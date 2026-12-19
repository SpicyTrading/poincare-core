/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PoincareCore.Part457
import PoincareCore.Part456
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ContMDiffOn
local notation:max "Qd" => ContDiff
local notation:max "Qe" => EuclideanSpace
local notation:max "Qf" => MeasurableSpace
local notation:max "Qg" => AffineBasis
local notation:max "Qh" => IsCompact
local notation:max "Qi" => ChartedSpace
local notation:max "Qj" => IsManifold
local notation:max "Qk" => HasDerivAt
local notation:max "Ql" => BorelSpace
local notation:max "Qm" => ConnectedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set MeasureTheory Topology
open scoped Manifold ContDiff
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qi (Qe ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
theorem ugS
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (time : ℝ)
    (ad9 agM : ℝ → P.charts.Point)
    (axj : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 ad9)
    (aTx : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 agM)
    (hp0 : Function.Periodic ad9 c9)
    (hp1 : Function.Periodic agM c9)
    (a5p : aKM P ad9 time) (bku : aKM P agM time)
    (A0 : agw (P.flow.metric time) ad9 agM)
    {delta : ℝ} (hdelta : 0 < delta) (cQ : delta < auxiliary) :
    let c0 := anB Q (Q.circle.quotient 0) ∘ ad9
    let c1 := anB Q (Q.circle.quotient delta) ∘ agM
    ∃ (m : ℕ) (e : Q.charts.Point → EuclideanSpace ℝ (Fin m))
      (R T : EuclideanSpace ℝ (Fin m) →L[ℝ] aW)
      (H0 H1 : ℝ ≃o ℝ) (D : ℝ)
      (B : Q.charts.Point → EuclideanSpace ℝ (Fin m) →L[ℝ]
        EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ),
      ContMDiff (𝓡 ((n + 1) + 1)) (𝓡 m) ∞ e ∧ IsClosedEmbedding e ∧
      q6.aKE (n := (n + 1) + 1) e ∧
      (∀ q, R (e q) = aSK q.1.2) ∧
      (∀ q, T (e q) = aSK q.2) ∧
      0 < D ∧
      (∀ x, H0 (x + c9) = H0 x + D) ∧
      (∀ x, H1 (x + c9) = H1 x + D) ∧
      (∀ x, P.circle.quotient (H0 x) = (ad9 x).2) ∧
      (∀ x, P.circle.quotient (H1 x) = (agM x).2) ∧
      Continuous B ∧ (∀ q v, 0 ≤ B q v v) ∧
      (∀ q v w, B q v w = B q w v) ∧
      (∀ (q : Q.charts.Point) (v : TangentSpace (𝓡 ((n + 1) + 1)) q),
        B q (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v)
          (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v) = (Q.flow.metric time).inner q v v) ∧
      ∃ r : ℝ, 0 < r ∧
        ∃ L : ah9 (n := (n + 1) + 1)
            e R c0 c1 H0 H1 (c9 / circumference) D,
          ContMDiffOn (𝓡 2) (𝓡 ((n + 1) + 1)) ∞ L.annulus.map
            (interior pJ) ∧
          L.annulus.anI B r ≤ aMt (Q.flow.metric time) c0 c1 ∧
          ∀ s : ℝ, 0 < s →
            ∀ A : ah9 (n := (n + 1) + 1)
                e R c0 c1 H0 H1 (c9 / circumference) D,
              L.annulus.anI B r ≤ A.annulus.anI B s := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let : Fact (0 < auxiliary) := ⟨Q.circle.positive⟩
  obtain ⟨m, e, R, T, H0, H1, D, B, he, hei, yA, hR, hT, hD, hH0, hH1,
      hzero, hone, hB, hpos, hsymm, hdiag, r, hr, A, hA, aeW, ai4⟩ :=
    ug9 P Q time ad9 agM axj aTx
      hp0 hp1 a5p bku A0 hdelta cQ
  have hbounded : Bornology.IsBounded (range B) := (isCompact_range hB).isBounded
  obtain ⟨K, hK⟩ := hbounded.exists_norm_le
  have hsm := fKf P Q e (he.of_le (by simp))
    hei.isEmbedding yA R hR A (Q.flow.metric time) B hB
    (fun q => hK _ (mem_range_self q)) hdiag hr (ai4 r hr) hA
  exact ⟨m, e, R, T, H0, H1, D, B, he, hei, yA, hR, hT, hD, hH0, hH1,
    hzero, hone, hB, hpos, hsymm, hdiag, r, hr, A, hsm, aeW, ai4⟩
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem h9q
    {I : Type*} [Fintype I] (face : I → auq d6)
    (F : I → Qa d6 d6)
    (b : I → Qg (Fin 3) ℝ d6)
    (hF : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (o7 : ∀ i, (face i).carrier = F i '' convexHull ℝ (range (b i)))
    (fq : ∀ i k, ((face i).boundary k).map = F i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (hinj : ∀ i k, InjOn ((face i).boundary k).map (Icc (0 : ℝ) 1))
    (hinter : ∀ i j, i ≠ j →
      (∃ k l : Fin 3, (face i).carrier ∩ (face j).carrier =
          ((face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
          ((face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ w : Fin 3, (face i).carrier ∩ (face j).carrier ⊆ {F i (b i w)})
    (cW : ∀ i j, i ≠ j →
      (face i).carrier ∩ (face j).carrier ⊆ frontier (face i).carrier)
    (g : RiemannianMetric 2 d6)
    {gamma : ℝ → d6} (hg : Qd ℝ ∞ gamma) {a b' p : ℝ}
    (hginj : InjOn gamma (Icc a b')) (hp : p ∈ Ioo a b') (l7 : deriv gamma p ≠ 0)
    {K U V : Set d6} (hK : Qh K) (hpK : gamma p ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = gamma '' Icc a b' ∪ K) (hfV : frontier V = frontier U)
    (hcover : (⋃ i, (face i).carrier) = closure U)
    (q : Euler.ali F b) (hq : q.1 = gamma p) :
    avo g F b q.1 = Real.pi := by
  obtain ⟨phi, ell, hd, hzero, hell, wD⟩ :=
    oDC hg hginj hp l7 hK hpK
      hU hV hdisj hfU hfV
  apply leR face F b hF hFi hsource o7
    fq hinj hinter cW g q (hq.symm ▸ hd) (hq.symm ▸ hzero) hell
  simpa only [hq, hcover] using wD
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Bundle
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem uD9
    {I : Type*} [Fintype I]
    (g : RiemannianMetric 2 d6)
    (F : I → Qa d6 d6)
    (b : I → Qg (Fin 3) ℝ d6)
    (hF : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (cW : ∀ i j, i ≠ j →
      (F i '' convexHull ℝ (range (b i))) ∩ (F j '' convexHull ℝ (range (b j))) ⊆
        frontier (F i '' convexHull ℝ (range (b i))))
    (q : d6) (agu : ∀ i, F i (b i 0) = q)
    {phi : d6 → ℝ × ℝ}
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (jw : HasFDerivAt phi L.toContinuousLinearMap q) (hzero : phi q = 0)
    (positive : Bool)
    (wD : ∀ᶠ z in 𝓝 q,
      z ∈ ⋃ i, F i '' convexHull ℝ (range (b i)) ↔
        if positive then 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2
        else (phi z).1 ≤ 0 ∨ (phi z).2 ≤ 0) :
    (∑ i, au8 g (F i) (b i) 0) =
      if positive then g.agT q (L.symm (1, 0)) (L.symm (0, 1))
      else 2 * Real.pi - g.agT q (L.symm (1, 0)) (L.symm (0, 1)) := by
  let x (i : I) : d6 := anp (F i) (b i) 0 1
  let y (i : I) : d6 := anp (F i) (b i) 0 2
  let u := L.symm (1, 0)
  let v := L.symm (0, 1)
  have hu : u ≠ 0 := by
    intro h
    have hh := congrArg (fun w => (L w).1) h
    norm_num [u] at hh
  have hv : v ≠ 0 := by
    intro h
    have hh := congrArg (fun w => (L w).2) h
    norm_num [v] at hh
  have huv : g.agT q u v ∈ Ioo (0 : ℝ) Real.pi := by
    apply g.kQH
    intro a ha
    have hh := congrArg (fun w => (L w).2) ha
    norm_num [u, v] at hh
  have htarget (w : d6) :
      (∃ a c : ℝ, 0 < a ∧ 0 < c ∧ w = a • u + c • v) ↔
        0 < (L w).1 ∧ 0 < (L w).2 := by
    constructor
    · rintro ⟨a, c, ha, hc, rfl⟩
      simpa [u, v] using And.intro ha hc
    · intro hw
      refine ⟨(L w).1, (L w).2, hw.1, hw.2, ?_⟩
      apply L.injective
      simp [u, v]
  have hangle (i : I) : g.agT q (x i) (y i) =
      au8 g (F i) (b i) 0 := by
    change g.agT q (x i) (y i) = g.agT (F i (b i 0)) (x i) (y i)
    exact congrArg (fun p : d6 => g.agT p (x i) (y i)) (agu i).symm
  have hmem (i : I) : q ∈ F i '' convexHull ℝ (range (b i)) :=
    ⟨b i 0, subset_convexHull ℝ _ (mem_range_self 0), agu i⟩
  have hcone (i : I) (w : d6) :
      (∀ k, (b i).coord k ((F i).symm q) = 0 →
        0 < fderiv ℝ (fun z => (b i).coord k ((F i).symm z)) q w) ↔
      ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ w = a • x i + c • y i := by
    have h := lcG (F i) (b i) (hF i) (hFi i)
      (hsource i) w
    rw [agu] at h
    simpa only [x, y, bzY _ _ (hF i) (hsource i),
      mfderiv_eq_fderiv, TangentSpace] using h
  have hx (i : I) : x i ≠ 0 :=
    cPg (F i) (b i) (hF i) (hFi i) (hsource i)
      (by decide : (0 : Fin 3) ≠ 1)
  have hy (i : I) : y i ≠ 0 :=
    cPg (F i) (b i) (hF i) (hFi i) (hsource i)
      (by decide : (0 : Fin 3) ≠ 2)
  have jw4 (i : I) : g.agT q (x i) (y i) ∈ Ioo (0 : ℝ) Real.pi := by
    rw [hangle]
    exact jlm g (F i) (b i) (hF i) (hFi i) (hsource i) 0
  have asY := uEa F b hF hFi hsource cW
    L jw hzero positive wD
  simp only [hmem, true_and, true_implies, hcone] at asY
  simp_rw [← htarget] at asY
  cases positive
  · have hsum := uDj g q x y u v
      hx hy jw4 hu hv huv (by simpa only [Bool.false_eq_true, if_false] using asY)
    simpa only [hangle, Bool.false_eq_true, if_false] using hsum
  · have hsum := uDi g q x y u v
      hx hy jw4 hu hv huv (by simpa only [if_true] using asY)
    simpa only [hangle, if_true] using hsum
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem uO1
    {gamma : ℝ → d6} (hg : Qd ℝ ∞ gamma) {T p : ℝ}
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (hp : p ∈ Ioo (0 : ℝ) T) (l7 : deriv gamma p ≠ 0)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = gamma '' Icc 0 T)
    (hfV : frontier V = gamma '' Icc 0 T) :
    ∃ (phi : d6 → ℝ) (ell : d6 →L[ℝ] ℝ),
      HasFDerivAt phi ell (gamma p) ∧ phi (gamma p) = 0 ∧ ell ≠ 0 ∧
        (∀ᶠ z in 𝓝 (gamma p), z ∈ closure U ↔ 0 ≤ phi z) := by
  obtain ⟨L, h, S, x, hS, hx, hh, jU, wD⟩ :=
    uE9 hg j6 hinj hp l7 hU hV hdisj hfU hfV
  let X : d6 →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp L.toContinuousLinearMap
  let Y : d6 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp L.toContinuousLinearMap
  let phi := fun z => Y z - h (X z)
  let ell : d6 →L[ℝ] ℝ := Y - deriv h x • X
  have hdh : Qk h (deriv h x) x :=
    ((hh x hx).contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp) |>.hasDerivAt
  have ffm : X (gamma p) = x := by
    change (L (gamma p)).1 = x
    rw [jU]
  have leL : Y (gamma p) = h x := by
    change (L (gamma p)).2 = h x
    rw [jU]
  have hd : HasFDerivAt phi ell (gamma p) := by
    exact Y.hasFDerivAt.sub
      (hdh.comp_hasFDerivAt_of_eq (gamma p) X.hasFDerivAt ffm.symm)
  have hv : ell (L.symm (0, 1)) = 1 := by
    change (L (L.symm (0, 1))).2 - deriv h x * (L (L.symm (0, 1))).1 = 1
    rw [L.apply_symm_apply]
    simp
  have hell : ell ≠ 0 := by
    intro heq
    have hz : ell (L.symm (0, 1)) = 0 := by rw [heq]; rfl
    linarith
  refine ⟨phi, ell, hd, ?_, hell, ?_⟩
  · dsimp only [phi]
    rw [ffm, leL, sub_self]
  · have ht : Tendsto L (𝓝 (gamma p)) (𝓝 (x, h x)) := by
      rw [← jU]
      exact L.continuous.tendsto _
    filter_upwards [ht.eventually wD] with z hz
    change z ∈ closure U ↔ 0 ≤ (L z).2 - h (L z).1
    rw [sub_nonneg]
    simpa only [L.symm_apply_apply] using hz.1
theorem uO2
    {I : Type*} [Fintype I] (face : I → auq d6)
    (F : I → Qa d6 d6)
    (b : I → Qg (Fin 3) ℝ d6)
    (hF : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (o7 : ∀ i, (face i).carrier = F i '' convexHull ℝ (range (b i)))
    (fq : ∀ i k, ((face i).boundary k).map = F i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (hinj : ∀ i k, InjOn ((face i).boundary k).map (Icc (0 : ℝ) 1))
    (hinter : ∀ i j, i ≠ j →
      (∃ k l : Fin 3, (face i).carrier ∩ (face j).carrier =
          ((face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
          ((face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ w : Fin 3, (face i).carrier ∩ (face j).carrier ⊆ {F i (b i w)})
    (cW : ∀ i j, i ≠ j →
      (face i).carrier ∩ (face j).carrier ⊆ frontier (face i).carrier)
    (g : RiemannianMetric 2 d6)
    {gamma : ℝ → d6} (hg : Qd ℝ ∞ gamma) {T p : ℝ}
    (j6 : gamma 0 = gamma T) (hginj : InjOn gamma (Ico 0 T))
    (hp : p ∈ Ioo (0 : ℝ) T) (l7 : deriv gamma p ≠ 0)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = gamma '' Icc 0 T)
    (hfV : frontier V = gamma '' Icc 0 T)
    (hcover : (⋃ i, (face i).carrier) = closure U)
    (q : Euler.ali F b) (hq : q.1 = gamma p) :
    avo g F b q.1 = Real.pi := by
  obtain ⟨phi, ell, hd, hzero, hell, wD⟩ :=
    uO1 hg j6 hginj hp l7 hU hV hdisj hfU hfV
  apply leR face F b hF hFi hsource o7
    fq hinj hinter cW g q (hq.symm ▸ hd) (hq.symm ▸ hzero) hell
  simpa only [hq, hcover] using wD
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Matrix
open PoincareMT.Topology.Surface Poincare.Topology.Plane.anf
namespace PoincareMT
theorem uCZ
    {gamma : ℝ → d6} (hg : Qd ℝ ∞ gamma) {T : ℝ} (hT : 0 < T)
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    (hind : LinearIndependent ℝ
      (![deriv gamma 0, -deriv gamma T] : Fin 2 → d6))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = gamma '' Icc 0 T)
    (hfV : frontier V = gamma '' Icc 0 T) (hcompact : Qh (closure U))
    (acX : ∀ t ∈ Ioo (0 : ℝ) T, ∀ᶠ z in 𝓝[>] (0 : ℝ),
      gamma t + z • Poincare.Topology.Plane.Curves.ajJ (deriv gamma t) ∈ U) :
    ∃ (m : ℕ) (face : Fin m → auq d6)
      (C : Fin m → Qa Plane d6)
      (b : Fin m → Qg (Fin 3) ℝ Plane),
      (∀ p, Qc (𝓡 2) (𝓡 2) ∞ (C p) (C p).source) ∧
      (∀ p, Qc (𝓡 2) (𝓡 2) ∞ (C p).symm (C p).target) ∧
      (∀ p, convexHull ℝ (range (b p)) ⊆ (C p).source) ∧
      (∀ p, (face p).carrier = C p '' convexHull ℝ (range (b p))) ∧
      (∀ p k, ((face p).boundary k).map = C p ∘
        adz (b p (k.succAbove 0)) (b p (k.succAbove 1))) ∧
      (∀ p q, p ≠ q → (face p).carrier ∩ (face q).carrier ⊆ frontier (face p).carrier) ∧
      (∀ p q, p ≠ q →
        (∃ k l : Fin 3, (face p).carrier ∩ (face q).carrier =
          ((face p).boundary k).map '' Icc (0 : ℝ) 1 ∧
          ((face p).boundary k).map '' Icc (0 : ℝ) 1 =
            ((face q).boundary l).map '' Icc (0 : ℝ) 1) ∨
        ∃ v : Fin 3, (face p).carrier ∩ (face q).carrier ⊆ {C p (b p v)}) ∧
      (⋃ p, (face p).carrier) = closure U := by
  classical
  obtain ⟨n, F, d, hF, hFi, hsource, aXV, wD⟩ :=
    uQH hg hT j6 hinj l7 hind
      hU hV hdisj hfU hfV hcompact acX
  obtain ⟨marks, R, hinter, hcover⟩ :=
    lfl F d hF hFi hsource aXV
  let A := (i : Fin n) × (R i).mesh.Triangle
  let _ := Fintype.ofFinite A
  let index := Fintype.equivFin A
  let face (p : Fin (Fintype.card A)) := (R (index.symm p).1).face (index.symm p).2
  let C (p : Fin (Fintype.card A)) := F (index.symm p).1
  let b (p : Fin (Fintype.card A)) :=
    acE (R (index.symm p).1).mesh (index.symm p).2
  refine ⟨Fintype.card A, face, C, b, fun p => hF _, fun p => hFi _,
    fun p => (R (index.symm p).1).ayI (index.symm p).2,
    fun p => (R (index.symm p).1).aCZ (index.symm p).2,
    fun p k => (R (index.symm p).1).amf (index.symm p).2 k, ?_, ?_, ?_⟩
  · intro p q hpq
    exact (hinter (index.symm p) (index.symm q)
      (fun h => hpq (index.symm.injective h))).2
  · intro p q hpq
    exact (hinter (index.symm p) (index.symm q)
      (fun h => hpq (index.symm.injective h))).1
  · rw [← wD, ← hcover]
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨index.symm p, hp⟩
    · intro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      apply mem_iUnion.mpr
      refine ⟨index p, ?_⟩
      change x ∈ ((R (index.symm (index p)).1).face (index.symm (index p)).2).carrier
      rw [index.symm_apply_apply]
      exact hp
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem oGA
    {I : Type*} [Fintype I] (face : I → auq d6)
    (F : I → Qa d6 d6)
    (b : I → Qg (Fin 3) ℝ d6)
    (hF : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, Qc (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (o7 : ∀ i, (face i).carrier = F i '' convexHull ℝ (range (b i)))
    (fq : ∀ i k, ((face i).boundary k).map = F i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (hinj : ∀ i k, InjOn ((face i).boundary k).map (Icc (0 : ℝ) 1))
    (hinter : ∀ i j, i ≠ j →
      (∃ k l : Fin 3, (face i).carrier ∩ (face j).carrier =
          ((face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
          ((face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ w : Fin 3, (face i).carrier ∩ (face j).carrier ⊆ {F i (b i w)})
    (cW : ∀ i j, i ≠ j →
      (face i).carrier ∩ (face j).carrier ⊆ frontier (face i).carrier)
    (g : RiemannianMetric 2 d6) (q : Euler.ali F b)
    {alpha beta : ℝ → d6}
    (ha : Qd ℝ ∞ alpha) (hb : Qd ℝ ∞ beta)
    {a A B d c : ℝ} (haA : a < A) (hBd : B < d) (hc : 0 < c)
    (hai : InjOn alpha (Icc a A)) (hbi : InjOn beta (Icc B d))
    (j6 : alpha A = beta B) (hreg : deriv alpha A ≠ 0)
    (aks : deriv beta B = c • deriv alpha A)
    {K U V : Set d6} (hK : Qh K) (hpK : alpha A ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = (alpha '' Icc a A ∪ beta '' Icc B d) ∪ K)
    (hfV : frontier V = frontier U)
    (hcover : (⋃ i, (face i).carrier) = closure U) (hq : q.1 = alpha A) :
    avo g F b q.1 = Real.pi := by
  obtain ⟨phi, ell, hd, hz, hell, wD⟩ :=
    uN1 ha hb haA hBd hc hai hbi
      j6 hreg aks hK hpK hU hV hdisj hfU hfV
  apply leR face F b hF hFi hsource
    o7 fq hinj hinter cW g q (phi := phi) (ell := ell)
  · simpa only [hq] using hd
  · simpa only [hq] using hz
  · exact hell
  · simpa only [hq, hcover] using wD
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface Poincare.Topology.Plane.anf
open aeO
namespace PoincareMT.bWM
theorem lfD
    {gamma : Bool → ℝ → d6} {sigma : ℝ → d6}
    {T b : Bool → ℝ} {S : ℝ} {U : Set d6}
    {C : bFA gamma sigma T S U}
    (D : bWM C b)
    (hU : IsOpen U) (hcompact : Qh (closure U))
    (cW : frontier U = gamma false '' Icc 0 (T false) ∪
      gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S) :
    ∃ (m : ℕ) (F : Fin m → Qa Plane d6)
      (basis : Fin m → Qg (Fin 3) ℝ Plane),
      (∀ p, Qc (𝓡 2) (𝓡 2) ∞ (F p) (F p).source) ∧
      (∀ p, Qc (𝓡 2) (𝓡 2) ∞ (F p).symm (F p).target) ∧
      (∀ p, convexHull ℝ (range (basis p)) ⊆ (F p).source) ∧
      (∀ p q, p ≠ q → aqX
        (F p) (F q) (basis p) (basis q)) ∧
      (⋃ p, F p '' convexHull ℝ (range (basis p))) = closure U := by
  classical
  obtain ⟨A, _, core, _, _, _, _, aMW, eN2, fLT, _⟩ :=
    D.lfE hU hcompact cW
  let occupied (e : Bool) (i : Bool × Bool) :=
    if C.positive e then i = (true, true) else i ≠ (true, true)
  let J := {p : Bool × (Bool × Bool) // occupied p.1 p.2}
  let G : J → Qa Plane d6 := fun j => A.coordinates j.1.1 j.1.2
  let d : J → Qg (Fin 3) ℝ Plane := fun j => A.basis j.1.1 j.1.2
  have n8 (e : Bool) (i : Bool × Bool) (hi : occupied e i) :
      (A.face e i).carrier ⊆ C.carrier e := by
    rw [← A.fLS e]
    exact fun _ hp => mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hp⟩⟩
  have hGG (j k : J) (hjk : j ≠ k) :
      aqX (G j) (G k) (d j) (d k) := by
    rcases j with ⟨⟨e, i⟩, hi⟩
    rcases k with ⟨⟨f, j⟩, hj⟩
    by_cases hef : e = f
    · subst f
      exact A.canonical e i j (fun h => hjk (Subtype.ext (congrArg (Prod.mk e) h)))
    · apply aqX.disjoint
      change Disjoint (A.coordinates e i '' convexHull ℝ (range (A.basis e i)))
        (A.coordinates f j '' convexHull ℝ (range (A.basis f j)))
      rw [← A.carrier, ← A.carrier]
      exact (C.disjoint_of_ne e f hef).mono (n8 e i hi) (n8 f j hj)
  have ahd (j : J) : G j '' affineSegment ℝ (d j ((0 : Fin 3).succAbove 0))
      (d j ((0 : Fin 3).succAbove 1)) = segment ℝ
        (C.chart j.1.1 (aey 0 j.1.2 (C.radius j.1.1, 0)))
        (C.chart j.1.1 (aey 0 j.1.2 (0, C.radius j.1.1))) := by
    dsimp only [G, d]
    rw [← Euler.b9v, ← image_comp, ← A.boundary, segment_eq_image]
    exact image_congr (fun t _ => A.chord j.1.1 j.1.2 t)
  have ahw (i : D.bPf) (right : Bool) : ∃ u v : d6,
      ((D.awF i).rE.ajE right).map '' Icc (0 : ℝ) 1 = segment ℝ u v := by
    rw [(D.awF i).rE.aVu]
    cases right
    · exact ⟨_, _, dmT (D.awF i).frame (D.awF i).rE⟩
    · exact ⟨_, _, dau (D.awF i).frame (D.awF i).rE⟩
  obtain ⟨m, F, basis, hF, hFi, hsource, aXV, hsupport⟩ :=
    lfI
      (fun i =>
        (m8.trans (D.awF i).frame).toHomeomorph.toOpenPartialHomeomorph)
      (fun i => (D.awF i).graph) (fun i => (D.awF i).left)
      (fun i => (D.awF i).right) (fun i => (D.awF i).left_direction.1)
      (fun i => (D.awF i).left_direction.2) (fun i => (D.awF i).right_direction.1)
      (fun i => (D.awF i).right_direction.2) (fun i => (D.awF i).cfV)
      (fun i => (D.awF i).cfW) (fun i => (D.awF i).rE)
      (fun i => contMDiffOn_iff_contDiffOn.mpr
        (m8.trans (D.awF i).frame).contDiff.contDiffOn)
      (fun i => contMDiffOn_iff_contDiffOn.mpr
        (m8.trans (D.awF i).frame).symm.contDiff.contDiffOn)
      D.lfu ahw G d (fun j => A.smooth j.1.1 j.1.2)
      (fun j => A.yF j.1.1 j.1.2) (fun j => A.source j.1.1 j.1.2) hGG
      (fun _ => 0)
      (fun j => C.chart j.1.1 (aey 0 j.1.2 (C.radius j.1.1, 0)))
      (fun j => C.chart j.1.1 (aey 0 j.1.2 (0, C.radius j.1.1))) ahd
      (by
        intro i j p hp
        change p ∈ (D.awF i).rE.carrier ∩
          (A.coordinates j.1.1 j.1.2 '' convexHull ℝ (range (A.basis j.1.1 j.1.2))) at hp
        rw [← A.carrier] at hp
        exact D.dQg j.1.1 i ⟨n8 _ _ j.2 hp.2, hp.1⟩)
      (by
        intro i j p hp
        change p ∈ A.coordinates j.1.1 j.1.2 '' affineSegment ℝ
          (A.basis j.1.1 j.1.2 ((0 : Fin 3).succAbove 0))
          (A.basis j.1.1 j.1.2 ((0 : Fin 3).succAbove 1))
        rw [← Euler.b9v, ← image_comp, ← A.boundary]
        exact D.lfH hU A j.1.1 j.1.2 j.2 i
          ⟨(A.carrier _ _).symm.subset hp.2, hp.1⟩)
      core (fun t j => eN2 j.1.1 j.1.2 j.2 t) (fun t i p => fLT i t p)
  have aOl : (⋃ j : J, G j '' convexHull ℝ (range (d j))) =
      C.carrier false ∪ C.carrier true := by
    ext p
    constructor
    · intro hp
      obtain ⟨j, hp⟩ := mem_iUnion.mp hp
      have h : p ∈ C.carrier j.1.1 := n8 _ _ j.2 ((A.carrier _ _).symm.subset hp)
      cases he : j.1.1
      · exact Or.inl (by simpa only [he] using h)
      · exact Or.inr (by simpa only [he] using h)
    · rintro (hp | hp)
      · obtain ⟨i, hi, hp⟩ := mem_iUnion₂.mp hp
        apply mem_iUnion.mpr
        refine ⟨⟨(false, i), hi⟩, ?_⟩
        change p ∈ A.coordinates false i '' convexHull ℝ (range (A.basis false i))
        rwa [← A.carrier, A.dQx]
      · obtain ⟨i, hi, hp⟩ := mem_iUnion₂.mp hp
        apply mem_iUnion.mpr
        refine ⟨⟨(true, i), hi⟩, ?_⟩
        change p ∈ A.coordinates true i '' convexHull ℝ (range (A.basis true i))
        rwa [← A.carrier, A.dQx]
  refine ⟨m, F, basis, hF, hFi, hsource, aXV, ?_⟩
  rw [hsupport, aOl, D.fLN]
  simpa only [carrier, union_assoc] using aMW.symm
end PoincareMT.bWM
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface Poincare.Topology.Plane.anf
open aeO
namespace PoincareMT.b0U
theorem lfD
    {base alpha beta : ℝ → d6} {D A B : ℝ} {U : Set d6}
    {C : dQC base alpha beta D A B U} (P : b0U C)
    (hU : IsOpen U) (hcompact : Qh (closure U))
    (cW : frontier U = base '' Icc 0 D ∪ (alpha '' Icc 0 A ∪ beta '' Icc 0 B)) :
    ∃ (m : ℕ) (F : Fin m → Qa Plane d6)
      (basis : Fin m → Qg (Fin 3) ℝ Plane),
      (∀ p, Qc (𝓡 2) (𝓡 2) ∞ (F p) (F p).source) ∧
      (∀ p, Qc (𝓡 2) (𝓡 2) ∞ (F p).symm (F p).target) ∧
      (∀ p, convexHull ℝ (range (basis p)) ⊆ (F p).source) ∧
      (∀ p q, p ≠ q → aqX
        (F p) (F q) (basis p) (basis q)) ∧
      (⋃ p, F p '' convexHull ℝ (range (basis p))) = closure U := by
  classical
  obtain ⟨bIz, _, core, _, _, _, _, aMW, eN2, fLT, _⟩ :=
    P.lfE hU hcompact cW
  let occupied (e : Fin 3) (i : Bool × Bool) :=
    if C.positive e then i = (true, true) else i ≠ (true, true)
  let J := {p : Fin 3 × (Bool × Bool) // occupied p.1 p.2}
  let G : J → Qa Plane d6 :=
    fun j => bIz.coordinates j.1.1 j.1.2
  let d : J → Qg (Fin 3) ℝ Plane := fun j => bIz.basis j.1.1 j.1.2
  have n8 (e : Fin 3) (i : Bool × Bool) (hi : occupied e i) :
      (bIz.face e i).carrier ⊆ C.carrier e := by
    rw [← bIz.fLS e]
    exact fun _ hp => mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hp⟩⟩
  have hGG (j k : J) (hjk : j ≠ k) :
      aqX (G j) (G k) (d j) (d k) := by
    rcases j with ⟨⟨e, i⟩, hi⟩
    rcases k with ⟨⟨f, j⟩, hj⟩
    by_cases hef : e = f
    · subst f
      exact bIz.canonical e i j (fun h => hjk (Subtype.ext (congrArg (Prod.mk e) h)))
    · apply aqX.disjoint
      change Disjoint (bIz.coordinates e i '' convexHull ℝ (range (bIz.basis e i)))
        (bIz.coordinates f j '' convexHull ℝ (range (bIz.basis f j)))
      rw [← bIz.carrier, ← bIz.carrier]
      exact (C.separated hef).mono (n8 e i hi) (n8 f j hj)
  have ahd (j : J) : G j '' affineSegment ℝ (d j ((0 : Fin 3).succAbove 0))
      (d j ((0 : Fin 3).succAbove 1)) = segment ℝ
        (C.chart j.1.1 (aey 0 j.1.2 (C.radius j.1.1, 0)))
        (C.chart j.1.1 (aey 0 j.1.2 (0, C.radius j.1.1))) := by
    dsimp only [G, d]
    rw [← Euler.b9v, ← image_comp, ← bIz.boundary, segment_eq_image]
    exact image_congr (fun t _ => bIz.chord j.1.1 j.1.2 t)
  have ahw (i : P.bPf) (right : Bool) : ∃ u v : d6,
      ((P.awF i).rE.ajE right).map '' Icc (0 : ℝ) 1 = segment ℝ u v := by
    rw [(P.awF i).rE.aVu]
    cases right
    · exact ⟨_, _, dmT (P.awF i).frame (P.awF i).rE⟩
    · exact ⟨_, _, dau (P.awF i).frame (P.awF i).rE⟩
  obtain ⟨m, F, basis, hF, hFi, hsource, aXV, hsupport⟩ :=
    lfI
      (fun i =>
        (m8.trans (P.awF i).frame).toHomeomorph.toOpenPartialHomeomorph)
      (fun i => (P.awF i).graph) (fun i => (P.awF i).left)
      (fun i => (P.awF i).right) (fun i => (P.awF i).left_direction.1)
      (fun i => (P.awF i).left_direction.2) (fun i => (P.awF i).right_direction.1)
      (fun i => (P.awF i).right_direction.2) (fun i => (P.awF i).cfV)
      (fun i => (P.awF i).cfW) (fun i => (P.awF i).rE)
      (fun i => contMDiffOn_iff_contDiffOn.mpr
        (m8.trans (P.awF i).frame).contDiff.contDiffOn)
      (fun i => contMDiffOn_iff_contDiffOn.mpr
        (m8.trans (P.awF i).frame).symm.contDiff.contDiffOn)
      P.lfu ahw G d (fun j => bIz.smooth j.1.1 j.1.2)
      (fun j => bIz.yF j.1.1 j.1.2) (fun j => bIz.source j.1.1 j.1.2) hGG
      (fun _ => 0)
      (fun j => C.chart j.1.1 (aey 0 j.1.2 (C.radius j.1.1, 0)))
      (fun j => C.chart j.1.1 (aey 0 j.1.2 (0, C.radius j.1.1))) ahd
      (by
        intro i j p hp
        change p ∈ (P.awF i).rE.carrier ∩
          (bIz.coordinates j.1.1 j.1.2 '' convexHull ℝ (range (bIz.basis j.1.1 j.1.2))) at hp
        rw [← bIz.carrier] at hp
        exact P.dQg j.1.1 i ⟨n8 _ _ j.2 hp.2, hp.1⟩)
      (by
        intro i j p hp
        change p ∈ bIz.coordinates j.1.1 j.1.2 '' affineSegment ℝ
          (bIz.basis j.1.1 j.1.2 ((0 : Fin 3).succAbove 0))
          (bIz.basis j.1.1 j.1.2 ((0 : Fin 3).succAbove 1))
        rw [← Euler.b9v, ← image_comp, ← bIz.boundary]
        exact P.lfH hU bIz j.1.1 j.1.2 j.2 i
          ⟨(bIz.carrier _ _).symm.subset hp.2, hp.1⟩)
      core (fun t j => eN2 j.1.1 j.1.2 j.2 t) (fun t i p => fLT i t p)
  have aOl : (⋃ j : J, G j '' convexHull ℝ (range (d j))) = ⋃ e, C.carrier e := by
    ext p
    constructor
    · intro hp
      obtain ⟨j, hp⟩ := mem_iUnion.mp hp
      exact mem_iUnion.mpr ⟨j.1.1, n8 _ _ j.2 ((bIz.carrier _ _).symm.subset hp)⟩
    · intro hp
      obtain ⟨e, hp⟩ := mem_iUnion.mp hp
      obtain ⟨i, hi, hp⟩ := mem_iUnion₂.mp hp
      apply mem_iUnion.mpr
      refine ⟨⟨(e, i), hi⟩, ?_⟩
      change p ∈ bIz.coordinates e i '' convexHull ℝ (range (bIz.basis e i))
      rwa [← bIz.carrier, bIz.dQx]
  refine ⟨m, F, basis, hF, hFi, hsource, aXV, ?_⟩
  rw [hsupport, aOl, P.fLN]
  simpa only [carrier, union_assoc] using aMW.symm
end PoincareMT.b0U
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Matrix
open PoincareMT.Topology.Surface Poincare.Topology.Plane.anf
open aeO
namespace PoincareMT
private theorem oGZ
    {gamma : ℝ → d6} {T : ℝ} {r : Bool → ℝ} (rev : Bool)
    {n : ℕ} (c : Fin (n + 1) → ℝ) (hc : StrictMono c)
    (fO : c 0 = r (if rev then !false else false))
    (hlast : c (Fin.last n) = T - r (if rev then !true else true)) (i : Fin n) :
    (fun t => gamma (if rev then T - t else t)) '' Icc (c i.castSucc) (c i.succ) ⊆
      gamma '' Icc (r false) (T - r true) := by
  rintro p ⟨t, ht, rfl⟩
  have hlo : r (if rev then !false else false) ≤ t := by
    rw [← fO]
    exact (hc.monotone (Fin.zero_le i.castSucc)).trans ht.1
  have hhi : t ≤ T - r (if rev then !true else true) := by
    rw [← hlast]
    exact ht.2.trans (hc.monotone (Fin.le_last i.succ))
  refine ⟨if rev then T - t else t, ?_, rfl⟩
  cases rev with
  | false => simpa using And.intro hlo hhi
  | true =>
    have hlo' : r true ≤ t := by simpa using hlo
    have bZX : t ≤ T - r false := by simpa using hhi
    change T - t ∈ Icc (r false) (T - r true)
    constructor <;> linarith
theorem uLT
    {alpha beta : ℝ → d6} (ha : Qd ℝ ∞ alpha)
    (hb : Qd ℝ ∞ beta) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (bfC : ∀ t ∈ Ioo (0 : ℝ) A, deriv alpha t ≠ 0)
    (bi5 : ∀ t ∈ Ioo (0 : ℝ) B, deriv beta t ≠ 0)
    (hinter : (alpha '' Icc 0 A) ∩ (beta '' Icc 0 B) ⊆ {alpha 0, alpha A})
    (hbase : beta 0 = alpha 0) (j6 : beta B = alpha A)
    (bAl : LinearIndependent ℝ
      (![deriv alpha 0, deriv beta 0] : Fin 2 → d6))
    (bAk : LinearIndependent ℝ
      (![-deriv alpha A, -deriv beta B] : Fin 2 → d6))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B)
    (hfV : frontier V = frontier U) (hcompact : Qh (closure U)) :
    ∃ (m : ℕ) (C : Fin m → Qa Plane d6)
      (b : Fin m → Qg (Fin 3) ℝ Plane) (p0 p1 : Fin m),
      (∀ p, Qc (𝓡 2) (𝓡 2) ∞ (C p) (C p).source) ∧
      (∀ p, Qc (𝓡 2) (𝓡 2) ∞ (C p).symm (C p).target) ∧
      (∀ p, convexHull ℝ (range (b p)) ⊆ (C p).source) ∧
      (∀ p q, p ≠ q → aqX (C p) (C q) (b p) (b q)) ∧
      (⋃ p, C p '' convexHull ℝ (range (b p))) = closure U ∧
      C p0 (b p0 0) = alpha 0 ∧ C p1 (b p1 0) = alpha A := by
  classical
  obtain ⟨H, r, F, W, positive, z4, lfW,
    ctd, d0, n0, c0, L0, G0, f0, a0C, _, hc0, b5c, d7j, _,
    B0, hB0, cHy, fLX, csc, _,
    c0n, d1, n1, c1, L1, G1, f1, bPa, _, hc1, gv4, gv5, _,
    B1, hB1, czM, hadj1, cj8, _, mD, core, lP, dlS, hlocal⟩ :=
    uLE ha hb hA hB hai hbi bfC bi5
      hinter hbase j6 bAl bAk hU hV hdisj hfU hfV hcompact
  let occupied (e : Bool) (i : Bool × Bool) :=
    if positive e then i = (true, true) else i ≠ (true, true)
  let D (e : Bool) := ⋃ i, ⋃ (_ : occupied e i),
    F e i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e}
  let R := ((D false ∪ D true) ∪ ⋃ i, (B0 i).carrier) ∪ ⋃ i, (B1 i).carrier
  change Disjoint (D false) (D true) at lfW
  change core.tobzA.support = closure (U \ R) at lP
  change closure U = R ∪ core.tobzA.support at dlS
  change ∀ p ∈ closure U ∩ frontier U, ∃ Q : Set d6,
    IsOpen Q ∧ p ∈ Q ∧ Q ∩ closure U ⊆ R at hlocal
  have hr (e : Bool) := (z4 e).1
  have aSD (e : Bool) := (z4 e).2.1
  have hH0 (e : Bool) := (z4 e).2.2.2.1
  have mJ (e : Bool) := (z4 e).2.2.2.2.2.2.1
  have aEv (e : Bool) := (z4 e).2.2.2.2.2.2.2.1
  have cQ (e : Bool) := (z4 e).2.2.2.2.2.2.2.2.1
  have hFD (e : Bool) := (z4 e).2.2.2.2.2.2.2.2.2.2.2.1
  have hrA (e : Bool) : r e ≤ A := by linarith [aSD e, min_le_left A B]
  have hrB (e : Bool) : r e ≤ B := by linarith [aSD e, min_le_right A B]
  choose face n8 hzero hone htwo Q b hQ hQi hsource o7 fq using
    fun (e : Bool) (i : Bool × Bool) => d61
      (F e i) (hr e) (hFD e i).1 (hFD e i).2.2.1 (hFD e i).2.2.2.1
  have iaM (e : Bool) : (⋃ i, ⋃ (_ : occupied e i), (face e i).carrier) = D e := by
    simp only [n8]
    rfl
  have jxV (e : Bool) (i : Bool × Bool) (hi : occupied e i) :
      (face e i).carrier ⊆ D e := by
    rw [← iaM e]
    exact fun _ hx => mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hx⟩⟩
  have fL0 (e : Bool) : D e ⊆ D false ∪ D true := by
    cases e
    · exact subset_union_left
    · exact subset_union_right
  have aus (e : Bool) (i : Bool × Bool) : (face e i).carrier ⊆
      H e '' ((H e).source ∩ (aey 0 i) ''
        {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) := by
    rw [n8]
    exact (hFD e i).2.2.2.2.2.2.2.1
  have kJ (e : Bool) (i : Bool × Bool) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ((face e i).boundary 1).map t = H e (aey 0 i (0, t * r e)) := by
    rw [hone]
    exact (hFD e i).2.2.2.2.2.1 _ ⟨mul_nonneg ht.1 (hr e).le,
      mul_le_of_le_one_left (hr e).le ht.2⟩
  have fL1 (e : Bool) (i : Bool × Bool) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ((face e i).boundary 2).map t = H e (aey 0 i (t * r e, 0)) := by
    rw [htwo]
    exact (hFD e i).2.2.2.2.1 _ ⟨mul_nonneg ht.1 (hr e).le,
      mul_le_of_le_one_left (hr e).le ht.2⟩
  have ahd (e : Bool) (i : Bool × Bool) (t : ℝ) : ((face e i).boundary 0).map t =
      (1 - t) • H e (aey 0 i (r e, 0)) +
        t • H e (aey 0 i (0, r e)) := by
    rw [hzero, (hFD e i).2.2.2.2.2.2.1,
      (hFD e i).2.2.2.2.1 (r e) ⟨(hr e).le, le_rfl⟩,
      (hFD e i).2.2.2.2.2.1 (r e) ⟨(hr e).le, le_rfl⟩]
  have hCC (e : Bool) := jxN
    (H e) (hr e) (face e) (Q e) (b e) (o7 e) (fq e) (aus e)
      (fun i => by rw [n8]; exact (hFD e i).2.2.2.2.2.2.2.2)
      (cQ e) (kJ e) (fL1 e)
  let I := Fin n0 ⊕ Fin n1
  let L : I → d6 ≃L[ℝ] d6 := Sum.elim
    (fun i => m8.trans (L0 i).symm)
    (fun i => m8.trans (L1 i).symm)
  let lo : I → ℝ → ℝ := Sum.elim f0 f1
  let a : I → ℝ := Sum.elim (fun i => G0 i (c0 i.castSucc)) (fun i => G1 i (c1 i.castSucc))
  let z : I → ℝ := Sum.elim (fun i => G0 i (c0 i.succ)) (fun i => G1 i (c1 i.succ))
  let ua : I → ℝ := Sum.elim
    (fun i => (L0 i (d0 (c0 i.castSucc))).1) (fun i => (L1 i (d1 (c1 i.castSucc))).1)
  let wa : I → ℝ := Sum.elim
    (fun i => (L0 i (d0 (c0 i.castSucc))).2) (fun i => (L1 i (d1 (c1 i.castSucc))).2)
  let ub : I → ℝ := Sum.elim
    (fun i => (L0 i (d0 (c0 i.succ))).1) (fun i => (L1 i (d1 (c1 i.succ))).1)
  let wb : I → ℝ := Sum.elim
    (fun i => (L0 i (d0 (c0 i.succ))).2) (fun i => (L1 i (d1 (c1 i.succ))).2)
  let ell : I → ℝ := Sum.elim (fun _ => a0C) (fun _ => bPa)
  let b5I : ∀ i, ajc (L i).toHomeomorph.toOpenPartialHomeomorph
      (lo i) (a i) (z i) (ua i) (wa i) (ub i) (wb i) (ell i) (ell i) := Sum.rec B0 B1
  let g0 : ℝ → d6 := fun t => alpha (if ctd then A - t else t)
  let g1 : ℝ → d6 := fun t => beta (if c0n then B - t else t)
  let bLQ (j : Fin (n0 + 1)) := segment ℝ (g0 (c0 j)) (g0 (c0 j) + a0C • d0 (c0 j))
  let cQ1 (j : Fin (n1 + 1)) := segment ℝ (g1 (c1 j)) (g1 (c1 j) + bPa • d1 (c1 j))
  have hBB := uLU
    (fun i => (L i).toHomeomorph.toOpenPartialHomeomorph) lo a z ua wa ub wb ell ell b5I
      bLQ (fun i => (hB0 i).2.1) (fun i => (hB0 i).2.2.1) cHy fLX
      cQ1 (fun i => (hB1 i).2.1) (fun i => (hB1 i).2.2.1) czM hadj1 mD
  have oG0 (i : Fin n0) : (B0 i).akz ⊆ alpha '' Icc (r false) (A - r true) := by
    rw [(hB0 i).1]
    exact oGZ ctd c0 hc0 b5c d7j i
  have oG1 (i : Fin n1) : (B1 i).akz ⊆ beta '' Icc (r false) (B - r true) := by
    rw [(hB1 i).1]
    exact oGZ c0n c1 hc1 gv4 gv5 i
  have jG (i : I) : (b5I i).akz ⊆ frontier U := by
    rw [hfU]
    cases i with
    | inl i => exact (oG0 i).trans ((image_mono (Icc_subset_Icc (hr false).le
        (sub_le_self A (hr true).le))).trans subset_union_left)
    | inr i => exact (oG1 i).trans ((image_mono (Icc_subset_Icc (hr false).le
        (sub_le_self B (hr true).le))).trans subset_union_right)
  have fL2 (i : I) : (b5I i).carrier ⊆ R := by
    cases i with
    | inl i => exact fun _ hx => Or.inl (Or.inr (mem_iUnion.mpr ⟨i, hx⟩))
    | inr i => exact fun _ hx => Or.inr (mem_iUnion.mpr ⟨i, hx⟩)
  have uLV (i : I) : (b5I i).carrier \ (b5I i).akz ⊆ U := by
    cases i with
    | inl i => exact (hB0 i).2.2.2.2
    | inr i => exact (hB1 i).2.2.2.2
  have ahw (i : I) (right : Bool) : ∃ u v : d6,
      ((b5I i).ajE right).map '' Icc (0 : ℝ) 1 = segment ℝ u v := by
    rw [(b5I i).aVu]
    cases i with
    | inl i =>
      cases right
      · exact ⟨_, _, (hB0 i).2.1⟩
      · exact ⟨_, _, (hB0 i).2.2.1⟩
    | inr i =>
      cases right
      · exact ⟨_, _, (hB1 i).2.1⟩
      · exact ⟨_, _, (hB1 i).2.2.1⟩
  let axes (e : Bool) := (fun t : ℝ => H e (0, t * r e)) '' Icc 0 1 ∪
    (fun t : ℝ => H e (t * r e, 0)) '' Icc 0 1
  have aQm (e : Bool) : axes e ⊆ frontier U := by
    rw [hfU]
    rintro p (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · dsimp only
      rw [aEv]
      refine Or.inr ⟨_, ?_, rfl⟩
      have hs : t * r e ∈ Icc (0 : ℝ) (r e) :=
        ⟨mul_nonneg ht.1 (hr e).le, mul_le_of_le_one_left (hr e).le ht.2⟩
      cases e <;> dsimp at hs ⊢ <;> constructor <;>
        linarith [hs.1, hs.2, hrB false, hrB true]
    · dsimp only
      rw [mJ]
      refine Or.inl ⟨_, ?_, rfl⟩
      have hs : t * r e ∈ Icc (0 : ℝ) (r e) :=
        ⟨mul_nonneg ht.1 (hr e).le, mul_le_of_le_one_left (hr e).le ht.2⟩
      cases e <;> dsimp at hs ⊢ <;> constructor <;>
        linarith [hs.1, hs.2, hrA false, hrA true]
  have ffr (e : Bool) :
      (⋃ i, ⋃ (_ : occupied e i), (face e i).carrier) ⊆ R := by
    rw [iaM]
    exact (fL0 e).trans (subset_union_left.trans subset_union_left)
  obtain ⟨mesh, aIG, _, lfX, lfY⟩ :=
    uLW H r face positive Q b hQ hQi
      hsource o7 fq aus kJ fL1 ahd
      L lo a z ua wa ub wb ell ell b5I aQm ffr fL2 jG hlocal core lP
  have o9 (i : I) (e : Bool) :
      D e ∩ (b5I i).carrier ⊆ (b5I i).akV ∪ (b5I i).ajW := by
    have ht : (D false ∪ D true) ∩ (b5I i).carrier ⊆
        (b5I i).akV ∪ (b5I i).ajW := by
      cases i with
      | inl i =>
        change (D false ∪ D true) ∩ (B0 i).carrier ⊆ (B0 i).akV ∪ (B0 i).ajW
        rw [csc i]
        split_ifs <;> simp
      | inr i =>
        change (D false ∪ D true) ∩ (B1 i).carrier ⊆ (B1 i).akV ∪ (B1 i).ajW
        rw [cj8 i]
        split_ifs <;> simp
    exact fun _ hx => ht ⟨fL0 e hx.1, hx.2⟩
  have ctg := jxU hai hinter
  have c0o : Disjoint (beta '' Ioo 0 B) (alpha '' Icc 0 A) := by
    apply jxU hbi
    simpa only [inter_comm, hbase, j6] using hinter
  have uLX (i : I) (e : Bool) :
      axes e ∩ (b5I i).akz ⊆ {H e (r e, 0), H e (0, r e)} := by
    cases i with
    | inl i =>
      exact fun _ hx => oGW
        hai ctg r hr hrA hrB e (H e) (mJ e) (aEv e) ⟨hx.1, oG0 i hx.2⟩
    | inr i =>
      exact fun _ hx => uLP
        hbi c0o r hr hrA hrB e (H e) (mJ e) (aEv e) ⟨hx.1, oG1 i hx.2⟩
  have aM4 (e : Bool) (i : Bool × Bool) :
      ∃ (C : Qa d6 d6)
        (basis : Qg (Fin 3) ℝ d6),
        Qc (𝓡 2) (𝓡 2) ∞ C C.source ∧
        Qc (𝓡 2) (𝓡 2) ∞ C.symm C.target ∧
        convexHull ℝ (range basis) ⊆ C.source ∧
        (face e i).carrier = C '' convexHull ℝ (range basis) ∧
        ∀ k, ((face e i).boundary k).map = C ∘
          adz (basis (k.succAbove 0)) (basis (k.succAbove 1)) :=
    ⟨Q e i, b e i, hQ e i, hQi e i, hsource e i, o7 e i, fq e i⟩
  have lfZ (i : I) (e : Bool) (j : Bool × Bool) (hj : occupied e j) :
      (face e j).carrier ∩ (b5I i).carrier ⊆
        ((face e j).boundary 0).map '' Icc (0 : ℝ) 1 := by
    apply lcE (H e) (hr e)
      (face e) (positive e) ?_ (aus e) (kJ e) (fL1 e) (ahd e)
      (aM4 e) (b5I i) (disjoint_frontier_iff_isOpen.mpr hU).symm
      (uLV i) (aQm e) (uLX i e) ?_ j hj
    · simpa [awP] using cQ e (true, true) (r e) ⟨(hr e).le, le_rfl⟩
    · change (⋃ j, ⋃ (_ : occupied e j), (face e j).carrier) ∩ (b5I i).carrier ⊆ _
      rw [iaM]
      exact o9 i e
  let J := {p : Bool × (Bool × Bool) // occupied p.1 p.2}
  let G : J → Qa Plane d6 := fun j => Q j.1.1 j.1.2
  let d : J → Qg (Fin 3) ℝ Plane := fun j => b j.1.1 j.1.2
  have hGG (j k : J) (hjk : j ≠ k) :
      aqX (G j) (G k) (d j) (d k) := by
    rcases j with ⟨⟨e, i⟩, hi⟩
    rcases k with ⟨⟨f, j⟩, hj⟩
    by_cases hef : e = f
    · subst f
      exact hCC e i j (fun h => hjk (Subtype.ext (congrArg (Prod.mk e) h)))
    · apply aqX.disjoint
      change Disjoint (Q e i '' convexHull ℝ (range (b e i)))
        (Q f j '' convexHull ℝ (range (b f j)))
      rw [← o7, ← o7]
      have hDD : Disjoint (D e) (D f) := by
        cases e <;> cases f
        · exact False.elim (hef rfl)
        · exact lfW
        · exact lfW.symm
        · exact False.elim (hef rfl)
      exact hDD.mono (jxV e i hi) (jxV f j hj)
  have lf0 (j : J) : G j '' affineSegment ℝ (d j ((0 : Fin 3).succAbove 0))
      (d j ((0 : Fin 3).succAbove 1)) = segment ℝ
        (H j.1.1 (aey 0 j.1.2 (r j.1.1, 0)))
        (H j.1.1 (aey 0 j.1.2 (0, r j.1.1))) := by
    dsimp only [G, d]
    rw [← Euler.b9v, ← image_comp, ← fq, segment_eq_image]
    exact image_congr (fun t _ => ahd j.1.1 j.1.2 t)
  obtain ⟨m, C, bases, hC, hCi, hCs, hCp, lf1, aas⟩ :=
    uLY
      (fun i => (L i).toHomeomorph.toOpenPartialHomeomorph) lo a z ua wa ub wb ell ell b5I
      (fun i => contMDiffOn_iff_contDiffOn.mpr (L i).contDiff.contDiffOn)
      (fun i => contMDiffOn_iff_contDiffOn.mpr (L i).symm.contDiff.contDiffOn)
      hBB ahw G d (fun j => hQ j.1.1 j.1.2) (fun j => hQi j.1.1 j.1.2)
      (fun j => hsource j.1.1 j.1.2) hGG (fun _ => 0)
      (fun j => H j.1.1 (aey 0 j.1.2 (r j.1.1, 0)))
      (fun j => H j.1.1 (aey 0 j.1.2 (0, r j.1.1))) lf0
      (by
        intro i j p hp
        change p ∈ (b5I i).carrier ∩ (Q j.1.1 j.1.2 '' convexHull ℝ (range (b j.1.1 j.1.2))) at hp
        rw [← o7] at hp
        exact o9 i j.1.1 ⟨jxV _ _ j.2 hp.2, hp.1⟩)
      (by
        intro i j p hp
        change p ∈ Q j.1.1 j.1.2 '' affineSegment ℝ
          (b j.1.1 j.1.2 ((0 : Fin 3).succAbove 0)) (b j.1.1 j.1.2 ((0 : Fin 3).succAbove 1))
        rw [← Euler.b9v, ← image_comp, ← fq]
        exact lfZ i j.1.1 j.1.2 j.2 ⟨(o7 _ _).symm ▸ hp.2, hp.1⟩)
      mesh (fun t j => lfX j.1.1 j.1.2 j.2 t) (fun t i p => lfY i t p)
  have aOl : (⋃ j : J, G j '' convexHull ℝ (range (d j))) = D false ∪ D true := by
    ext p
    constructor
    · intro hp
      obtain ⟨j, hp⟩ := mem_iUnion.mp hp
      exact fL0 j.1.1 (jxV _ _ j.2 ((o7 _ _).symm ▸ hp))
    · rintro (hp | hp)
      · obtain ⟨i, hi, hp⟩ := mem_iUnion₂.mp hp
        apply mem_iUnion.mpr
        refine ⟨⟨(false, i), hi⟩, ?_⟩
        change p ∈ Q false i '' convexHull ℝ (range (b false i))
        rwa [← o7, n8]
      · obtain ⟨i, hi, hp⟩ := mem_iUnion₂.mp hp
        apply mem_iUnion.mpr
        refine ⟨⟨(true, i), hi⟩, ?_⟩
        change p ∈ Q true i '' convexHull ℝ (range (b true i))
        rwa [← o7, n8]
  have aQl : (⋃ i : I, (b5I i).carrier) =
      (⋃ i, (B0 i).carrier) ∪ ⋃ i, (B1 i).carrier := by
    simp only [I, b5I, iUnion_sum]
  have htip (e : Bool) (i : Bool × Bool) : Q e i (b e i 0) = alpha (if e then A else 0) := by
    have hb0 := congrFun (fq e i 1) 0
    have hstart : ((face e i).boundary 1).map 0 = Q e i (b e i 0) := by
      simpa [Function.comp_apply, adz] using hb0
    rw [← hstart, kJ e i 0 (by simp)]
    refine (congrArg (H e) ?_).trans (hH0 e)
    ext <;> simp [awP]
  let selected (e : Bool) : Bool × Bool := if positive e then (true, true) else (false, false)
  have aeG (e : Bool) : occupied e (selected e) := by
    dsimp only [occupied, selected]
    split_ifs <;> simp
  obtain ⟨p0, uLZ, uL0⟩ := aas ⟨(false, selected false), aeG false⟩
  obtain ⟨p1, uL1, uL2⟩ := aas ⟨(true, selected true), aeG true⟩
  refine ⟨m, C, bases, p0, p1, hC, hCi, hCs, hCp, ?_, ?_, ?_⟩
  · rw [lf1, aOl, aQl, aIG]
    simpa only [R, union_assoc] using dlS.symm
  · rw [uLZ, uL0]
    exact htip false (selected false)
  · rw [uL1, uL2]
    exact htip true (selected true)
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.a0P
theorem wb1
    (P : aXn.{u}) :
    ∃ atS : ℝ, 0 < atS ∧ atS ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qi (Qe ℝ (Fin 3)) M] [Qj (𝓡 3) ∞ M]
        [Qf M] [Ql M] [T2Space M] [T3Space M]
        [SecondCountableTopology M] [Qm M]
        (K : oz 3 M) {epsilon : ℝ},
        0 < epsilon → epsilon ≤ atS → Qh (univ : Set M) →
        ∃ p : M, ¬ ∃ N : amh K 0 epsilon, N.center = p := by
  classical
  obtain ⟨atS, hP5, cQ, ahv⟩ := P.fSk
  refine ⟨atS, hP5, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K epsilon hepsilon hε hcompact
  by_contra hnone
  have awx : ∀ p : M, ∃ N : amh K 0 epsilon, N.center = p := by
    intro p
    by_contra hp
    exact hnone ⟨p, hp⟩
  let H := pdv K hepsilon (hε.trans cQ)
    (by norm_num : (0 : ℝ) < 1) (fun p => Or.inl (awx p))
  obtain ⟨conclusion⟩ := ahv (K.flow.metric 0) H hε rfl
  rcases conclusion.pdw hcompact with hclosed | lEM
  · obtain ⟨_, _, ⟨shape⟩⟩ := hclosed
    cases shape with
    | cRN A B _ _ _ hA _ => exact not_le_of_gt A.gCC hA
    | cRO T _ _ _ _ hA _ => exact not_le_of_gt T.as9.gCC hA
  · obtain ⟨T, _, oL⟩ := lEM
    let : CompactSpace M := ⟨hcompact⟩
    exact T.pdy (K.flow.connection 0)
      (K.complete 0 le_rfl)
      (K.gC7 P.dDf hcompact 0 le_rfl)
      oL
end PoincareMT.a0P
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qi (Qe ℝ (Fin 3)) M] [Qj (𝓡 3) ∞ M]
  [Qf M] [Ql M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qm M]
theorem aFS.wdg
    {K : oz 3 M} {p : M} {t : ℝ}
    (A : aFS K p t) :
    au4 (A.target.flow.metric 0) univ =
      Real.sqrt A.scale * au4 (K.flow.metric t) univ := by
  apply Homothety.pdP (K.flow.metric t) (A.target.flow.metric 0)
    (Diffeomorph.refl (𝓡 3) M ∞) A.scale A.iO
  intro x v w
  simpa only [Diffeomorph.coe_refl, id_eq, mfderiv_id, ContinuousLinearMap.id_apply,
    zero_div, add_zero] using A.ahN 0 x v w
theorem wdh
    (P : aJL.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 400 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
        ∃ C : ℝ, 0 < C ∧
          ∀ {M : Type u} [Qb M]
            [Qi (Qe ℝ (Fin 3)) M] [Qj (𝓡 3) ∞ M]
            [Qf M] [Ql M] [T2Space M] [T3Space M]
            [SecondCountableTopology M] [Qm M]
            (K : oz 3 M),
            Qh (univ : Set M) → ¬ aWx K →
            aRm K → ∀ b : ℝ,
            ∃ t : ℝ, t < min b 0 ∧ ∃ p : M,
              ∃ A : aFS K p t,
                ¬ aC7 (A.target.flow.metric 0)
                  (A.target.flow.connection 0) ∧
                (¬ ∃ B D : nJ (A.target.flow.metric 0),
                  B.aan ≤ C ∧ D.aan ≤ C ∧
                    B.carrier ∪ D.carrier = univ) ∧
                (∀ x : M,
                  (∃ N : amh A.target 0 epsilon, N.center = x) ∨
                  (∃ B : nJ (A.target.flow.metric 0),
                    B.epsilon = epsilon ∧ B.aan ≤ C ∧ x ∈ B.core)) := by
  obtain ⟨l8, hε₀, cQ, eSm⟩ := wdi P
  refine ⟨l8, hε₀, cQ, ?_⟩
  intro epsilon hepsilon hε
  obtain ⟨C, D, hC, _, hcases⟩ := eSm epsilon hepsilon hε
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K hcompact aLq hno b
  obtain ⟨t, ht, p, hp⟩ := wdd P K
    hcompact aLq (max 10 (max D (c16 C))) b
  obtain ⟨A⟩ := P.normalization M K p t (ht.le.trans (min_le_right _ _))
  have hdiam : max 10 (max D (c16 C)) <
      au4 (A.target.flow.metric 0) univ := by
    rw [A.wdg, A.baS, mul_comm]
    exact hp
  have pdQ : ¬ aC7 (A.target.flow.metric 0)
      (A.target.flow.connection 0) := by
    intro aeV
    have hbound := wdj (A.target.flow.metric 0)
      (A.target.flow.connection 0) (A.target.complete 0 le_rfl) aeV p
    rw [A.bk0, Real.sqrt_one, mul_one] at hbound
    exact (not_le_of_gt ((le_max_left _ _).trans_lt hdiam)) hbound
  have wdk : ¬ aWx A.target :=
    fun aeV => pdQ (iny (aeV 0 le_rfl))
  have wdl : ¬ ∃ B D : nJ (A.target.flow.metric 0),
      B.aan ≤ C ∧ D.aan ≤ C ∧ B.carrier ∪ D.carrier = univ := by
    rintro ⟨B, E, hB, hE, oL⟩
    have hbound := B.wdm E
      (A.target.flow.connection 0) hC hB hE oL p
    rw [A.bk0, Real.sqrt_one, mul_one] at hbound
    exact (not_lt_of_ge (((le_max_right _ _).trans (le_max_right _ _)).trans hdiam.le)) hbound
  refine ⟨t, ht, p, A, pdQ, wdl, ?_⟩
  rcases hcases A.target wdk hcompact hno with hbound | hcover
  · have h := hbound p
    rw [A.bk0, Real.one_rpow, mul_one] at h
    exact ((not_lt_of_ge (((le_max_left _ _).trans (le_max_right _ _)).trans hdiam.le)) h).elim
  · exact hcover
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.a0P
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace bY.aMS bY.aTa
  oz.cbE oz.dDq
theorem wgm
    (P : aJL.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 400 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
        ∀ kappa : ℝ, 0 < kappa →
          ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
            ∀ {M : Type u} [Qb M]
              [Qi (Qe ℝ (Fin 3)) M] [Qj (𝓡 3) ∞ M]
              [Qf M] [Ql M] [T2Space M] [T3Space M]
              [SecondCountableTopology M] [Qm M]
              (K : oz 3 M) (p : M),
              aBl K.flow kappa → Qh (univ : Set M) →
              aRm K →
              D < Real.sqrt ((K.flow.connection 0).aF p) *
                au4 (K.flow.metric 0) univ →
              (∃ N : amh K 0 epsilon, N.center = p) ∨
              cbF K epsilon C p := by
  classical
  obtain ⟨cHi, hL, cQ, abE⟩ :=
    wgh P
  obtain ⟨b1j, hN, _, eSo⟩ := wge P
  refine ⟨min cHi b1j, lt_min hL hN,
    (min_le_left _ _).trans cQ, ?_⟩
  intro epsilon hepsilon hε kappa aaS
  obtain ⟨C₀, hC₀, amp⟩ :=
    eSo epsilon hepsilon (hε.trans (min_le_right _ _))
  obtain ⟨C, hC, inH⟩ := abE kappa aaS C₀ hC₀
  suffices h : ∃ D : ℝ, 0 < D ∧
      ∀ {M : Type u} [Qb M]
        [Qi (Qe ℝ (Fin 3)) M] [Qj (𝓡 3) ∞ M]
        [Qf M] [Ql M] [T2Space M] [T3Space M]
        [SecondCountableTopology M] [Qm M]
        (K : oz 3 M) (p : M),
        aBl K.flow kappa → Qh (univ : Set M) →
        aRm K →
        D < Real.sqrt ((K.flow.connection 0).aF p) *
          au4 (K.flow.metric 0) univ →
        (∃ N : amh K 0 epsilon, N.center = p) ∨
        cbF K epsilon C p by
    obtain ⟨D, hD, h⟩ := h
    exact ⟨C, D, hC, hD, h⟩
  by_contra hbad
  obtain ⟨S, _, hno, hdiam, ach, hcap⟩ :=
    wgc P aaS hbad
  obtain ⟨G, _, lEc, lEd, dDs, cSu⟩ :=
    inH epsilon hepsilon (hε.trans (min_le_left _ _)) S hno hdiam ach hcap
  let L : oz 3 (ULift.{u} G.limit.carrier.carrier) := G.limit.flow.ulift
  have lEe : ¬ Qh (univ : Set (ULift.{u} G.limit.carrier.carrier)) := by
    intro hcompact
    apply lEc
    simpa only [image_univ, EquivLike.range_eq_univ] using
      hcompact.image (Homeomorph.ulift : ULift.{u} G.limit.carrier.carrier ≃ₜ
        G.limit.carrier.carrier).continuous
  have inI : aRm L :=
    G.limit.flow.lEf lEd
  rcases amp L lEe inI (ULift.up G.limit.base) with ⟨N, hN⟩ | hA
  · exact dDs ⟨G.limit.flow.inJ N, by simp [hN]⟩
  · exact cSu hA.of_ulift
end PoincareMT.a0P
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem pdV
    (P : aJL.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qi (Qe ℝ (Fin 3)) M] [Qj (𝓡 3) ∞ M]
        [Qf M] [Ql M] [T2Space M] [T3Space M]
        [SecondCountableTopology M] [Qm M]
        (K : oz 3 M) {epsilon C : ℝ},
        0 < epsilon → epsilon ≤ l8 → 0 < C → Qh (univ : Set M) →
        (∀ p : M,
          (∃ N : amh K 0 epsilon, N.center = p) ∨
          (∃ A : nJ (K.flow.metric 0),
            A.epsilon = epsilon ∧ A.aan ≤ C ∧ p ∈ A.core)) →
        ∃ kind : bay,
          Nonempty (aDp kind (univ : Set M)) ∧
          Nonempty (in0 (K.flow.metric 0) epsilon C univ) := by
  obtain ⟨l8, hε₀, cQ, ahv⟩ := P.fSk
  refine ⟨l8, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K epsilon C hepsilon hε hC hcompact hcover
  let H := pdv K hepsilon (hε.trans cQ) hC hcover
  obtain ⟨conclusion⟩ := ahv (K.flow.metric 0) H hε rfl
  rcases conclusion.pdw hcompact with hclosed | lEM
  · exact hclosed
  · obtain ⟨T, _, oL⟩ := lEM
    let : CompactSpace M := ⟨hcompact⟩
    exact (T.pdy (K.flow.connection 0)
      (K.complete 0 le_rfl)
      (K.gC7 P.dDf hcompact 0 le_rfl)
      oL).elim
variable {M : Type u} [Qb M]
  [Qi (Qe ℝ (Fin 3)) M] [Qj (𝓡 3) ∞ M]
  [Qf M] [Ql M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} {epsilon C : ℝ}
theorem in0.wdr
    (shape : in0 g epsilon C univ)
    (htwo : ¬ ∃ A B : nJ g,
      A.aan ≤ C ∧ B.aan ≤ C ∧ A.carrier ∪ B.carrier = univ) :
    ∃ T : cgx g,
      T.carrier = univ ∧ T.as9.epsilon = epsilon ∧ T.azi.epsilon = epsilon ∧
      T.iG.epsilon = epsilon ∧ T.as9.aan ≤ C ∧ T.azi.aan ≤ C := by
  cases shape with
  | cRN A B oL _ _ hA hB => exact (htwo ⟨A, B, hA, hB, oL.symm⟩).elim
  | cRO T oL hA hB hT hAC hBC => exact ⟨T, oL, hA, hB, hT, hAC, hBC⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
structure baH
    (H : adv E) where
  iG : ∀ k, aqf (H.segment k)
  radius : ℝ
  radius_pos : 0 < radius
  oUH : (4 * max C 2)⁻¹ * epsilon⁻¹ / 8 ≤ radius
  vpU : radius ≤ A + 2 * bhq epsilon C
  cHP : ∀ r < radius, PoincareMT.nF.iG.cAR
    (fun k x => ((H.aAj iG k).edist (H.aGj iG k) x).toReal)
    (fun k x => (H.bCP iG k).aF x) r
  ac2 : ℕ → ℕ
  eP1 : StrictMono ac2
  cmg : ∀ j : ℕ, (iG (ac2 j)).aeb
  jDa : ∀ j : ℕ,
    ((H.aAj iG (ac2 j)).edist
      (H.aGj iG (ac2 j)) (cmg j)).toReal <
        radius + 1 / ((j : ℝ) + 1)
  jDb : ∀ j : ℕ, (j : ℝ) <
    (H.bCP iG (ac2 j)).aF (cmg j)
  vpV : ∀ n : ℕ, ∃ j : ℕ,
    radius - 1 / ((n : ℝ) + 1) <
      ((H.aAj iG (ac2 j)).edist
        (H.aGj iG (ac2 j)) (cmg j)).toReal
  vpW : ∀ n : ℕ, ∀ᶠ k in atTop,
    radius - 1 / ((n : ℝ) + 1) <
      ((H.aAj iG k).edist (H.aGj iG k)
        (H.etG iG k)).toReal
  vpX : oVD H iG
  vpY : ∀ k, Nonempty (lqU H iG k)
  vpZ : ∀ {A1 delta : ℝ} {k : ℕ}
    (x : H.aJJ iG A1 k) {i : ℤ},
    i ∈ (iG k).chain.shape.active →
    (x : (iG k).aeb).val ∈ ((iG k).chain.b9 i).carrier →
    |(((iG k).chain.b9 i).dD
        (x : (iG k).aeb).val).2| ≤
      3 * ((iG k).chain.b9 i).epsilon⁻¹ / 4 →
    0 < delta → delta / 48 ≤ H.baG iG k i →
    oVE H iG (A1 := A1) (delta := delta) k x
theorem vmt
    (P : kD.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E),
        epsilon ≤ l8 → Nonempty (baH H) := by
  obtain ⟨aLY, aja, a2H, hR⟩ :=
    vka.{u}
  obtain ⟨avU, aAO, cAS, hS⟩ :=
    vpR.{u} P
  obtain ⟨dbc, hMpos, oUz, hM⟩ :=
    vp0.{u}
  obtain ⟨fO5, bx1, d8A, hW⟩ :=
    oUx.{u}
  let l8 := min aLY (min avU (min dbc fO5))
  have hpos : 0 < l8 := lt_min aja (lt_min aAO (lt_min hMpos bx1))
  have cQ : l8 ≤ (1 / 200 : ℝ) :=
    (min_le_left _ _).trans (a2H.trans (by norm_num))
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A E H hE
  have hER : epsilon ≤ aLY := hE.trans (min_le_left _ _)
  have hES : epsilon ≤ avU :=
    hE.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hEM : epsilon ≤ dbc :=
    hE.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hEW : epsilon ≤ fO5 :=
    hE.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨T, A1, hA1, vp1, vp2, hbound,
      phi, jw, x, hx⟩ := hR H hER
  have btx := hS H T hES
  refine ⟨{
    iG := T
    radius := A1
    radius_pos := hA1
    oUH := vp1
    vpU := vp2
    cHP := hbound
    ac2 := phi
    eP1 := jw
    cmg := x
    jDa := fun j => (hx j).1
    jDb := fun j => (hx j).2
    vpV :=
      PoincareMT.nF.iG.vpT
        hbound jw x hx
    vpW :=
      H.vpF T hbound
    vpX := btx
    vpY := hW H T hEW
    vpZ := ?_ }⟩
  intro A1' delta k x' i hi hx' aiw hdelta jg
  exact hM H T hEM (A1 := A1') (delta := delta) (k := k) x' hi hx'
    aiw hdelta jg
end PoincareMT.nF.adv
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter Metric
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
set_option maxHeartbeats 1800000 in
structure bL7
    (H : adv E) (T : ∀ k, aqf (H.segment k))
    (A1 : ℝ) (hA1 : 0 < A1) (phi : ℕ → ℕ)
    (G : asG
      (fun k => H.apK T A1 (phi k))
      (fun k => H.aAk T A1 hA1 (phi k)))
    (q : G.f9.carrier) (a : ℝ) where
  offset : ℕ
  radius : ℝ
  radius_pos : 0 < radius
  iO : 0 < a
  gyM : epsilon < 1 / 2
  b9 : ∀ k, zS
    (E (phi (G.subsequence (k + offset)) + H.shift)).flow
    (E (phi (G.subsequence (k + offset)) + H.shift)).time epsilon
  raw : ∀ k, btv
    (C := (E (phi (G.subsequence (k + offset)) + H.shift)).flow.slice
      (E (phi (G.subsequence (k + offset)) + H.shift)).time)
    (U := ak9 (b9 k)) (J := bfO)
    (a7Y (b9 k)) (zS.bqX (b9 k))
  bfG : ∀ k, (b9 k).center = (G.embedding (k + offset) q).val.val
  target : letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    closedBall (extChartAt (𝓡 3) q q) (2 * radius) ⊆ (extChartAt (𝓡 3) q).target
  exhaustion : letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    ∀ k, (extChartAt (𝓡 3) q).symm ''
      closedBall (extChartAt (𝓡 3) q q) (2 * radius) ⊆ G.exhaustion (k + offset)
  lpT : ∀ k, a / 2 ≤
    (E (phi (G.subsequence (k + offset)) + H.shift)).flow.scalar
      ⟨(E (phi (G.subsequence (k + offset)) + H.shift)).time,
        (E (phi (G.subsequence (k + offset)) + H.shift)).basepoint⟩ * (b9 k).scale ^ 2
  vli : ∀ k,
    (E (phi (G.subsequence (k + offset)) + H.shift)).flow.scalar
      ⟨(E (phi (G.subsequence (k + offset)) + H.shift)).time,
        (E (phi (G.subsequence (k + offset)) + H.shift)).basepoint⟩ * (b9 k).scale ^ 2 ≤ 2 * a
  capture : letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    ∀ k z, z ∈ closedBall (extChartAt (𝓡 3) q q) (2 * radius) →
      (G.embedding (k + offset) ((extChartAt (𝓡 3) q).symm z)).val.val ∈
        ((E (phi (G.subsequence (k + offset)) + H.shift)).flow.metric
          (E (phi (G.subsequence (k + offset)) + H.shift)).time).ball
          (b9 k).center ((b9 k).scale * (epsilon⁻¹ / 16))
set_option maxHeartbeats 1800000 in
theorem vk7
    (P : kD.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E) (T : ∀ k, aqf (H.segment k)),
        epsilon ≤ l8 → ∀ (A1 : ℝ) (hA1 : 0 < A1) (phi : ℕ → ℕ)
          (G : asG
            (fun k => H.apK T A1 (phi k))
            (fun k => H.aAk T A1 hA1 (phi k))),
          letI := G.f9.topologicalSpace
          letI := G.f9.chartedSpace
          letI := G.f9.isManifold
          ∀ (D₀ : aO G.adP) (q : G.f9.carrier),
            Nonempty (bL7 H T A1 hA1 phi G q
              (D₀.aF q)⁻¹) := by
  classical
  obtain ⟨l8, hpos, cQ, hsource⟩ :=
    vlj P
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A E H T hepsilon A1 hA1 phi G
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D₀ q
  obtain ⟨S, hcenter, ha, _, r, hr, htarget, htail⟩ :=
    hsource H T hepsilon A1 hA1 phi G D₀ q
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  have cfi (k : ℕ) := hN (k + N) (by omega)
  exact ⟨{
    offset := N
    radius := r
    radius_pos := hr
    iO := ha
    gyM := lt_of_le_of_lt (hepsilon.trans cQ) (by norm_num)
    b9 := fun k => S (k + N)
    raw := fun k => Classical.choice
      (zS.gys (S (k + N)))
    bfG := fun k => hcenter (k + N)
    target := htarget
    exhaustion := fun k => (cfi k).2.2.1
    lpT := fun k => (cfi k).1
    vli := fun k => (cfi k).2.1
    capture := fun k => (cfi k).2.2.2 }⟩
end PoincareMT.nF.adv
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF.adv
theorem vk3
    (P : kD.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)}
        (H : adv E)
        (T : ∀ k, aqf (H.segment k)),
        epsilon ≤ l8 → ∀ {A1 : ℝ} (hA1 : 0 < A1)
          (D : ∀ k, aO (H.apK T A1 k)),
          (∀ r < A1, iG.cAR
            (fun k x => ((H.aAj T k).edist (H.aGj T k) x).toReal)
            (fun k x => (H.bCP T k).aF x) r) →
          ∀ delta : ℝ, 0 < delta → ∀ l : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop,
            ∀ x ∈ aYY (H.apK T A1 k)
              (H.aAk T A1 hA1 k) delta,
              (D k).aah l x ≤ B := by
  obtain ⟨aLY, aja, a2H, l7⟩ :=
    vk4.{u}
  obtain ⟨avU, aAO, _hSsmall, btx⟩ :=
    oUb P
  refine ⟨min aLY avU, lt_min aja aAO,
    (min_le_left _ _).trans a2H, ?_⟩
  intro epsilon C A E H T hepsilon A1 hA1 D aqb delta hdelta l
  obtain ⟨K, _hK, hscalar⟩ := l7 H T
    (hepsilon.trans (min_le_left _ _)) aqb delta hdelta
  obtain ⟨B, hB, hbound⟩ := btx H T
    (hepsilon.trans (min_le_right _ _)) K l
  refine ⟨B, hB, ?_⟩
  filter_upwards [hscalar] with k hk x hx
  rw [oUc (g := H.aAj T k)
    (V := H.aJJ T A1 k) (DU := D k)
    (D := H.bCP T k) l x]
  exact hbound k x (hk x (jBq _ _ _ hx))
end PoincareMT.nF.adv
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.adv
open iG PoincareMT.Proofs.nF.bFS PoincareMT.Proofs.nF.bvM
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
set_option maxHeartbeats 2400000 in
theorem vlp (H : adv E)
    (T : ∀ k, aqf (H.segment k)) (A1 : ℝ) (hA1 : 0 < A1)
    (phi : ℕ → ℕ)
    (G : asG
      (fun k => H.apK T A1 (phi k))
      (fun k => H.aAk T A1 hA1 (phi k))) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (N : d9 G.adP) (j : ℕ), N.carrier ⊆ G.exhaustion j →
      ∀ n : ℕ, n + 1 ≤ ⌊N.epsilon⁻¹⌋₊ → ∀ rho : ℝ, 0 < rho →
        ∃ K : ℕ, ∀ k ≥ K, ∀ z : e8,
          z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ → ∀ r ≤ n + 1,
            ‖iteratedFDeriv ℝ r (fun x =>
              (H.aBk (phi (G.subsequence k))).c7
                (H.aD8 T A1 hA1 phi G k ∘
                  aqY N z.1 z.2) x -
              G.adP.c7 (aqY N z.1 z.2) x) 0‖ ≤
                rho := by
  classical
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro N j oUk n hn
  let idx := fun k => phi (G.subsequence k)
  let e := H.aD8 T A1 hA1 phi G
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ
    (fun k => subset_closure.trans (G.bkG k))
  obtain ⟨F, fhv, hF, hcover⟩ := G.llH j
  let S := {q : G.f9.carrier // q ∈ F}
  let q : S → G.f9.carrier := Subtype.val
  let aXg := fun l : S => (extChartAt (𝓡 3) (q l)) '' fhv (q l)
  have hK (l : S) : IsCompact (aXg l) := (hF l.1 l.2).2.2.2.2.1
  have htarget (l : S) : aXg l ⊆ (extChartAt (𝓡 3) (q l)).target :=
    (hF l.1 l.2).2.2.2.2.2
  have agz (l : S) (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ aXg l) :
      (extChartAt (𝓡 3) (q l)).symm y ∈ G.exhaustion (j + 1) := by
    obtain ⟨x, hx, rfl⟩ := hy
    have hc := (hF l.1 l.2).2.2.2.1 hx
    rw [(extChartAt (𝓡 3) (q l)).left_inv hc.1]
    exact hc.2
  obtain ⟨a, b, B, ha, _, _, hbounds⟩ :=
    G.oPE q aXg hK htarget (n + 1)
  let J := {v : ℕ × e8 × S // j ≤ v.1 ∧
    v.2.1.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ ∧
    N.cO v.2.1 ∈ fhv (q v.2.2)}
  let y := fun i : J => (extChartAt (𝓡 3) (q i.1.2.2)) (N.cO i.1.2.1)
  have hy (i : J) : y i ∈ aXg i.1.2.2 := mem_image_of_mem _ i.2.2.2
  have hp (i : J) : N.cO i.1.2.1 ∈
      (extChartAt (𝓡 3) (q i.1.2.2)).source :=
    ((hF i.1.2.2.1 i.1.2.2.2).2.2.2.1 i.2.2.2).1
  have hcap (i : J) : N.carrier ⊆ (e i.1.1).source := by
    rw [H.dnU]
    exact oUk.trans (hmono i.2.1)
  have hBj : akd (n + 1)
      (fun i : J => G.adP.c7 (extChartAt (𝓡 3) (q i.1.2.2)).symm)
      y := by
    intro r hr
    exact ⟨B, fun i => (hbounds i.1.2.2 (y i) (hy i)).2 r hr⟩
  have hmap := vfb N
    (fun i : J => i.1.2.1.1) (fun i => i.1.2.1.2) (fun i => q i.1.2.2)
    (fun i => i.2.2.1) hp n hn hBj ha
    (fun i v => (hbounds i.1.2.2 (y i) (hy i)).1 v |>.1)
  have yJ : ∀ delta : ℝ, 0 < delta → ∃ K : ℕ, ∀ i : J, K ≤ i.1.1 →
      ∀ r ≤ n + 1, ‖iteratedFDeriv ℝ r
          ((H.aBk (idx i.1.1)).c7
            (e i.1.1 ∘ (extChartAt (𝓡 3) (q i.1.2.2)).symm)) (y i) -
        iteratedFDeriv ℝ r
          (G.adP.c7 (extChartAt (𝓡 3) (q i.1.2.2)).symm) (y i)‖ ≤
            delta := by
    intro delta hdelta
    obtain ⟨K, htail⟩ := eventually_atTop.mp
      (H.lp1 T A1 hA1 phi G
        q aXg (j + 1) hK htarget agz (n + 1) delta hdelta)
    exact ⟨K, fun i hi r hr => htail i.1.1 hi i.1.2.2 (y i) (hy i) r hr⟩
  have htail := vfe
    (fun i : J => H.aBk (idx i.1.1)) (fun i => e i.1.1) N hcap
    (fun i => i.1.2.1.1) (fun i => i.1.2.1.2) (fun i => q i.1.2.2)
    (fun i => i.2.2.1) hp (n + 1) (fun i => i.1.1) hmap yJ
  intro rho jD
  obtain ⟨K, ifY⟩ := htail rho jD
  refine ⟨max j K, ?_⟩
  intro k hk z hz r hr
  have hjk : j ≤ k := (le_max_left _ _).trans hk
  have fO1 := oUk (N.btu z hz)
  obtain ⟨q₀, hq₀⟩ := mem_iUnion.mp (hcover (subset_closure fO1))
  obtain ⟨hqF, hqC⟩ := mem_iUnion.mp hq₀
  let l : S := ⟨q₀, hqF⟩
  let i : J := ⟨(k, z, l), hjk, hz, interior_subset hqC⟩
  exact ifY i ((le_max_right _ _).trans hk) r hr
end PoincareMT.nF.adv
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
universe u
namespace PoincareMT
theorem xld (P : alX.{u}) :
    dQU.{u} :=
  Proofs.je.xlf P (je.xlg P)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aGO
variable {M : Type u} [Qb M]
  [Qi (Qe ℝ (Fin 3)) M] [Qj (𝓡 3) ∞ M]
  [Qf M] [Ql M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
  {L : bjx H} {N : btY H}
  {F : kW.{u}} {I : aGo F T}
theorem x9D
    (B : aGO H L N I) (P : eyc.{u})
    (dFJ : I.bjz.Nonempty) (hconstant : H.constant ≤ 99) :
    Nonempty (cKg I) := by
  apply B.pUU P dFJ
  intro K hK e
  have jD : I.rho < H.r₀ := B.l6J.symm ▸ I.fZB
  obtain ⟨horn, xO, nW, htail, fq, aj7⟩ :=
    N.limit.ycd
      B.cKf B.eV3 K e I.rho I.rho_pos jD B.l6P
      hconstant hK
  refine ⟨horn, fq, ?_, xO, ?_, htail⟩
  · intro x hx
    rw [← N.limit.bcI]
    have hpos : 0 < H.constant * I.rho⁻¹ ^ 2 :=
      mul_pos H.an2 (sq_pos_of_pos (inv_pos.mpr I.rho_pos))
    nlinarith [aj7 x hx]
  · simpa only [N.limit.bcI] using nW
end PoincareMT.aGO
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
theorem w90
    (P : aov) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ {g₀ : k5}
      (E : agj g₀)
      (NC : cSS E.flow)
      (t : ℕ → ℝ) (x : ℕ → cZ)
      (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
      (_htone : Tendsto t atTop (𝓝 1))
      (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
      (L : ab9 (afJ P E t x ht hR)
        (acV ⊤)) (j : ℕ),
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
    letI : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    letI : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
    letI : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
    letI : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
    ∀ N : nJ (L.limit.flow.metric 0), N.epsilon ≤ delta →
      N.connection = L.limit.flow.connection 0 →
      IsCompact (closure N.carrier) → closure N.carrier ⊆ L.exhaustion.space j →
      ∀ᶠ k in atTop,
        let f : L.limit.carrier.carrier → cZ := fun z =>
          ((L.embedding k).forward 0
            ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
        ∃ C : nJ (E.flow.metric (t (L.subsequence k))),
          C.epsilon = N.epsilon ∧
          C.aan = 8 * N.aan + 16 / NC.kappa ∧
          C.connection = E.flow.connection (t (L.subsequence k)) ∧
          C.carrier = f '' N.carrier ∧ C.core = f '' N.core ∧
          C.vQ = f '' N.vQ ∧ C.aa4 = f '' N.aa4 ∧
          C.aqJ = N.aqJ := by
  obtain ⟨delta, hdelta, aE3⟩ :=
    w9Q P
  refine ⟨delta, hdelta, ?_⟩
  intro g₀ E NC t x ht htone hR L j
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
  intro N cQH aeS hcompact agz
  have he : N.epsilon ≤ 1 / 24 := N.aBZ.trans (by norm_num)
  have j6 := lST P E t x ht hR L N.j9
    (N.afa.symm ▸ he) (N.baK.trans aeS)
    (hcompact.of_isClosed_subset isClosed_closure (closure_mono N.aoh)) j
    ((closure_mono N.aoh).trans agz)
  have fq := lST P E t x ht hR L N.tZ
    (N.aA0.symm ▸ he) (N.bq1.trans aeS)
    (hcompact.of_isClosed_subset isClosed_closure (closure_mono N.aEz)) j
    ((closure_mono N.aEz).trans agz)
  apply aE3 E NC t x ht htone hR L j N cQH aeS hcompact agz
  filter_upwards [j6, fq] with k hkE hkB
  exact ⟨N.afa ▸ hkE, N.aA0 ▸ hkB⟩
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.lN
local notation "V" => EuclideanSpace ℝ (Fin 3)
@[instance_reducible] private noncomputable def lS2 :
    NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
attribute [local instance] lS2
@[instance_reducible] private noncomputable def c1t :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
attribute [local instance] c1t
private theorem extend_const (x v y : V) :
    FiberBundle.extend V (E := TangentSpace (𝓡 3)) (x := x) v y = v := by
  simp only [FiberBundle.extend, trivializationAt_model_space_apply]
  have h := (trivializationAt V (TangentSpace (𝓡 3)) x).symmL_apply
    (R := ℝ) (b := y) (by change y ∈ Set.univ; trivial) (y := v)
  simp only [TangentBundle.symmL_model_space] at h
  exact h.symm
private theorem w99
    {g : RiemannianMetric 3 V} (D : aO g) (x u a b c d : V) :
    D.j7 D.wX x ![u, a, b, c, d] =
      fderiv ℝ (fun y => D.jW y a b c d) x u -
        (D.jW x (D.aeZ u a x) b c d +
          D.jW x a (D.aeZ u b x) c d +
          D.jW x a b (D.aeZ u c x) d +
          D.jW x a b c (D.aeZ u d x)) := by
  have he (v : V) :
      FiberBundle.extend V (E := TangentSpace (𝓡 3)) (x := x) v = fun _ => v :=
    funext (extend_const x v)
  rw [D.e9f]
  dsimp only
  rw [he, he, he, he, mvfderiv, mfderiv_eq_fderiv]
  rfl
private theorem jRI
    (chu : ℕ → V →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] ℝ)
    {ckj : ℕ → V} {v : V} (hv : Tendsto ckj atTop (𝓝 v))
    (hL : ∀ i : Fin 3, Tendsto
      (fun k => chu k (EuclideanSpace.basisFun (Fin 3) ℝ i)) atTop
      (𝓝 (L (EuclideanSpace.basisFun (Fin 3) ℝ i)))) :
    Tendsto (fun k => chu k (ckj k)) atTop (𝓝 (L v)) := by
  have heq (A : V →ₗ[ℝ] ℝ) (w : V) :
      A w = ∑ i : Fin 3, w i * A (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
    have hw : (∑ i : Fin 3, w i • EuclideanSpace.basisFun (Fin 3) ℝ i) = w := by
      simpa only [EuclideanSpace.basisFun_repr] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w
    conv_lhs => rw [← hw, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hseq : (fun k => chu k (ckj k)) =
      (fun k => ∑ i : Fin 3, ckj k i * chu k (EuclideanSpace.basisFun (Fin 3) ℝ i)) :=
    funext (fun k => heq (chu k) (ckj k))
  rw [hseq, heq L v]
  apply tendsto_finsetSum
  intro i _
  exact (((EuclideanSpace.proj i : V →L[ℝ] ℝ).continuous.tendsto v).comp hv).mul (hL i)
theorem xaa
    {aa1 : ℕ → RiemannianMetric 3 V} {g : RiemannianMetric 3 V}
    (aiq : ∀ k, aO (aa1 k)) (D : aO g)
    (adQ : ℕ → V) (p u a b c d : V)
    (nQ : ∀ m ≤ 3, Tendsto
      (fun k => iteratedFDeriv ℝ m (aa1 k).jd (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ m g.jd p))) :
    Tendsto (fun k => (aiq k).j7 (aiq k).wX
      (adQ k) ![u, a, b, c, d]) atTop
      (𝓝 (D.j7 D.wX p ![u, a, b, c, d])) := by
  have kq (v₁ v₂ v₃ v₄ : V) :
      Tendsto (fun k => (aiq k).jW (adQ k) v₁ v₂ v₃ v₄) atTop
        (𝓝 (D.jW p v₁ v₂ v₃ v₄)) := by
    have h := ((continuousMultilinearCurryFin0 ℝ V ℝ).continuous.tendsto _).comp
      (jRl aiq D adQ p v₁ v₂ v₃ v₄ 0
        (fun m hm => nQ m (by omega)))
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply] using h
  have hconn (v w : V) :
      Tendsto (fun k => (aiq k).aeZ v w (adQ k)) atTop
        (𝓝 (D.aeZ v w p)) := by
    have h := ((continuousMultilinearCurryFin0 ℝ V V).continuous.tendsto _).comp
      (pzi aiq D adQ p v w 0
        (fun m hm => nQ m (by omega)))
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply] using h
  have hderiv : Tendsto
      (fun k => fderiv ℝ (fun y => (aiq k).jW y a b c d) (adQ k) u)
      atTop (𝓝 (fderiv ℝ (fun y => D.jW y a b c d) p u)) := by
    let C := continuousMultilinearCurryFin1 ℝ V ℝ
    have heq (f : V → ℝ) (x : V) : C (iteratedFDeriv ℝ 1 f x) = fderiv ℝ f x := by
      ext v
      simp [C, continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    have h := (C.continuous.tendsto _).comp
      (jRl aiq D adQ p a b c d 1 nQ)
    have h' : Tendsto
        (fun k => fderiv ℝ (fun y => (aiq k).jW y a b c d) (adQ k))
        atTop (𝓝 (fderiv ℝ (fun y => D.jW y a b c d) p)) := by
      simpa only [Function.comp_def, heq] using h
    exact ((ContinuousLinearMap.apply ℝ ℝ u).continuous.tendsto _).comp h'
  let A (g' : RiemannianMetric 3 V) (D' : aO g') (x : V) : V →ₗ[ℝ] ℝ :=
    { toFun := fun v => D'.jW x v b c d
      map_add' := fun v w => D'.ceb x v w b c d
      map_smul' := fun q v => D'.bnX x q v b c d }
  let B (g' : RiemannianMetric 3 V) (D' : aO g') (x : V) : V →ₗ[ℝ] ℝ :=
    { toFun := fun v => D'.jW x a v c d
      map_add' := fun v w => D'.cki x a v w c d
      map_smul' := fun q v => D'.bxr x q a v c d }
  let C (g' : RiemannianMetric 3 V) (D' : aO g') (x : V) : V →ₗ[ℝ] ℝ :=
    { toFun := fun v => D'.jW x a b v d
      map_add' := fun v w => D'.cx2 x a b v d w
      map_smul' := fun q v => D'.bN8 x q a b v d }
  let F (g' : RiemannianMetric 3 V) (D' : aO g') (x : V) : V →ₗ[ℝ] ℝ :=
    { toFun := fun v => D'.jW x a b c v
      map_add' := fun v w => D'.b8Z x a b c v w
      map_smul' := fun q v => D'.bst x q a b c v }
  have hA := jRI (fun k => A (aa1 k) (aiq k) (adQ k)) (A g D p)
    (hconn u a) (fun i => kq (EuclideanSpace.basisFun (Fin 3) ℝ i) b c d)
  have hB := jRI (fun k => B (aa1 k) (aiq k) (adQ k)) (B g D p)
    (hconn u b) (fun i => kq a (EuclideanSpace.basisFun (Fin 3) ℝ i) c d)
  have hC := jRI (fun k => C (aa1 k) (aiq k) (adQ k)) (C g D p)
    (hconn u c) (fun i => kq a b (EuclideanSpace.basisFun (Fin 3) ℝ i) d)
  have hF := jRI (fun k => F (aa1 k) (aiq k) (adQ k)) (F g D p)
    (hconn u d) (fun i => kq a b c (EuclideanSpace.basisFun (Fin 3) ℝ i))
  simp_rw [w99]
  exact hderiv.sub (((hA.add hB).add hC).add hF)
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
variable (g : RiemannianMetric 3 cZ)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
  (hcomplete : mC g) (D : aO g)
  (hsec : D.ahW)
include D hsec
theorem lSX :
    MonotoneOn (avv g nY hcomplete) (Ioi 0) := by
  intro a ha b hb hab
  exact lSY D nY hsec hcomplete
    (chC g nY hcomplete ha)
    (chC g nY hcomplete hb)
    ((aAl g nY hcomplete).symm.monotone hab)
theorem lSZ :
    AntitoneOn (fun s => avv g nY hcomplete s / s) (Ioi 0) := by
  let f := avv g nY hcomplete
  have aJx (s : ℝ) (hs : 0 < s) : deriv f s * s ≤ f s := by
    let R := aAl g nY hcomplete
    have h := gGq D nY hsec
      (chC g nY hcomplete hs)
    rw [(eUp g nY hcomplete hs).deriv]
    change aCS g (R.symm s) * s ≤ arC g (R.symm s)
    change aCS g (R.symm s) * R (R.symm s) ≤ _ at h
    simpa only [OrderIso.apply_symm_apply] using h
  have hd (s : ℝ) (hs : 0 < s) : Qk (fun r => f r / r)
      ((deriv f s * s - f s) / s ^ 2) s := by
    convert! (((cbY g nY hcomplete).differentiable
      (by simp) s).hasDerivAt.div (hasDerivAt_id s) hs.ne') using 1
    simp only [f, id_eq, mul_one]
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt)
  intro s hs
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (aJx s (interior_subset hs)))
    (sq_nonneg s)
theorem w9u {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    |avv g nY hcomplete b -
        avv g nY hcomplete a| ≤
      avv g nY hcomplete a / a * |b - a| := by
  let f := avv g nY hcomplete
  rcases le_total a b with hab | hba
  · have hmono := lSX g nY hcomplete D hsec ha hb hab
    have hratio := lSZ g nY hcomplete D hsec
      ha hb hab
    have mD := (div_le_div_iff₀ hb ha).mp hratio
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hab)]
    change f b - f a ≤ f a / a * (b - a)
    calc
      _ ≤ f a * (b - a) / a := (le_div_iff₀ ha).mpr (by nlinarith only [mD])
      _ = _ := by ring
  · have hmono := lSX g nY hcomplete D hsec hb ha hba
    have hratio := lSZ g nY hcomplete D hsec
      hb ha hba
    have mD := (div_le_div_iff₀ ha hb).mp hratio
    rw [abs_of_nonpos (sub_nonpos.mpr hmono), abs_of_nonpos (sub_nonpos.mpr hba)]
    change -(f b - f a) ≤ f a / a * -(b - a)
    calc
      _ ≤ f a * -(b - a) / a := (le_div_iff₀ ha).mpr (by nlinarith only [mD])
      _ = _ := by ring
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
private noncomputable abbrev e2 : cZ := EuclideanSpace.single (2 : Fin 3) 1
theorem w9v
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (hD : D.adt)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    (hsec : D.ahW) (hcomplete : mC g)
    {a b L ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hL : 0 ≤ L) (hε : 0 < ε)
    (hbound : ∀ r ∈ Icc a b, D.aah 1 (r • e2) ≤ L)
    (mo : ε ≤ a0W g a / ai8 g a)
    (uj : L * (acJ g b - acJ g a) ≤ ε / 2) :
    arC g a * (ε / 2) *
      (acJ g b - acJ g a) ≤ aCS g a := by
  let K (r : ℝ) := a0W g r / ai8 g r
  let c := arC g a * (ε / 2)
  have hfloor (r : ℝ) (hr : r ∈ Icc a b) : ε / 2 ≤ K r := by
    have hdiff := w9w D nY hD ha hr.1
      (fun s hs => hbound s ⟨hs.1, hs.2.trans hr.2⟩)
    have hmono := (aRr g).monotone hr.2
    have hlen := mul_le_mul_of_nonneg_left
      (show acJ g r - acJ g a ≤
        acJ g b - acJ g a by linarith) hL
    have nW := (abs_le.mp hdiff).1
    dsimp only [K]
    linarith
  have kJ (r : ℝ) (hr : r ∈ Icc a b) : bGi g r ≤ -c := by
    have hr0 := ha.trans_le hr.1
    have jD := lSY D nY hsec hcomplete ha hr0 hr.1
    have hmul := mul_le_mul jD (hfloor r hr) (half_pos hε).le
      (cnw g hr0).le
    have heq : bGi g r = -arC g r * K r := by
      dsimp only [bGi, K]
      ring
    rw [heq]
    dsimp only [c]
    linarith
  let F (r : ℝ) := aCS g r + c * acJ g r
  have hd (r : ℝ) (hr : r ∈ Icc a b) :
      Qk F (aUO g r * (bGi g r + c)) r := by
    convert! (fme g (ha.trans_le hr.1)).add
      ((bGj g r).const_mul c) using 1
    dsimp only [aUO]
    ring
  have hanti : AntitoneOn F (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (interior_subset hr)).hasDerivWithinAt)
      (fun r hr => mul_nonpos_of_nonneg_of_nonpos (cTf g r).le
        (by linarith [kJ r (interior_subset hr)]))
  have h := hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hb := ebQ D nY hsec hcomplete (ha.trans_le hab)
  dsimp only [F, c] at h
  linarith
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
noncomputable def azz (g : RiemannianMetric 3 cZ)
    (x : cZ) : cZ :=
  (‖x‖ * aUO g ‖x‖)⁻¹ • x
private theorem gGL {x : cZ} (hx : x ≠ 0) :
    HasFDerivAt (fun y : cZ => ‖y‖)
      (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq_eq_abs, abs_norm] at h
  convert! h using 1
  ext w
  simp [smul_eq_mul]
  ring
private theorem xdz (g : RiemannianMetric 3 cZ)
    {r : ℝ} (hr : 0 < r) :
    Qk (fun s => (s * aUO g s)⁻¹)
      (-(1 + r ^ 2 * (2 * bP5 g r +
        cB6 g r + cTe g r * r ^ 2)) /
          (r ^ 2 * aUO g r)) r := by
  have hb := ((b2l g).differentiable (by simp) r).hasDerivAt
  have hs := hb.sqrt (az8 g r).ne'
  have hd := ((hasDerivAt_id r).mul hs).inv
    (mul_ne_zero hr.ne' (cTf g r).ne')
  convert! hd using 1
  simp only [Pi.mul_apply, id_eq, one_mul]
  rw [jQV g hr]
  unfold aUO
  field_simp [hr.ne', (Real.sqrt_pos.mpr (az8 g r)).ne']
  rw [Real.sq_sqrt (az8 g r).le]
  ring
theorem lTc (g : RiemannianMetric 3 cZ)
    {x : cZ} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (azz g) x := by
  have hr : ContDiffAt ℝ ∞ (fun y : cZ => ‖y‖) x := contDiffAt_norm ℝ hx
  have hb := (b2l g).contDiffAt.comp x hr
  have hs := hb.sqrt (az8 g ‖x‖).ne'
  exact ((hr.mul hs).inv (mul_ne_zero (norm_ne_zero_iff.mpr hx)
    (cTf g ‖x‖).ne')).smul contDiffAt_id
theorem lTx
    (g : RiemannianMetric 3 cZ)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    {x : cZ} (hx : x ≠ 0) (w : cZ) :
    g.inner x x w = ai8 g ‖x‖ * inner ℝ x w := by
  rw [lRf g nY hx]
  simp only [real_inner_self_eq_norm_sq, chB]
  field_simp [norm_ne_zero_iff.mpr hx]
  ring
theorem jRx
    (g : RiemannianMetric 3 cZ)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    {x : cZ} (hx : x ≠ 0) :
    g.inner x (azz g x) (azz g x) = 1 := by
  simp only [azz, map_smul, smul_apply, smul_eq_mul]
  rw [lTx g nY hx, real_inner_self_eq_norm_sq]
  unfold aUO
  field_simp [norm_ne_zero_iff.mpr hx,
    (Real.sqrt_pos.mpr (az8 g ‖x‖)).ne']
  rw [Real.sq_sqrt (az8 g ‖x‖).le]
theorem xdA
    (g : RiemannianMetric 3 cZ)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    {x : cZ} (hx : x ≠ 0) (w : cZ) :
    g.inner x (azz g x) w • azz g x =
      (inner ℝ x w / ‖x‖ ^ 2) • x := by
  simp only [azz, map_smul, smul_apply, smul_eq_mul, smul_smul]
  rw [lTx g nY hx]
  congr 1
  unfold aUO
  field_simp [norm_ne_zero_iff.mpr hx,
    (Real.sqrt_pos.mpr (az8 g ‖x‖)).ne']
  rw [Real.sq_sqrt (az8 g ‖x‖).le]
theorem pAr
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    {x : cZ} (hx : x ≠ 0) (w : cZ) :
    D.connection (azz g) x w =
      (aCS g ‖x‖ / arC g ‖x‖) •
        (w - g.inner x (azz g x) w • azz g x) := by
  have hr := norm_pos_iff.mpr hx
  have ha := (xdz g hr).comp_hasFDerivAt x (gGL hx)
  have hd := ha.smul (hasFDerivAt_id x)
  change HasFDerivAt (azz g) _ x at hd
  have hc := itz D nY hx w (azz g x)
  change D.aeZ w (azz g x) x = _ at hc
  rw [D.buP
    ((lTc g hx).differentiableAt (by simp))]
  rw [hd.fderiv, hc, xdA g nY hx]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul,
    azz, inner_smul_right, Function.comp_apply, id_eq,
    real_inner_self_eq_norm_sq, real_inner_comm w x]
  unfold aCS arC
  change @Eq cZ _ _
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hr.ne', (cTf g ‖x‖).ne',
    (Real.sqrt_pos.mpr (a1W g ‖x‖)).ne']
  ring
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.lN.aiF
theorem pAR
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) {r : ℝ} (hr : 0 < r) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    ∀ᶠ k in atTop,
      let Q := (afJ P E t x ht hR).scale (L.subsequence k)
      let hQ := (afJ P E t x ht hR).aez (L.subsequence k)
      let G : RiemannianMetric 3 cZ :=
        M13.ado (E.flow.metric (t (L.subsequence k))) Q hQ
      let phi : L.limit.rS.carrier → cZ :=
        fun z => ((L.embedding k).forward 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
      G.ball (x (L.subsequence k)) r ⊆
        phi '' (L.limit.flow.metric 0).ball L.limit.base (2 * r) := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
  let g := L.limit.flow.metric 0
  let K : Set L.limit.rS.carrier := closure (g.ball L.limit.base (3 * r))
  have hK : IsCompact K := Proofs.M09.bri g
    (L.limit.complete 0 L.limit.zero_mem) L.limit.base (3 * r)
  obtain ⟨j, hj⟩ := hK.elim_directed_cover L.exhaustion.space L.exhaustion.ak0
    (fun z _ => by rw [L.exhaustion.bDj]; exact mem_univ z)
    (fun i j => ⟨max i j, L.exhaustion.avu (le_max_left _ _),
      L.exhaustion.avu (le_max_right _ _)⟩)
  have hball : closure (g.ball L.limit.base (2 * r)) ⊆ interior K := by
    let : MetricSpace L.limit.carrier.carrier := Proofs.M09.btR g
    have hopen : IsOpen (g.ball L.limit.base (3 * r)) := by
      change IsOpen {z | edist L.limit.base z < ENNReal.ofReal (3 * r)}
      exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
    have hinner : g.ball L.limit.base (3 * r) ⊆ interior K :=
      hopen.subset_interior_iff.mpr subset_closure
    apply Subset.trans _ hinner
    rw [gGH g L.limit.base (by positivity : 0 < 2 * r)]
    intro z hz
    change g.edist L.limit.base z < ENNReal.ofReal (3 * r)
    rw [← Proofs.M09.ebu g, edist_dist, dist_comm,
      ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 3 * r)]
    exact (Metric.mem_closedBall.mp hz).trans_lt (by linarith only [hr])
  obtain ⟨N, _hjN, alI⟩ := lSp
    P E t x ht hR L j K hK hj (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  filter_upwards [eventually_ge_atTop N] with k hk
  let Q := (afJ P E t x ht hR).scale (L.subsequence k)
  have hQ : 0 < Q := (afJ P E t x ht hR).aez (L.subsequence k)
  let gk := E.flow.metric (t (L.subsequence k))
  let G : RiemannianMetric 3 cZ := M13.ado gk Q hQ
  let phi (z : L.limit.rS.carrier) := ((L.embedding k).forward 0
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
  have hbase : phi L.limit.base = x (L.subsequence k) :=
    congrArg (fun p : (aNe E.flow.base.flow).point => p.2.val)
      (L.ay7 k _)
  have abK := M13.homothety_ball_image gk G
    (Diffeomorph.refl (𝓡 3) cZ ∞) Q hQ
    (M13.aNS gk Q hQ) (x (L.subsequence k)) (r / Real.sqrt Q)
  have hroot : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  have aao : Real.sqrt Q * (r / Real.sqrt Q) = r := by field_simp
  change id '' gk.ball (x (L.subsequence k)) (r / Real.sqrt Q) =
    G.ball (x (L.subsequence k)) (Real.sqrt Q * (r / Real.sqrt Q)) at abK
  rw [image_id, aao] at abK
  have cQ : r / Real.sqrt Q ≤ 2 * r / Real.sqrt (Q / (1 - 1 / 2)) := by
    rw [show Q / (1 - 1 / 2) = 2 * Q by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hQ)
      (mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
        (Real.sqrt_pos.mpr hQ))).mpr
    have htwo : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    nlinarith only [mul_le_mul_of_nonneg_right htwo (mul_nonneg hr.le (Real.sqrt_nonneg Q))]
  change G.ball (x (L.subsequence k)) r ⊆ phi '' g.ball L.limit.base (2 * r)
  intro y hy
  apply alI k hk L.limit.base (2 * r) (by positivity) hball
  change y ∈ gk.ball (phi L.limit.base) (2 * r / Real.sqrt (Q / (1 - 1 / 2)))
  rw [hbase]
  have hy' : y ∈ gk.ball (x (L.subsequence k)) (r / Real.sqrt Q) := by
    rw [abK]
    exact hy
  exact hy'.trans_le (ENNReal.ofReal_le_ofReal cQ)
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.lN.aiF
local notation "V" => cZ
theorem w85
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → V)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) (y : L.limit.rS.carrier) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k in atTop,
      let Q := (afJ P E t x ht hR).scale (L.subsequence k)
      let hQ := (afJ P E t x ht hR).aez (L.subsequence k)
      let G : RiemannianMetric 3 V :=
        M13.ado (E.flow.metric (t (L.subsequence k))) Q hQ
      let f (z : L.limit.rS.carrier) :=
        ((L.embedding k).forward 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
      G.edist (x (L.subsequence k)) (f y) < ENNReal.ofReal B := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : SecondCountableTopology L.limit.carrier.carrier := L.limit.carrier.abd
  have : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
  have : LocallyCompactSpace L.limit.carrier.carrier :=
    ChartedSpace.locallyCompactSpace V L.limit.carrier.carrier
  let g : RiemannianMetric 3 L.limit.carrier.carrier := L.limit.flow.metric 0
  let d := (g.edist L.limit.base y).toReal + 1
  have hd : 0 < d := by dsimp only [d]; positivity
  have azo : g.edist L.limit.base y < ENNReal.ofReal d := by
    rw [← ENNReal.ofReal_toReal (g.edist_ne_top _ _),
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg]
    dsimp only [d]
    linarith
  obtain ⟨gamma, hstart, j6, hsmooth, uj⟩ :=
    M13.eJL g azo
  have hcompact : IsCompact (gamma '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hsmooth.continuousOn
  obtain ⟨K, hK, lU, _⟩ := exists_compact_between hcompact isOpen_univ (subset_univ _)
  obtain ⟨j, agz⟩ := hK.elim_directed_cover L.exhaustion.space L.exhaustion.ak0
    (fun z _ => by rw [L.exhaustion.bDj]; exact mem_univ z)
    (fun i j => ⟨max i j, L.exhaustion.avu (le_max_left _ _),
      L.exhaustion.avu (le_max_right _ _)⟩)
  obtain ⟨n, hjn, acM⟩ := fWl
    P E t x ht hR L j K hK agz 1 zero_lt_one
  refine ⟨2 * d, mul_pos (by norm_num) hd, ?_⟩
  filter_upwards [eventually_ge_atTop n] with k hk
  let Q := (afJ P E t x ht hR).scale (L.subsequence k)
  have hQ : 0 < Q := (afJ P E t x ht hR).aez (L.subsequence k)
  let G : RiemannianMetric 3 V :=
    M13.ado (E.flow.metric (t (L.subsequence k))) Q hQ
  have hzero : (0 : ℝ) ∈ Icc (-L.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩
  let f (z : L.limit.rS.carrier) := ((L.embedding k).forward 0 hzero z).val
  have htime := ((L.embedding k).forward 0 hzero L.limit.base).property
  have hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (interior K) :=
    ((ase htime).contMDiff.comp_contMDiffOn
      ((L.embedding k).aa6 0 hzero)).mono
        (interior_subset.trans (agz.trans (L.exhaustion.avu (hjn.trans hk))))
  have hbound (z : L.limit.rS.carrier) (hz : z ∈ interior K)
      (v : TangentSpace (𝓡 3) z) :
      G.cV (f z) (mfderiv (𝓡 3) (𝓡 3) f z v) ≤ 2 * g.cV z v := by
    have hh := acM k hk z (interior_subset hz) v
    have hnonneg : 0 ≤ g.inner z v v := by
      by_cases hv : v = 0
      · simp only [hv, map_zero, le_refl]
      · exact (g.pos z v hv).le
    have afR : G.inner (f z) (mfderiv (𝓡 3) (𝓡 3) f z v)
        (mfderiv (𝓡 3) (𝓡 3) f z v) ≤ 4 * g.inner z v v := by
      change Q * (E.flow.metric (t (L.subsequence k))).inner (f z)
        (mfderiv (𝓡 3) (𝓡 3) f z v) (mfderiv (𝓡 3) (𝓡 3) f z v) ≤ _
      have j4 := (le_abs_self _).trans hh
      linarith only [j4, hnonneg]
    have hn := gGB g G f z v zero_lt_one
      (by norm_num : (0 : ℝ) ≤ 4) (by simpa only [one_mul] using afR)
    have yT : Real.sqrt (4 : ℝ) = 2 := by norm_num
    simpa only [div_one, yT] using hn
  have hmaps : MapsTo gamma (Icc (0 : ℝ) 1) (interior K) :=
    fun z hz => lU (mem_image_of_mem gamma hz)
  have hlen := eS1 g G f isOpen_interior hf
    (by norm_num : (0 : ℝ) ≤ 2) hbound gamma 0 1 hsmooth hmaps
  have hbase : f L.limit.base = x (L.subsequence k) :=
    congrArg (fun p : (aNe E.flow.base.flow).point => p.2.val)
      (L.ay7 k _)
  have hdist := M13.dNB G
    (x := x (L.subsequence k)) (y := f y)
    ((hf.of_le (by simp)).comp hsmooth hmaps)
    (by simpa only [Function.comp_apply, hstart] using hbase)
    (congrArg f j6) zero_le_one
  have hstrict := ENNReal.mul_lt_mul_right
    (by norm_num : ENNReal.ofReal (2 : ℝ) ≠ 0) ENNReal.ofReal_ne_top uj
  exact (le_trans hdist hlen).trans_lt
    (hstrict.trans_eq (ENNReal.ofReal_mul (by norm_num)).symm)
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.Uniqueness
open abq
private noncomputable abbrev e (i : Fin 3) : cZ :=
  EuclideanSpace.single i 1
variable (g : RiemannianMetric 3 cZ)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
  (hcomplete : mC g)
noncomputable def cny (s : ℝ) : cZ :=
  (aAl g nY hcomplete).symm s • e 2
noncomputable def ebS (s : ℝ) : cZ :=
  (Real.sqrt (ai8 g
    ((aAl g nY hcomplete).symm s)))⁻¹ • e 2
noncomputable def fml (s : ℝ) : cZ :=
  (Real.sqrt (aEZ g
    ((aAl g nY hcomplete).symm s)))⁻¹ • e 0
theorem pyi : Qd ℝ ∞ (cny g nY hcomplete) :=
  (ebT g nY hcomplete).smul contDiff_const
theorem pyj : Qd ℝ ∞ (ebS g nY hcomplete) :=
  ((((b2l g).comp
    (ebT g nY hcomplete)).sqrt
      (fun _s => (az8 g _).ne')).inv
      (fun _s => (Real.sqrt_pos.mpr (az8 g _)).ne')).smul contDiff_const
theorem w4p : Qd ℝ ∞ (fml g nY hcomplete) :=
  ((((dEG g).comp
    (ebT g nY hcomplete)).sqrt
      (fun _s => (a1W g _).ne')).inv
      (fun _s => (Real.sqrt_pos.mpr (a1W g _)).ne')).smul contDiff_const
theorem lRz (s : ℝ) :
    Qk (cny g nY hcomplete)
      (ebS g nY hcomplete s) s :=
  (eUo g nY hcomplete s).smul_const (e 2)
theorem pyk (s : ℝ) :
    g.cV (cny g nY hcomplete s)
      (ebS g nY hcomplete s) = 1 := by
  let r := (aAl g nY hcomplete).symm s
  have hinner : g.inner (r • e 2)
      ((Real.sqrt (ai8 g r))⁻¹ • e 2)
      ((Real.sqrt (ai8 g r))⁻¹ • e 2) = 1 := by
    change g.jd (r • e 2) _ _ = _
    simp only [map_smul, smul_apply, smul_eq_mul]
    change (Real.sqrt (ai8 g r))⁻¹ *
      ((Real.sqrt (ai8 g r))⁻¹ * ai8 g r) = 1
    field_simp [(Real.sqrt_pos.mpr (az8 g r)).ne']
    rw [Real.sq_sqrt (az8 g r).le]
  exact (congrArg Real.sqrt hinner).trans Real.sqrt_one
theorem w4q (s : ℝ) :
    g.cV (cny g nY hcomplete s)
      (fml g nY hcomplete s) = 1 := by
  let r := (aAl g nY hcomplete).symm s
  have hinner : g.inner (r • e 2)
      ((Real.sqrt (aEZ g r))⁻¹ • e 0)
      ((Real.sqrt (aEZ g r))⁻¹ • e 0) = 1 := by
    change g.jd (r • e 2) _ _ = _
    simp only [map_smul, smul_apply, smul_eq_mul]
    change (Real.sqrt (aEZ g r))⁻¹ *
      ((Real.sqrt (aEZ g r))⁻¹ * aEZ g r) = 1
    field_simp [(Real.sqrt_pos.mpr (a1W g r)).ne']
    rw [Real.sq_sqrt (a1W g r).le]
  exact (congrArg Real.sqrt hinner).trans Real.sqrt_one
private theorem pyl
    {a : ℝ → ℝ} {r R : ℝ} (ha : 0 < a r)
    (hd : Qk a (2 * a r * R) r) :
    Qk (fun s => (Real.sqrt (a s))⁻¹)
      (-R * (Real.sqrt (a r))⁻¹) r := by
  have h := (hd.sqrt ha.ne').inv (Real.sqrt_pos.mpr ha).ne'
  apply h.congr_deriv
  field_simp [(Real.sqrt_pos.mpr ha).ne']
  rw [Real.sq_sqrt ha.le]
  ring
variable (D : aO g)
private theorem pym (x u v : cZ) :
    aaZ g.jd x u v = D.aeZ u v x :=
  (D.bbL x u v).symm
include D
theorem w4r {s : ℝ} (hs : 0 < s) :
    ah8.afs g
      (cny g nY hcomplete)
      (fml g nY hcomplete) 1 s = 0 := by
  let r := (aAl g nY hcomplete).symm s
  have hr : 0 < r := chC g nY hcomplete hs
  have ha := ((dEG g).differentiable (by simp) r).hasDerivAt
  rw [jQU g hr] at ha
  have ha' : Qk (aEZ g)
      (2 * aEZ g r * (r * bP5 g r)) r := by
    convert! ha using 1
    ring
  have hd := ((pyl (a1W g r) ha').comp s
    (eUo g nY hcomplete s)).smul_const (e 0)
  change HasDerivAt (fml g nY hcomplete) _ s at hd
  rw [aO.c76, ah8.aco]
  change deriv (fml g nY hcomplete) s +
    aaZ g.jd
      (cny g nY hcomplete s)
      (deriv (cny g nY hcomplete) s)
      (fml g nY hcomplete s) = 0
  rw [hd.deriv, (lRz g nY hcomplete s).deriv]
  change _ + aaZ g.jd (r • e 2)
    ((Real.sqrt (ai8 g r))⁻¹ • e 2)
    ((Real.sqrt (aEZ g r))⁻¹ • e 0) = 0
  rw [map_smul, map_smul, smul_apply, pym g D,
    pyn D nY hr]
  simp only [smul_smul]
  rw [← add_smul]
  convert! zero_smul ℝ (e 0) using 1
  congr 1
  ring
theorem pyo {s : ℝ} (hs : 0 < s) :
    ah8.afs g
      (cny g nY hcomplete)
      (ebS g nY hcomplete) 1 s = 0 := by
  let r := (aAl g nY hcomplete).symm s
  have hr : 0 < r := chC g nY hcomplete hs
  have hb := ((b2l g).differentiable (by simp) r).hasDerivAt
  rw [jQV g hr] at hb
  let B := 2 * bP5 g r + cB6 g r +
    cTe g r * r ^ 2
  have hb' : Qk (ai8 g)
      (2 * ai8 g r * (r * B)) r := by
    convert! hb using 1
    dsimp only [B]
    ring
  have hd := ((pyl (az8 g r) hb').comp s
    (eUo g nY hcomplete s)).smul_const (e 2)
  change HasDerivAt (ebS g nY hcomplete) _ s at hd
  rw [aO.c76, ah8.aco]
  change deriv (ebS g nY hcomplete) s +
    aaZ g.jd
      (cny g nY hcomplete s)
      (deriv (cny g nY hcomplete) s)
      (ebS g nY hcomplete s) = 0
  rw [hd.deriv, (lRz g nY hcomplete s).deriv]
  change _ + aaZ g.jd (r • e 2)
    ((Real.sqrt (ai8 g r))⁻¹ • e 2)
    ((Real.sqrt (ai8 g r))⁻¹ • e 2) = 0
  rw [map_smul, map_smul, smul_apply, pym g D,
    pyp D nY hr]
  simp only [smul_smul]
  rw [← add_smul]
  convert! zero_smul ℝ (e 2) using 1
  congr 1
  dsimp only [B]
  ring
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.Uniqueness
open fmd
private noncomputable def ebU (f : ℝ → ℝ) (x : cZ) :
    cZ := byQ f ‖x‖ • x
private theorem pyH {f : ℝ → ℝ} (hf : Qd ℝ ∞ f)
    (ho : Function.Odd f) : Qd ℝ ∞ (ebU f) :=
  (w2M (itw hf)
    (itx hf ho)).smul contDiff_id
private theorem lRL {f : ℝ → ℝ} (hf : Qd ℝ ∞ f)
    (hz : f 0 = 0) (hp : ∀ r : ℝ, 0 < r → 0 < f r) (x : cZ) :
    ‖ebU f x‖ = f ‖x‖ := by
  by_cases hx : x = 0
  · simp only [hx, ebU, norm_zero, smul_zero, hz]
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hmul : ‖x‖ * byQ f ‖x‖ = f ‖x‖ := by
    simpa only [hz, sub_zero] using fWc hf ‖x‖
  have hd : 0 < byQ f ‖x‖ :=
    (mul_pos_iff_of_pos_left hr).mp (hmul.symm ▸ hp ‖x‖ hr)
  rw [ebU, _root_.norm_smul, Real.norm_eq_abs, abs_of_pos hd, mul_comm]
  exact hmul
private theorem pyI {f q : ℝ → ℝ} (hf : Qd ℝ ∞ f)
    (hq : Qd ℝ ∞ q) (hf0 : f 0 = 0) (hq0 : q 0 = 0)
    (hp : ∀ r : ℝ, 0 < r → 0 < f r) (hinv : ∀ r : ℝ, q (f r) = r)
    (x : cZ) : ebU q (ebU f x) = x := by
  by_cases hx : x = 0
  · simp only [hx, ebU, norm_zero, smul_zero]
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have lRM : ‖x‖ * byQ f ‖x‖ = f ‖x‖ := by
    simpa only [hf0, sub_zero] using fWc hf ‖x‖
  have w44 : f ‖x‖ * byQ q (f ‖x‖) = ‖x‖ := by
    simpa only [hq0, sub_zero, hinv] using fWc hq (f ‖x‖)
  have hcoeff : byQ q (f ‖x‖) * byQ f ‖x‖ = 1 := by
    apply mul_left_cancel₀ hr
    calc
      ‖x‖ * (byQ q (f ‖x‖) * byQ f ‖x‖) =
          (‖x‖ * byQ f ‖x‖) * byQ q (f ‖x‖) := by ring
      _ = ‖x‖ * 1 := by rw [lRM, w44, mul_one]
  change byQ q ‖ebU f x‖ • (byQ f ‖x‖ • x) = x
  rw [lRL hf hf0 hp, smul_smul, hcoeff, one_smul]
variable (g : RiemannianMetric 3 cZ)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
  (hcomplete : mC g)
noncomputable def dqi (x : cZ) : cZ :=
  ebU (acJ g) x
noncomputable def a9i (x : cZ) : cZ :=
  ebU (aAl g nY hcomplete).symm x
include nY in
theorem w45 :
    Qd ℝ ∞ (dqi g) :=
  pyH (bGb g) (lRG g nY)
theorem jRc :
    Qd ℝ ∞ (a9i g nY hcomplete) :=
  pyH (ebT g nY hcomplete)
    (lRA g nY hcomplete)
theorem jRd (x : cZ) :
    ‖dqi g x‖ = acJ g ‖x‖ := by
  apply lRL (bGb g) (aXq g)
  intro r hr
  simpa only [aXq] using aRr g hr
theorem lRN (x : cZ) :
    ‖a9i g nY hcomplete x‖ =
      (aAl g nY hcomplete).symm ‖x‖ :=
  lRL (ebT g nY hcomplete)
    (ddc g nY hcomplete)
    (fun _ hr => chC g nY hcomplete hr) x
theorem jRe (x : cZ) :
    a9i g nY hcomplete (dqi g x) = x := by
  apply pyI (bGb g)
    (ebT g nY hcomplete)
    (aXq g) (ddc g nY hcomplete)
  · intro r hr
    simpa only [aXq] using aRr g hr
  · exact (aAl g nY hcomplete).symm_apply_apply
theorem lRO (x : cZ) :
    dqi g (a9i g nY hcomplete x) = x := by
  apply pyI (ebT g nY hcomplete)
    (bGb g) (ddc g nY hcomplete)
    (aXq g)
  · exact fun _ hr => chC g nY hcomplete hr
  · exact (aAl g nY hcomplete).apply_symm_apply
noncomputable def gGm :
    Diffeomorph (𝓡 3) (𝓡 3) cZ cZ ∞ where
  toEquiv :=
    { toFun := dqi g
      invFun := a9i g nY hcomplete
      left_inv := jRe g nY hcomplete
      right_inv := lRO g nY hcomplete }
  contMDiff_toFun := (w45 g nY).contMDiff
  contMDiff_invFun := (jRc g nY hcomplete).contMDiff
theorem px1 : a9i g nY hcomplete 0 = 0 := by
  simp only [a9i, ebU, smul_zero]
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.Uniqueness
open fmd
variable (g : RiemannianMetric 3 cZ)
  (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∀ x u v : cZ,
      g.inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
  (hcomplete : mC g)
noncomputable def cB8 (s : ℝ) : ℝ :=
  byQ (avv g nY hcomplete) s
theorem w3V :
    Qd ℝ ∞ (cB8 g nY hcomplete) :=
  itw (cbY g nY hcomplete)
theorem pyb :
    Function.Even (cB8 g nY hcomplete) :=
  itx (cbY g nY hcomplete)
    (px9 g nY hcomplete)
theorem jRa :
    cB8 g nY hcomplete 0 = 1 := by
  rw [cB8, pxF,
    (jQ1 g nY hcomplete).deriv]
theorem gGo (s : ℝ) :
    s * cB8 g nY hcomplete s =
      avv g nY hcomplete s := by
  rw [cB8,
    fWc (cbY g nY hcomplete),
    itI, sub_zero]
theorem jQ4 (s : ℝ) :
    0 < cB8 g nY hcomplete s := by
  have hp (r : ℝ) (hr : 0 < r) :
      0 < cB8 g nY hcomplete r := by
    have h := cTg g nY hcomplete hr
    rw [← gGo g nY hcomplete] at h
    exact (mul_pos_iff_of_pos_left hr).mp h
  rcases lt_trichotomy s 0 with hs | hs | hs
  · have h := hp (-s) (neg_pos.mpr hs)
    rwa [pyb g nY hcomplete s] at h
  · rw [hs, jRa]
    norm_num
  · exact hp s hs
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.Uniqueness
theorem itK
    (P : kD.{0}) {g₀ : k5}
    (H : aHV g₀) (G : ao0 g₀)
    {t : ℝ} (ht : t ∈ Ico 0 G.lifetime)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        (G.flow.metric t).inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) =
            (G.flow.metric t).inner x u v) :
    let f := avv (G.flow.metric t) nY (G.complete P ht)
    ∀ s > 0, 0 < f s ∧ f s ^ 2 ≤ 2 * H.bDf ∧
      0 ≤ deriv f s ∧ deriv f s ≤ 1 ∧ deriv (deriv f) s ≤ 0 ∧ s * deriv f s ≤ f s := by
  intro f s hs
  let g := G.flow.metric t
  let r := (aAl g nY (G.complete P ht)).symm s
  have hr : 0 < r := chC g nY (G.complete P ht) hs
  have hsec := jQX P G ht
  have fO : deriv f s = aCS g r :=
    (eUp g nY (G.complete P ht) hs).deriv
  have kJ : deriv (deriv f) s = bGi g r :=
    (fWe g nY (G.complete P ht) hs).deriv
  have hrad : arC g r ^ 2 ≤ 2 * H.bDf := by
    have hh := lRe (G.flow.connection t)
      nY (G.complete P ht) hsec (inv_pos.mpr H.cJv)
      (K := ∅) isCompact_empty (fun x _ => w31 P H G ht x) hr
    simpa only [div_inv_eq_mul] using hh
  refine ⟨cTg g nY (G.complete P ht) hs, hrad, ?_, ?_, ?_, ?_⟩
  · rw [fO]
    exact ebQ (G.flow.connection t) nY hsec (G.complete P ht) hr
  · rw [fO]
    exact itG (G.flow.connection t) nY hsec hr
  · rw [kJ]
    exact itH (G.flow.connection t) nY hsec hr
  · have hh := gGq (G.flow.connection t) nY hsec hr
    have heq : acJ g r = s :=
      (aAl g nY (G.complete P ht)).apply_symm_apply s
    rw [heq, mul_comm, ← fO] at hh
    exact hh
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
open dO.Annuli dO.Annuli.aqN
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem uY.aaIY
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3}
    {R S T D : Set X} {j : V2 → X}
    (P : uY e R j) (he : j3 e R)
    (hopen : ∀ v : ℝ, 0 < v → v ≤ 1 →
      IsOpen ((Subtype.val : R → X) ⁻¹' (P.map '' (Disk ×ˢ Ioo (-v) v))) ∧
      IsOpen ((Subtype.val : frontier R → X) ⁻¹' (P.map '' (Rim ×ˢ Ioo (-v) v))))
    (aNE : IsClosed S) (cAK : IsClosed T)
    (hcover : frontier R ⊆ S ∪ T)
    (ends : Bool → V2) (rP : ∀ k, ends k ∈ Rim)
    (abvT : ends false ≠ ends true)
    (ajN : ∀ z ∈ Rim, j z ∈ S ∩ T ↔ ∃ k : Bool, z = ends k)
    (hD : j '' Disk ⊆ D)
    (B : ∀ k : Bool, aes e D T (j (ends k)) true)
    (sign : Bool → ℝ) (_hsign : ∀ k, sign k = -1 ∨ sign k = 1)
    (pcu : ∀ k z, z ∈ (B k).coordinates.source →
      ((B k).chart.symm z ∈ S ↔ ((B k).coordinates z).1.2 = 0))
    (cW : ∀ k z, z ∈ (B k).coordinates.source →
      ((B k).chart.symm z ∈ frontier R ↔
        (((B k).coordinates z).1.2 = 0 ∧ 0 ≤ sign k * ((B k).coordinates z).1.1) ∨
        (((B k).coordinates z).1.1 = 0 ∧ 0 ≤ ((B k).coordinates z).1.2))) :
    ∃ P' : uY e R j,
      P'.map '' (Disk ×ˢ I) ⊆ P.map '' (Disk ×ˢ I) ∧
      (∀ z ∈ Rim, ∀ t ∈ I,
        (P'.map (z, t) ∈ S ↔ j z ∈ S) ∧ (P'.map (z, t) ∈ T ↔ j z ∈ T)) ∧
      ∀ v : ℝ, 0 < v → v ≤ 1 →
        IsOpen ((Subtype.val : R → X) ⁻¹' (P'.map '' (Disk ×ˢ Ioo (-v) v))) := by
  classical
  obtain ⟨H, hH, hmarks⟩ := abvU ends rP abvT
  obtain ⟨h, dZO, hh⟩ := hH
  have hmid (i : Bool) : h (aEg i (1 / 2)) = ends i :=
    (hh ⟨_, (e3S i (by norm_num)).1⟩).symm.trans (hmarks i)
  have ahM (i : Bool) : ∃ a b : ℝ,
      0 < a ∧ a < 1 / 2 ∧ 1 / 2 < b ∧ b < 1 ∧
      e5 e (j ∘ h ∘ aEg i) (Icc a b) ∧
      InjOn (j ∘ h ∘ aEg i) (Icc a b) ∧
      MapsTo (j ∘ h ∘ aEg i) (Icc a b) (B i).chart.source ∧
      MapsTo ((B i).chart ∘ (j ∘ h ∘ aEg i)) (Icc a b) (B i).coordinates.source := by
    exact P.abvV H dZO hh i (B i) (congrArg j (hmid i))
  choose a b ha ham hmb hb hp hpi hps hpc using ahM
  have hH : H.f8 := ⟨h, dZO, hh⟩
  choose w g hw biW hg hgi aQG hg0 hgz a5U using fun i =>
    P.abvW he (hopen (1 / 2) (by norm_num) (by norm_num)).1
      hD (B i) (sign i) (pcu i) (cW i) H hH h hh i
      (ha i).le (lt_trans (ham i) (hmb i)) (hb i).le
      (hp i) (hpi i) (hps i) (hpc i) (fun _ _ => rfl)
  obtain ⟨o, G, hG, nT, oA⟩ := abvX
    a b w (fun i => by linarith [ha i]) (fun i => lt_trans (ham i) (hmb i))
      (fun i => by linarith [hb i]) hw biW g hg hgi aQG hg0 hgz
  obtain ⟨G', hG', cTx, hconj⟩ := abvY H hH G hG nT
  obtain ⟨F, hF, hFi, bDQ, hF0, hFo, cpA⟩ :=
    reb P
      (hopen (1 / 2) (by norm_num) (by norm_num)).2 G' hG'
      (fun z hz => cTx _ (Or.inl rfl)) (fun z hz => cTx z (Or.inr hz))
  let U : Bool → Set Rim := fun i => {z |
    0 < aht.aAr.sign i * (H.symm z : V2) 0 ∧
      cdh i (H.symm z) ∈ Ioo (a i) (b i)}
  have hU (i) : IsOpen (U i) := by
    have hc : Continuous (fun z : Rim => (H.symm z : V2)) :=
      continuous_subtype_val.comp H.symm.continuous
    exact (isOpen_lt continuous_const (continuous_const.mul ((continuous_apply 0).comp hc))).inter
      (isOpen_Ioo.preimage ((abvZ i).comp hc))
  have abv0 (z : Rim) (hz : j z ∈ S ∩ T) : z ∈ ⋃ i, U i := by
    obtain ⟨i, hi⟩ := (ajN z z.property).mp hz
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    have hzi : z = H ⟨aEg i (1 / 2), (e3S i (by norm_num)).1⟩ :=
      Subtype.ext                                (hi.trans (hmarks i).symm)
    change 0 < aht.aAr.sign i * (H.symm z : V2) 0 ∧ _
    rw [hzi, H.symm_apply_apply]
    constructor
    · exact (e3S i (show (1 / 2 : ℝ) ∈ Ioo (-(1 / 2 : ℝ)) (3 / 2) by norm_num)).2
    · change cdh i (aEg i (1 / 2)) ∈ Ioo (a i) (b i)
      rw [ree i (by norm_num)]
      exact ⟨ham i, hmb i⟩
  let r := min (w false) (w true)
  have hr : 0 < r := lt_min (hw false) (hw true)
  have hrw (i : Bool) : r ≤ w i := by
    cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  apply P.abv1 he (fun v hv hv1 => (hopen v hv hv1).1)
    hF hFi bDQ hF0 hFo aNE cAK hcover (isOpen_iUnion hU) abv0 hr
  intro z hz t ht htr
  obtain ⟨i, hzi⟩ := mem_iUnion.mp hz
  let s := cdh i (H.symm z)
  have hs : s ∈ Icc (a i) (b i) := Ioo_subset_Icc_self hzi.2
  have harm : aEg i s = (H.symm z : V2) :=
    kma i (H.symm z).property hzi.1
  have hbase : h (aEg i s) = (z : V2) := by
    rw [harm, ← hh (H.symm z), H.apply_symm_apply]
  let x : bzo := ⟨((H.symm z : V2), t / 2), (H.symm z).property,
    by linarith [ht.1], by linarith [ht.2]⟩
  have a0p : |t / 2| ≤ w i / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (htr.trans (hrw i)) (by norm_num)
  have hx : (x : E) = (aEg i s, t / 2) := Prod.ext harm.symm rfl
  have hGx := oA i s (t / 2) x hs a0p hx
  have hCx : (⟨cE0 ((z : V2), t), eiP.mpr ⟨z.property, ht⟩⟩ :
      bzo) = e3T H x := by
    apply Subtype.ext
    simp [x]
  have hvalue : F ((z : V2), t) = P.map
      (h (aEg i (g i (aht.aAr.sign (o i) * (t / 2), s)).1),
        (g i (aht.aAr.sign (o i) * (t / 2), s)).2) := by
    have fKo : (e3T H (G x) : E) =
        (h (G x : E).1, (G x : E).2) := by
      rw [abv2, hh]
    exact (cpA _ ⟨z.property, ht⟩).trans
      ((congrArg (fun q : bzo => P.map (G' q)) hCx).trans
        ((congrArg (fun q : bzo => P.map q) (hconj x)).trans
          (congrArg P.map (fKo.trans
            (congrArg (fun p : E => (h p.1, p.2)) hGx)))))
  have gbm : (aht.aAr.sign (o i) * (t / 2), s) ∈
      Icc (-w i) (w i) ×ˢ Icc (a i) (b i) := by
    refine ⟨?_, hs⟩
    have habs := abs_le.mp a0p
    cases o i <;> simp only [aht.aAr.sign, Bool.false_eq_true, if_false,
      if_true, one_mul, neg_one_mul]
    all_goals constructor <;> linarith [habs.1, habs.2, hw i]
  have hmark := a5U i _ gbm
  dsimp only [Function.comp_apply] at hmark
  rw [hbase] at hmark
  rw [hvalue]
  exact and_congr hmark.1 hmark.2
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
universe u
local notation "V3" => (Fin 3 → ℝ)
set_option maxHeartbeats 4000000 in
theorem ank.aaAr
    {E X κ : Type u} {ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] [MetricSpace X] [Fintype κ] [DecidableEq κ]
    {e : ι → Qa X V3} {f : X → E}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (Q : K.acf 3 → Qa X V3)
    (hQ : ∀ s j, (e j).symm.trans (Q s) ∈ jz V3)
    (A : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (hA : ∀ s, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set E)))
    {R : Set X} (hR : Qh R) (aZc : j3 e R)
    (hKR : g '' K.space ⊆ R)
    (hf : ∀ j, k7 (f ∘ (e j).symm) (e j).target)
    (hreal : ∀ x ∈ R, f x ∈ K.space ∧ g (f x) = x)
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hSR : ∀ i, S i ⊆ interior R)
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (O₀ : κ → Set X) (W₀ : ∀ i, (S i × unitInterval) ≃ₜ closure (O₀ i))
    (hQ₀ : Qh (R \ ⋃ i, O₀ i)) (aVX : j3 e (R \ ⋃ i, O₀ i))
    (hO₀ : ∀ i, IsOpen (O₀ i)) (aYm : ∀ i, closure (O₀ i) ⊆ interior R)
    (a2c : Pairwise fun i j => Disjoint (closure (O₀ i)) (closure (O₀ j)))
    (aEU : ∀ i z, (W₀ i z : X) ∈ O₀ i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (aKi : ∀ i z, (W₀ i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    (aQz : ∀ i, S i ⊆ closure (O₀ i))
    (B₀ : κ × Bool → Set X) (sB₀ : ∀ j, oG e (B₀ j))
    (a3r : Pairwise fun j k => Disjoint (B₀ j) (B₀ k))
    (a7b : ∀ j, B₀ j ⊆ closure (O₀ j.1))
    (aJg : frontier (R \ ⋃ i, O₀ i) = frontier R ∪ ⋃ j, B₀ j)
    (hno : ank e f (R \ ⋃ i, O₀ i))
    (J : SimplicialComplex ℝ E) (hJK : J ≤ K)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
    (hmark : ∀ z ∈ K.space, g z ∈ frontier R ↔ z ∈ J.space)
    (hRc : IsConnected R)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : Qa X V3,
      MapsTo g (K.jZ p).space B.source ∧
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      (K.jZ p).n9 (B ∘ g)) :
    Fintype.card κ + 1 ≤ Module.finrank (ZMod 2) (a3x.homology R 1) +
      4 * Nat.card (K.acf 3) + J.vertices.ncard := by
  classical
  have hfc : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨i,hi⟩ := aZc.cover x
    have hh := (hf i).continuousOn.comp (e i).continuousOn (fun _ hy => (e i).map_source hy)
    have hh' : ContinuousOn f (e i).source := hh.congr
      (fun y hy => (congrArg f ((e i).left_inv hy)).symm)
    exact hh'.continuousAt ((e i).open_source.mem_nhds hi)
  have kdZ : ∀ z ∈ K.space, g z ∈ (interior R)ᶜ ↔ z ∈ J.space := by
    intro z hz
    constructor
    · intro hn
      exact (hmark z hz).mp ⟨subset_closure (hKR ⟨z,hz,rfl⟩),hn⟩
    · intro hj
      exact ((hmark z hz).mpr hj).2
  have hSZ : Disjoint (⋃ i,S i) (interior R)ᶜ :=
    disjoint_left.mpr (fun x hx hn => hn (iUnion_subset hSR hx))
  obtain ⟨F₁,C,hC,hCZ,arE,akw,_,⟨s₁⟩,bPu,kd0⟩ :=
    aatl S sS hdis aZc.cover aZc.compatible
      K J hK hJK g hg.continuousOn hgi ac6 isOpen_interior.isClosed_compl kdZ hSZ
  have hfix : EqOn F₁ id (interior R)ᶜ := fun x hx =>
    arE (fun hc => disjoint_left.mp hCZ hc hx)
  obtain ⟨_,sB₁,W₁,_,_,gRW,mH7,mH8,hO₁,fsT,mH9,_,mIa,b1p,etv,
      mIb,mIc,ctT,mIe⟩ :=
    hno.qOJ S O₀ sS W₀ rfl hQ₀ aVX hO₀ aYm a2c aEU aKi
      aQz B₀ sB₀ a3r a7b aJg F₁ hfix akw K g hf hg hgi hreal
  have kd1 : Pairwise fun i j => Disjoint (F₁ '' S i) (F₁ '' S j) := by
    intro i j hij
    exact (hdis hij).image (F₁.injective.injOn (s := univ))
      (subset_univ _) (subset_univ _)
  have hunion : (⋃ i,F₁ '' S i) = F₁ '' (⋃ i,S i) := image_iUnion.symm
  have aaAs : ∀ i a, a ∈ K.faces → a.card = 2 →
      apP e (F₁ '' S i) K g a := by
    intro i a ha hac
    apply apP.aakJ (fun i => F₁ '' S i) s₁ kd1
    simpa only [hunion] using (kd0 a ha hac).2
  have hbound := (gRW ▸ mIe).aaAt K hK g hg hgi
    Q hQ A hmap hA hR aZc hKR hf hreal (fun i => F₁ '' S i) s₁
    (fun i => (etv i).trans (fsT i)) kd1
    (by simpa only [hunion] using bPu) aaAs
    (by simpa only [hunion] using fun a ha hac => (kd0 a ha hac).1)
    (fun i => F₁ '' O₀ i) W₁ (gRW ▸ mH7) (gRW ▸ mH8) hO₁ fsT mH9
    mIa b1p etv (fun i => F₁ '' B₀ i) sB₁ mIb mIc (gRW ▸ ctT)
    J hJK hpure hmark hfc hRc
  exact hbound
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
theorem ab2E
    {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {η : Bool → Type*} [∀ s, Finite (η s)]
    (e : ι → Qa X0 V3) (d : κ → Qa X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {alpha beta : ℝ} (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < p)
    (he : j3 e (rG phi ⁻¹' AddCircle.nV p alpha beta))
    (cW : frontier (rG phi ⁻¹' AddCircle.nV p alpha beta) =
      rG phi ⁻¹' {(alpha : C0), (beta : C0)})
    (hI : ∀ side : Bool, alo e (rG phi ⁻¹'
      AddCircle.nV p (if side then beta else alpha) (if side then alpha + p else beta)))
    (hinj : ∀ side : Bool, ∀ x : (rG phi ⁻¹'
      AddCircle.nV p (if side then beta else alpha) (if side then alpha + p else beta)),
      Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(_, X0)) x))
    (J : Bool → SimplicialComplex ℝ E) (hJ : ∀ s, (J s).faces.Finite)
    {rho : ℝ} (jD : 0 < rho) (c : Bool → E × ℝ → X0)
    (hc : ∀ s, e5 e (c s) ((J s).space ×ˢ Icc (-rho) rho))
    (hi : ∀ s, IsEmbedding (fun z : (J s).space ×ˢ Icc (-rho) rho => c s z))
    (hopen : ∀ s eps, 0 < eps → eps ≤ rho →
      IsOpen (c s '' ((J s).space ×ˢ Ioo (-eps) eps)))
    (H : ∀ s, (J s).space ≃ₜ
      (rG phi ⁻¹' {if s then (beta : C0) else (alpha : C0)} : Set X0))
    (hzero : ∀ s (x : (J s).space), c s (x, 0) = H s x)
    (i0w : ∀ s : Bool,
      ∀ x : rG phi ⁻¹' {if s then (beta : C0) else (alpha : C0)},
      Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(_, X0)) x))
    (ad7 : ∀ s (x : (J s).space) t, t ∈ Icc (-rho) rho →
      Q0 (q5 phi (c s (x, t))) =
        ((Q0 (q5 phi (c s (x, 0)))).1,
          (if s then (beta : C0) else (alpha : C0)) +
            (((if s then -1 else 1) * t : ℝ) : C0)))
    (K : ∀ s, η s → SimplicialComplex ℝ E)
    (hcover : ∀ s, (⋃ i, (K s i).space) = (J s).space)
    (hK : ∀ s i, (K s i).faces.Finite)
    (hdisjoint : ∀ s, Pairwise fun i j => Disjoint (K s i).space (K s j).space)
    (u : ∀ s, η s → ℝ × ℝ → E)
    (hu : ∀ s i, fF (u s i) (Icc 0 p ×ˢ Icc 0 p))
    (himage : ∀ s i, u s i '' (Icc 0 p ×ˢ Icc 0 p) = (K s i).space)
    (abD : ∀ s i (z w : aqa.Square p),
      u s i (z.1, z.2) = u s i (w.1, w.2) ↔
        aqa.projection p z = aqa.projection p w) :
    (∃ f : H0 ≃ₜ H0,
      bbz e d (bjS (Fin 0) (Fin 3) L0 f) ∧
      Nonempty (phi.HomotopyRel ⟨f, f.continuous⟩ B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel ⟨f, f.continuous⟩ B0)) ∨
    ∃ r : ℝ, 0 < r ∧ r ≤ rho ∧
      ∃ (g : ∀ s, C((J s).space, C0 × C0)) (psi : C(H0, H0)),
        aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
        Nonempty (phi.HomotopyRel psi B0) ∧ Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
        rG psi = rG phi ∧
        (∀ s, IsCoveringMap (g s)) ∧
        (∀ s, e5 e (c s) ((J s).space ×ˢ Icc (-r) r)) ∧
        (∀ s, IsEmbedding (fun z : (J s).space ×ˢ Icc (-r) r => c s z)) ∧
        Disjoint (c false '' ((J false).space ×ˢ Icc (-r) r))
          (c true '' ((J true).space ×ˢ Icc (-r) r)) ∧
        (∀ s (x : (J s).space) t, t ∈ Icc (-r) r →
          Q0 (q5 psi (c s (x, t))) =
            (g s x, (if s then (beta : C0) else (alpha : C0)) +
              (((if s then -1 else 1) * t : ℝ) : C0))) ∧
        (∀ s, IsLocalHomeomorphOn (q5 psi)
          (c s '' ((J s).space ×ˢ Ioo (-r) r))) ∧
        ∃ side : Bool, c5Z e
          (rG psi ⁻¹' AddCircle.nV p
            (if side then beta else alpha) (if side then alpha + p else beta)) psi := by
  classical
  let : Fact (0 < p) := ⟨by norm_num⟩
  have hleft (z : E × ℝ) (hz : z ∈ (J false).space ×ˢ Icc (-rho) rho) :
      rG phi (c false z) = ((alpha + z.2 : ℝ) : C0) := by
    have h := congrArg Prod.snd (ad7 false ⟨z.1, hz.1⟩ z.2 hz.2)
    simpa only [bw3, Bool.false_eq_true, if_false, one_mul,
      Prod.snd, AddCircle.coe_add] using h
  have hright (z : E × ℝ) (hz : z ∈ (J true).space ×ˢ Icc (-rho) rho) :
      rG phi (c true z) = ((beta - z.2 : ℝ) : C0) := by
    have h := congrArg Prod.snd (ad7 true ⟨z.1, hz.1⟩ z.2 hz.2)
    simpa only [bw3, if_true, neg_one_mul, Prod.snd,
      sub_eq_add_neg, AddCircle.coe_add, AddCircle.coe_neg] using h
  obtain ⟨r, hr, a2A, _, _, _, hsub, hdis, _⟩ :=
    m9U p (rG phi)
      (fun s => (J s).space) c jD ha hab hb hleft hright
  have hcr (s : Bool) : e5 e (c s) ((J s).space ×ˢ Icc (-r) r) := by
    obtain ⟨L, hL, hLs⟩ := (J s).bJ0 (hJ s) (by linarith : -r < r)
    rw [← hLs]
    exact (hc s).restrict_finite L hL (hLs.subset.trans (hsub s))
  have hir (s : Bool) : IsEmbedding (fun z : (J s).space ×ˢ Icc (-r) r => c s z) :=
    (hi s).comp (IsEmbedding.inclusion (hsub s))
  obtain ⟨g, psi, A, hg, _, _, aad, ⟨aXE⟩, ⟨auY⟩, hnormal, _, kL, hlocal⟩ :=
    ab2V hd phi jw F J hJ hr c hcr hir
      (fun s eps oQ hle => hopen s eps oQ (hle.trans a2A)) hdis
      (fun s => if s then (beta : C0) else (alpha : C0)) (fun s => if s then -1 else 1)
      (by intro s; cases s <;> norm_num) H hzero i0w
      (fun s x t ht => ad7 s x t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      K hcover hK hdisjoint u hu himage abD
  have aiw (s : Bool) : (J s).space ×ˢ Icc (-(r / 4)) (r / 4) ⊆
      (J s).space ×ˢ Icc (-r) r := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hiq (s : Bool) : IsEmbedding
      (fun z : (J s).space ×ˢ Icc (-(r / 4)) (r / 4) => c s z) :=
    (hir s).comp (IsEmbedding.inclusion (aiw s))
  have hcq (s : Bool) : e5 e (c s) ((J s).space ×ˢ Icc (-(r / 4)) (r / 4)) := by
    obtain ⟨L, hL, hLs⟩ := (J s).bJ0 (hJ s)
      (by linarith : -(r / 4) < r / 4)
    rw [← hLs]
    exact (hcr s).restrict_finite L hL (hLs.subset.trans (aiw s))
  have zW (s : Bool) :
      (rG phi ⁻¹' {if s then (beta : C0) else (alpha : C0)} : Set X0) =
        rG psi ⁻¹' {if s then (beta : C0) else (alpha : C0)} := by
    rw [hnormal]
  let H' (s : Bool) := (H s).trans (Homeomorph.setCongr (zW s))
  have he' : j3 e (rG psi ⁻¹' AddCircle.nV p alpha beta) := by
    rw [hnormal]; exact he
  have arA : frontier (rG psi ⁻¹' AddCircle.nV p alpha beta) =
      rG psi ⁻¹' {(alpha : C0), (beta : C0)} := by
    rw [hnormal]; exact cW
  have hI' (side : Bool) : alo e (rG psi ⁻¹'
      AddCircle.nV p (if side then beta else alpha) (if side then alpha + p else beta)) := by
    rw [hnormal]; exact hI side
  have hinj' (side : Bool) : ∀ x : (rG psi ⁻¹'
      AddCircle.nV p (if side then beta else alpha) (if side then alpha + p else beta)),
      Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(_, X0)) x) := by
    rw [hnormal]; exact hinj side
  have alternative := ab5R e d hd psi aad auY
    ha hab hb he' arA hI' hinj' (fun s => (J s).space)
    (fun s => (J s).adC (hJ s)) (by linarith : 0 < r / 4) c hiq
    (fun s eps oQ hle => hopen s eps oQ (by linarith)) H'
    (fun s x => hzero s x) g hg kL
  rcases alternative with ⟨f, hf, ⟨Hf⟩, Ff⟩ | failure
  · exact Or.inl ⟨f, hf, ⟨aXE.trans Hf⟩, Ff⟩
  · exact Or.inr ⟨r / 4, by linarith, by linarith, g, psi, aad, ⟨aXE⟩, ⟨auY⟩,
      hnormal, hg, hcq, hiq,
      hdis.mono (image_mono (aiw false)) (image_mono (aiw true)),
      kL, hlocal, failure⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
open aht aht.aAr
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
theorem acjN
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    {r w : ℝ} {j : Bool → V2 → X}
    (P : ∀ side, uY e (R \ U.map '' akT r) (j side))
    (F : Bool → V2 × ℝ → X) (ρ : Bool → ℝ) (o : Bool → Bool → Bool)
    (hmark : ∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
      (P side).map (z, s) = F side (z, (w / ρ side) * s))
    (amI : ∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F side (aCo b t, s) =
        aIW U r (ρ side) 0 1 side b (sign (o side b) * s, t))
    (ahi : ∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
      F side (z, s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
    (hdis : Disjoint ((P false).map '' (Disk ×ˢ J)) ((P true).map '' (Disk ×ˢ J)))
    (hopen : ∀ side, ∀ v : ℝ, 0 < v → v ≤ 1 →
      IsOpen ((Subtype.val : ↥(R \ U.map '' akT r) → X) ⁻¹'
        ((P side).map '' (Disk ×ˢ Ioo (-v) v))))
    (i13 : ∀ side, o side false = o side true) :
    ∃ (P' : ∀ side, uY e (R \ U.map '' akT r) (j side))
      (F' : Bool → V2 × ℝ → X),
      (∀ side, (P' side).map = (P side).map ∘ bzp (sign (o side false))) ∧
      (∀ side, F' side = F side ∘ bzp (sign (o side false))) ∧
      (∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
        (P' side).map (z, s) = F' side (z, (w / ρ side) * s)) ∧
      (∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
        F' side (aCo b t, s) = aIW U r (ρ side) 0 1 side b (s, t)) ∧
      (∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
        F' side (z, s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t) ∧
      Disjoint ((P' false).map '' (Disk ×ˢ J)) ((P' true).map '' (Disk ×ˢ J)) ∧
      (∀ side, ∀ v : ℝ, 0 < v → v ≤ 1 →
        IsOpen ((Subtype.val : ↥(R \ U.map '' akT r) → X) ⁻¹'
          ((P' side).map '' (Disk ×ˢ Ioo (-v) v)))) ∧
      (∀ side a, (P' side).map '' (Disk ×ˢ Icc (-a) a) =
        (P side).map '' (Disk ×ˢ Icc (-a) a)) ∧
      ∀ side a, (P' side).map '' (Disk ×ˢ Ioo (-a) a) =
        (P side).map '' (Disk ×ˢ Ioo (-a) a) := by
  classical
  choose P' hP hclosed eUL using fun side =>
    acjO (P side) (o side false)
  let F' : Bool → V2 × ℝ → X := fun side => F side ∘ bzp (sign (o side false))
  refine ⟨P', F', hP, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, hclosed, eUL⟩
  · intro side z hz s hs
    have bj3 : sign (o side false) * s ∈ J :=
      ((gYY (o side false) Rim 1 (z, s)).mpr ⟨hz, hs⟩).2
    rw [hP side]
    change (P side).map (z, sign (o side false) * s) =
      F side (z, sign (o side false) * ((w / ρ side) * s))
    rw [hmark side z hz _ bj3]
    congr 1
    apply Prod.ext
    · rfl
    · dsimp
      ring
  · intro side
    exact acjP U (o side) (i13 side) (amI side)
  · intro side
    exact acjQ U (o side false) (ahi side)
  · rw [hclosed false 1, hclosed true 1]
    exact hdis
  · intro side v hv hv1
    rw [eUL side v]
    exact hopen side v hv hv1
end PoincareMT.aY.dO.Annuli.aqN
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Poincare.Topology.Orientation.ProjectivePlane
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
open aht aht.aAr aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
theorem ackO
    {X ι : Type} [Qb X] [T2Space X] [LocallyCompactSpace X]
    (O : aqA X)
    {e : ι → Qa X V3} {R W Q : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X} {j : V2 → X}
    (he : j3 e R)
    (U : af0 e R W S T C D f₀ f₁) (side : Bool)
    (K : SimplicialComplex ℝ P2) (hK : K.faces.Finite)
    (hKs : K.space = if side then T else S)
    (hf : e5 e (if side then f₁ else f₀) K.space)
    (hi : IsEmbedding (fun z : K.space => (if side then f₁ else f₀) z))
    (kZ : ∀ z ∈ K.space,
      (if side then f₁ else f₀) z ∈ frontier R ↔ z ∈ frontier K.space)
    {r w : ℝ} (hr : 0 < r) (hr1 : r < 1) (hw : 0 < w)
    (P : uY e Q j) (hQ : IsClosed Q) (hQR : Q ⊆ R)
    (himage : j '' Disk = (if side then f₁ '' T else f₀ '' S) ∩ Q)
    (o : Bool → Bool)
    (amI : ∀ b t, t ∈ I → ∀ s ∈ J,
      P.map (a2l b t, s) = aIW U r w 0 1 side b (sign (o b) * s, t)) :
    o false = o true := by
  have awY : (if side then f₁ else f₀) '' K.space =
      (if side then f₁ '' T else f₀ '' S) := by
    cases side <;> simp_all
  have hz : ((0, 0), (1 / 2 : ℝ)) ∈ iG := by
    norm_num [iG]
  have hcenter : U.map ((0, 0), (1 / 2 : ℝ)) ∈
      (if side then f₁ '' T else f₀ '' S) := by
    cases side
    · exact (U.cVr _ hz).mpr rfl
    · exact (U.cVs _ hz).mpr (by norm_num)
  have hnot : U.map ((0, 0), (1 / 2 : ℝ)) ∉ frontier R := by
    rw [U.brS _ hz]
    norm_num
  have hne : (interior K.space).Nonempty := by
    rw [← awY] at hcenter
    obtain ⟨z, hzK, aB0⟩ := hcenter
    refine ⟨z, ?_⟩
    by_contra hn
    exact hnot (aB0 ▸ (kZ z hzK).mpr ⟨subset_closure hzK, hn⟩)
  have hex :=
    ackP
      O e he.cover he.compatible K hK (if side then f₁ else f₀)
      hf hi hne R kZ
  rw [awY] at hex
  obtain ⟨E, hcover, hpair, lV⟩ := hex
  exact ackQ U side hr hr1 hw P hQ hQR himage o amI
    E (fun x hx => ⟨⟨x, hx⟩, hcover ⟨x, hx⟩⟩) hpair lV
theorem ackB
    {X ι : Type} [Qb X] [T2Space X] [LocallyCompactSpace X]
    (O : aqA X)
    {e : ι → Qa X V3} {R W Q : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X} {j : V2 → X}
    (he : j3 e R)
    (U : af0 e R W S T C D f₀ f₁) (side : Bool)
    (K : SimplicialComplex ℝ P2) (hK : K.faces.Finite)
    (hKs : K.space = if side then T else S)
    (hf : e5 e (if side then f₁ else f₀) K.space)
    (hi : IsEmbedding (fun z : K.space => (if side then f₁ else f₀) z))
    (kZ : ∀ z ∈ K.space,
      (if side then f₁ else f₀) z ∈ frontier R ↔ z ∈ frontier K.space)
    {r ρ w : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hρ : 0 < ρ) (hw : 0 < w) (hwρ : w / ρ ≤ 1)
    (P : uY e Q j) (hQ : IsClosed Q) (hQR : Q ⊆ R)
    (himage : j '' Disk = (if side then f₁ '' T else f₀ '' S) ∩ Q)
    (F : V2 × ℝ → X) (o : Bool → Bool)
    (hmark : ∀ z ∈ Rim, ∀ s ∈ J, P.map (z, s) = F (z, (w / ρ) * s))
    (amI : ∀ b t, t ∈ I → ∀ s ∈ J,
      F (a2l b t, s) = aIW U r ρ 0 1 side b (sign (o b) * s, t)) :
    o false = o true := by
  exact ackO O he U side K hK hKs hf hi kZ
    hr hr1 hw P hQ hQR himage o
    (acke U P F r side o hρ hw hwρ hmark amI)
end PoincareMT.aY.dO.Annuli.aqN
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.cqa
open aht aht.aAr aqN aef
open bgt bw8 bsa
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
open Classical in
theorem acoA
    {X ι : Type} [TopologicalSpace X] [T2Space X]
    (E : Bool → Type) [∀ b, NormedAddCommGroup (E b)]
    [∀ b, NormedSpace ℝ (E b)] [∀ b, FiniteDimensional ℝ (E b)]
    {e : ι → OpenPartialHomeomorph X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    (hR : IsCompact R) (hI : alo e R) (hconn : IsPreconnected R)
    {r w : ℝ} (hw : 0 < w) (hr1 : r < 1)
    {j : Bool → V2 → X}
    (P : ∀ b, uY e (R \ U.map '' akT r) (j b))
    (F : Bool → V2 × ℝ → X) (ρ : Bool → ℝ)
    (hρ : ∀ b, 0 < ρ b) (hρr : ∀ b, ρ b < r) (hwρ : ∀ b, w/ρ b ≤ 1)
    (hmark : ∀ b, ∀ z ∈ Rim, ∀ s ∈ J,
      (P b).map (z,s) = F b (z,(w/ρ b)*s))
    (amI : ∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F side (aCo b t,s) = aIW U r (ρ side) 0 1 side b (s,t))
    (ahi : ∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
      F side (z,s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
    (hdis : Disjoint ((P false).map '' (Disk ×ˢ J)) ((P true).map '' (Disk ×ˢ J)))
    (hopen : ∀ b v, 0 < v → v ≤ 1 →
      IsOpen ((Subtype.val : ↥(R \ U.map '' akT r) → X) ⁻¹'
        ((P b).map '' (Disk ×ˢ Ioo (-v) v))))
    (aDj : connectedComponentIn (frontier R) (U.map ((0,0),0)) ≠
      connectedComponentIn (frontier R) (U.map ((0,0),1)))
    (K : ∀ b, SimplicialComplex ℝ (E b)) (hK : ∀ b, (K b).faces.Finite)
    (hpure : ∀ b, ∀ s ∈ (K b).faces, ∃ t ∈ (K b).faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ b, ∀ s ∈ (K b).faces, s.card = 2 →
      {t : Finset (E b) | t ∈ (K b).faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ b, ∀ p ∈ (K b).vertices, IsConnected ((K b).link p).space)
    (hcount : ∀ b, (K b).aiu = 0)
    (aHC : ∀ b, (K b).space ≃ₜ
      connectedComponentIn (frontier R) (U.map ((0,0),if b then 1 else 0)))
    (a : ∀ b, E b → X) (ha : ∀ b, e5 e (a b) (K b).space)
    (hav : ∀ b, ∀ z : (K b).space, a b z = (aHC b z : X)) :
    let Z₀ := connectedComponentIn (frontier R) (U.map ((0,0),0))
    let Z₁ := connectedComponentIn (frontier R) (U.map ((0,0),1))
    ∃ H : (Z₀ × I) ≃ₜ R,
      (∀ x, (H (x,⟨0,by norm_num⟩) : X) = x) ∧
      range (fun x => (H (x,⟨1,by norm_num⟩) : X)) = Z₁ ∧
      (∀ x t, (H (x,t) : X) ∈ frontier R ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1) ∧
      ∃ (s : Finset R) (G : X → (s → ℝ × V3))
        (HG : ((G '' Z₀) ×ˢ I) ≃ₜ (G '' R)),
        Continuous G ∧
        (∀ i, k7 (G ∘ (e i).symm) (e i).target) ∧
        (∀ x ∈ R, ∀ y : X, G x = G y → x = y) ∧
        HG.f8 ∧ HG.symm.f8 ∧
        (∀ (x : Z₀) (t : I),
          (HG ⟨(G x,t),⟨mem_image_of_mem G x.property,t.property⟩⟩ : s → ℝ × V3) =
            G (H (x,t))) ∧
        ∀ x ∈ R, ∃ (i : ι) (V : Set X) (b : (s → ℝ × V3) →ᴬ[ℝ] V3),
          IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (b ∘ G) (e i) V := by
  classical
  dsimp only
  obtain ⟨B₀,L₀,_,_,hb₀,ha₀,hi₀,dB8,cL5⟩ :=
    ryR U hR hI.1 hI.1.compatible hw hr1 P F ρ
      hρ hρr hwρ hmark amI ahi hdis hopen aDj ⟨0,by norm_num⟩
      (Or.inl rfl) (K false) (hK false) (hpure false) (k9 false) (abz false)
      (hcount false) (aHC false) (a false) (ha false) (hav false)
  obtain ⟨B₁,L₁,_,_,hb₁,ha₁,hi₁,b58,c59⟩ :=
    ryR U hR hI.1 hI.1.compatible hw hr1 P F ρ
      hρ hρr hwρ hmark amI ahi hdis hopen aDj ⟨1,by norm_num⟩
      (Or.inr rfl) (K true) (hK true) (hpure true) (k9 true) (abz true)
      (hcount true) (aHC true) (a true) (ha true) (hav true)
  obtain ⟨hc₀,e5r,a5N⟩ := ryD U hR hI.1 hw hr1.le
    P F ρ hρ hρr hwρ hmark amI ahi hdis aDj ⟨0,by norm_num⟩ (Or.inl rfl)
  obtain ⟨hc₁,e5s,a8F⟩ := ryD U hR hI.1 hw hr1.le
    P F ρ hρ hρr hwρ hmark amI ahi hdis aDj ⟨1,by norm_num⟩ (Or.inr rfl)
  rw [← dB8] at hc₀ e5r a5N
  rw [← b58] at hc₁ e5s a8F
  have aWG := hc₀.trans cL5.symm
  have a4L := hc₁.trans c59.symm
  have avM : Disjoint (a false '' B₀.space) (a true '' B₁.space) := by
    rw [dB8,b58]
    apply disjoint_left.mpr
    intro x hx₀ hx₁
    exact aDj ((connectedComponentIn_eq hx₀.1).trans
      (connectedComponentIn_eq hx₁.1).symm)
  obtain ⟨H,hzero,htop,_,_,cW,_,r7⟩ :=
    acoa U hR hI hconn hw hr1 P F ρ hρ hρr
      hwρ hmark amI ahi hdis hopen hb₀ hb₁ ha₀ ha₁ hi₀ hi₁ cL5.symm
      c59.symm aWG a4L avM e5r e5s
  change (⋃ i, range (a4Z U P r i)) ∪ a false '' B₀.space = _ at a5N
  rw [← a5N]
  exact ⟨H,hzero,htop.trans a8F,cW,r7⟩
end PoincareMT.aY.dO.Annuli.cqa
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
local macro "rawLocalSurgeryTopology.topology" : term =>
  `(PoincareMT.M38.exists_raw_local_surgery_topology_data)
set_option autoImplicit false
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
noncomputable def z4c
    {M : Type u} [Qb M] [Qf M] [Ql M]
    [Qi (Qe ℝ (Fin 3)) M]
    [Qj (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M]
    {N : aPs (M := M)}
    (G : b5S N)
    (L : bIG G.certificate.flow)
    (E : fM7 G.certificate.flow)
    (hconnected : IsConnected (Set.univ : Set M)) : bf9 N where
  global := G
  b2J := E
  icC := hconnected
  iGE := z4b G.certificate L E.bWV
end PoincareMT
end
