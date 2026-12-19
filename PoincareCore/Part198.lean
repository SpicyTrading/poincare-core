/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Module.Connected
import PoincareCore.Part188
import PoincareCore.Part189
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => MeasurableSpace
local notation:max "Qg" => ContMDiffOn
local notation:max "Qh" => ConnectedSpace
local notation:max "Qi" => BorelSpace
local notation:max "Qj" => IsLocalDiffeomorph
local notation:max "Qk" => NormedAddCommGroup
local notation:max "Ql" => ContDiffAt
local notation:max "Qm" => ContDiff
local notation:max "Qn" => IntervalIntegrable
local notation:max "Qo" => ContMDiff
local notation:max "Qp" => IsCompact
local notation:max "Qq" => HasDerivAt
local notation:max "Qr" => ContinuousOn
local notation:max "Qs" => PreconnectedSpace
local notation:max "Qt" => ContDiffOn
local notation:max "Qu" => NormedSpace
local notation:max "Qv" => MetricSpace
local notation:max "Qw" => Diffeomorph
local notation:max "Qx" => IsContinuousRiemannianBundle
local notation:max "Qy" => IsCoveringMap
local notation:max "Qz" => ContinuousAt
local notation:max "Ja" => SimplyConnectedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
set_option backward.isDefEq.respectTransparency true
open scoped Topology unitInterval
namespace IsCoveringMap
open PoincareMT PoincareMT.Proofs.M02 PoincareMT.Proofs.M59
variable {E X S : Type*} [Qc E] [Qc X]
  [Qc S] [T2Space S] [LocallyCompactSpace S]
  [Ja E] {p : E → X}
theorem aeOf
    (hp : Qy p) (q : b38 (Fin 1) S) (c : E)
    (hpi : Subsingleton (HomotopyGroup.Pi 2 E c))
    (av3 : ∀ (c' : E), p c' = p c → ∀ r : Path c c',
      ∃ (d : C(E, E)) (hd : d c = c'),
        (∀ e, p (d e) = p e) ∧
          ∀ A : HomotopyGroup.Pi 2 C(S, E) (ContinuousMap.const S c),
            beL (Fin 2) (cFO S d)
              (djf S d hd) A =
              (dLI C(S, E) 2).map
                (r.map ContinuousMap.continuous_const') A)
    {a b : GenLoop (Fin 2) C(S, X) (ContinuousMap.const S (p c))}
    {l : Path (ContinuousMap.const S (p c)) (ContinuousMap.const S (p c))}
    (H : GenLoop.aYv l a b) : GenLoop.Homotopic a b := by
  obtain ⟨A, hA⟩ := hp.aeOg q c a
  obtain ⟨c', hc', B, L, ⟨K⟩, hB, _⟩ := hp.aeOh q c H A hA
  let r := PathConnectedSpace.somePath c c'
  obtain ⟨K'⟩ := q.aeOi hpi K r
  obtain ⟨d, hd, hdp, nIW⟩ := av3 c' hc' r
  let D := a2q (cFO S d) (djf S d hd) A
  have hDB : GenLoop.Homotopic D B := by
    have heq : (⟦D⟧ : HomotopyGroup.Pi 2 C(S, E) (ContinuousMap.const S c')) = ⟦B⟧ :=
      (nIW ⟦A⟧).trans
      (Quotient.sound (GenLoop.e7Z K'))
    exact Quotient.exact heq
  have hD : a2q (cFO S ⟨p, hp.continuous⟩)
      (djf S ⟨p, hp.continuous⟩ hc') D = a := by
    ext v s
    exact (hdp (A v s)).trans
      (congrArg (fun g : GenLoop (Fin 2) C(S, X) (ContinuousMap.const S (p c)) =>
        g v s) hA)
  have h := e66 (cFO S ⟨p, hp.continuous⟩)
    (djf S ⟨p, hp.continuous⟩ hc') hDB
  rwa [hD, hB] at h
theorem aeOj
    (hp : Qy p) (q : b38 (Fin 1) S) (c : E)
    (hpi : Subsingleton (HomotopyGroup.Pi 2 E c))
    (av3 : ∀ (c' : E), p c' = p c → ∀ r : Path c c',
      ∃ (d : C(E, E)) (hd : d c = c'),
        (∀ e, p (d e) = p e) ∧
          ∀ A : HomotopyGroup.Pi 3 E c,
            beL (Fin 3) d hd A =
              (dLI E 3).map r A)
    {a b : GenLoop (Fin 2) C(S, X) (ContinuousMap.const S (p c))}
    {l : Path (ContinuousMap.const S (p c)) (ContinuousMap.const S (p c))}
    (H : GenLoop.aYv l a b) : GenLoop.Homotopic a b := by
  apply hp.aeOf q c hpi ?_ H
  intro c' hc' r
  obtain ⟨d, hd, hdp, nIW⟩ := av3 c' hc' r
  let T := dLI E 2
  have eZ8 : Subsingleton (HomotopyGroup.Pi 2 E c') := by
    constructor
    intro a b
    have ha : T.map r (T.map r.symm a) = a := by
      simpa using T.esy r.symm a
    have hb : T.map r (T.map r.symm b) = b := by
      simpa using T.esy r.symm b
    exact ha.symm.trans ((congrArg (T.map r) (hpi.elim _ _)).trans hb)
  refine ⟨d, hd, hdp, ?_⟩
  intro A
  apply (q.g4B 2 c' eZ8).injective
  refine (q.nIX 2 hpi eZ8 d hd A).trans
    ((nIW _).trans ?_)
  refine Quotient.inductionOn A fun a => ?_
  exact q.aeOk 2 hpi eZ8 r
    (GenLoop.d19 (jcJ (S := S) r) a)
end IsCoveringMap
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology unitInterval
universe u
namespace PoincareMT
variable {M : Type u} [Qc M] [Qd lQ M] [T2Space M]
theorem aeMz
    (hconnected : IsConnected (univ : Set M)) (x : M)
    (hpi : Subsingleton (HomotopyGroup.Pi 2 M x))
    (amp : ¬Qp (univ : Set (aBw x))) :
    Subsingleton (HomotopyGroup.Pi 3 M x) := by
  let : Qh M := connectedSpace_iff_univ.mpr hconnected
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace lQ M
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  let : b8G M := ChartedSpace.sjF lQ M
  let hp := aBw.kEb x
  let : T2Space (aBw x) := hp.t2Space
  let : Qd lQ (aBw x) := hp.isLocalHomeomorph.dHE
  let : Subsingleton (HomotopyGroup.Pi 2 M x) := hpi
  have nIM : Subsingleton (HomotopyGroup.Pi 2 (aBw x)
      (aBw.basepoint x)) := by
    constructor
    intro a b
    exact (hp.kEc (N := Fin 2) (aBw.basepoint x)).injective
      (hpi.elim _ _)
  let : Subsingleton (HomotopyGroup.Pi 3 (aBw x) (aBw.basepoint x)) :=
    Proofs.M59.aeMA
      (aBw.basepoint x) amp nIM
  exact (hp.kEc (N := Fin 3) (aBw.basepoint x)).surjective.subsingleton
theorem aeMB [Qe (𝓡 3) ∞ M]
    (hcompact : Qp (univ : Set M)) (hconnected : IsConnected (univ : Set M))
    (q : aGf) (x : M) (hpi : Subsingleton (HomotopyGroup.Pi 2 M x))
    (amp : ¬Qp (univ : Set (aBw x)))
    (Gamma Delta : beX (M := M))
    (ahj : bvG q x Gamma) (aOs : bvG q x Delta) :
    bCF Gamma = bCF Delta := by
  let : Subsingleton (HomotopyGroup.Pi 3 M x) :=
    aeMz hconnected x hpi amp
  let : Subsingleton (HomotopyGroup.Pi 2 (yW (M := M)) (aky x)) :=
    (kEd hcompact x hpi).injective.subsingleton
  rw [← g4w q x Gamma ahj, ← g4w q x Delta aOs]
  exact congrArg (Sigma.mk x) (Subsingleton.elim _ _)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Topology unitInterval
universe u
namespace PoincareMT
open Proofs.M02
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
theorem sjG (q : aGf) (x : M)
    (Gamma : beX (M := M)) (ahj : bvG q x Gamma) :
    boF Gamma q.pole = aky x := by
  have hz : (fun _ : Fin 2 => (0 : I)) ∈ Cube.boundary (Fin 2) := ⟨0, Or.inl rfl⟩
  rw [← q.cf7 _ hz, ← gjC q x Gamma ahj]
  exact GenLoop.boundary (e7W q x Gamma ahj) _ hz
theorem aeMC (q : aGf) (x : M)
    (Gamma Delta : beX (M := M))
    (ahj : bvG q x Gamma) (aOs : bvG q x Delta)
    (H : (boF Gamma).Homotopy (boF Delta)) :
    ∃ l : Path (aky x) (aky x),
      Nonempty (GenLoop.aYv l
        (e7W q x Gamma ahj) (e7W q x Delta aOs)) := by
  let l : Path (aky x) (aky x) :=
    { toFun := fun t => H (t, q.pole)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := (H.apply_zero q.pole).trans (sjG q x Gamma ahj)
      target' := (H.apply_one q.pole).trans (sjG q x Delta aOs) }
  refine ⟨l, ⟨{
    toFun := fun v => H (v.1, q.map v.2)
    continuous_toFun := H.continuous.comp
      (continuous_fst.prodMk (q.map.continuous.comp continuous_snd))
    map_zero_left := fun v => (H.apply_zero (q.map v)).trans
      (gjC q x Gamma ahj v).symm
    map_one_left := fun v => (H.apply_one (q.map v)).trans
      (gjC q x Delta aOs v).symm
    bHs := fun t v => congrArg (fun s => H (t, s))
      (q.cf7 v v.2) }⟩⟩
theorem aeMD [T2Space M]
    (hcompact : Qp (Set.univ : Set M)) (q : aGf) (x : M)
    (hfree : ∀ (a b : GenLoop (Fin 2) C(q9, M) (ContinuousMap.const q9 x))
      (l : Path (ContinuousMap.const q9 x) (ContinuousMap.const q9 x)),
      GenLoop.aYv l a b → GenLoop.Homotopic a b)
    (Gamma Delta : beX (M := M))
    (ahj : bvG q x Gamma) (aOs : bvG q x Delta)
    (hH : (boF Gamma).Homotopic (boF Delta)) :
    bCF Gamma = bCF Delta := by
  obtain ⟨H⟩ := hH
  obtain ⟨l, ⟨K⟩⟩ := aeMC q x Gamma Delta ahj aOs H
  have hab := hfree _ _ _ (K.map Proofs.lT.ceG)
  have heq : (⟦e7W q x Gamma ahj⟧ :
      HomotopyGroup.Pi 2 (yW (M := M)) (aky x)) =
      ⟦e7W q x Delta aOs⟧ :=
    (g4x hcompact 2 x).injective (Quotient.sound hab)
  rw [← g4w q x Gamma ahj, ← g4w q x Delta aOs]
  exact congrArg (Sigma.mk x) heq
end PoincareMT
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Alexandrov
universe u v
namespace PoincareMT.RiemannianMetric
theorem sz7
    (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ N : ℕ,
      ∀ {M : Type u} [Qc M] [T3Space M] [Qs M]
        [Qd (Qa ℝ (Fin n)) M]
        [Qe (𝓡 n) ∞ M],
      ∀ (g : RiemannianMetric n M) (D : aO g),
        mC g →
        (∀ x (v w : Qb (𝓡 n) x), -1 ≤ D.oH x v w) →
      ∀ (p : M) {ι : Type v} [Fintype ι] (q : ι → M),
        (∀ i, q i ≠ p) →
        (∀ i j, i ≠ j →
          α ≤ Poincare.Alexandrov.aLG
            (g.edist p (q i)).toReal (g.edist p (q j)).toReal
            (g.edist (q i) (q j)).toReal) →
        Fintype.card ι ≤ N := by
  classical
  obtain ⟨N, hN⟩ := Poincare.Euclidean.szK
    (Qa ℝ (Fin n)) hα
  refine ⟨N, ?_⟩
  intro M _ _ _ _ _ g D hcomplete hsec p ι _ q hq hsep
  let : Qv M := g.toMetricSpace
  let : Nonempty M := ⟨p⟩
  let : Qh M := ⟨inferInstance⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let r : ι → ℝ := fun i => (g.edist p (q i)).toReal
  have hr (i : ι) : 0 < r i := by
    change 0 < dist p (q i)
    exact dist_pos.mpr (hq i).symm
  choose γ hγ0 cX7 eHB bRT bgH using fun i =>
    g.cGa hcomplete p (q i) (hr i)
  let T : ι → Qb (𝓡 n) p :=
    fun i => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (γ i) 0 1
  have hT (i : ι) : ‖T i‖ = 1 := by
    change g.cV p (T i) = 1
    have heq := congrArg (fun x : M => g.cV x
      (show EuclideanSpace ℝ (Fin n) from T i)) (hγ0 i)
    exact heq.symm.trans (bRT i 0 ⟨le_rfl, (hr i).le⟩)
  have hangle (i j : ι) :
      aLG (r i) (r j) (dist (q i) (q j)) ≤
        InnerProductGeometry.angle (T i) (T j) := by
    apply nPe (hr i) (hr j) (hT i) (hT j)
    have h := Alexandrov.nPm g D hcomplete hsec (hr i) (hr j)
      (eHB i) (eHB j) (hγ0 i) (hγ0 j) (bRT j) (bgH i) (bgH j)
    rw [show γ i (r i) = q i from cX7 i,
      show γ j (r j) = q j from cX7 j] at h
    exact h
  have hdim : Module.finrank ℝ (Qb (𝓡 n) p) = n := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
    simp
  let b := (g.orthonormalBasis p).reindex (finCongr hdim)
  apply hN (fun i => b.repr (T i))
  · intro i
    exact (b.repr.norm_map (T i)).trans (hT i)
  · intro i j hij
    change α ≤ InnerProductGeometry.angle
      (b.repr.toLinearIsometry (T i)) (b.repr.toLinearIsometry (T j))
    rw [b.repr.toLinearIsometry.angle_map]
    exact (hsep i j hij).trans (hangle i j)
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Alexandrov
namespace PoincareMT.RiemannianMetric
theorem kGR
    {n : ℕ} {M : Type*} [Qc M] [T3Space M]
    [Qd (Qa ℝ (Fin n)) M]
    [Qe (𝓡 n) ∞ M] [Qs M]
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g)
    (hsec : ∀ x (v w : Qb (𝓡 n) x), -1 ≤ D.oH x v w) :
    @Poincare.Alexandrov.bsn M g.toMetricSpace := by
  let : Qv M := g.toMetricSpace
  intro q hq
  let : Nonempty M := ⟨q 0⟩
  let : Qh M := ⟨inferInstance⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let vtx : Fin 3 → M := fun i => q ⟨i.val + 1, by omega⟩
  let r : Fin 3 → ℝ := fun i => (g.edist (q 0) (vtx i)).toReal
  have hr (i : Fin 3) : 0 < r i := by
    change 0 < dist (q 0) (vtx i)
    apply dist_pos.mpr
    exact hq.ne (by dsimp [vtx]; intro h; have := congrArg Fin.val h; simp at this)
  choose γ hγ0 cX7 eHB bRT bgH using fun i =>
    g.cGa hcomplete (q 0) (vtx i) (hr i)
  let T : Fin 3 → Qb (𝓡 n) (q 0) :=
    fun i => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (γ i) 0 1
  have hT (i : Fin 3) : ‖T i‖ = 1 := by
    change g.cV (q 0) (T i) = 1
    have heq := congrArg (fun x : M => g.cV x
      (show EuclideanSpace ℝ (Fin n) from T i)) (hγ0 i)
    exact heq.symm.trans (bRT i 0 ⟨le_rfl, (hr i).le⟩)
  have hangle (i j : Fin 3) :
      aLG (r i) (r j) (dist (vtx i) (vtx j)) ≤
        InnerProductGeometry.angle (T i) (T j) := by
    apply nPe (hr i) (hr j) (hT i) (hT j)
    have h := Alexandrov.nPm g D hcomplete hsec (hr i) (hr j)
      (eHB i) (eHB j) (hγ0 i) (hγ0 j) (bRT j) (bgH i) (bgH j)
    rw [show γ i (r i) = vtx i from cX7 i,
      show γ j (r j) = vtx j from cX7 j] at h
    exact h
  have hsum := add_le_add (add_le_add (hangle 0 1) (hangle 0 2)) (hangle 1 2)
  exact hsum.trans (szS (T 0) (T 1) (T 2))
end PoincareMT.RiemannianMetric
end
end
section
open Set MeasureTheory PoincareMT
open scoped Manifold ContDiff Bundle Topology
theorem PoincareMT.RiemannianMetric.stG
    {n : ℕ} {M X : Type*} [Qc M] [T3Space M] [Qs M]
    [Qf M] [Qi M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [Qf X] [Nonempty X]
    (g : RiemannianMetric n M) (D : aO g) (hc : mC g)
    (hn : 1≤n)
    (hsec : ∀ x (v w : Qb (𝓡 n) x), -1≤D.oH x v w)
    (p : M) (f : X → M) (hf : Measurable f) (lU : ∀ x, f x∈g.ball p 2)
    (μ : Measure X) (R K : X → ℝ) (hRi : Integrable R μ) (hKi : Integrable K μ)
    (hRn : ∀ x, 0≤R x) (hKn : ∀ x, 0≤K x)
    {r B : ℝ} (hr : 0<r) (hr1 : r≤1) (hB : 0≤B)
    (hbound : ∀ x:X, (∫ y in f ⁻¹' g.ball (f x) r, R y ∂μ) ≤
      B*(1+∫ y in f ⁻¹' g.ball (f x) (2*r), K y ∂μ)) :
    (∫ x, R x ∂μ) ≤
      (⌈RiemannianMetric.akE n 1 6 /
        RiemannianMetric.akE n 1 (r/4)⌉₊:ℝ)*B*(1+∫ x, K x ∂μ) := by
  classical
  let : Qh M := {toNonempty := ⟨p⟩}
  let := g.toMetricSpace
  let : ProperSpace M := g.a0j hc
  let : SecondCountableTopology M := g.secondCountableTopology
  have hcompact : Qp (closure (g.ball p (5*2))) := by
    rw [←g.toMetricSpace_ball]
    exact (isCompact_closedBall p (5*2)).of_isClosed_subset
      isClosed_closure Metric.closure_ball_subset_closedBall
  obtain ⟨S,hS,hcard,_,hcover⟩ := g.gkV p hn
    (by norm_num : (0:ℝ)<2) (by positivity : 0<r/2) (by linarith : r/2≤2)
    (by norm_num : (0:ℝ)≤1) hcompact D
    (fun x _ v => D.e8A x 1 (hsec x) v)
  have akf (q : S) : ∃ x:X, ∀ y:X,
      f y∈g.ball q.val (r/2) → f y∈g.ball (f x) r := by
    by_cases hx : ∃ x:X, f x∈g.ball q.val (r/2)
    · obtain ⟨x,hx⟩ := hx
      refine ⟨x,?_⟩
      intro y hy
      rw [←g.toMetricSpace_ball] at hx hy ⊢
      change dist (f y) (f x)<r
      change dist (f x) q.val<r/2 at hx
      change dist (f y) q.val<r/2 at hy
      have ht := dist_triangle (f y) q.val (f x)
      rw [dist_comm q.val (f x)] at ht
      exact lt_of_le_of_lt ht (by linarith)
    · exact ⟨Classical.arbitrary X,fun y hy => (hx ⟨y,hy⟩).elim⟩
  choose center hcenter using akf
  have hmeas (x:X) (s:ℝ) : MeasurableSet (f ⁻¹' g.ball (f x) s) := by
    rw [←g.toMetricSpace_ball]
    exact Metric.isOpen_ball.measurableSet.preimage hf
  have asK : (univ:Set X) ⊆ ⋃ q∈(Finset.univ:Finset S), f ⁻¹' g.ball (f (center q)) r := by
    intro x _
    obtain ⟨q,hq,hx⟩ := mem_iUnion₂.mp (hcover (lU x))
    exact mem_iUnion₂.mpr ⟨⟨q,hq⟩,Finset.mem_univ _,hcenter ⟨q,hq⟩ x hx⟩
  have hs := Poincare.apI.nNt
    (μ := μ) (R := R) (K := K) (E := univ) (W := univ) MeasurableSet.univ
    (Finset.univ:Finset S)
    (fun q => f ⁻¹' g.ball (f (center q)) r)
    (fun q => f ⁻¹' g.ball (f (center q)) (2*r))
    (fun q _ => hmeas _ _) hRn hKn hRi.integrableOn
    (fun _ _ => hRi.integrableOn) hKi.integrableOn asK
    (fun _ _ => subset_univ _) hB (fun q _ => hbound (center q))
  simp only [Measure.restrict_univ,Finset.card_univ,Fintype.card_coe] at hs
  refine hs.trans ?_
  apply mul_le_mul_of_nonneg_right _ (add_nonneg zero_le_one (integral_nonneg hKn))
  apply mul_le_mul_of_nonneg_right _ hB
  have hcard' : S.card ≤ ⌈akE n 1 6 / akE n 1 (r/4)⌉₊ := by
    simpa only [show (3:ℝ)*2=6 by norm_num,show r/2/2=r/4 by ring] using hcard
  exact_mod_cast hcard'
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qf M] [Qi M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qs M] {g : RiemannianMetric n M}
theorem stj
    (D : aO g) (p : M) (hn : 1 ≤ n)
    (hcomplete : mC g)
    (hsec : ∀ x (v w : Qb (𝓡 n) x), -1 ≤ D.oH x v w)
    {r : ℝ} (hr : 0 < r) :
    (∫ x in g.ball p r, max 0 (D.aF x) ∂g.e6) ≤
      (∫ x in g.ball p r, D.aF x ∂g.e6) +
        (n : ℝ) ^ 2 * RiemannianMetric.akE n 1 r := by
  have hiR := g.cx5 hcomplete D.ayr p r
  have hiP := g.cx5 hcomplete
    ((continuous_const (y := (0 : ℝ))).sup D.ayr) p r
  have hiC := g.cx5 hcomplete
    (continuous_const (y := (n : ℝ) ^ 2)) p r
  have hs : ∀ x : M, max 0 (D.aF x) ≤ D.aF x + (n : ℝ) ^ 2 := by
    intro x
    apply max_le
    · have hb := D.g6o x 1 (hsec x)
      nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    · exact le_add_of_nonneg_right (sq_nonneg _)
  have hb := integral_mono hiP (hiR.add hiC) hs
  dsimp only [Pi.add_apply] at hb
  rw [integral_add hiR hiC, integral_const] at hb
  simp only [smul_eq_mul, measureReal_restrict_apply_univ] at hb
  have hv := g.gkG
    p hn hcomplete D hsec hr
  nlinarith only [hb, mul_le_mul_of_nonneg_left hv (sq_nonneg (n : ℝ))]
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
theorem suG
    {n : ℕ} {M : Type*} [Qc M]
    [Qf M] [Qi M] [T3Space M] [Qs M]
    [Qd (Qa ℝ (Fin (n + 1))) M]
    [Qe (𝓡 (n + 1)) ∞ M]
    {g : RiemannianMetric (n + 1) M}
    (D : aO g) (hc : mC g)
    (hsec : ∀ x (v w : Qb (𝓡 (n + 1)) x),
      -1 ≤ D.oH x v w)
    {f : M → ℝ} (hf : Qo (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    {I : Set ℝ} (hI : IsOpen I) (kZ : IsProperMap (I.restrictPreimage f))
    {l L H a d b R : ℝ} (hl : 0 < l) (hL : 0 ≤ L) (hH : 0 ≤ H)
    (had : a < d) (hdb : d ≤ b) (abC : Icc a b ⊆ I)
    (hR : 0 < R) (p : M)
    (oM : ∀ x : M, f x ∈ I →
      l ≤ g.cV x (g.gradient f x) ∧
        g.cV x (g.gradient f x) ≤ L)
    (agQ : ∀ x : M, f x ∈ I → ∀ v : Qb (𝓡 (n + 1)) x,
      D.k8 f x v v ≤ H * g.inner x v v)
    (hball : f ⁻¹' Icc a b ⊆ g.ball p R) :
    ∀ t ∈ Icc d b, g.aTd hf t ≤
      L * RiemannianMetric.akE (n + 1) 1 R / (d - a) *
        Real.exp (((n : ℝ) * H / l ^ 2) * (b - a)) := by
  have hreg (x : M) (hx : f x ∈ I) :
      mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0 :=
    (g.b8S f x).mp (hl.trans_le (oM x hx).1)
  have hcont := (D.fCQ hf hI kZ hreg).1.continuousOn
  have hd (t : ℝ) (ht : t ∈ I) := D.suH
    hf hI kZ hl hH (fun x hx => (oM x hx).1) agQ ht
  have al5 := g.suI hf D hc hsec
    kZ hreg (had.le.trans hdb) abC hL hR p
    (fun x hx => (oM x (abC hx)).2) hball
  have h := Poincare.ODE.suJ had hdb
    (hcont.mono abC) (fun t _ => g.jeR hf t)
    (fun t ht => (hd t (abC (Ioo_subset_Icc_self ht))).1)
    (fun t ht => (hd t (abC (Ioo_subset_Icc_self ht))).2) al5
  have hK : 0 ≤ (n : ℝ) * H / l ^ 2 := by positivity
  simpa only [max_eq_left hK] using h
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
theorem nOA
    {n : ℕ} {M X : Type*} [Qc M]
    [Qf M] [Qi M] [T3Space M] [Qs M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [Qc X]
    (g : RiemannianMetric n M) (p : M) (hn : 1 ≤ n)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hcomplete : mC g) (D : aO g)
    (hsec : ∀ x (v w : Qb (𝓡 n) x), -1 ≤ D.oH x v w)
    (f : X → M) (hf : ∀ x, f x ∈ g.ball p 1)
    (hlocal : ∀ x y : X, (g.edist (f x) (f y)).toReal < 2 * r →
      x ∈ connectedComponent y) :
    Finite (ConnectedComponents X) ∧
      Nat.card (ConnectedComponents X) ≤
        ⌈akE n 1 3 / akE n 1 (r / 2)⌉₊ := by
  classical
  let : Qv M := g.toMetricSpace
  obtain ⟨S, _, _, hcard, hcover⟩ :=
    g.kGW p hn hr hr1 hcomplete D hsec
  have asK (x : X) : ∃ i : S, dist (f x) i.val < r := by
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp (hcover (hf x))
    refine ⟨⟨q, hq⟩, ?_⟩
    rw [← g.toMetricSpace_ball] at hxq
    exact hxq
  obtain ⟨hfinite, hbound⟩ := Poincare.Topology.sxT f
    (fun q : S => q.val) asK hlocal
  refine ⟨hfinite, hbound.trans ?_⟩
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hcard
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
theorem nOB
    {n : ℕ} {M X : Type*} [Qc M]
    [Qf M] [Qi M] [T3Space M] [Qs M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [PseudoMetricSpace X] [Qs X]
    (g : RiemannianMetric n M) (p : M) (hn : 1 ≤ n)
    {r d : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hd : 0 ≤ d)
    (hcomplete : mC g) (D : aO g)
    (hsec : ∀ x (v w : Qb (𝓡 n) x), -1 ≤ D.oH x v w)
    (f : X → M) (hf : ∀ x, f x ∈ g.ball p 1)
    (hlocal : ∀ x y : X, (g.edist (f x) (f y)).toReal < 2 * r → dist x y ≤ d)
    (x y : X) :
    dist x y ≤ (⌈akE n 1 3 / akE n 1 (r / 2)⌉₊ : ℝ) * d := by
  classical
  let : Qv M := g.toMetricSpace
  obtain ⟨S, _, _, hcard, hcover⟩ :=
    g.kGW p hn hr hr1 hcomplete D hsec
  have asK (z : X) : ∃ i : S, dist (f z) i.val < r := by
    obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.mp (hcover (hf z))
    refine ⟨⟨q, hq⟩, ?_⟩
    rw [← g.toMetricSpace_ball] at hzq
    exact hzq
  have hbound := Poincare.Topology.sxZ f
    (fun q : S => q.val) hd asK hlocal x y
  apply hbound.trans
  apply mul_le_mul_of_nonneg_right _ hd
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
    (show (S.card : ℝ) ≤ ⌈akE n 1 3 / akE n 1 (r / 2)⌉₊ by
      exact_mod_cast hcard)
end PoincareMT.RiemannianMetric
end
section
open Set Function TopologicalSpace MeasureTheory
open Poincare.Geometry.Manifold.aEk Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
private theorem PoincareMT.RiemannianMetric.sxB
    {n m k : ℕ} (hdim : n = m + k) {M : Type*} [TopologicalSpace M] [T3Space M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M]
    (g : PoincareMT.RiemannianMetric n M)
    (D : PoincareMT.aO g) (hc : PoincareMT.mC g)
    (hsec : ∀ x (v w : TangentSpace (𝓡 n) x), -1 ≤ D.oH x v w)
    (f : Fin k → M → ℝ)
    (w : ∀ x : M, Fin k → TangentSpace (𝓡 n) x)
    (hf : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i))
    (U : Opens M) {δ H η r : ℝ} (hδ : 0 ≤ δ)
    (cQ : δ ≤ 1 / (8 * ((k : ℝ) + 1))) (bRP : 0 ≤ H)
    (hunit : ∀ x ∈ U, ∀ i, g.cV x (g.gradient (f i) x) ≤ 1 ∧
      g.cV x (w x i) ≤ 1)
    (atY : ∀ x ∈ U, ∀ i,
      g.inner x (g.gradient (f i) x) (w x i) ≤ -1 + 2 * δ)
    (mD : ∀ x ∈ U, ∀ i j, i ≠ j →
      |g.inner x (g.gradient (f i) x) (g.gradient (f j) x)| ≤ δ)
    (aJw : ∀ x ∈ U, ∀ i j, i ≠ j →
      g.inner x (g.gradient (f i) x) (g.gradient (f j) x) ≤ 0)
    (hH : ∀ x ∈ U, ∀ i v, D.k8 (f i) x v v ≤ (H / r) * g.inner x v v)
    (p : M) (hr : 0 < r) (hr1 : r ≤ 1) (hη : 0 < η) :
    let F := fun y i => f i y
    let hF : ContMDiff (𝓡 n) 𝓘(ℝ, Fin k → ℝ) ∞ F :=
      contMDiff_pi_space.mpr hf
    ∃ hreg : ∀ x ∈ U, Surjective
        (mfderiv (𝓡 n) 𝓘(ℝ, Fin k → ℝ) F x),
      ∀ c : Fin k → ℝ,
        (∀ x ∈ U, F x = c → g.edist p x < ENNReal.ofReal (2 * r)) →
        (∀ x ∈ U, F x = c → ∀ y,
          g.edist x y ≤ ENNReal.ofReal (η * r) → y ∈ U) →
        letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = m + k) :=
          ⟨by rw [finrank_euclideanSpace_fin, hdim]⟩
        letI := ajb (m := m) hF U hreg c
        letI := akU (m := m) hF U hreg c
        let gL := PoincareMT.RiemannianMetric.Induced.aOU g
          (abe F U c) (aF1 (m := m) hF U hreg c)
          (bRL (m := m) hF U hreg c)
        IsCompact (Set.univ : Set (afj F U c)) ∧
          (PoincareMT.RiemannianMetric.e6 gL).real Set.univ ≤
            PoincareMT.RiemannianMetric.eHo m k H η * r ^ m := by
  subst n
  exact g.nOd D hc hsec
    f w hf U hδ cQ bRP hunit atY mD aJw hH p hr hr1 hη
private theorem sxC
    {d : ℕ} {M : Type*} [Qc M] [T3Space M]
    [Qf M] [Qi M]
    [Qd (Qa ℝ (Fin (d + 1))) M] [Qe (𝓡 (d + 1)) ∞ M]
    (g : PoincareMT.RiemannianMetric (d + 1) M) {φ : M → ℝ}
    (hφ : Qo (𝓡 (d + 1)) 𝓘(ℝ, ℝ) ∞ φ)
    (hreg : ∀ x, mfderiv (𝓡 (d + 1)) 𝓘(ℝ, ℝ) φ x ≠ 0) (t : ℝ) :
    g.aTd hφ t =
      (g.awL hφ ⊤ (fun x _ => hreg x) t).real univ := by
  have htop : g.ahS hφ = ⊤ := by
    apply top_le_iff.mp
    intro x _
    exact (g.cx4 hφ x).mpr (hreg x)
  unfold PoincareMT.RiemannianMetric.aTd
  have hcongr (U V : Opens M)
      (hU : ∀ x ∈ U, mfderiv (𝓡 (d + 1)) 𝓘(ℝ, ℝ) φ x ≠ 0)
      (hV : ∀ x ∈ V, mfderiv (𝓡 (d + 1)) 𝓘(ℝ, ℝ) φ x ≠ 0)
      (he : U = V) :
      (g.awL hφ U hU t).real univ =
        (g.awL hφ V hV t).real univ := by
    cases he
    rfl
  exact hcongr _ _ _ _ htop
theorem PoincareMT.RiemannianMetric.sxD
    {d k : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin ((d + 1) + k))) M]
    [IsManifold (𝓡 ((d + 1) + k)) ∞ M]
    (g : PoincareMT.RiemannianMetric ((d + 1) + k) M)
    (D : PoincareMT.aO g) (hc : PoincareMT.mC g)
    (hsec : ∀ x (v w : TangentSpace (𝓡 ((d + 1) + k)) x),
      -1 ≤ D.oH x v w)
    (f : Fin (k + 1) → M → ℝ)
    (w : ∀ x : M, Fin (k + 1) → TangentSpace (𝓡 ((d + 1) + k)) x)
    (hf : ∀ i, ContMDiff (𝓡 ((d + 1) + k)) 𝓘(ℝ, ℝ) ∞ (f i))
    (U : Opens M) {δ H η r : ℝ} (hδ : 0 ≤ δ)
    (cQ : δ ≤ 1 / (8 * ((k : ℝ) + 2))) (bRP : 0 ≤ H)
    (hunit : ∀ x ∈ U, ∀ i, g.cV x (g.gradient (f i) x) ≤ 1 ∧
      g.cV x (w x i) ≤ 1)
    (atY : ∀ x ∈ U, ∀ i,
      g.inner x (g.gradient (f i) x) (w x i) ≤ -1 + 2 * δ)
    (mD : ∀ x ∈ U, ∀ i j, i ≠ j →
      |g.inner x (g.gradient (f i) x) (g.gradient (f j) x)| ≤ δ)
    (aJw : ∀ x ∈ U, ∀ i j, i ≠ j →
      g.inner x (g.gradient (f i) x) (g.gradient (f j) x) ≤ 0)
    (hH : ∀ x ∈ U, ∀ i v, D.k8 (f i) x v v ≤ (H / r) * g.inner x v v)
    (p : M) (hr : 0 < r) (hr1 : r ≤ 1) (hη : 0 < η) :
    let P := fun y (i : Fin k) => f i.castSucc y
    let hP : ContMDiff (𝓡 ((d + 1) + k)) 𝓘(ℝ, Fin k → ℝ) ∞ P :=
      contMDiff_pi_space.mpr (fun i => hf i.castSucc)
    ∃ hprefix : ∀ x ∈ U, Surjective
        (mfderiv (𝓡 ((d + 1) + k)) 𝓘(ℝ, Fin k → ℝ) P x),
      ∀ c : Fin k → ℝ,
        letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((d + 1) + k))) =
          (d + 1) + k) := ⟨finrank_euclideanSpace_fin⟩
        letI := ajb (m := d + 1) hP U hprefix c
        letI := akU (m := d + 1) hP U hprefix c
        let gP := g.aoz hP U hprefix c
        let φP := f (Fin.last k) ∘ abe P U c
        ∃ hφP : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ, ℝ) ∞ φP,
          (∀ x : afj P U c,
            (1 / 2 ≤ gP.cV x (gP.gradient φP x) ∧
              gP.cV x (gP.gradient φP x) ≤ 1) ∧
            ∀ v : TangentSpace (𝓡 (d + 1)) x,
              gP.abj.k8 φP x v v ≤ (2 * H / r) * gP.inner x v v) ∧
          ∀ t : ℝ,
            (∀ x ∈ U, P x = c → f (Fin.last k) x = t →
              g.edist p x < ENNReal.ofReal (2 * r)) →
            (∀ x ∈ U, P x = c → f (Fin.last k) x = t → ∀ y,
              g.edist x y ≤ ENNReal.ofReal (η * r) → y ∈ U) →
            gP.aTd hφP t ≤
              PoincareMT.RiemannianMetric.eHo d (k + 1) H η * r ^ d := by
  classical
  let P := fun y (i : Fin k) => f i.castSucc y
  let hP : ContMDiff (𝓡 ((d + 1) + k)) 𝓘(ℝ, Fin k → ℝ) ∞ P :=
    contMDiff_pi_space.mpr (fun i => hf i.castSucc)
  have aEn : δ ≤ 1 / (8 * ((k : ℝ) + 1)) := cQ.trans
    (one_div_le_one_div_of_le (by positivity) (by linarith))
  obtain ⟨_, hprefix, hbounds⟩ := g.nOq D f w hf U
    hδ aEn (div_nonneg bRP hr.le) hunit atY mD aJw hH
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin ((d + 1) + k))) =
    (d + 1) + k) := ⟨finrank_euclideanSpace_fin⟩
  let (c : Fin k → ℝ) := ajb (m := d + 1) hP U hprefix c
  let (c : Fin k → ℝ) := akU (m := d + 1) hP U hprefix c
  have hlast : ∀ c : Fin k → ℝ, ∀ x : afj P U c,
      mfderiv (𝓡 (d + 1)) 𝓘(ℝ, ℝ)
        (f (Fin.last k) ∘ abe P U c) x ≠ 0 := by
    intro c x hx
    let gP := g.aoz hP U hprefix c
    have hz := (gP.dw2 _ x).mpr hx
    have hb := ((hbounds c).2 x).1.1
    rw [hz] at hb
    simp only [PoincareMT.RiemannianMetric.cV, map_zero, Real.sqrt_zero] at hb
    norm_num at hb
  obtain ⟨kL, hvol⟩ := g.nN1 f hf U hprefix hlast
  obtain ⟨b4q, aeW⟩ := g.sxB
    (m := d) (k := k + 1) (by omega) D hc hsec f w hf U
    hδ (by simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using cQ)
    bRP hunit atY mD aJw hH p hr hr1 hη
  refine ⟨hprefix, ?_⟩
  intro c
  let gP := g.aoz hP U hprefix c
  let φP := f (Fin.last k) ∘ abe P U c
  let hφP := (hf (Fin.last k)).comp
    (aF1 (m := d + 1) hP U hprefix c)
  refine ⟨hφP, ?_, ?_⟩
  · intro x
    refine ⟨((hbounds c).2 x).1, ?_⟩
    intro v
    simpa only [mul_div_assoc] using ((hbounds c).2 x).2 v
  · intro t hbounded adr
    let djJ : Fin (k + 1) → ℝ := Fin.lastCases t c
    have dxf : (fun i : Fin k => djJ i.castSucc) = c := by
      funext i
      simp [djJ]
    have cyj : djJ (Fin.last k) = t := by simp [djJ]
    have dMe (x : M) (hx : (fun i => f i x) = djJ) : P x = c := by
      funext i
      simpa only [P, djJ, Fin.lastCases_castSucc] using congrFun hx i.castSucc
    have bRR (x : M) (hx : (fun i => f i x) = djJ) : f (Fin.last k) x = t := by
      simpa only [cyj] using congrFun hx (Fin.last k)
    have hb := (aeW djJ
      (fun x hx he => hbounded x hx (dMe x he) (bRR x he))
      (fun x hx he => adr x hx (dMe x he) (bRR x he))).2
    obtain ⟨oW, kHF⟩ := hvol djJ
    have he := kHF univ
    simp only [Set.mem_univ, Set.ofPred_true] at he
    have sxE := sxC
      (g.aoz hP U hprefix (fun i => djJ i.castSucc))
      ((hf (Fin.last k)).comp
        (aF1 (m := d + 1) hP U hprefix (fun i => djJ i.castSucc)))
      oW (djJ (Fin.last k))
    have hfinal := (sxE.trans he).trans_le hb
    let area (c' : Fin k → ℝ) (t' : ℝ) : ℝ :=
      (g.aoz hP U hprefix c').aTd
        ((hf (Fin.last k)).comp
          (aF1 (m := d + 1) hP U hprefix c')) t'
    change area (fun i => djJ i.castSucc) (djJ (Fin.last k)) ≤ _ at hfinal
    rw [dxf, cyj] at hfinal
    exact hfinal
end
section
noncomputable section
open Set Filter ComplexConjugate
open scoped Topology ContDiff
namespace PoincareMT.agK
private theorem ulE (L : ℂ →L[ℝ] ℂ) (h : IsConformalMap L) :
    L Complex.I = Complex.I * L 1 ∨ L Complex.I = -Complex.I * L 1 := by
  rcases h.is_complex_or_conj_linear with ⟨K, hK⟩ | ⟨K, hK⟩
  · left
    rw [← hK]
    simpa only [ContinuousLinearMap.coe_restrictScalars', smul_eq_mul, mul_one]
      using K.map_smul Complex.I (1 : ℂ)
  · right
    have h1 : K 1 = L 1 := by
      simpa using congrArg (fun T : ℂ →L[ℝ] ℂ => T 1) hK
    have hi : K Complex.I = -L Complex.I := by
      simpa using congrArg (fun T : ℂ →L[ℝ] ℂ => T Complex.I) hK
    have hm : K Complex.I = Complex.I * K 1 := by
      simpa only [smul_eq_mul, mul_one] using K.map_smul Complex.I (1 : ℂ)
    rw [h1, hi] at hm
    linear_combination -hm
private theorem ulF {f : ℂ → ℂ} {S : Set ℂ}
    (hS : IsOpen S) (hSc : IsPreconnected S) (hf : Qt ℝ ∞ f S)
    (hc : ∀ z ∈ S, IsConformalMap (fderiv ℝ f z)) :
    (∀ z ∈ S, DifferentiableAt ℂ f z) ∨
      (∀ z ∈ S, DifferentiableAt ℂ (conj ∘ f) z) := by
  let L := fderiv ℝ f
  let sigma : ℂ → ℝ := fun z => (L z Complex.I / L z 1).im
  have hn (z : ℂ) (hz : z ∈ S) : L z 1 ≠ 0 := by
    simpa only [map_zero] using (hc z hz).injective.ne (one_ne_zero : (1 : ℂ) ≠ 0)
  have hd (z : ℂ) (hz : z ∈ S) : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)
  have hLc : ContinuousOn L S := hf.continuousOn_fderiv_of_isOpen hS (by simp)
  have hsig : Qr sigma S := Complex.continuous_im.comp_continuousOn
    ((hLc.clm_apply continuousOn_const).div (hLc.clm_apply continuousOn_const) hn)
  have kH (z : ℂ) (hz : z ∈ S) :
      (sigma z = 1 ∧ L z Complex.I = Complex.I * L z 1) ∨
        (sigma z = -1 ∧ L z Complex.I = -Complex.I * L z 1) := by
    rcases ulE (L z) (hc z hz) with hh | hh
    · exact Or.inl ⟨by dsimp [sigma]; rw [hh, mul_div_cancel_right₀ _ (hn z hz)]; rfl, hh⟩
    · exact Or.inr ⟨by dsimp [sigma]; rw [hh, mul_div_cancel_right₀ _ (hn z hz)]; rfl, hh⟩
  have hsne (z : ℂ) (hz : z ∈ S) : sigma z ≠ 0 := by
    rcases kH z hz with hh | hh <;> rw [hh.1] <;> norm_num
  rcases hSc.mapsTo_Ioi_or_Iio hsig hsne with hpos | hneg
  · left
    intro z hz
    have he : L z Complex.I = Complex.I * L z 1 := by
      rcases kH z hz with hh | hh
      · exact hh.2
      · have h := hpos hz
        rw [mem_Ioi, hh.1] at h
        norm_num at h
    exact differentiableAt_complex_iff_differentiableAt_real.mpr
      ⟨hd z hz, by simpa only [smul_eq_mul] using he⟩
  · right
    intro z hz
    have he : L z Complex.I = -Complex.I * L z 1 := by
      rcases kH z hz with hh | hh
      · have h := hneg hz
        rw [mem_Iio, hh.1] at h
        norm_num at h
      · exact hh.2
    have hder := Complex.conjCLE.hasFDerivAt.comp z (hd z hz).hasFDerivAt
    apply differentiableAt_complex_iff_differentiableAt_real.mpr
    refine ⟨hder.differentiableAt, ?_⟩
    change fderiv ℝ (Complex.conjCLE ∘ f) z Complex.I =
      Complex.I • fderiv ℝ (Complex.conjCLE ∘ f) z 1
    rw [hder.fderiv]
    change conj (L z Complex.I) = Complex.I * conj (L z 1)
    rw [he]
    simp
private theorem ulG (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball c r \ {c}) := by
  let e := OpenPartialHomeomorph.univBall c r
  have he : Function.Injective e := (e.isOpenEmbedding (by simp [e])).injective
  have himg : e '' ({0}ᶜ : Set ℂ) = Metric.ball c r \ {c} := by
    rw [compl_eq_univ_sdiff, image_sdiff he]
    have hu : e '' univ = Metric.ball c r := by
      simpa [e, OpenPartialHomeomorph.univBall_target c hr] using e.image_source_eq_target
    rw [hu, image_singleton]
    simp [e]
  rw [← himg]
  apply (isPathConnected_compl_singleton_of_one_lt_rank
    (by rw [← Module.finrank_eq_rank]; norm_num) (0 : ℂ)).isConnected.isPreconnected.image
  exact (OpenPartialHomeomorph.continuous_univBall c r).continuousOn
theorem oxj {f : ℂ → ℂ} {c : ℂ}
    (hc : Qz f c)
    (hf : ∀ᶠ z in 𝓝[≠] c, Ql ℝ ∞ f z ∧ IsConformalMap (fderiv ℝ f z)) :
    AnalyticAt ℂ f c ∨ AnalyticAt ℂ (conj ∘ f) c := by
  obtain ⟨r, hr, hball⟩ := (nhdsWithin_hasBasis Metric.nhds_basis_ball _).mem_iff.mp hf
  have hS : IsOpen (Metric.ball c r \ {c}) := Metric.isOpen_ball.sdiff isClosed_singleton
  have hs : Qt ℝ ∞ f (Metric.ball c r \ {c}) :=
    fun z hz => (hball hz).1.contDiffWithinAt
  have hmem : Metric.ball c r \ {c} ∈ 𝓝[≠] c :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds c hr)) self_mem_nhdsWithin
  rcases ulF hS (ulG c hr)
      hs (fun z hz => (hball hz).2) with h | h
  · exact Or.inl (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (Filter.Eventually.mono hmem h) hc)
  · exact Or.inr (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (Filter.Eventually.mono hmem h)
      (Complex.continuous_conj.continuousAt.comp hc))
theorem uiN {f : ℂ → ℂ} {c : ℂ}
    (hc : Qz f c)
    (hf : ∀ᶠ z in 𝓝[≠] c, Ql ℝ ∞ f z ∧ IsConformalMap (fderiv ℝ f z)) :
    𝓝 (f c) ≤ map f (𝓝 c) := by
  have hnot : ¬ ∀ᶠ z in 𝓝 c, f z = f c := by
    intro heq
    have hzero : ∀ᶠ z in 𝓝 c, fderiv ℝ f z = 0 := by
      filter_upwards [heq.eventually_nhds] with z hz
      have hz' : f =ᶠ[𝓝 z] fun _ => f c := hz
      exact hz'.fderiv_eq.trans (by simp)
    obtain ⟨z, hz, abP⟩ := ((hzero.filter_mono nhdsWithin_le_nhds).and hf).exists
    have hinj := abP.2.injective
    rw [hz] at hinj
    have h01 : (0 : ℂ) = 1 := hinj rfl
    exact zero_ne_one h01
  rcases oxj hc hf with ha | ha
  · exact ha.eventually_constant_or_nhds_le_map_nhds.resolve_left hnot
  · have k8v : ¬ ∀ᶠ z in 𝓝 c, conj (f z) = conj (f c) := by
      intro heq
      exact hnot (heq.mono fun z hz => Complex.conjCLE.injective hz)
    have hopen := ha.eventually_constant_or_nhds_le_map_nhds.resolve_left k8v
    have hmap := Filter.map_mono (m := conj) hopen
    have hnhds : map conj (𝓝 (conj (f c))) = 𝓝 (f c) := by
      have h := Complex.conjCLE.toHomeomorph.map_nhds_eq (conj (f c))
      change map conj (𝓝 (conj (f c))) = 𝓝 (conj (conj (f c))) at h
      simpa only [Complex.conj_conj] using h
    change map conj (𝓝 (conj (f c))) ≤ _ at hmap
    rw [hnhds] at hmap
    simpa only [map_map, Function.comp_def, Complex.conj_conj] using hmap
theorem uiO {f : ℂ → ℂ} {c : ℂ}
    (hc : Qz f c)
    (hf : ∀ᶠ z in 𝓝[≠] c, Ql ℝ ∞ f z ∧ IsConformalMap (fderiv ℝ f z)) :
    ∀ᶠ z in 𝓝[≠] c, f z ≠ f c := by
  have hnot : ¬ ∀ᶠ z in 𝓝 c, f z = f c := by
    intro heq
    have hzero : ∀ᶠ z in 𝓝 c, fderiv ℝ f z = 0 := by
      filter_upwards [heq.eventually_nhds] with z hz
      have hz' : f =ᶠ[𝓝 z] fun _ => f c := hz
      exact hz'.fderiv_eq.trans (by simp)
    obtain ⟨z, hz, abP⟩ := ((hzero.filter_mono nhdsWithin_le_nhds).and hf).exists
    have hinj := abP.2.injective
    rw [hz] at hinj
    have h01 : (0 : ℂ) = 1 := hinj rfl
    exact zero_ne_one h01
  rcases oxj hc hf with ha | ha
  · exact (ha.eventually_eq_or_eventually_ne analyticAt_const).resolve_left hnot
  · have k8v : ¬ ∀ᶠ z in 𝓝 c, conj (f z) = conj (f c) := by
      intro heq
      exact hnot (heq.mono fun z hz => Complex.conjCLE.injective hz)
    have hi := (ha.eventually_eq_or_eventually_ne analyticAt_const).resolve_left k8v
    exact hi.mono fun z hz heq => hz (congrArg conj heq)
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT.agK
open aO.Dirichlet
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem ujE (w : aeI D aaP) (c : ℝ) :
    ¬ (cfP D aaP bcb
      bqx bs5 w : Plane → ℝ)
        =ᵐ[g.e6.restrict aaP] (fun _ => c) := by
  intro hconst
  let q := bcb
  let hq := bqx
  let hqc := bs5
  have hwq : (toL2 D aaP w : Plane → ℝ)
      =ᵐ[g.e6.restrict aaP] (fun x => c - q x) := by
    filter_upwards [hconst, ae_restrict_of_ae (Lp.coeFn_add
      ((hq.continuous.memLp_of_hasCompactSupport hqc).toLp q)
      (toL2 D aaP w)),
      ae_restrict_of_ae ((hq.continuous.memLp_of_hasCompactSupport hqc).coeFn_toLp)]
      with x hx h7m hxq
    change ((((hq.continuous.memLp_of_hasCompactSupport hqc).toLp q) +
      toL2 D aaP w : Lp ℝ 2 g.e6) : Plane → ℝ) x = c at hx
    rw [h7m, Pi.add_apply, hxq] at hx
    linarith
  let a0 : Plane := EuclideanSpace.single (0 : Fin 2) 1
  let a1 : Plane := EuclideanSpace.single (0 : Fin 2) 2
  have ha0 : ‖a0‖ = 1 := by simp [a0]
  have ha1 : ‖a1‖ = 2 := by norm_num [a1]
  have h0 := owy D w (contMDiff_const.sub hq) hwq
    (Or.inl ha0)
  have h1 := owy D w (contMDiff_const.sub hq) hwq
    (Or.inr ha1)
  change c - bcb a0 = 0 at h0
  change c - bcb a1 = 0 at h1
  rw [owz ha0] at h0
  rw [owA ha1] at h1
  linarith
end PoincareMT.agK
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology NNReal
namespace PoincareMT.adL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space dVF
private theorem p5u {a b : ENNReal}
    (h : ∀ D : ℝ, 1 < D → a ≤ ENNReal.ofReal (D ^ 2) * b) : a ≤ b := by
  have hlim : Tendsto (fun D : ℝ ↦ ENNReal.ofReal (D ^ 2))
      (𝓝[>] (1 : ℝ)) (𝓝 (1 : ENNReal)) := by
    have hc : Continuous (fun D : ℝ ↦ ENNReal.ofReal (D ^ 2)) :=
      ENNReal.continuous_ofReal.comp (continuous_id.pow 2)
    simpa only [one_pow, ENNReal.ofReal_one] using (hc.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
  have hmul := ENNReal.Tendsto.mul_const hlim (b := b) (Or.inl one_ne_zero)
  rw [one_mul] at hmul
  apply ge_of_tendsto hmul
  filter_upwards [self_mem_nhdsWithin] with D hD
  exact h D hD
theorem yEl
    {n : ℕ} (C : d5.{0} n) {a b c d : ℝ}
    (F : ℕ → anZ n a b C) (H : ℕ → anZ n c d C)
    (G : adL ⟨fun _ ↦ C, F⟩)
    (L : adL ⟨fun _ ↦ C, H⟩)
    (aBC : a < 0 ∧ 0 < b) (aET : c < 0 ∧ 0 < d)
    (azO : G.f9.aio (G.m4.w9 0))
    (aHw : L.f9.aio (L.m4.w9 0))
    (hsource : ∀ k r, (F (G.subsequence k)).awj 0 r =
      (H (L.subsequence k)).awj 0 r)
    (d7 : ∀ k,
      (F (G.subsequence k)).w9 0 = (H (L.subsequence k)).w9 0)
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (f : G.f9.carrier → L.f9.carrier)
    (hconv : ∀ x, Tendsto (fun k ↦ ((L.embedding (σ k)).inverse
      (0, ((G.embedding (σ k)).toFun (0, x)).2)).2) atTop (𝓝 (f x)))
    (x y : G.f9.carrier) :
    (L.m4.w9 0).edist (f x) (f y) = (G.m4.w9 0).edist x y := by
  let := (L.m4.w9 0).toMetricSpace
  let := (G.m4.w9 0).toMetricSpace
  let r := dist G.m4.base x + dist G.m4.base y + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hx : x ∈ G.m4.awj 0 r := by
    change x ∈ (G.m4.w9 0).ball G.m4.base r
    rw [← (G.m4.w9 0).toMetricSpace_ball, Metric.mem_ball, dist_comm]
    dsimp [r]
    linarith [(G.m4.w9 0).edist G.m4.base y |>.toReal_nonneg]
  have hy : y ∈ G.m4.awj 0 r := by
    change y ∈ (G.m4.w9 0).ball G.m4.base r
    rw [← (G.m4.w9 0).toMetricSpace_ball, Metric.mem_ball, dist_comm]
    dsimp [r]
    linarith [(G.m4.w9 0).edist G.m4.base x |>.toReal_nonneg]
  have hlim := (hconv x).edist (hconv y)
  have hb (D : ℝ) (hD : 1 < D) := hσ.tendsto_atTop.eventually
    (yEm C F H G L aBC aET
      azO aHw hsource d7 hr hD)
  apply le_antisymm
  · apply p5u
    intro D hD
    apply le_of_tendsto hlim
    filter_upwards [hb D hD] with k hk
    exact (hk x hx y hy).1
  · apply p5u
    intro D hD
    apply ge_of_tendsto (ENNReal.Tendsto.const_mul hlim (a := ENNReal.ofReal (D ^ 2))
      (Or.inr ENNReal.ofReal_ne_top))
    filter_upwards [hb D hD] with k hk
    exact (hk x hx y hy).2
theorem yEn
    {n : ℕ} (C : d5.{0} n) {a b c d : ℝ}
    (F : ℕ → anZ n a b C) (H : ℕ → anZ n c d C)
    (G : adL ⟨fun _ ↦ C, F⟩)
    (L : adL ⟨fun _ ↦ C, H⟩)
    (aBC : a < 0 ∧ 0 < b) (aET : c < 0 ∧ 0 < d)
    (azO : G.f9.aio (G.m4.w9 0))
    (aHw : L.f9.aio (L.m4.w9 0))
    (hsource : ∀ k r, (F (G.subsequence k)).awj 0 r =
      (H (L.subsequence k)).awj 0 r)
    (d7 : ∀ k,
      (F (G.subsequence k)).w9 0 = (H (L.subsequence k)).w9 0) :
    letI := (L.m4.w9 0).toMetricSpace
    letI := (G.m4.w9 0).toMetricSpace
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ f : G.f9.carrier → L.f9.carrier,
      Isometry f ∧ ∀ K : Set G.f9.carrier, IsCompact K →
        TendstoUniformlyOn (fun k x ↦ ((L.embedding (σ k)).inverse
          (0, ((G.embedding (σ k)).toFun (0, x)).2)).2) f atTop K := by
  let := (L.m4.w9 0).toMetricSpace
  let := (G.m4.w9 0).toMetricSpace
  obtain ⟨σ, hσ, f, _, hconv⟩ := yEo C F H G L
    aBC aET azO aHw hsource d7
  refine ⟨σ, hσ, f, ?_, hconv⟩
  intro x y
  exact yEl C F H G L aBC aET
    azO aHw hsource d7 hσ f
    (fun z ↦ (hconv {z} isCompact_singleton).tendsto_at (mem_singleton z)) x y
end PoincareMT.adL
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology NNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qf M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
  {K : oz n M} {S : afq K}
theorem iCp
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop (univ ×ˢ Ioi (0 : ℝ)))
    (q : G.limit.carrier.carrier)
    {a : Qa ℝ (Fin n)} {r α β : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hαβ : α ≤ β)
    (lC : Metric.closedBall a (2 * r) ⊆
      (chartAt (Qa ℝ (Fin n)) q).target) :
    ∃ D : ℝ≥0, LipschitzOnWith D
      (fun z : Qa ℝ (Fin n) × ℝ =>
        l ((chartAt (Qa ℝ (Fin n)) q).symm z.1, z.2))
      (Metric.closedBall a r ×ˢ Icc α β) := by
  obtain ⟨D, C, hC, hg⟩ := G.eWF
    P q hr hα hαβ lC
  refine ⟨D, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro z hz w hw
  have g6G := hlim.tendsto_at (show
    ((chartAt (Qa ℝ (Fin n)) q).symm z.1, z.2) ∈ univ ×ˢ Ioi (0 : ℝ)
      from ⟨mem_univ _, hα.trans_le hz.2.1⟩)
  have fae := hlim.tendsto_at (show
    ((chartAt (Qa ℝ (Fin n)) q).symm w.1, w.2) ∈ univ ×ˢ Ioi (0 : ℝ)
      from ⟨mem_univ _, hα.trans_le hw.2.1⟩)
  apply le_of_tendsto (g6G.dist fae)
  filter_upwards [hσ.tendsto_atTop.eventually hg] with k hk
  exact hk.1.dist_le_mul z hz w hw
theorem p4J
    (G : ahf S) (P : agf K)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (l : G.limit.carrier.carrier × ℝ → ℝ)
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 (σ k) z.1 z.2) l atTop (univ ×ˢ Ioi (0 : ℝ)))
    (q : G.limit.carrier.carrier) :
    LocallyLipschitzOn ((chartAt (Qa ℝ (Fin n)) q).target ×ˢ Ioi (0 : ℝ))
      (fun z : Qa ℝ (Fin n) × ℝ =>
        l ((chartAt (Qa ℝ (Fin n)) q).symm z.1, z.2)) := by
  intro z hz
  have hzpos : 0 < z.2 := hz.2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (chartAt (Qa ℝ (Fin n)) q).open_target z.1 hz.1
  have lC : Metric.closedBall z.1 (2 * (r / 4)) ⊆
      (chartAt (Qa ℝ (Fin n)) q).target := by
    intro x hx
    apply hball
    change dist x z.1 < r
    have hd : dist x z.1 ≤ 2 * (r / 4) := hx
    linarith
  obtain ⟨D, hD⟩ := G.iCp P hσ l hlim q
    (show 0 < r / 4 by positivity) (show 0 < z.2 / 2 by linarith)
    (show z.2 / 2 ≤ z.2 + 1 by linarith) lC
  refine ⟨D, Metric.closedBall z.1 (r / 4) ×ˢ Icc (z.2 / 2) (z.2 + 1), ?_, hD⟩
  exact mem_nhdsWithin_of_mem_nhds (prod_mem_nhds
    (Metric.closedBall_mem_nhds z.1 (by positivity))
    (Icc_mem_nhds (by linarith) (by linarith)))
theorem yCy
    (G : ahf S) (P : agf K) :
    ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ l : G.limit.carrier.carrier × ℝ → ℝ,
      Qr l (univ ×ˢ Ioi (0 : ℝ)) ∧
      TendstoLocallyUniformlyOn
        (fun k z => (G.eWL σ hσ).aA5 k z.1 z.2)
        l atTop (univ ×ˢ Ioi (0 : ℝ)) ∧
      (∀ A : Set (G.limit.carrier.carrier × ℝ), Qp A → A ⊆ univ ×ˢ Ioi (0 : ℝ) →
        TendstoUniformlyOn
          (fun k z => (G.eWL σ hσ).aA5 k z.1 z.2) l atTop A) ∧
      ∀ q : G.limit.carrier.carrier,
        LocallyLipschitzOn ((chartAt (Qa ℝ (Fin n)) q).target ×ˢ Ioi (0 : ℝ))
          (fun z : Qa ℝ (Fin n) × ℝ =>
            l ((chartAt (Qa ℝ (Fin n)) q).symm z.1, z.2)) := by
  obtain ⟨σ, hσ, l, hl, hlim⟩ := G.yCD P
  refine ⟨σ, hσ, l, hl, hlim, ?_, ?_⟩
  · intro A hA hsub
    exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hA).mp (hlim.mono hsub)
  · exact G.p4J P hσ l hlim
end PoincareMT.ahf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.agf
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qf M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M] {K : oz n M}
theorem yCS
    (P : agf K) (p x y : M) (hxy : x ≠ y)
    {τ B scale : ℝ} (hτ : 0 < τ) (jg : 0 < scale)
    (hx : aat K.flow 0 p x τ ≤ B)
    (hy : aat K.flow 0 p y τ ≤ B) :
    ∃ (u : ℝ → ℝ) (d : ℝ),
      u τ = ((K.flow.metric (-τ)).edist x y).toReal ∧
      (∀ s, ((K.flow.metric (-s)).edist x y).toReal ≤ u s) ∧
      Qq u d τ ∧
      d ≤ 2 * (n : ℝ) * scale + 24 * B / (τ * scale) +
        576 / (τ ^ 2 * scale ^ 3) := by
  let g := K.flow.metric (-τ)
  let c := (g.edist x y).toReal
  have hc : 0 < c := by
    let := g.toMetricSpace
    exact dist_pos.mpr hxy
  obtain ⟨ε, hε, γ, hγ, hγ0, hγ1, hmin⟩ :=
    g.bzJ (K.complete (-τ) (by linarith)) x y
  have aFm : Qg 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ (Ioo (-ε) (1 + ε)) :=
    fun s hs => (Conjugate.Realization.aVh hγ hs).contMDiffWithinAt
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-ε) (1 + ε) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hzero := hsub (show (0 : ℝ) ∈ Icc 0 1 by simp)
  obtain ⟨C, hC⟩ := hγ.bxo (by linarith)
  have hv := (hγ.aQV hzero x (by
    simpa only [hγ0] using mem_extChartAt_source x)).1
  have hC0 : g.cV x (deriv (fun s => extChartAt (𝓡 n) x (γ s)) 0) = C := by
    simpa only [RiemannianMetric.bHH, RiemannianMetric.cV] using
      (hγ.bVJ hzero hγ0 hv).symm.trans (hC 0 hzero)
  have hCc : (C : ℝ) = c := by
    have h := hγ.bxn hε hγ0 hv hmin
    rw [hC0] at h
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ (C : ℝ) from C.2)] using
      congrArg ENNReal.toReal h
  have oM (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      g.cV (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) = c := by
    exact (hC s (hsub hs)).trans hCc
  let u : ℝ → ℝ := fun s => ∫ a in (0 : ℝ)..1,
    (K.flow.metric (-s)).cV (γ a) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ a 1)
  let d : ℝ := ∫ a in (0 : ℝ)..1, (K.flow.connection (-τ)).e4 (γ a)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ a 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ a 1) / c
  have htime : -τ ∈ interior (Iic (0 : ℝ)) := by
    rw [interior_Iic]
    exact neg_neg_of_pos hτ
  have hder := K.flow.lHc zero_le_one isOpen_Ioo hsub
    aFm htime (by
      intro a ha heq
      have hs := oM a ha
      rw [heq, RiemannianMetric.cV, map_zero, Real.sqrt_zero] at hs
      exact hc.ne' hs.symm)
  have hd : Qq u d τ := by
    have h := hder.comp τ (hasDerivAt_neg τ)
    apply h.congr_deriv
    rw [mul_neg_one, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le zero_le_one] at ha
    have hs := oM a ha
    change (K.flow.metric (-τ)).cV _ _ = c at hs
    simp only [hs, neg_div, neg_neg]
  refine ⟨u, d, ?_, ?_, hd, ?_⟩
  · change (∫ a in (0 : ℝ)..1, _) = _
    calc
      _ = ∫ _a in (0 : ℝ)..1, c := intervalIntegral.integral_congr (fun a ha => by
        exact oM a (by simpa only [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ha))
      _ = _ := by simp [c, g]
  · intro s
    have h := (K.flow.metric (-s)).toReal_edist_le_integral_speed zero_le_one
      isOpen_Ioo hsub aFm
    simpa only [hγ0, hγ1] using h
  · have hmin' : g.edist (γ 0) (γ 1) = ENNReal.ofReal (1 * c) := by
      rw [hγ0, hγ1, one_mul]
      exact (ENNReal.ofReal_toReal (g.edist_ne_top x y)).symm
    have h := P.yCT p hτ isOpen_Ioo hsub
      (by simpa only [zero_sub] using hγ) zero_le_one hc
      (by simpa only [zero_sub] using oM)
      (by simpa only [zero_sub] using hmin') jg (by simpa only [hγ0] using hx)
      (by simpa only [hγ1] using hy)
    convert! h using 1
    dsimp only [d]
    congr 1
    ext a
    rw [zero_sub]
theorem yCU
    (P : agf K) (p x y : M)
    {τ B scale : ℝ} (hτ : 0 < τ) (jg : 0 < scale)
    (hx : aat K.flow 0 p x τ ≤ B)
    (hy : aat K.flow 0 p y τ ≤ B) :
    ∃ (u : ℝ → ℝ) (d : ℝ),
      u τ = ((K.flow.metric (-τ)).edist x y).toReal ∧
      (∀ s, ((K.flow.metric (-s)).edist x y).toReal ≤ u s) ∧
      Qq u d τ ∧
      d ≤ 2 * (n : ℝ) * scale + 24 * B / (τ * scale) +
        576 / (τ ^ 2 * scale ^ 3) := by
  by_cases hxy : x = y
  · subst y
    have hB := (P.cTU p x τ hτ).le.trans hx
    refine ⟨fun _ => 0, 0, ?_, ?_, hasDerivAt_const τ 0, by positivity⟩
    · let := (K.flow.metric (-τ)).toMetricSpace
      exact (dist_self x).symm
    · intro s
      let := (K.flow.metric (-s)).toMetricSpace
      exact (dist_self x).le
  · exact P.yCS p x y hxy hτ jg hx hy
end PoincareMT.agf
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qh M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] {g : RiemannianMetric n M}
theorem yHU
    (D : aO g) (hc : mC g) {C : Set M}
    (hconvex : ∀ (γ : ℝ → M) (a b : ℝ), g.og γ (Icc a b) →
      γ a ∈ C → γ b ∈ C → MapsTo γ (Icc a b) C)
    {f : M → ℝ} (hf : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {H A R : ℝ} (hH : 0 ≤ H) (hR : 0 < R)
    (agQ : ∀ y ∈ C, ∀ v : Qb (𝓡 n) y,
      -H * g.inner y v v ≤ D.k8 f y v v)
    {p x : M} (hp : p ∈ C) (hx : x ∈ C)
    (o8 : A ≤ f x - f p) (hdist : (g.edist p x).toReal ≤ R) :
    (A - H * R ^ 2 / 2) / R ≤ g.cV x (D.gradient f x) := by
  obtain ⟨ε, hε, γ, hγ, h0, h1, hmin⟩ :=
    g.bzJ hc p x
  have hI : Icc (0 : ℝ) 1 ⊆ Ioo (-ε) (1 + ε) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have p6p : g.og γ (Icc 0 1) := fun t ht => hγ t (hI ht)
  have hγC : MapsTo γ (Icc 0 1) C := hconvex γ 0 1 p6p (h0.symm ▸ hp) (h1.symm ▸ hx)
  have ht0 := hI (show (0 : ℝ) ∈ Icc 0 1 by simp)
  obtain ⟨speed, oM⟩ := hγ.bxo (by linarith)
  have hv := (hγ.aQV ht0 p (by
    simpa only [h0] using mem_extChartAt_source p)).1
  have bHF :
      g.cV p (deriv (fun s => extChartAt (𝓡 n) p (γ s)) 0) = speed := by
    simpa only [RiemannianMetric.bHH, RiemannianMetric.cV] using
      (hγ.bVJ ht0 h0 hv).symm.trans (oM 0 ht0)
  have yHV : (speed : ℝ) = (g.edist p x).toReal := by
    have h := hγ.bxn hε h0 hv hmin
    rw [bHF] at h
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ (speed : ℝ) from speed.2)] using
      congrArg ENNReal.toReal h
  have hb := D.toh isOpen_univ hf.contMDiffOn
    p6p (fun _ _ => mem_univ _) (μ := -H)
    (fun t ht => (oM t (hI ht)).trans yHV)
    (fun t ht v => agQ (γ t) (hγC ht) v)
  rw [h0, h1] at hb
  have hsq : (g.edist p x).toReal ^ 2 ≤ R ^ 2 :=
    (sq_le_sq₀ ENNReal.toReal_nonneg hR.le).mpr hdist
  have yJ := mul_le_mul_of_nonneg_left hsq hH
  have hnorm := Real.sqrt_nonneg (g.inner x (D.gradient f x) (D.gradient f x))
  have uj := mul_le_mul_of_nonneg_left hdist hnorm
  apply (div_le_iff₀ hR).mpr
  change 0 ≤ g.cV x (D.gradient f x) at hnorm
  change g.cV x (D.gradient f x) * (g.edist p x).toReal ≤
    g.cV x (D.gradient f x) * R at uj
  nlinarith
theorem yHW
    (D : aO g) (hc : mC g) {C : Set M}
    (hC : Qp C)
    (hconvex : ∀ (γ : ℝ → M) (a b : ℝ), g.og γ (Icc a b) →
      γ a ∈ C → γ b ∈ C → MapsTo γ (Icc a b) C)
    {p : M} (hp : p ∈ C) {A : ℝ} (hA : 0 < A) :
    ∃ R : ℝ, 0 < R ∧ (∀ x ∈ C, (g.edist p x).toReal ≤ R) ∧
      ∀ (f : M → ℝ), Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
      ∀ H : ℝ, 0 ≤ H → H * R ^ 2 ≤ A →
      (∀ y ∈ C, ∀ v : Qb (𝓡 n) y,
        -H * g.inner y v v ≤ D.k8 f y v v) →
      ∀ x ∈ C, A ≤ f x - f p → A / (2 * R) ≤ g.cV x (D.gradient f x) := by
  obtain ⟨q, hq, hmax⟩ := hC.exists_isMaxOn ⟨p, hp⟩ (g.aSv p).continuousOn
  let R := max 1 (g.edist p q).toReal
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdist (x : M) (hx : x ∈ C) : (g.edist p x).toReal ≤ R :=
    (hmax hx).trans (le_max_right _ _)
  refine ⟨R, hR, hdist, ?_⟩
  intro f hf H hH yJ agQ x hx o8
  have h := D.yHU hc hconvex hf hH hR
    agQ hp hx o8 (hdist x hx)
  apply le_trans ?_ h
  have he : A / (2 * R) = (A / 2) / R := by ring
  rw [he]
  apply div_le_div_of_nonneg_right _ hR.le
  linarith
end PoincareMT.aO
end
section
open Set Metric
open scoped Topology Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qh M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem yHX
    (g : RiemannianMetric n M) (hc : mC g)
    (f : M → ℝ) (p : M) (hp : f p = 0)
    (hcompact : Qp {x | f x ≤ 1})
    (hconvex : ∀ (γ : ℝ → M) (a b : ℝ), g.og γ (Icc a b) →
      ConvexOn ℝ (Icc a b) (f ∘ γ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, 1 ≤ f x → (g.edist p x).toReal ≤ R * f x := by
  letI := g.toMetricSpace
  obtain ⟨B, hB⟩ := hcompact.bddAbove_image (continuous_const.dist continuous_id).continuousOn
  let R := max B 0 + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_right B 0]
  have hBR : B < R := by dsimp [R]; linarith [le_max_left B 0]
  have hsub (x : M) (hx : f x ≤ 1) : dist p x < R :=
    (hB (mem_image_of_mem (fun y => dist p y) hx)).trans_lt hBR
  refine ⟨R, hR, ?_⟩
  intro x hx
  by_contra! abo
  let L := (g.edist p x).toReal
  have hRL : R < L := (le_mul_of_one_le_right hR.le hx).trans_lt abo
  have hL : 0 < L := hR.trans hRL
  obtain ⟨γ, h0, dqS, hγ, _, hmin⟩ :=
    g.cGa hc p x hL
  change γ L = x at dqS
  have hzero : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have guI : R ∈ Icc 0 L := ⟨hR.le, hRL.le⟩
  have hdist : dist p (γ R) = R := by
    change (g.edist p (γ R)).toReal = R
    rw [← h0, hmin 0 hzero R guI]
    simp only [zero_sub, abs_neg, abs_of_pos hR, ENNReal.toReal_ofReal hR.le]
  have hvalue : 1 < f (γ R) := by
    by_contra! cQ
    have h := hsub (γ R) cQ
    rw [hdist] at h
    exact lt_irrefl _ h
  have p6q := (hconvex γ 0 L hγ).secant_mono_aux1 hzero
    (show L ∈ Icc 0 L from ⟨hL.le, le_rfl⟩) hR hRL
  simp only [Function.comp_apply, h0, dqS, hp, sub_zero, mul_zero, zero_add] at p6q
  have hstrict : L < L * f (γ R) := by nlinarith
  exact (not_lt_of_ge p6q) (abo.trans hstrict)
open Poincare.Riemannian.ayY
theorem yHY
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hsec : D.ahW) (p : M) :
    letI := g.toMetricSpace
    ∃ R : ℝ, 0 < R ∧ ∀ x, 1 ≤ a7u p x →
      (g.edist p x).toReal ≤ R * a7u p x := by
  letI := g.toMetricSpace
  have hdist (x y : M) : dist x y = (g.edist x y).toReal := rfl
  apply g.yHX hc
    (a7u p) p (kI6 p)
  · have heq : {x | a7u p x ≤ 1} = aDP p 1 := by
      ext x
      exact ceu zero_le_one
    rw [heq]
    exact g.fDn D hc hsec hdist p zero_le_one
  · intro γ a b hγ
    exact nQo fun ray acX _ =>
      g.e9q D hc hsec hdist acX hγ
end PoincareMT.RiemannianMetric
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem p6A
    (D : aO g) {f : M → ℝ}
    (hf : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {γ : ℝ → M} {L H : ℝ} (hL : 0 ≤ L)
    (hγ : g.og γ (Icc 0 L))
    (oM : ∀ t ∈ Icc 0 L,
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1)
    (agQ : ∀ t ∈ Icc 0 L, ∀ v : Qb (𝓡 n) (γ t),
      -H * g.inner (γ t) v v ≤ D.k8 f (γ t) v v) :
    mvfderiv (𝓡 n) f (γ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) * L ≤
      f (γ L) - f (γ 0) + H * L ^ 2 / 2 := by
  let F := (fun x => -f x) ∘ γ
  let V := fun t => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1
  let A := fun t => D.k8 (fun x => -f x) (γ t) (V t) (V t)
  have fO (t : ℝ) (ht : t ∈ Icc 0 L) : Qq F (deriv F t) t := by
    exact ((contMDiffAt_iff_contDiffAt.mp
      ((hf.neg.contMDiffAt.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).comp t
        (hγ.contMDiffAt ht))).differentiableAt (by simp)).hasDerivAt
  have kJ (t : ℝ) (ht : t ∈ Icc 0 L) : Qq (deriv F) (A t) t :=
    D.dMC isOpen_univ hf.neg.contMDiffOn
      hγ ht (mem_univ _)
  have hA (t : ℝ) (ht : t ∈ Icc 0 L) : A t ≤ H := by
    have hnn : 0 ≤ g.inner (γ t) (V t) (V t) := by
      by_cases hv : V t = 0
      · simp [hv]
      · exact (g.pos (γ t) (V t) hv).le
    have hsq := congrArg (fun a : ℝ => a ^ 2) (oM t ht)
    change (Real.sqrt (g.inner (γ t) (V t) (V t))) ^ 2 = 1 ^ 2 at hsq
    rw [Real.sq_sqrt hnn, one_pow] at hsq
    have hneg : A t = -D.k8 f (γ t) (V t) (V t) := by
      simpa only [A, neg_one_mul] using D.ceg (-1) f (γ t) (V t) (V t)
    rw [hneg]
    have h := agQ t ht (V t)
    rw [hsq, mul_one] at h
    linarith
  have hbound := Poincare.Analysis.fDs hL
    fO (fun t ht => kJ t ⟨ht.1.le, ht.2.le⟩)
    (fun t ht => hA t ⟨ht.1.le, ht.2.le⟩)
  have hdu : deriv F 0 =
      -mvfderiv (𝓡 n) f (γ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) := by
    have heq := congrArg (fun A => A (1 : ℝ))
      (mfderiv_comp 0 (hf.neg.contMDiffAt.mdifferentiableAt (by simp))
        ((hγ.contMDiffAt ⟨le_rfl, hL⟩).mdifferentiableAt (by simp)))
    rw [mfderiv_eq_fderiv] at heq
    change deriv F 0 = mvfderiv (𝓡 n) (fun x => -f x) (γ 0)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) at heq
    have hE9 : mvfderiv (𝓡 n) (fun x => -f x) (γ 0) =
        -mvfderiv (𝓡 n) f (γ 0) := mvfderiv_neg
    rw [hE9, neg_apply] at heq
    exact heq
  rw [hdu] at hbound
  change -f (γ L) ≤ -f (γ 0) + L *
    (-mvfderiv (𝓡 n) f (γ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1)) + H * L ^ 2 / 2 at hbound
  linarith
theorem p6B
    (D : aO g) (f : M → ℝ) (x : M)
    (v a : Qb (𝓡 n) x) {σ α G l : ℝ}
    (hσ : |σ| = 1) (hα : 0 ≤ α) (hG : 0 ≤ G)
    (aRQ : g.cV x (σ • v - a) ≤ α)
    (oR : g.cV x (D.gradient f x) ≤ G)
    (aRe : mvfderiv (𝓡 n) f x v ≤ -l) :
    l - G * α ≤ |mvfderiv (𝓡 n) f x a| := by
  have hb := (D.b4x f x (σ • v - a)).trans
    (mul_le_mul oR aRQ (Real.sqrt_nonneg _) hG)
  simp only [map_sub, map_smul, smul_eq_mul] at hb
  have aPA : l ≤ |σ * mvfderiv (𝓡 n) f x v| := by
    rw [abs_mul, hσ, one_mul]
    linarith [neg_le_abs (mvfderiv (𝓡 n) f x v)]
  have adp := abs_sub_abs_le_abs_sub
    (σ * mvfderiv (𝓡 n) f x v) (mvfderiv (𝓡 n) f x a)
  linarith
end PoincareMT.aO
end
section
open Set Metric
open scoped Topology Manifold ContDiff ENNReal
namespace Poincare.Riemannian.ayY
variable {M : Type*} [Qv M] [ProperSpace M]
theorem yHZ
    (aDQ : glI M) {p x : M} {c : ℝ}
    (hne : (aDP p c)ᶜ.Nonempty)
    (hx : a7u p x ≤ c) (hpos : 0 < a7u p x) :
    infDist x (aDP p c)ᶜ = c - a7u p x := by
  let f := a7u p x
  have hc : 0 ≤ c := hpos.le.trans hx
  have hxC : x ∈ aDP p c := (ceu hc).mp hx
  have jG : c - f ≤ infDist x (aDP p c)ᶜ := by
    apply kI2 hne
    intro ray acX aUc
    have h := glL acX aUc x
    change -aiH ray x ≤ f at h
    linarith
  apply le_antisymm ?_ jG
  by_contra hnot
  have abo : c - f < infDist x (aDP p c)ᶜ := lt_of_not_ge hnot
  let e := min (f / 2) ((infDist x (aDP p c)ᶜ - (c - f)) / 2)
  have he : 0 < e := lt_min (half_pos hpos) (half_pos (sub_pos.mpr abo))
  have hef : e ≤ f / 2 := min_le_left _ _
  have hed : e ≤ (infDist x (aDP p c)ᶜ - (c - f)) / 2 :=
    min_le_right _ _
  have ahb : c - f + e ≤ infDist x (aDP p c)ᶜ := by linarith
  have aum := nQj aDQ p c hne
    (show 0 ≤ c - f + e by change f ≤ c at hx; linarith)
  have fG1 : x ∈ aDP p (f - e) := by
    have h := aum ▸ (show x ∈ {y ∈ aDP p c |
      c - f + e ≤ infDist y (aDP p c)ᶜ} from ⟨hxC, ahb⟩)
    convert h using 1 <;> ring
  have h := (ceu (show 0 ≤ f - e by linarith)).mpr fG1
  change f ≤ f - e at h
  linarith
end Poincare.Riemannian.ayY
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qh M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem p6s
    (g : RiemannianMetric n M) (hc : mC g)
    {C : Set M} (hC : IsClosed C) (cW : (frontier C).Nonempty)
    (hcompl : Cᶜ.Nonempty) {x : M} (hx : x ∈ C) :
    letI := g.toMetricSpace
    infDist x (frontier C) = infDist x Cᶜ := by
  letI := g.toMetricSpace
  apply le_antisymm
  · apply (le_infDist hcompl).2
    exact (g.p6n hc hC hx).1
      (fun y hy => infDist_le_dist_of_mem hy)
  · apply (le_infDist cW).2
    exact (g.p6n hc hC hx).2
      (fun y hy => infDist_le_dist_of_mem hy)
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
private def p6H (R r₀ : ℝ) (hR : 0 < R) : ℝ ≃ₘ[ℝ] ℝ where
  toFun r := r₀ + r / Real.sqrt R
  invFun r := (r - r₀) * Real.sqrt R
  left_inv r := by
    dsimp
    field_simp [(Real.sqrt_pos.mpr hR).ne']
    ring
  right_inv r := by
    dsimp
    rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hR).ne']
    ring
  contMDiff_toFun := (contDiff_const.add (contDiff_id.div_const _)).contMDiff
  contMDiff_invFun := ((contDiff_id.sub contDiff_const).mul contDiff_const).contMDiff
private theorem yIF (R r₀ : ℝ) (hR : 0 < R)
    (r v : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (p6H R r₀ hR) r v =
      v / Real.sqrt R := by
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (fun t : ℝ => r₀ + t / Real.sqrt R) r v = _
  have hd : Qq (fun t : ℝ => r₀ + t / Real.sqrt R) (1 / Real.sqrt R) r :=
    ((hasDerivAt_id r).div_const (Real.sqrt R)).const_add r₀
  rw [hd.hasFDerivAt.fderiv]
  simp [div_eq_mul_inv]
variable {C : Type*} [Qc C]
  [Qd (Qa ℝ (Fin 2)) C] [Qe (𝓡 2) ∞ C]
  {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem yIG
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 2 C)
    (e : (C × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ M)
    (ad7 : ∀ (z : C × ℝ) (v w : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
      g.inner (e z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
          h.inner z.1 v.1 w.1 + v.2 * w.2)
    {R : ℝ} (hR : 0 < R) (q : aZ → C)
    (hq : Qj (𝓡 2) (𝓡 2) ∞ q)
    (hsurj : Function.Surjective q)
    (aiS : ∀ x y, q x = q y ↔ y = x ∨ y = -x)
    (aaW : ∀ (x : aZ) (v w : Qb (𝓡 2) x),
      R * h.inner (q x) (mfderiv (𝓡 2) (𝓡 2) q x v)
        (mfderiv (𝓡 2) (𝓡 2) q x w) =
          2 * (Poincare.Geometry.Riemannian.akh.ady 2).inner x v w)
    (p : M) :
    ∃ (Φ : e8 → M) (x : aZ),
      Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ ∧
      Function.Surjective Φ ∧ Φ (x, 0) = p ∧
      (∀ z w, Φ z = Φ w ↔ w = z ∨ w = (-z.1, z.2)) ∧
      (fun z v w => R * oP g Φ z v w) =
        ada 0 := by
  let ℓ := p6H R (e.symm p).2 hR
  let b : e8 → C × ℝ := Prod.map q ℓ
  let Φ : e8 → M := e ∘ b
  have hb : Qj ((𝓡 2).prod 𝓘(ℝ, ℝ))
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ b := hq.prodMap ℓ.isLocalDiffeomorph
  obtain ⟨x, hx⟩ := hsurj (e.symm p).1
  refine ⟨Φ, x, fun z => (hb z).comp (𝓡 3) M (e.isLocalDiffeomorph (b z)),
    ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨a, ha⟩ := hsurj (e.symm y).1
    refine ⟨(a, ℓ.symm (e.symm y).2), ?_⟩
    change e (q a, ℓ (ℓ.symm (e.symm y).2)) = y
    rw [ha, ℓ.apply_symm_apply, Prod.mk.eta, e.apply_symm_apply]
  · change e (q x, (e.symm p).2 + 0 / Real.sqrt R) = p
    rw [hx, zero_div, add_zero, Prod.mk.eta, e.apply_symm_apply]
  · intro z w
    constructor
    · intro heq
      have hp : b z = b w := e.injective heq
      have hs : q z.1 = q w.1 := congrArg Prod.fst hp
      have hl : z.2 = w.2 := ℓ.injective (congrArg Prod.snd hp)
      rcases (aiS _ _).mp hs with hs | hs
      · exact Or.inl (Prod.ext hs hl.symm)
      · exact Or.inr (Prod.ext hs hl.symm)
    · rintro (rfl | rfl)
      · rfl
      · change e (q z.1, ℓ z.2) = e (q (-z.1), ℓ z.2)
        rw [(aiS z.1 (-z.1)).mpr (Or.inr rfl)]
  · funext z v w
    have hdb (v : aiK z) :
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) b z v =
          (mfderiv (𝓡 2) (𝓡 2) q z.1 v.1, v.2 / Real.sqrt R) := by
      change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (Prod.map q ℓ) z v = _
      rw [mfderiv_prodMap (hq.mdifferentiable (by simp) _)
        (ℓ.mdifferentiable (by simp) _)]
      change (mfderiv (𝓡 2) (𝓡 2) q z.1 v.1,
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℓ z.2 v.2) = _
      rw [yIF]
    have hdΦ (v : aiK z) :
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ z v =
          mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (b z)
            (mfderiv (𝓡 2) (𝓡 2) q z.1 v.1, v.2 / Real.sqrt R) := by
      rw [mfderiv_comp z (e.mdifferentiable (by simp) _) (hb.mdifferentiable (by simp) _)]
      exact congrArg (fun t => mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (b z) t) (hdb v)
    change R * g.inner (Φ z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ z v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) Φ z w) = _
    rw [hdΦ, hdΦ]
    change R * g.inner (e (b z)) _ _ = _
    rw [ad7]
    change R * (h.inner (q z.1)
      (mfderiv (𝓡 2) (𝓡 2) q z.1 v.1)
      (mfderiv (𝓡 2) (𝓡 2) q z.1 w.1) +
        (v.2 / Real.sqrt R) * (w.2 / Real.sqrt R)) = _
    rw [mul_add, aaW]
    have w8 : R * ((v.2 / Real.sqrt R) * (w.2 / Real.sqrt R)) = v.2 * w.2 := by
      rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt hR.le]
      exact mul_div_cancel₀ _ hR.ne'
    rw [w8]
    simp only [ada, sub_zero, mul_one]
    rfl
variable [T2Space C] [T3Space C] [Qh C]
  [SecondCountableTopology C] [Qf C] [Qi C]
theorem bC7.yIC
    {A : oz 2 C} (H : bC7 A)
    (g : RiemannianMetric 3 M) (D : aO g)
    (e : (C × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ M)
    (ad7 : ∀ (z : C × ℝ) (v w : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
      g.inner (e z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
          (A.flow.metric 0).inner z.1 v.1 w.1 + v.2 * w.2)
    (p : M) :
    0 < D.aF p ∧
      ((∃ (Φ : e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ M)
          (x : aZ), Φ (x, 0) = p ∧
          (fun z v w => D.aF p * oP g Φ z v w) =
            ada 0) ∨
        ∃ (Φ : e8 → M) (x : aZ),
          Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ ∧
          Function.Surjective Φ ∧ Φ (x, 0) = p ∧
          (∀ z w, Φ z = Φ w ↔ w = z ∨ w = (-z.1, z.2)) ∧
          (fun z v w => D.aF p * oP g Φ z v w) =
            ada 0) := by
  let : CompactSpace C := H.compact
  obtain ⟨hpos, aaW | ⟨q, _, hsurj, hlocal, hnorm, aiS⟩⟩ :=
    p6I
      (A.flow.metric 0) g (A.flow.connection 0) D (H.cSs 0 le_rfl)
      e ad7 p
  · exact ⟨hpos, Or.inl aaW⟩
  · exact ⟨hpos, Or.inr (yIG
      g (A.flow.metric 0) e ad7 hpos q hlocal hsurj aiS hnorm p)⟩
end PoincareMT
end
end
section
noncomputable section
open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qc M] [Qf M] [Qi M]
  [T3Space M] [SecondCountableTopology M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem yFy
    (g : RiemannianMetric 3 M) (D : aO g) (hc : mC g)
    (hflat : ∀ x : M, D.iQ x = 0)
    (p : M) {ν : ℝ} (hν : 0 < ν)
    (z9 : ENNReal.ofReal ν ≤ g.e6 (g.ball p 1)) :
    let ρ := bz2 3 0 1 ν
    g.e6 (g.ball p ρ) = ENNReal.ofReal (axf 3 * ρ ^ 3) := by
  classical
  let ρ := bz2 3 0 1 ν
  have hρ : 0 < ρ := dyU 3 0 (by norm_num) ν
  have hρ1 : ρ < 1 := dOe 3 0 (by norm_num) ν
  obtain ⟨L, e, hL, he, he0, hed, ow, _, hinj⟩ :=
    g.oaD D p
      (by norm_num : 1 ≤ 3) (le_refl 0) (by norm_num : (0 : ℝ) < 1) hν
      (g.aLd hc p (2 * 1))
      (fun x _ => (hflat x).le) z9
  have hnorm := g.bZM p
    (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (by simp))) he0 hed hL
  have d7 (v : EuclideanSpace ℝ (Fin 3)) (hv : v ∈ Metric.ball 0 1) :
      g.c7 e v = innerSL ℝ :=
    g.nYI D he hnorm
      (fun w hw => (ow w hw).1) hv (fun t _ => hflat _)
      (fun t ht => ((ow v hv).2 t ht).1)
  have hcover := Poincare.aCt.fb8
    g p (by norm_num : (0 : ℝ) < 1)
    (g.aLd hc p 1) L e hL he0 hed
    (fun w hw => (ow w hw).1)
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) ρ ⊆ Metric.ball 0 1 :=
    Metric.ball_subset_ball hρ1.le
  have hinj' : InjOn e (Metric.ball 0 ρ) := hinj.mono Metric.ball_subset_closedBall
  have himage := (g.jnx p hρ hρ1.le hcover
    (fun v hv => by simpa only [one_smul, ENNReal.ofReal_one, mul_one] using
      ((ow           v (hsub hv)).2 1 (by simp)).2) hinj').1
  have hdensity (v : EuclideanSpace ℝ (Fin 3)) (hv : v ∈ Metric.ball 0 ρ) :
      g.zR e v = 1 := by
    have a7E : Matrix.of (fun i j : Fin 3 => g.inner (e v)
        (mfderiv (𝓡 3) (𝓡 3) e v (EuclideanSpace.basisFun (Fin 3) ℝ i))
        (mfderiv (𝓡 3) (𝓡 3) e v (EuclideanSpace.basisFun (Fin 3) ℝ j))) = 1 := by
      ext i j
      change g.c7 e v (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) = _
      rw [d7 v (hsub hv)]
      change inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
      rw [EuclideanSpace.basisFun_inner]
      simp [EuclideanSpace.basisFun_apply, Matrix.one_apply]
    simp only [zR, a7E, Matrix.det_one, Real.sqrt_one]
  change g.e6 (g.ball p ρ) = _
  rw [← himage, g.gqn
    Metric.isOpen_ball.measurableSet
    (fun v hv => (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (hsub hv))).mdifferentiableAt
      (by simp)) hinj']
  calc
    _ = ∫⁻ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) ρ, (1 : ℝ≥0∞) :=
      setLIntegral_congr_fun Metric.isOpen_ball.measurableSet (fun v hv => by
        rw [hdensity v hv, ENNReal.ofReal_one])
    _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) ρ) := by simp
    _ = _ := gqt 3 hρ
theorem yFt
    (g : RiemannianMetric 3 M) (D : aO g) (hc : mC g)
    (hflat : ∀ x : M, D.iQ x = 0)
    (p : M) {ν : ℝ} (hν : 0 < ν)
    (z9 : ∀ r : ℝ, 0 < r → ENNReal.ofReal (ν * r ^ 3) ≤
      g.e6 (g.ball p r)) :
    ∀ r : ℝ, 0 < r →
      g.e6 (g.ball p r) = ENNReal.ofReal (axf 3 * r ^ 3) := by
  intro r hr
  let ρ := bz2 3 0 1 ν
  have hρ : 0 < ρ := dyU 3 0 (by norm_num) ν
  let a := ρ / r
  have ha : 0 < a := div_pos hρ hr
  have ha2 : 0 < a ^ 2 := pow_pos ha 2
  let g' := ac3 g (a ^ 2) ha2
  let D' := asA g D (a ^ 2) ha2
  have yT : Real.sqrt (a ^ 2) = a := Real.sqrt_sq ha.le
  have hc' : mC g' := cj3 g _ ha2 hc
  have yFz (x : M) : D'.iQ x = 0 := by
    have hzero (u v w z : Qb (𝓡 3) x) : D.jW x u v w z = 0 := by
      have h := fa6.goM D x u v z
      rw [hflat x] at h
      have hz : D.curvature x u v z = 0 := by
        by_contra hne
        have hpos : 0 < g.cV x (D.curvature x u v z) :=
          Real.sqrt_pos.mpr (g.pos x _ hne)
        exact (not_lt_of_ge (by simpa only [zero_mul] using h)) hpos
      simp only [aO.jW, hz, map_zero, zero_apply]
    simp only [D', aO.iQ, c7x,
      hzero, mul_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, Real.sqrt_zero]
  have hunit : ENNReal.ofReal ν ≤ g'.e6 (g'.ball p 1) := by
    have h := mul_le_mul_right (z9 (1 / a) (by positivity)) (ENNReal.ofReal a ^ 3)
    have hid : ENNReal.ofReal a ^ 3 * ENNReal.ofReal (ν * (1 / a) ^ 3) =
        ENNReal.ofReal ν := by
      rw [← ENNReal.ofReal_pow ha.le, ← ENNReal.ofReal_mul (pow_nonneg ha.le 3)]
      congr 1
      field_simp
    rw [hid] at h
    simpa only [g', d2v, djz,
      Measure.smul_apply, smul_eq_mul, yT] using h
  have hlocal := g'.yFy
    D' hc' yFz p hν hunit
  change g'.e6 (g'.ball p ρ) = ENNReal.ofReal (axf 3 * ρ ^ 3)
    at hlocal
  have hrad : ρ / a = r := by dsimp [a]; field_simp
  simp only [g', d2v, djz, Measure.smul_apply,
    smul_eq_mul, yT, hrad] at hlocal
  have hid : ENNReal.ofReal (axf 3 * ρ ^ 3) =
      ENNReal.ofReal a ^ 3 * ENNReal.ofReal (axf 3 * r ^ 3) := by
    rw [← ENNReal.ofReal_pow ha.le, ← ENNReal.ofReal_mul (pow_nonneg ha.le 3)]
    congr 1
    dsimp [a]
    field_simp
  have h0 : ENNReal.ofReal a ^ 3 ≠ 0 := pow_ne_zero 3 (ENNReal.ofReal_pos.mpr ha).ne'
  have ht : ENNReal.ofReal a ^ 3 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hcancel := congrArg (fun z : ℝ≥0∞ => (ENNReal.ofReal a ^ 3)⁻¹ * z)
    (hlocal.trans hid)
  simpa only [ENNReal.inv_mul_cancel_left h0 ht] using hcancel
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qd (Qa ℝ (Fin n)) M]
  [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N]
  [T3Space M] [T3Space N]
  [Qf M] [Qi M] [Qf N] [Qi N]
theorem aBl.mbZ
    {F : bY n M (Iic 0)} {G : bY n N (Iic 0)} {p : M → N}
    (hp : Qj (𝓡 n) (𝓡 n) ∞ p) (hc : Qy p)
    (hinner : ∀ t ≤ 0, ∀ (x : M) (v w : Qb (𝓡 n) x),
      (F.metric t).inner x v w = (G.metric t).inner (p x)
        (mfderiv (𝓡 n) (𝓡 n) p x v) (mfderiv (𝓡 n) (𝓡 n) p x w))
    {κ : ℝ} (hnc : aBl G κ) :
    aBl F κ := by
  intro r₀ hr₀ t ht x r hr cru hbound
  have hball := (F.metric t).p2Z (G.metric t) hp hc (hinner t ht) x r
  have hbase : ∀ s ∈ Ioc (t - r ^ 2) t, ∀ y ∈ (G.metric t).ball (p x) r,
      |(G.connection s).iQ y| ≤ r⁻¹ ^ 2 := by
    intro s hs y hy
    obtain ⟨z, hz, rfl⟩ := hball.symm ▸ hy
    rw [← (F.connection s).bj7
      (G.connection s) isOpen_univ hp.contMDiff.contMDiffOn
      (fun q _ => hinner s (hs.2.trans ht) q) (mem_univ z)]
    exact hbound s hs z hz
  have hvol := jKS
    (F.metric t) (G.metric t) hp.contMDiff (hinner t ht) ((F.metric t).ball x r)
  rw [hball] at hvol
  exact (hnc r₀ hr₀ t ht (p x) r hr cru hbase).trans hvol
theorem oz.waM
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [Qh M] [Qh N]
    (K : oz n N) (p : M → N)
    (hp : Qj (𝓡 n) (𝓡 n) ∞ p) (hc : Qy p)
    (hsurj : Function.Surjective p) :
    ∃ L : oz n M, L.kappa = K.kappa ∧
      ∀ t : ℝ, ∀ (x : M) (v w : Qb (𝓡 n) x),
        (L.flow.metric t).inner x v w = (K.flow.metric t).inner (p x)
          (mfderiv (𝓡 n) (𝓡 n) p x v) (mfderiv (𝓡 n) (𝓡 n) p x w) := by
  let F := K.flow.caM p hp (fun t =>
    ((K.flow.metric t).atF p hp).abj)
  have hnorm (t : ℝ) (x : M) :
      (F.connection t).iQ x = (K.flow.connection t).iQ (p x) :=
    (F.connection t).bj7 (K.flow.connection t)
      isOpen_univ hp.contMDiff.contMDiffOn (fun _ _ _ _ => rfl) (mem_univ x)
  let L : oz n M :=
    { flow := F
      kappa := K.kappa
      aqS := K.aqS
      complete := fun t ht =>
        (K.flow.metric t).sFG p hp hc (K.complete t ht)
      au2 := fun t ht x =>
        ((F.connection t).bOd
          (K.flow.connection t) isOpen_univ hp.contMDiff.contMDiffOn
          (fun _ _ _ _ => rfl) (mem_univ x)).mpr (K.au2 t ht (p x))
      a72 := by
        intro t ht
        obtain ⟨B, hB, hbound⟩ := K.a72 t ht
        exact ⟨B, hB, fun x => by rw [hnorm]; exact hbound (p x)⟩
      a6N := by
        intro t ht
        obtain ⟨x, hx⟩ := K.a6N t ht
        obtain ⟨y, rfl⟩ := hsurj x
        exact ⟨y, by rw [hnorm]; exact hx⟩
      asd := K.asd.mbZ hp hc (fun _ _ _ _ _ => rfl) }
  exact ⟨L, rfl, fun _ _ _ _ => rfl⟩
end PoincareMT
end
end
section
open Set MeasureTheory
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type u} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem yxM {g : RiemannianMetric 3 M}
    (D : aO g) (hD : D.adt)
    (f : aZ → M) (hf : eHZ g f)
    (ρ : ℝ) (hρ : ∀ p, ρ ≤ D.aF (f p)) :
    4 * Real.pi + (ρ / 2) * aGY g f ≤
      ∫ z : aW, bKW D f z := by
  obtain ⟨S⟩ := enN auC
  exact yxq D hD S f hf
    (nS4 g f hf.smooth hf.u1m) ρ hρ
theorem sGG {a b : ℝ} (hab : a < b)
    (F : bY 3 M (Icc a b)) (hcompact : Qp (univ : Set M))
    (bb3 : ∀ t ∈ Icc a b, (F.connection t).adt)
    (hscalar : Qg ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × M => (F.connection p.1).aF p.2) (Icc a b ×ˢ univ))
    (f : aZ → M) (t : ℝ) (ht : t ∈ Icc a b)
    (hf : eHZ (F.metric t) f) :
    nRy F f t := by
  have hmin := yxB F hcompact f hscalar ht
  have aRK := (yxk hab F hcompact bb3 f
    (hf.smooth.of_le (by simp)) t ht).2
  have hbound (ρ : ℝ) (hρ : ∀ x : M, ρ ≤ (F.connection t).aF x) :
      -(∫ z : aW, bKW (F.connection t) f z) ≤
        -4 * Real.pi - (ρ / 2) * aGY (F.metric t) f := by
    have h := yxM (F.connection t) (bb3 t ht)
      f hf ρ (fun p => hρ (f p))
    linarith
  exact ⟨hmin, ⟨_, aRK, hbound, hbound _ (fun x => hmin.2 ⟨x, rfl⟩)⟩⟩
end PoincareMT
end
section
open Set PoincareMT.bY.Splitting
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.M30
theorem ySB
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    (hc : IsCoveringMap (am7 D))
    (hcard : ∀ x : M,
      Nat.card (am7 D ⁻¹' {x}) = 2)
    (hcomplete : mC g)
    (hdim : ∀ x : M, at3 D x = 1)
    (hlocal : ∀ p : auR D,
      ∃ (U : Set M) (V : (y : M) → TangentSpace (𝓡 n) y),
        IsOpen U ∧ p.1.proj ∈ U ∧
        ContMDiffOn (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) U ∧
        V p.1.proj = p.1.snd ∧
        ∀ y ∈ U, g.inner y (V y) (V y) = 1 ∧
          (∀ w, D.e4 y (V y) w = 0) ∧
          ∀ w, D.connection V y w = 0) :
    letI := azN D hc
    letI := aEW D hc
    let g' := b6W D hc
    let X := f1g D hc
    ∃ dQ : ℝ → auR D → auR D,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
        (Function.uncurry dQ) ∧
      (∀ p, IsMIntegralCurve (I := 𝓡 n) (fun t => dQ t p) X) ∧
      (∀ p, dQ 0 p = p) ∧
      (∀ s t p, dQ (s + t) p = dQ s (dQ t p)) ∧
      ∀ (t : ℝ) (p : auR D)
        (v w : TangentSpace (𝓡 n) p),
        g'.inner (dQ t p) (mfderiv (𝓡 n) (𝓡 n) (dQ t) p v)
          (mfderiv (𝓡 n) (𝓡 n) (dQ t) p w) = g'.inner p v w := by
  let := azN D hc
  let := aEW D hc
  let := cuA D hc
  let g' := b6W D hc
  let X := f1g D hc
  have hc' : mC g' := lWn D hc hcard hcomplete
  obtain ⟨hX, hunit, aum⟩ :=
    ySu D hc hdim hlocal
  have oM (p : auR D) : g'.cV p (X p) ≤ 1 := by
    have hp : g'.inner p (X p) (X p) = 1 := hunit p
    simpa only [RiemannianMetric.cV, hp, Real.sqrt_one] using
      (le_refl (1 : ℝ))
  obtain ⟨dQ, h0, aak, hact, hs⟩ :=
    g'.kIC hc' hX (C := 1) zero_le_one oM
  refine ⟨dQ, hs, aak, h0, hact, ?_⟩
  intro t p v w
  exact ySC g'.abj hX aum hs aak h0 t p v w
end PoincareMT.M30
end
section
open Set Manifold PoincareMT.bY.Splitting
open scoped Manifold ContDiff Bundle
universe u v w
namespace PoincareMT.M30
theorem ySW
    {ι : Type w} {N : ι → Type u} {M : Type v}
    [∀ i, Qc (N i)] [Qc M]
    [∀ i, T2Space (N i)] [∀ i, Qh (N i)]
    [∀ i, Qd (Qa ℝ (Fin 3)) (N i)]
    [Qd (Qa ℝ (Fin 3)) M]
    [∀ i, Qe (𝓡 3) ∞ (N i)] [Qe (𝓡 3) ∞ M]
    (hC : kD.{u})
    (a : ι → ℝ) (ha : ∀ i, a i < 0)
    (F : ∀ i, bY 3 (N i) (Icc (a i) 0))
    (yZ : ∀ i, ∀ t ∈ Icc (a i) 0, ∀ z : N i,
      ((F i).connection t).aaO z)
    {g : RiemannianMetric 3 M} (D : aO g)
    (e : ∀ i, N i → M)
    (he : ∀ i, Qj (𝓡 3) (𝓡 3) ∞ (e i))
    (d7 : ∀ i, ∀ z : N i, ∀ v1 v2 : Qb (𝓡 3) z,
      ((F i).metric 0).inner z v1 v2 = g.inner (e i z)
        (mfderiv (𝓡 3) (𝓡 3) (e i) z v1)
        (mfderiv (𝓡 3) (𝓡 3) (e i) z v2))
    (p0 : M) (aBm : D.iQ p0 ≠ 0)
    (x : M) (v1 v2 : Qb (𝓡 3) x)
    (hv1 : g.inner x v1 v1 = 1) (hv2 : g.inner x v2 v2 = 1)
    (horth : g.inner x v1 v2 = 0)
    (hzero : D.jW x v1 v2 v1 v2 = 0)
    (w7 : ∀ y : M, ∃ i : ι,
      x ∈ range (e i) ∧ p0 ∈ range (e i) ∧ y ∈ range (e i)) :
    (∀ y : M, at3 D y = 1) ∧
      ∀ p : auR D,
        ∃ (U : Set M) (V : (y : M) → Qb (𝓡 3) y),
          IsOpen U ∧ p.1.proj ∈ U ∧
          Qg (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ (T% V) U ∧
          V p.1.proj = p.1.snd ∧
          ∀ y ∈ U, g.inner y (V y) (V y) = 1 ∧
            (∀ z : Qb (𝓡 3) y, D.e4 y (V y) z = 0) ∧
            ∀ z : Qb (𝓡 3) y, D.connection V y z = 0 := by
  classical
  have yP : ∀ i : ι, x ∈ range (e i) → p0 ∈ range (e i) →
      ∀ y : N i, at3 ((F i).connection 0) y = 1 := by
    intro i hxi hp0
    obtain ⟨xi, hxi⟩ := hxi
    obtain ⟨pi, hpi⟩ := hp0
    subst x
    subst p0
    let L := mfderiv (𝓡 3) (𝓡 3) (e i) xi
    have hL : L.IsInvertible :=
      ⟨(he i xi).mfderivToContinuousLinearEquiv (by simp), rfl⟩
    let u1 : Qb (𝓡 3) xi := L.inverse v1
    let u2 : Qb (𝓡 3) xi := L.inverse v2
    have hu1 : L u1 = v1 := hL.self_apply_inverse v1
    have hu2 : L u2 = v2 := hL.self_apply_inverse v2
    have ySY : ((F i).metric 0).inner xi u1 u1 = 1 := by
      calc
        ((F i).metric 0).inner xi u1 u1 =
            g.inner (e i xi) (L u1) (L u1) := d7 i xi u1 u1
        _ = 1 := by rw [hu1]; exact hv1
    have ySZ : ((F i).metric 0).inner xi u2 u2 = 1 := by
      calc
        ((F i).metric 0).inner xi u2 u2 =
            g.inner (e i xi) (L u2) (L u2) := d7 i xi u2 u2
        _ = 1 := by rw [hu2]; exact hv2
    have yS0 : ((F i).metric 0).inner xi u1 u2 = 0 := by
      calc
        ((F i).metric 0).inner xi u1 u2 =
            g.inner (e i xi) (L u1) (L u2) := d7 i xi u1 u2
        _ = 0 := by rw [hu1, hu2]; exact horth
    have kq : ((F i).connection 0).jW xi u1 u2 u1 u2 = 0 := by
      calc
        ((F i).connection 0).jW xi u1 u2 u1 u2 =
            D.jW (e i xi) (L u1) (L u2) (L u1) (L u2) :=
          aO.bdj
            ((F i).connection 0) D isOpen_univ (he i).contMDiff.contMDiffOn
            (fun z _ a b => d7 i z a b) (mem_univ xi) u1 u2 u1 u2
        _ = 0 := by rw [hu1, hu2]; exact hzero
    have hnorm : ((F i).connection 0).iQ pi ≠ 0 := by
      rw [aO.bj7
        ((F i).connection 0) D isOpen_univ (he i).contMDiff.contMDiffOn
        (fun z _ a b => d7 i z a b) (mem_univ pi)]
      exact aBm
    exact ySG
      (ha i) hC (F i) (fun t ht z => yZ i t ht z)
      ⟨pi, hnorm⟩ xi u1 u2 ySY ySZ yS0 kq
  have yS1 : ∀ y : M, at3 D y = 1 := by
    intro y
    obtain ⟨i, hxi, hp0, hy⟩ := w7 y
    obtain ⟨yi, hyi⟩ := hy
    have hs := yP i hxi hp0 yi
    have ht := ySD
      ((F i).connection 0) D (he i) (d7 i) yi
    rw [ht] at hs
    simpa [hyi] using hs
  have adi : ∀ (y : M) (v : Qb (𝓡 3) y),
      g.inner y v v = 1 →
      (∀ z : Qb (𝓡 3) y, D.e4 y v z = 0) →
      ∃ (U : Set M) (V : (z : M) → Qb (𝓡 3) z),
        IsOpen U ∧ y ∈ U ∧
        Qg (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ (T% V) U ∧
        V y = v ∧
        ∀ z ∈ U, g.inner z (V z) (V z) = 1 ∧
          (∀ w : Qb (𝓡 3) z, D.e4 z (V z) w = 0) ∧
          ∀ w : Qb (𝓡 3) z, D.connection V z w = 0 := by
    intro y v hv aag
    obtain ⟨i, hxi, hp0, hy⟩ := w7 y
    obtain ⟨yi, hyi⟩ := hy
    subst y
    have hdim : ∀ z : N i, at3 ((F i).connection 0) z = 1 :=
      yP i hxi hp0
    have hsec : ∀ t ∈ Icc (a i) 0,
        ((F i).connection t).ahW := by
      intro t ht z u w
      exact ((F i).connection t).aLF
        z (yZ i t ht z) u w
    exact yS2
      hC (ha i) (F i) hsec hdim D (he i) (d7 i) yi v hv aag
  refine ⟨yS1, ?_⟩
  intro p
  exact adi p.1.proj p.1.snd p.2.1 p.2.2
end PoincareMT.M30
end
section
noncomputable section
open Function Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Topology
namespace PoincareMT.jKH
theorem waP {M : Type*} [Qc M]
    (q : aZ × ℝ → M) (hc : Qy q)
    (hsplit : ∀ d : (aZ × ℝ) ≃ₜ (aZ × ℝ), q ∘ d = q →
      ∃ (L : Qa ℝ (Fin 3) ≃ₗᵢ[ℝ] Qa ℝ (Fin 3)) (s c : ℝ),
        (s = 1 ∨ s = -1) ∧ ∀ z, d z = (av0 L z.1, s * z.2 + c))
    (p8 : ∀ (L : Qa ℝ (Fin 3) ≃ₗᵢ[ℝ] Qa ℝ (Fin 3))
      (c : ℝ), (∀ z, q (av0 L z.1, z.2 + c) = q z) → c = 0) :
    Injective q ∨
      (∀ p p', q p = q p' ↔ p' = p ∨ p' = (-p.1, p.2)) ∨
      ∃ a : ℝ, ∀ p p', q p = q p' ↔ p' = p ∨ p' = (-p.1, 2 * a - p.2) := by
  classical
  let : Ja aZ := Poincare.Topology.dbA 0
  let : Ja (aZ × ℝ) :=
    Poincare.Topology.gCz
  let : LocallyPathConnectedSpace aZ :=
    ChartedSpace.locallyPathConnectedSpace (Qa ℝ (Fin 2)) aZ
  by_cases hinj : Injective q
  · exact Or.inl hinj
  obtain ⟨p₀, p₁, heq, hne⟩ := not_injective_iff.mp hinj
  obtain ⟨d, hd, hdp⟩ := Poincare.Topology.pcK hc p₀ p₁ heq
  have b5n : d ≠ Homeomorph.refl _ := by
    intro h
    have hh : d p₀ = p₀ := by rw [h]; rfl
    exact hne (hh.symm.trans hdp)
  obtain ⟨a, hcenter⟩ := wbw q hsplit p8
  obtain ⟨L, s, hs, zF⟩ := hcenter d hd
  have hL := pcL q hc a d hd b5n L s zF
  have htwo (e : (aZ × ℝ) ≃ₜ (aZ × ℝ)) (he : q ∘ e = q) :
      e = Homeomorph.refl _ ∨ e = d := by
    by_cases pcM : e = Homeomorph.refl _
    · exact Or.inl pcM
    right
    obtain ⟨A, r, _, fSS⟩ := hcenter e he
    have hA := pcL q hc a e he pcM A r fSS
    apply Homeomorph.ext
    exact congrFun (hc.eq_of_comp_eq e.continuous d.continuous (he.trans hd.symm)
      (p₀.1, a) (by simp only [fSS, zF, hA, hL, sub_self, mul_zero, zero_add]))
  have abD (p p' : aZ × ℝ) :
      q p = q p' ↔ p' = p ∨ p' = d p := by
    constructor
    · intro h
      obtain ⟨e, he, hep⟩ := Poincare.Topology.pcK hc p p' h
      rcases htwo e he with rfl | rfl
      · exact Or.inl hep.symm
      · exact Or.inr hep.symm
    · rintro (rfl | rfl)
      · rfl
      · exact (congrFun hd p).symm
  right
  have hneg (x : aZ) : av0 (LinearIsometryEquiv.neg ℝ) x = -x :=
    Subtype.ext rfl
  rcases hs with rfl | rfl
  · left
    intro p p'
    simpa only [zF, hL, hneg, one_mul, sub_add_cancel] using abD p p'
  · right
    refine ⟨a, fun p p' => ?_⟩
    have hh : d p = (-p.1, 2 * a - p.2) := by
      rw [zF, hL, hneg]
      exact Prod.ext rfl (by ring)
    simpa only [hh] using abD p p'
end PoincareMT.jKH
end
end
section
noncomputable section
open Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bvZ
theorem wbj (F : bvZ)
    (d : (aZ × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯
      (aZ × ℝ))
    (d7 : ∀ t ≤ 0, ∀ p (v w : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) p),
      F.bmR t (d p)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) d p v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) d p w) =
          F.bmR t p v w) :
    ∀ t ≤ 0, ∀ p (v w : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) p),
      F.bmR t (d.symm p)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) d.symm p v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) d.symm p w) =
          F.bmR t p v w := by
  intro t ht p v w
  have hcomp : d ∘ d.symm = id := funext d.apply_symm_apply
  have hd := mfderiv_comp p (d.contMDiff.mdifferentiable (by simp) _)
    (d.symm.contMDiff.mdifferentiable (by simp) p)
  rw [hcomp, mfderiv_id] at hd
  have hdv (a : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) p) :
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) d (d.symm p)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) d.symm p a) = a :=
    (congrArg (fun L => L a) hd).symm
  have hm := d7 t ht (d.symm p)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) d.symm p v)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) d.symm p w)
  calc
    _ = F.bmR t (d (d.symm p)) v w := by simpa only [hdv] using hm.symm
    _ = F.bmR t p v w :=
      congrArg (fun z => F.bmR t z v w) (d.apply_symm_apply p)
private theorem wbk {b : ℝ → ℝ} (hb : Isometry b) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ r : ℝ, ∀ z, b z = s * z + r := by
  have hs (x y : ℝ) : (b x - b y) ^ 2 = (x - y) ^ 2 := by
    have h := congrArg (fun z : ℝ => z ^ 2) (hb.dist_eq x y)
    simpa only [Real.dist_eq, sq_abs] using h
  have hsign : b 1 - b 0 = 1 ∨ b 1 - b 0 = -1 := by
    have h := hs 1 0
    norm_num at h
    exact h
  rcases hsign with hp | hn
  · refine ⟨1, Or.inl rfl, b 0, fun z => ?_⟩
    nlinarith [hs z 0, hs z 1]
  · refine ⟨-1, Or.inr rfl, b 0, fun z => ?_⟩
    nlinarith [hs z 0, hs z 1]
theorem waQ (F : bvZ) {c : ℝ}
    (jg : ∀ t ≤ 0, ∀ x (v w : Qb (𝓡 2) x),
      (F.metric t).inner x v w = (c - 2 * t) * (ady 2).inner x v w)
    (d : (aZ × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯
      (aZ × ℝ))
    (d7 : ∀ t ≤ 0, ∀ p (v w : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) p),
      F.bmR t (d p)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) d p v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) d p w) =
          F.bmR t p v w) :
    ∃ L : Qa ℝ (Fin 3) ≃ₗᵢ[ℝ] Qa ℝ (Fin 3),
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ r : ℝ,
        ∀ p, d p = (av0 L p.1, s * p.2 + r) := by
  obtain ⟨a, b, ha, hb, xg⟩ :=
    F.pcF jg d7 d.contMDiff
  have hinv := F.wbj d d7
  obtain ⟨ai, bi, hai, hbi, jKR⟩ :=
    F.pcF jg hinv d.symm.contMDiff
  let s0 : aZ := ⟨EuclideanSpace.single 0 1, by simp⟩
  have wbl (x : aZ) : ai (a x) = x := by
    have h := congrArg Prod.fst (d.symm_apply_apply (x, 0))
    simpa only [xg, jKR] using h
  have wbm (x : aZ) : a (ai x) = x := by
    have h := congrArg Prod.fst (d.apply_symm_apply (x, 0))
    simpa only [xg, jKR] using h
  have wbn (z : ℝ) : bi (b z) = z := by
    have h := congrArg Prod.snd (d.symm_apply_apply (s0, z))
    simpa only [xg, jKR] using h
  let aD : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ := {
    toFun := a
    invFun := ai
    left_inv := wbl
    right_inv := wbm
    contMDiff_toFun := ha
    contMDiff_invFun := hai }
  have ham := F.wbp jg d7 a b ha hb xg
  obtain ⟨L, hL⟩ := bY.Splitting.pcG
    (ady 2) id (Diffeomorph.refl (𝓡 2) aZ ∞).isLocalDiffeomorph
    Function.surjective_id (fun x v w => by rw [mfderiv_id]; rfl) aD ham
  have wbq := F.pcH jg d7 a b ha hb xg
  have wbr := F.pcH jg hinv ai bi hai hbi jKR
  have wbs : LipschitzWith 1 b := lipschitzWith_of_nnnorm_deriv_le
    (hb.contDiff.differentiable (by simp)) fun z => by
      change |deriv b z| ≤ (1 : ℝ)
      rcases sq_eq_one_iff.mp (wbq z) with h | h <;> simp [h]
  have wbt : LipschitzWith 1 bi := lipschitzWith_of_nnnorm_deriv_le
    (hbi.contDiff.differentiable (by simp)) fun z => by
      change |deriv bi z| ≤ (1 : ℝ)
      rcases sq_eq_one_iff.mp (wbr z) with h | h <;> simp [h]
  have wbu : Isometry b := by
    apply Isometry.of_dist_eq
    intro x y
    apply le_antisymm
    · simpa using wbs.dist_le_mul x y
    · simpa only [wbn, NNReal.coe_one, one_mul] using wbt.dist_le_mul (b x) (b y)
  obtain ⟨s, hs, r, hr⟩ := wbk wbu
  refine ⟨L, s, hs, r, fun p => ?_⟩
  rcases p with ⟨x, z⟩
  rw [xg, hr]
  exact Prod.ext (hL x).symm rfl
end PoincareMT.bvZ
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.oz
open bY.Splitting Poincare.Geometry.bY.ad8
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
  (K : oz 3 M) {b : ℝ} (hb : b ≤ 0)
  (x : M) (v w : Qb (𝓡 3) x)
  (hv : (K.flow.metric b).inner x v v = 1)
  (hw : (K.flow.metric b).inner x w w = 1)
  (hvw : (K.flow.metric b).inner x v w = 0)
  (hzero : (K.flow.connection b).jW x v w v w = 0)
include hb hv hw hvw hzero
theorem waW
    (t : ℝ) (ht : t ≤ b) (y : M) :
    ∃ z : Qb (𝓡 3) y, z ≠ 0 ∧
      ∀ u, (K.flow.connection t).e4 y z u = 0 := by
  have hshift : (fun s : ℝ => s + b) '' Iic 0 ⊆ Iic 0 := by
    rintro _ ⟨s, hs, rfl⟩
    exact add_nonpos (show s ≤ 0 from hs) hb
  let F := K.flow.translate b hshift ordConnected_Iic
    (show (Iic (0 : ℝ)).Nontrivial from
      ⟨-1, by norm_num, 0, by simp, by norm_num⟩)
  have hop : ∀ s ≤ 0, ∀ p, (F.connection s).aaO p := by
    intro s hs p
    exact K.au2 (s + b) (add_nonpos hs hb) p
  have hv' : (F.metric 0).inner x v v = 1 := by
    simpa only [F, bY.translate, zero_add] using hv
  have hw' : (F.metric 0).inner x w w = 1 := by
    simpa only [F, bY.translate, zero_add] using hw
  have hvw' : (F.metric 0).inner x v w = 0 := by
    simpa only [F, bY.translate, zero_add] using hvw
  have hz' : (F.connection 0).jW x v w v w = 0 := by
    change (K.flow.connection (0 + b)).jW x v w v w = 0
    exact (congrArg (fun s : ℝ =>
      (K.flow.connection s).jW x v w v w = 0) (zero_add b)).mpr hzero
  have hn := F.pcn
    aXQ hop x v w hv' hw' hvw' hz'
    (t - b) (sub_nonpos.mpr ht) y
  change (∃ z : TangentSpace (𝓡 3) y, z ≠ 0 ∧
    ∀ u, (K.flow.connection (t - b + b)).e4 y z u = 0) at hn
  exact (congrArg (fun s : ℝ => ∃ z : Qb (𝓡 3) y, z ≠ 0 ∧
    ∀ u, (K.flow.connection s).e4 y z u = 0) (sub_add_cancel t b)).mp hn
theorem gC1
    (t : ℝ) (ht : t ≤ b) (y : M) :
    at3 (K.flow.connection t) y = 1 := by
  have ht0 := ht.trans hb
  obtain ⟨p, hp⟩ := K.a6N t ht0
  have j4 := (K.flow.connection t).gC2
    (aXQ.acO 3 M _ _) p
    (K.au2 t ht0 p) hp
  have hab : t - 1 < t := by linarith
  let F := asr K.flow
    (show Icc (t - 1) t ⊆ Iic 0 from fun _ hs => hs.2.trans ht0)
    ordConnected_Icc ⟨t - 1, ⟨le_rfl, hab.le⟩, t, ⟨hab.le, le_rfl⟩, hab.ne⟩
  have hsec : ∀ s ∈ Icc (t - 1) t, (F.connection s).ahW := by
    intro s hs q a c
    exact (K.flow.connection s).aLF
      q (K.au2 s (hs.2.trans ht0) q) a c
  have oD := eus aXQ hab F hsec
    (show t ∈ Ioc (t - 1) t from ⟨hab, le_rfl⟩) y p
  change at3 (K.flow.connection t) y = at3 (K.flow.connection t) p
    at oD
  have hpos : 0 < at3 (K.flow.connection t) y := by
    obtain ⟨z, hz, hn⟩ := K.waW
      hb x v w hv hw hvw hzero t ht y
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨z, (a9b _ _ _).mpr hn⟩, ?_⟩
    intro heq
    exact hz (congrArg Subtype.val heq)
  omega
theorem lDM
    (t : ℝ) (ht : t ≤ b) (y : M) :
    bcv (K.flow.connection t) y = bcv (K.flow.connection b) y := by
  let : FiniteDimensional ℝ (Qb (𝓡 3) y) := by
    unfold TangentSpace
    infer_instance
  have hab : t - 1 < b := by linarith
  let F := asr K.flow
    (show Icc (t - 1) b ⊆ Iic 0 from fun _ hs => hs.2.trans hb)
    ordConnected_Icc ⟨t - 1, ⟨le_rfl, hab.le⟩, b, ⟨hab.le, le_rfl⟩, hab.ne⟩
  have hsec : ∀ s ∈ Icc (t - 1) b, (F.connection s).ahW := by
    intro s hs q a c
    exact (K.flow.connection s).aLF
      q (K.au2 s (hs.2.trans hb) q) a c
  symm
  apply Submodule.eq_of_le_of_finrank_eq
    (lyf aXQ hab F hsec y
      ⟨by linarith, ht⟩ ⟨hab.le, le_rfl⟩ ht)
  change at3 (K.flow.connection b) y = at3 (K.flow.connection t) y
  rw [K.gC1 hb x v w hv hw hvw hzero b le_rfl y,
    K.gC1 hb x v w hv hw hvw hzero t ht y]
theorem lDN
    (t : ℝ) (ht : t ≤ b) (y : M) (z u : Qb (𝓡 3) y)
    (hz : z ∈ bcv (K.flow.connection b) y) :
    (K.flow.metric t).inner y z u = (K.flow.metric b).inner y z u := by
  let q : ℝ → ℝ := fun s => (K.flow.metric s).inner y z u
  have hab : t - 1 < b := by linarith
  have hd (s : ℝ) (hs : s ∈ Icc (t - 1) b) :
      HasDerivWithinAt q 0 (Icc (t - 1) b) s := by
    have hn : (K.flow.connection s).e4 y z u = 0 := by
      apply (a9b _ _ _).mp _ u
      rw [K.lDM hb x v w hv hw hvw hzero s hs.2 y]
      exact hz
    simpa only [q, hn, mul_zero] using
      (K.flow.equation s (hs.2.trans hb) y z u).mono
        (show Icc (t - 1) b ⊆ Iic 0 from fun _ hr => hr.2.trans hb)
  have hdiff : DifferentiableOn ℝ q (Icc (t - 1) b) :=
    fun s hs => (hd s hs).differentiableWithinAt
  have hderiv (s : ℝ) (hs : s ∈ Ico (t - 1) b) :
      derivWithin q (Icc (t - 1) b) s = 0 :=
    (hd s ⟨hs.1, hs.2.le⟩).derivWithin
      (uniqueDiffOn_Icc hab s ⟨hs.1, hs.2.le⟩)
  exact (constant_of_derivWithin_zero hdiff hderiv t ⟨by linarith, ht⟩).trans
    (constant_of_derivWithin_zero hdiff hderiv b ⟨hab.le, le_rfl⟩).symm
theorem waX
    (y : M) :
    ∃ (U : Set M) (V : (q : M) → Qb (𝓡 3) q),
      IsOpen U ∧ y ∈ U ∧
      Qg (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ (T% V) U ∧
      ∀ t ≤ b, ∀ q ∈ U,
        (K.flow.metric t).inner q (V q) (V q) = 1 ∧
        (∀ z, (K.flow.connection t).e4 q (V q) z = 0) ∧
        ∀ z, (K.flow.connection t).connection V q z = 0 := by
  have abC (t : ℝ) (ht : t ≤ b) :
      Icc (t - 1) t ⊆ Iic (0 : ℝ) := fun _ hs => (hs.2.trans ht).trans hb
  let F (t : ℝ) (ht : t ≤ b) := asr K.flow (abC t ht) ordConnected_Icc
    ⟨t - 1, ⟨le_rfl, by linarith⟩, t, ⟨by linarith, le_rfl⟩, by linarith⟩
  have hsec (t : ℝ) (ht : t ≤ b) :
      ∀ s ∈ Icc (t - 1) t, ((F t ht).connection s).ahW := by
    intro s hs q a c
    exact (K.flow.connection s).aLF
      q (K.au2 s (abC t ht hs) q) a c
  obtain ⟨U, V, hU, hy, hV, hn⟩ := pco
    aXQ (by linarith : b - 1 < b) (F b le_rfl) (hsec b le_rfl)
    (K.gC1 hb x v w hv hw hvw hzero b le_rfl) y
  have aag (t : ℝ) (ht : t ≤ b) (q : M) (hq : q ∈ U) :
      V q ∈ bcv (K.flow.connection t) q := by
    rw [K.lDM hb x v w hv hw hvw hzero t ht q]
    exact (a9b _ _ _).mpr (hn q hq).2.1
  have hunit (t : ℝ) (ht : t ≤ b) (q : M) (hq : q ∈ U) :
      (K.flow.metric t).inner q (V q) (V q) = 1 := by
    rw [K.lDN hb x v w hv hw hvw hzero t ht q (V q) (V q)
      (aag b le_rfl q hq)]
    exact (hn q hq).1
  refine ⟨U, V, hU, hy, hV, fun t ht q hq => ⟨hunit t ht q hq,
    (a9b _ _ _).mp (aag t ht q hq), ?_⟩⟩
  intro z
  exact inz aXQ
    (by linarith : t - 1 < t) (F t ht) (hsec t ht) V
    (hV.contMDiffAt (hU.mem_nhds hq))
    (Filter.Eventually.mono (hU.mem_nhds hq)
      fun p hp => (a9b _ _ _).mp (aag t ht p hp))
    (Filter.Eventually.mono (hU.mem_nhds hq) fun p hp => hunit t ht p hp)
    (K.gC1 hb x v w hv hw hvw hzero t ht q) z
theorem waT :
    Nonempty (eSl (K.flow.connection b)) := by
  have hab : b - 1 < b := by linarith
  let F := asr K.flow
    (show Icc (b - 1) b ⊆ Iic 0 from fun _ hs => hs.2.trans hb)
    ordConnected_Icc ⟨b - 1, ⟨le_rfl, hab.le⟩, b, ⟨hab.le, le_rfl⟩, hab.ne⟩
  have hsec : ∀ s ∈ Icc (b - 1) b, (F.connection s).ahW := by
    intro s hs q a c
    exact (K.flow.connection s).aLF
      q (K.au2 s (hs.2.trans hb) q) a c
  have hdim := K.gC1 hb x v w hv hw hvw hzero b le_rfl
  exact ⟨{
    covering := jKJ
      aXQ hab F hsec hdim
    fSN := pcp
      aXQ hab F hsec hdim
    a0O := pcq (K.flow.connection b)
    eai := gC3 (K.flow.connection b)
    a0O_projection := pcr (K.flow.connection b)
    a0O_free := jKK (K.flow.connection b) }⟩
end PoincareMT.oz
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.gC4
variable {n : ℕ} {N U M : Type*}
  [Qc N] [Qc U] [Qc M]
  [Qf N] [Qi N] [Qf U] [Qi U]
  [Qf M] [Qi M] [T3Space N] [T3Space U] [T3Space M]
  [Qd (Qa ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
  [Qd (Qa ℝ (Fin (n + 1))) U] [Qe (𝓡 (n + 1)) ∞ U]
  [Qd (Qa ℝ (Fin (n + 1))) M] [Qe (𝓡 (n + 1)) ∞ M]
  [SecondCountableTopology N]
theorem wby
    (h : RiemannianMetric n N) (G : RiemannianMetric (n + 1) U)
    (g : RiemannianMetric (n + 1) M)
    (e : (N × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ U)
    (he : ∀ (z : N × ℝ) (v w : Qb ((𝓡 n).prod 𝓘(ℝ, ℝ)) z),
      G.inner (e z) (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) e z v)
        (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) e z w) =
          h.inner z.1 v.1 w.1 + v.2 * w.2)
    {p : U → M} (hp : Qo (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ p)
    (hsurj : Function.Surjective p)
    (hinner : ∀ (x : U) (v w : Qb (𝓡 (n + 1)) x),
      G.inner x v w = g.inner (p x)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) p x v)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) p x w))
    (d : Equiv.Perm (N × ℝ)) (l : ℝ) (hl : l ≠ 0)
    (hd : ∀ z, (d z).2 = z.2 + l) (av3 : ∀ z, p (e (d z)) = p (e z)) :
    m7 g univ ≤ h.e6 univ * ENNReal.ofReal |l| := by
  let S : Set (N × ℝ) := univ ×ˢ Icc 0 |l|
  have abC : (p ∘ e) '' S = univ :=
    wbz (p ∘ e)
      (hsurj.comp e.surjective) d l hl hd av3
  change (fun z => p (e z)) '' S = univ at abC
  have hv := jKS G g hp hinner (e '' S)
  rw [image_image, abC, auP g,
    auP G] at hv
  have aE4 := h.g6n G e he
  have hprod : G.e6 (e '' S) = h.e6 univ * ENNReal.ofReal |l| := by
    have hi : Function.Injective e := e.injective
    rw [← aE4.measure_preimage_emb e.toHomeomorph.measurableEmbedding,
      hi.preimage_image]
    simp only [S, Measure.prod_prod, Real.volume_Icc, sub_zero]
  rw [hprod] at hv
  simpa only [auP] using hv
end PoincareMT.gC4
end
end
section
noncomputable section
open Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bC7
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [Qf M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qh M]
  {K : oz 2 M}
theorem wb4
    (R : bC7 K) (p : M) :
    ∃ q : aZ → M,
      Qo (𝓡 2) (𝓡 2) ∞ q ∧ Function.Surjective q ∧
      Qj (𝓡 2) (𝓡 2) ∞ q ∧ Qy q ∧
      ∀ t ≤ 0, ∀ x (v w : Qb (𝓡 2) x),
        (K.flow.metric t).inner (q x) (mfderiv (𝓡 2) (𝓡 2) q x v)
          (mfderiv (𝓡 2) (𝓡 2) q x w) =
            (2 / (K.flow.connection 0).aF p - 2 * t) *
              (ady 2).inner x v w := by
  let : CompactSpace M := R.compact
  obtain ⟨hr, q, hq, hsurj, hlocal, d7, _⟩ :=
    gCG (K.flow.metric 0) (K.flow.connection 0)
      (R.cSs 0 le_rfl) p
  refine ⟨q, hq, hsurj, hlocal,
    isLocalHomeomorph_iff_isCoveringMap.mp hlocal.isLocalHomeomorph, ?_⟩
  intro t ht x v w
  obtain ⟨r, _, he⟩ := (bXu _).mp
    (R.cSs 0 le_rfl)
  have hscalar : (K.flow.connection 0).aF (q x) =
      (K.flow.connection 0).aF p := (he _).trans (he _).symm
  have hm : (K.flow.metric 0).inner (q x) (mfderiv (𝓡 2) (𝓡 2) q x v)
      (mfderiv (𝓡 2) (𝓡 2) q x w) =
        (2 / (K.flow.connection 0).aF p) * (ady 2).inner x v w := by
    apply (mul_left_cancel₀ hr.ne')
    rw [d7]
    field_simp
  rw [K.flow.pcP R.cSs t ht,
    hscalar, hm]
  field_simp
theorem wb5
    (R : bC7 K) :
    ∃ c : ℝ, 0 < c ∧ ∃ (F : bvZ) (q : aZ → M),
      Qo (𝓡 2) (𝓡 2) ∞ q ∧ Function.Surjective q ∧
      Qj (𝓡 2) (𝓡 2) ∞ q ∧ Qy q ∧
      (∀ t ≤ 0, ∀ x (v w : Qb (𝓡 2) x),
        (K.flow.metric t).inner (q x) (mfderiv (𝓡 2) (𝓡 2) q x v)
          (mfderiv (𝓡 2) (𝓡 2) q x w) = (F.metric t).inner x v w) ∧
      ∀ t ≤ 0, ∀ x (v w : Qb (𝓡 2) x),
        (F.metric t).inner x v w = (c - 2 * t) * (ady 2).inner x v w := by
  classical
  let p : M := Classical.choice inferInstance
  have hc : 0 < 2 / (K.flow.connection 0).aF p := by
    obtain ⟨c, hc, he⟩ := (bXu _).mp
      (R.cSs 0 le_rfl)
    rw [he p]
    positivity
  obtain ⟨q, hq, hsurj, hlocal, hcover, d7⟩ :=
    R.wb4 p
  let gs := fun t => (K.flow.metric t).atF q hlocal
  have aeV (t : ℝ) (ht : t ≤ 0) :
      aC7 (gs t) (gs t).abj := by
    obtain ⟨c, hc, kq⟩ := R.cSs t ht
    refine ⟨c, hc, fun x v w hv hw hvw => ?_⟩
    rw [(gs t).abj.cyk
      (K.flow.connection t) isOpen_univ hq.contMDiffOn
      (fun _ _ _ _ => rfl) (Set.mem_univ x)]
    exact kq (q x) _ _ hv hw hvw
  have hanti (t : ℝ) (ht : t ≤ 0) (x : aZ)
      (v w : Qb (𝓡 2) x) :
      (gs t).inner (-x) (mfderiv (𝓡 2) (𝓡 2) (fun y : aZ => -y) x v)
        (mfderiv (𝓡 2) (𝓡 2) (fun y : aZ => -y) x w) =
          (gs t).inner x v w := by
    change (K.flow.metric t).inner (q (-x))
      (mfderiv (𝓡 2) (𝓡 2) q (-x)
        (mfderiv (𝓡 2) (𝓡 2) (fun y : aZ => -y) x v))
      (mfderiv (𝓡 2) (𝓡 2) q (-x)
        (mfderiv (𝓡 2) (𝓡 2) (fun y : aZ => -y) x w)) =
      (K.flow.metric t).inner (q x) (mfderiv (𝓡 2) (𝓡 2) q x v)
        (mfderiv (𝓡 2) (𝓡 2) q x w)
    rw [d7 t ht, d7 t ht]
    have hneg : (av0 (LinearIsometryEquiv.neg ℝ) : aZ → aZ) =
        fun y => -y := rfl
    have hm := fDf (LinearIsometryEquiv.neg ℝ) x v w
    rw [hneg] at hm
    rw [hm]
  exact ⟨2 / (K.flow.connection 0).aF p, hc, {
    metric := gs
    connection := fun t => (gs t).abj
    round := aeV
    v54 := hanti
  }, q, hq, hsurj, hlocal, hcover, (fun _ _ _ _ _ => rfl), d7⟩
theorem wa2 [Ja M]
    (R : bC7 K) :
    ∃ c : ℝ, 0 < c ∧ ∃ (F : bvZ) (q : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ M),
      (∀ t ≤ 0, ∀ x (v w : Qb (𝓡 2) x),
        (K.flow.metric t).inner (q x) (mfderiv (𝓡 2) (𝓡 2) q x v)
          (mfderiv (𝓡 2) (𝓡 2) q x w) = (F.metric t).inner x v w) ∧
      ∀ t ≤ 0, ∀ x (v w : Qb (𝓡 2) x),
        (F.metric t).inner x v w = (c - 2 * t) * (ady 2).inner x v w := by
  obtain ⟨c, hc, F, q, _, _, hlocal, hcover, d7, jg⟩ :=
    R.wb5
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (Qa ℝ (Fin 2)) M
  let : Qh aZ := by
    apply isConnected_iff_connectedSpace.mp
    apply isConnected_sphere _ _ (by norm_num)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact ⟨c, hc, F, hlocal.diffeomorphOfBijective
    (Poincare.Topology.d2q hcover), d7, jg⟩
end PoincareMT.bC7
end
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.bfV
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
  {K : oz 3 M}
theorem eR8 (C : bfV K)
    {t : ℝ} (ht : t ≤ 0) (p : M) :
    0 < (K.flow.connection t).aF p ∧
      ∃ a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ,
        ∀ (x : aZ) (v w : Qb (𝓡 2) x),
          (K.flow.connection t).aF p * (C.sphere.metric t).inner (a x)
            (mfderiv (𝓡 2) (𝓡 2) a x v) (mfderiv (𝓡 2) (𝓡 2) a x w) =
              2 * (Poincare.Geometry.Riemannian.akh.ady 2).inner x v w := by
  have heq : (K.flow.connection t).aF p =
      (C.sphere.connection t).aF (C.identification.symm p).1 := by
    simpa only [C.identification.apply_symm_apply] using
      (C.sphere.metric t).d34 (K.flow.metric t)
        (C.sphere.connection t) (K.flow.connection t) C.identification
        (C.bTz t ht) (C.identification.symm p)
  obtain ⟨hpos, q, _, _, hlocal, d7, _⟩ :=
    gCG (C.sphere.metric t)
      (C.sphere.connection t) (C.sphere.round t ht) (C.identification.symm p).1
  let a := Poincare.Geometry.Manifold.g59 q hlocal
  refine ⟨heq.symm ▸ hpos, a, ?_⟩
  intro x v w
  rw [heq]
  exact d7 x v w
end PoincareMT.bfV
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
open Poincare.Riemannian.ayY
namespace PoincareMT.d9
variable {M : Type*} [Qv M] [T3Space M] [Qh M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qi M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem wiY
    (D : aO g) (hc : mC g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    {ray : ℝ → M} (acX : a3Q ray) :
    ∀ᵐ x ∂g.e6, x ∈ N.carrier →
      |mvfderiv (𝓡 3) (aiH ray) x
        (D.gradient (fun y => (N.dD y).2) x)| ≤
        (N.scale * Real.sqrt (1 - N.epsilon))⁻¹ := by
  filter_upwards [g.wiQ D hc hdist acX] with x hx
  intro hxc
  calc
    _ ≤ g.cV x (D.gradient (aiH ray) x) *
        g.cV x (D.gradient (fun y => (N.dD y).2) x) :=
      D.b4x _ _ _
    _ = g.cV x (D.gradient (fun y => (N.dD y).2) x) := by
      rw [hx, one_mul]
    _ ≤ _ := N.wiW D hxc
theorem wiF
    (D : aO g) (hc : mC g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    {ray : ℝ → M} (acX : a3Q ray)
    {φ : ℝ → ℝ} (hφ : Qm ℝ ∞ φ) :
    ∀ᵐ x ∂g.e6, x ∈ N.carrier →
      |mvfderiv (𝓡 3) (aiH ray) x (D.gradient (N.boK φ) x)| ≤
        |deriv φ (N.dD x).2| *
          (N.scale * Real.sqrt (1 - N.epsilon))⁻¹ := by
  filter_upwards [N.wiY D hc hdist acX] with x hx
  intro hxc
  rw [N.fgU D hφ hxc, map_smul, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hx hxc) (abs_nonneg _)
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
open Poincare.Riemannian.ayY
namespace PoincareMT.d9
variable {M : Type*} [Qv M] [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qi M]
  [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : d9 g)
omit [Qv M] in
theorem pfT
    {F : ℝ → ℝ} (hF : Measurable F)
    {κ : ℝ}
    {Q : M → ℝ}
    (hpoint : ∀ᵐ x ∂(g.e6.restrict N.carrier),
      κ * F (N.dD x).2 ≤ Q x) :
    ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon)) ^ 3 *
        (cbJ *
          ∫⁻ t in Ioo (-N.epsilon⁻¹) N.epsilon⁻¹,
            ENNReal.ofReal (κ * F t)) ≤
      ∫⁻ x in N.carrier, ENNReal.ofReal (Q x) ∂g.e6 := by
  have hFκ : Measurable (fun t : ℝ => κ * F t) := hF.const_mul κ
  have aDT : Measurable (fun t : ℝ => ENNReal.ofReal (κ * F t)) :=
    hFκ.ennreal_ofReal
  have z9 := N.pfS aDT
  have hmono :
      (∫⁻ x in N.carrier,
          ENNReal.ofReal (κ * F (N.dD x).2) ∂g.e6) ≤
        ∫⁻ x in N.carrier, ENNReal.ofReal (Q x) ∂g.e6 := by
    apply lintegral_mono_ae
    filter_upwards [hpoint] with x hx
    exact ENNReal.ofReal_le_ofReal hx
  exact z9.1.trans hmono
end PoincareMT.d9
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal
open Poincare.Riemannian.ayY
namespace PoincareMT.d9
variable {M : Type*} [Qv M] [Qh M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qi M] {g : RiemannianMetric 3 M}
theorem whD (N : d9 g)
    (D : aO g) (hc : mC g)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    {ray : ℝ → M} (acX : a3Q ray)
    (hε : N.epsilon ≤ 1 / 4)
    (hN : N.epsilon ≤ 1 / (4 * a7X * (2 * Real.pi + 2)))
    {A B : Set M} (hA : IsOpen A) (cW : frontier A = N.lK)
    (hAc : Qp (closure A))
    (kF :
      (N.region (-N.epsilon⁻¹) 0 ⊆ A ∧ N.region 0 N.epsilon⁻¹ ⊆ B) ∨
      (N.region (-N.epsilon⁻¹) 0 ⊆ B ∧ N.region 0 N.epsilon⁻¹ ⊆ A))
    {x : M} (hx : x ∈ N.carrier) (gwf : |(N.dD x).2| ≤ 1)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (aiH ray) x) :
    ∃ (L : ℝ) (γ : ℝ → M) (σ : ℝ),
      0 < L ∧ N.scale / (100 * N.epsilon) < L ∧ |σ| = 1 ∧ γ 0 = x ∧
      g.og γ (Icc 0 L) ∧ MapsTo γ (Icc 0 L) N.carrier ∧
      (∀ t ∈ Icc 0 L,
        g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) = 1) ∧
      (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
        g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) ∧
      (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, s ≤ t →
        ENNReal.ofReal (t - s) ≤ adk g N.carrier (γ s) (γ t)) ∧
      (∀ t ∈ Icc 0 L, aiH ray (γ t) = aiH ray x - t) ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 1 = -D.gradient (aiH ray) (γ 0) ∧
      γ L ∉ A ∧
      (N.dD (γ L)).2 = σ / (2 * N.epsilon) ∧
      ((N.region (-N.epsilon⁻¹) 0 ⊆ A ∧ N.region 0 N.epsilon⁻¹ ⊆ B ∧ σ = 1) ∨
        (N.region (-N.epsilon⁻¹) 0 ⊆ B ∧ N.region 0 N.epsilon⁻¹ ⊆ A ∧ σ = -1)) ∧
      σ * (N.dD (γ 0)).2 < σ * (N.dD (γ L)).2 := by
  have hi : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have ha : -N.epsilon⁻¹ < -N.epsilon⁻¹ / 2 := by linarith
  have hb : N.epsilon⁻¹ / 2 < N.epsilon⁻¹ := by linarith
  let K := closure A ∪ N.cO ''
    (univ ×ˢ Icc (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2))
  have hK : Qp K := hAc.union (N.aOz ha hb)
  obtain ⟨T, γ, hT, _, hγ0, hout, hγ, oM, hmin, atI, oC⟩ :=
    g.whE D hc hdist acX hf hK 0
  have hstart : γ 0 ∈ N.carrier := hγ0.symm ▸ hx
  have cg5 : |(N.dD (γ 0)).2| ≤ 1 := hγ0.symm ▸ gwf
  obtain ⟨L, hL, atN, o7, lFI, _⟩ :=
    N.whF hT.le hε hγ oM hstart cg5
      (fun h => hout (Or.inr h))
  have hsub : Icc 0 L ⊆ Icc 0 T := fun _ ht => ⟨ht.1, ht.2.trans hL.2⟩
  have d7 : ces γ (Icc 0 T) := by
    intro s hs t ht
    rw [hdist, hmin s hs t ht, ENNReal.toReal_ofReal (abs_nonneg _)]
  obtain ⟨σ, hσ, mJ⟩ : ∃ σ : ℝ, |σ| = 1 ∧
      (N.dD (γ L)).2 = σ / (2 * N.epsilon) := by
    rcases (abs_eq (show 0 ≤ N.epsilon⁻¹ / 2 by positivity)).mp lFI with hp | hn
    · refine ⟨1, by norm_num, ?_⟩
      rw [hp]
      simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
    · refine ⟨-1, by norm_num, ?_⟩
      rw [hn]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
  have hsign := N.whG hdist hN hA cW kF d7
    (fun h => hout (Or.inl (subset_closure h))) hstart cg5
    ⟨hL.1.le, hL.2⟩ (o7 ⟨hL.1.le, le_rfl⟩) hσ mJ
  have j6 := N.jLp hdist hN hA cW d7
    (fun h => hout (Or.inl (subset_closure h))) hstart cg5
    ⟨hL.1.le, hL.2⟩ (o7 ⟨hL.1.le, le_rfl⟩) hσ mJ
  refine ⟨L, γ, σ, hL.1, atN, hσ, hγ0, (fun t ht => hγ t (hsub ht)),
    o7, (fun t ht => oM t (hsub ht)),
    (fun s hs t ht => hmin s (hsub hs) t (hsub ht)), ?_,
    (fun t ht => atI t (hsub ht)), oC, j6, mJ, hsign, ?_⟩
  · intro s hs t ht hst
    have whH : g.edist (γ s) (γ t) = ENNReal.ofReal (t - s) := by
      rw [hmin s (hsub hs) t (hsub ht), abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    rw [← whH]
    apply le_sInf
    rintro l ⟨η, hη, hη0, hη1, _, rfl⟩
    let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    exact Manifold.riemannianEDist_le_pathELength hη hη0 hη1 zero_le_one
  · have hi4 : 4 ≤ N.epsilon⁻¹ := by
      rw [inv_eq_one_div]
      exact (le_div_iff₀ N.epsilon_pos).mpr (by linarith)
    rcases hsign with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · have heq : (1 : ℝ) / (2 * N.epsilon) = N.epsilon⁻¹ / 2 := by
        simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
      rw [mJ, heq]
      nlinarith [(abs_le.mp cg5).2]
    · have heq : (-1 : ℝ) / (2 * N.epsilon) = -(N.epsilon⁻¹ / 2) := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      rw [mJ, heq]
      nlinarith [(abs_le.mp cg5).1]
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qf M] [Qi M] [T3Space M] [SecondCountableTopology M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem pGH
    (g : RiemannianMetric n M) (D : aO g) (p₀ p : M)
    {A R r K v : ℝ} (hn : 1 ≤ n) (hK : 0 ≤ K)
    (hA : 0 < A) (hr : 0 < r) (hv : 0 < v)
    (hAR : A ≤ R) (hAr : A + r ≤ R)
    (hp : p ∈ g.ball p₀ A)
    (hcompact : IsCompact (closure (g.ball p₀ (5 * R))))
    (kq : ∀ x ∈ g.ball p₀ (5 * R), D.iQ x ≤ K)
    (hvol : ENNReal.ofReal v ≤ g.e6 (g.ball p₀ r)) :
    let ρ := bz2 n K R v
    0 < ρ ∧ ρ < R ∧
      ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      ∃ Φ : PartialDiffeomorph (𝓡 n) (𝓡 n)
          (EuclideanSpace ℝ (Fin n)) M ∞,
        Φ.source = Metric.ball 0 ρ ∧ Φ.target = g.ball p ρ ∧ Φ 0 = p ∧
        (∀ a b, g.c7 (extChartAt (𝓡 n) p).symm
          (extChartAt (𝓡 n) p p) (L a) (L b) = inner ℝ a b) ∧
        HasFDerivAt (fun w => extChartAt (𝓡 n) p (Φ w))
          L.toContinuousLinearMap 0 ∧
        (∀ w ∈ Metric.ball 0 R,
          g.og (fun t => Φ (t • w))
            {t : ℝ | t • w ∈ Metric.ball 0 R}) ∧
        ∀ w ∈ Metric.ball 0 ρ,
          g.edist p (Φ w) = ENNReal.ofReal ‖w‖ := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  have aja : 0 < R := lt_of_lt_of_le hA hAR
  have hbase : g.ball p₀ r ⊆ g.ball p R := by
    intro x hx
    change g.edist p x < ENNReal.ofReal R
    have adp := Manifold.riemannianEDist_triangle
      (I := 𝓡 n) (x := p) (y := p₀) (z := x)
    have mnr : g.edist p₀ p < ENNReal.ofReal A := by
      change g.edist p₀ p < ENNReal.ofReal A at hp
      exact hp
    have fJF : g.edist p p₀ < ENNReal.ofReal A := by
      simpa only [edist, Manifold.riemannianEDist_comm] using mnr
    have hsum' : ENNReal.ofReal A + ENNReal.ofReal r ≤ ENNReal.ofReal R := by
      rw [← ENNReal.ofReal_add hA.le hr.le]
      exact ENNReal.ofReal_le_ofReal hAr
    exact (adp.trans_lt (by simpa only [edist,
      Manifold.riemannianEDist_comm] using
        (ENNReal.add_lt_add fJF hx))).trans_le hsum'
  have zl9 : ENNReal.ofReal v ≤ g.e6 (g.ball p R) :=
    hvol.trans (measure_mono hbase)
  have abo : g.ball p (2 * R) ⊆ g.ball p₀ (5 * R) := by
    intro x hx
    change g.edist p₀ x < ENNReal.ofReal (5 * R)
    have adp := Manifold.riemannianEDist_triangle
      (I := 𝓡 n) (x := p₀) (y := p) (z := x)
    have hsum : g.edist p₀ p + g.edist p x <
        ENNReal.ofReal A + ENNReal.ofReal (2 * R) := by
      have mnr : g.edist p₀ p < ENNReal.ofReal A := by
        change g.edist p₀ p < ENNReal.ofReal A at hp
        exact hp
      exact ENNReal.add_lt_add mnr hx
    have hsum' : ENNReal.ofReal A + ENNReal.ofReal (2 * R) ≤
        ENNReal.ofReal (5 * R) := by
      rw [← ENNReal.ofReal_add hA.le (mul_nonneg (by norm_num) aja.le)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith
    exact (adp.trans_lt hsum).trans_le hsum'
  have zma : IsCompact (closure (g.ball p (2 * R))) :=
    hcompact.of_isClosed_subset isClosed_closure (closure_mono abo)
  have zmb : ∀ x ∈ g.ball p (2 * R), D.iQ x ≤ K := by
    intro x hx
    exact kq x (abo hx)
  exact g.jnz D p hn hK
    aja hv zma zmb zl9
end PoincareMT.RiemannianMetric
namespace PoincareMT.axa
open Filter
theorem zmc
    {n : ℕ} {T' T : ℝ}
    (H : axa n T' T)
    (hn : 1 ≤ n) {A : ℝ} (hA : 0 < A) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ k in atTop,
      let C := H.sequence.carrier k
      let F := H.sequence.flow k
      letI : TopologicalSpace C.carrier := C.topologicalSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
      ∀ p ∈ F.azx A,
        ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
        ∃ Φ : PartialDiffeomorph (𝓡 n) (𝓡 n)
            (EuclideanSpace ℝ (Fin n)) C.carrier ∞,
          Φ.source = Metric.ball 0 ρ ∧ Φ.target = (F.w9 0).ball p ρ ∧
          Φ 0 = p ∧
          (∀ a b, (F.w9 0).c7
            (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p p)
            (L a) (L b) = inner ℝ a b) ∧
          HasFDerivAt (fun w => extChartAt (𝓡 n) p (Φ w))
            L.toContinuousLinearMap 0 ∧
          (∀ w ∈ Metric.ball 0 ρ,
            (F.w9 0).og (fun t => Φ (t • w))
              {t : ℝ | t • w ∈ Metric.ball 0 ρ}) ∧
          ∀ w ∈ Metric.ball 0 ρ,
            (F.w9 0).edist p (Φ w) = ENNReal.ofReal ‖w‖ := by
  obtain ⟨r₀, κ, hr₀, hκ, hvol⟩ := H.zlH
  let R : ℝ := A + r₀ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨K, hK, kq⟩ := H.j4k (5 * R) (by positivity)
  let ρ := RiemannianMetric.bz2 n K R (κ * r₀ ^ n)
  have hρR : ρ < R := RiemannianMetric.dOe n K hR _
  refine ⟨ρ, RiemannianMetric.dyU n K hR _, ?_⟩
  filter_upwards [hvol, kq, H.dpo (5 * R) (by positivity)]
    with k mg5 chw edP
  let C := H.sequence.carrier k
  let F := H.sequence.flow k
  let : TopologicalSpace C.carrier := C.topologicalSpace
  let : MeasurableSpace C.carrier := C.measurableSpace
  let : BorelSpace C.carrier := C.borelSpace
  let : T3Space C.carrier := C.t3Space
  let : SecondCountableTopology C.carrier := C.abd
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrier := C.chartedSpace
  let : IsManifold (𝓡 n) ∞ C.carrier := C.isManifold
  dsimp only
  intro p hp
  obtain ⟨_, _, L, Φ, hsource, htarget, hΦ0, hL, zmd, ow, hdist⟩ :=
    RiemannianMetric.pGH
      (F.w9 0) (F.flow.connection 0) F.base p (K := K)
      (v := κ * r₀ ^ n) (A := A) (R := R) (r := r₀) hn hK hA hr₀
      (by positivity) (by dsimp [R]; linarith) (by dsimp [R]; linarith) hp
      edP (chw 0 H.aTF) mg5
  refine ⟨L, Φ, hsource, htarget, hΦ0, hL, zmd, ?_, hdist⟩
  intro w hw t ht
  exact ow w (Metric.ball_subset_ball hρR.le hw) t
    (Metric.ball_subset_ball hρR.le ht)
end PoincareMT.axa
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.oY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
theorem dlN
    (F : bY n M (Set.Icc a b))
    (hcompact : Qp (Set.univ : Set M))
    {k : ℕ} (T : ℝ → r6 n M k)
    (hT : ∀ s, vX (T s))
    (aLS : ∀ U : Set M, IsOpen U →
      ∀ X : Fin k → (y : M) → Qb (𝓡 n) y,
        (∀ i, Qg (𝓡 n)
          ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
          (T% (X i)) U) →
        Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M => T p.1 p.2 (fun i => X i p.2))
          (Set.Icc a b ×ˢ U)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc a b, ∀ x : M,
      ∀ v : Fin k → Qb (𝓡 n) x,
        (∀ i, (F.metric t).cV x (v i) ≤ 1) →
          |T t x v| ≤ K := by
  have hnonneg (p : ℝ × M) :
      0 ≤ (F.metric p.1).acp (T p.1) p.2 :=
    Real.sqrt_nonneg _
  have yT (p : ℝ × M) :
      Real.sqrt (((F.metric p.1).acp (T p.1) p.2) ^ 2) =
        (F.metric p.1).acp (T p.1) p.2 :=
    Real.sqrt_sq (hnonneg p)
  have afe : Qr
      (fun p : ℝ × M => (F.metric p.1).acp (T p.1) p.2)
      (Set.Icc a b ×ˢ Set.univ) := by
    simpa only [yT] using
      (aaH.jyJ F T hT aLS).continuousOn.sqrt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hcompact).exists_bound_of_continuousOn
    afe
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ht x v hv
  have hnorm : (F.metric t).acp (T t) x ≤ C := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hnonneg (t, x))] using
      hC (t, x) ⟨ht, mem_univ x⟩
  obtain ⟨A, hA⟩ := (hT t).1 x
  have hprod : (∏ i, (F.metric t).cV x (v i)) ≤ 1 :=
    Finset.prod_le_one (fun i _ => Real.sqrt_nonneg _)
      (fun i _ => hv i)
  calc
    |T t x v| ≤ (F.metric t).acp (T t) x *
        ∏ i, (F.metric t).cV x (v i) :=
      bSa (F.metric t) (T t) x A hA v
    _ ≤ (F.metric t).acp (T t) x * 1 :=
      mul_le_mul_of_nonneg_left hprod (hnonneg (t, x))
    _ ≤ max C 0 := by simpa only [mul_one] using hnorm.trans (le_max_left C 0)
theorem jqo
    (F : bY n M (Set.Icc a b))
    (hcompact : Qp (Set.univ : Set M)) :
    ∃ K0 K1 K2 : ℝ,
      (0 ≤ K0 ∧ 0 ≤ K1 ∧ 0 ≤ K2) ∧
        awg F K0 K1 K2 := by
  obtain ⟨K0, hK0, h0⟩ := dlN F hcompact
    (fun t => (F.connection t).wX)
    (fun t => aaH.isSmoothCovariantTensor_riemannEvaluation
      (F.connection t))
    (fun U hU X hX => aaH.epW
      F hU X hX)
  obtain ⟨K1, hK1, h1⟩ := dlN F hcompact
    (fun t => (F.connection t).j7
      (F.connection t).v9)
    (fun t => aaH.aBA
      (F.connection t)
      (aaH.isSmoothCovariantTensor_ricciEvaluation
        (F.connection t)))
    (fun U hU X hX => aaH.fHR
      F (fun t => aaH.isSmoothCovariantTensor_ricciEvaluation
        (F.connection t))
      (fun V hV Y hY => aaH.contMDiffOn_flow_ricciEvaluation
        F hV hY) hU hX)
  obtain ⟨K2, hK2, h2⟩ := dlN F hcompact
    (fun t => (F.connection t).v9)
    (fun t => aaH.isSmoothCovariantTensor_ricciEvaluation
      (F.connection t))
    (fun U hU X hX => aaH.contMDiffOn_flow_ricciEvaluation
      F hU hX)
  refine ⟨K0, K1, K2, ⟨hK0, hK1, hK2⟩, ?_⟩
  refine ⟨h0, h1, ?_⟩
  intro t ht x v w hv hw
  apply h2 t ht x ![v, w]
  intro i
  fin_cases i
  · exact hv
  · exact hw
end PoincareMT.oY
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
def a5A.cast {S : aPQ.{u}}
    {U : l5.{u}} {C₁ C₂ : aAY U}
    (h : C₁ = C₂) (x : a5A S C₁) : a5A S C₂ := h ▸ x
theorem a5A.u3j {S : aPQ.{u}}
    {U : l5.{u}} {C₁ C₂ : aAY U}
    (h : C₁ = C₂) (x : a5A S C₁) :
    HEq (x.cast h).alpha x.alpha := by subst C₂; rfl
theorem a5A.u3u {S : aPQ.{u}}
    (B : aGH.{u})
    {U : l5.{u}} {C₁ C₂ : aAY U}
    (h : C₂ = C₁) (x : a5A S C₁) :
    bIH B C₁.basepoint C₂.basepoint
      (bAt (jAg C₁ C₂ h))
      x.alpha (x.cast h.symm).alpha := by
  subst C₂
  exact lkc B C₁.basepoint x.alpha
variable {g₀ : k5} {D : ayb.{u} g₀}
  {W : aFb D.flow} {T : ℝ}
  {P : aMw D.flow T W}
  {K : aO9 D} {C : aRf D K}
  (H : aUv D W P K C)
  (B : aGH.{u})
  (A : baw D W P K C H B)
  (S : aPQ.{u})
  (t : Set.Icc (0 : ℝ) T) (ht : t.1 ∈ D.flow.lG)
  (hpost : Nonempty (D.flow.slice t.1).carrier)
  (hdelta : D.flow.parameters.delta t.1 < bST D.flow.aj5)
  (hh : D.flow.parameters.h t.1 < bSU D.flow.aj5)
def oNj
    (x : a5A S (P.component (b07 t ht hpost))) :
    a5A S (H.aEw t ht hpost).parent :=
  x.cast (eq_of_heq (H.jAh t ht hpost)).symm
noncomputable def icU
    (x : a5A S (P.component (b07 t ht hpost))) :
    a5A S (H.aEw t ht hpost).child :=
  oNi S B (H.aEw t ht hpost)
    (A.cH3 t ht hpost hdelta hh) (oNj H S t ht hpost x)
noncomputable def oNa
    (x : a5A S (P.component (b07 t ht hpost))) :
    a5A S (P.component t) :=
  (icU H B A S t ht hpost hdelta hh x).cast
    (eq_of_heq (H.lkg t ht hpost))
theorem u3l
    (x : a5A S (P.component (b07 t ht hpost)))
    (s : Set.Icc (0 : ℝ) T)
    (hs : (D.flow.event t.1 ht).kQ < s.1)
    (hJ : Disjoint D.flow.lG (Set.Ioc (D.flow.event t.1 ht).kQ s.1))
    (y : a5A S (P.component s))
    (l7 : bIH B
      (P.component (b07 t ht hpost)).basepoint (P.component s).basepoint
      (bAt
        (P.bhi (b07 t ht hpost) s hs hJ)) x.alpha y.alpha)
    (f : C((H.aEw t ht hpost).parent.carrier.carrier,
      (H.aEw t ht hpost).child.carrier.carrier))
    (hsmooth : Qo (𝓡 3) (𝓡 3) ∞ f)
    (hbase : f (H.aEw t ht hpost).parent.basepoint =
      (A.cH3 t ht hpost hdelta hh).comparison.da0)
    (hmap : ∀ alpha, aBg (n := 3) f hbase alpha =
      aBg (A.cH3 t ht hpost hdelta hh).comparison.map
        (A.cH3 t ht hpost hdelta hh).comparison.based alpha) :
    bIH B (P.component s).basepoint
      (H.aEw t ht hpost).child.basepoint
      (f.comp (bAt
        (esI H t ht hpost s hs hJ)))
      y.alpha (icU H B A S t ht hpost hdelta hh x).alpha := by
  have wL := oM4 S B
    (P.bhi (b07 t ht hpost) s hs hJ)
    (S.core (P.component (b07 t ht hpost)).compact
      (P.component (b07 t ht hpost)).connected
      (P.component (b07 t ht hpost)).basepoint x.aRI) l7
  have bkd := x.u3u B (eq_of_heq (H.jAh t ht hpost))
  have ae3 := u3t S B (H.aEw t ht hpost)
    (A.cH3 t ht hpost hdelta hh) (oNj H S t ht hpost x)
    f hsmooth hbase hmap
  exact jAc B (jAc B wL bkd) ae3
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
noncomputable def u18
    {g₀ : k5} (D : ayb.{u} g₀)
    (W : aFb D.flow) {T : ℝ}
    (P : aMw D.flow T W)
    (K : aO9 D) (C : aRf D K)
    (H : aUv D W P K C)
    (B : aGH.{u})
    (A : baw D W P K C H B)
    (S : aPQ.{u}) (ag7 : b5R.{u} S.quotient)
    {aoN : aLi.{u}}
    (ari : a1z ag7.toaVC aoN)
    (aPI : bR3.{u})
    (bAs : daU ag7.toaVC aPI ari)
    (hscalar : esu D.flow (Set.Icc 0 T))
    (slice : ∀ s, b05 S.quotient (P.component s))
    (aEL : ∀ s, (slice s).a8A = D.flow.metric s.1)
    (alR : ∀ (a b : Set.Icc (0 : ℝ) T) (hab : a.1 < b.1)
      (hJ : Disjoint D.flow.lG (Set.Ioc a.1 b.1)),
      bIH B (P.component a).basepoint (P.component b).basepoint
        (bAt (P.bhi a b hab hJ))
        (slice a).alpha (slice b).alpha)
    (events : ∀ (t : Set.Icc (0 : ℝ) T) (ht : t.1 ∈ D.flow.lG)
      (hpost : Nonempty (D.flow.slice t.1).carrier)
      (hd : D.flow.parameters.delta t.1 < bST D.flow.aj5)
      (hh : D.flow.parameters.h t.1 < bSU D.flow.aj5)
      (eta : ℝ) (jh : 0 < eta),
      gw1 B A S.quotient t ht hpost hd hh eta jh) :
    boD D W P K C H B A S.quotient ag7.toaVC ari where
  fNa := D.flow.ao7 P.bhj
  slice := slice
  oMj := aEL
  icF := fgb D P
  u0O := oMT D P
  oMk := u1S D P
  width := fun s => bdN S.quotient (slice s).metric
    (P.component s).basepoint (slice s).alpha
  jzP := fun _ => rfl
  d7I := fun s => sInf (Set.range (slice s).connection.aF)
  oMl := fun _ => rfl
  clO := by
    intro s
    apply le_csInf (show (Set.range (slice s).connection.aF).Nonempty from
      ⟨_, (P.component s).basepoint, rfl⟩)
    rintro _ ⟨x, rfl⟩
    have heq := (slice s).connection.av9
      (D.flow.connection s.1) isOpen_univ (P.component s).aBh.contMDiffOn
      (fun y _ v w => ?_) (Set.mem_univ x)
    · rw [heq]
      exact hscalar s.1 s.2 (P.afN s.2) _
    · rw [← aEL s]
      exact ((slice s).amg y v w).symm
  esz := u2c (g₀ := g₀) P
  icG := by
    intro a b ha hab hb hJ
    exact u2q
      (P.component ⟨a, ha, hab.le.trans hb⟩) S (slice ⟨a, ha, hab.le.trans hb⟩)
      ag7.toaVC ari aPI bAs (fgb D P ha hab hb hJ)
      _ D.flow.lG ha hab hb hJ
      (u2v D P S B ag7 slice aEL alR ha hab hb hJ)
  dQW := events
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Generalized.asS
theorem calibrated_ball_lower_bound_of_tangentNorm_comparison
    {n : ℕ} {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [T3Space M] [SecondCountableTopology M] [Qf M] [Qi M]
    (g h : RiemannianMetric n M) (p : M) {C v r : ℝ}
    (hC : 1 ≤ C) (hv : 0 ≤ v) (hr : 0 < r) (hr1 : r ≤ 1)
    (yI : ∀ q (w : Qb (𝓡 n) q),
      h.cV q w ≤ C * g.cV q w)
    (aEm : ∀ q (w : Qb (𝓡 n) q),
      g.cV q w ≤ C * h.cV q w)
    (z9 : ∀ s : ℝ, 0 < s → s ≤ 1 →
      ENNReal.ofReal (v * s ^ n) ≤ m7 g (g.ball p s)) :
    ENNReal.ofReal ((v / C ^ (2 * n)) * r ^ n) ≤
      m7 h (h.ball p r) := by
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hC0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hCp).ne'
  have hdist (q : M) : h.edist p q ≤ ENNReal.ofReal C * g.edist p q := by
    apply g.d36 h
      (F := id) contMDiff_id hCp _ p q
    intro z w
    simpa only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply] using yI z w
  have hball : g.ball p (r / C) ⊆ h.ball p r := by
    intro q hq
    have hlt := ENNReal.mul_lt_mul_right hC0 ENNReal.ofReal_ne_top hq
    have heq : ENNReal.ofReal C * ENNReal.ofReal (r / C) = ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_mul hCp.le, mul_div_cancel₀ r hCp.ne']
    exact (hdist q).trans_lt (hlt.trans_eq heq)
  have aE4 : m7 g (g.ball p (r / C)) ≤
      ENNReal.ofReal C ^ n * m7 h (g.ball p (r / C)) := by
    have hopen : IsOpen (g.ball p (r / C)) := by
      let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      let : Qx (Qa ℝ (Fin n))
          (Qb (𝓡 n) : M → Type _) :=
        ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
      let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
      have hc : Continuous (fun q => g.edist p q) := continuous_const.edist continuous_id
      exact isOpen_lt hc continuous_const
    rw [auP, auP]
    have hm := h.ckW g (OpenPartialHomeomorph.refl M)
      isOpen_univ (subset_refl _) contMDiff_id.contMDiffOn hCp
      (fun q _ w => by
        change g.cV q (mfderiv (𝓡 n) (𝓡 n) id q w) ≤ C * h.cV q w
        simpa only [mfderiv_id, ContinuousLinearMap.id_apply] using aEm q w)
      hopen.measurableSet (subset_univ _)
    change g.e6 (id '' g.ball p (r / C)) ≤ _ at hm
    simpa only [image_id] using hm
  have cQ : 0 < r / C := div_pos hr hCp
  have dOX : r / C ≤ 1 := (div_le_iff₀ hCp).mpr (by simpa only [one_mul] using hr1.trans hC)
  have hleft : 0 ≤ (v / C ^ (2 * n)) * r ^ n :=
    mul_nonneg (div_nonneg hv (pow_nonneg hCp.le _)) (pow_nonneg hr.le _)
  apply (ENNReal.mul_le_mul_iff_right (pow_ne_zero n hC0)
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).mp
  calc
    _ = ENNReal.ofReal (v * (r / C) ^ n) := by
      rw [← ENNReal.ofReal_pow hCp.le, ← ENNReal.ofReal_mul' hleft]
      congr 1
      rw [div_pow, show 2 * n = n + n by omega, pow_add]
      field_simp
    _ ≤ m7 g (g.ball p (r / C)) := z9 _ cQ dOX
    _ ≤ ENNReal.ofReal C ^ n * m7 h (g.ball p (r / C)) := aE4
    _ ≤ _ := mul_le_mul_right (measure_mono hball) _
theorem u5U
    (n : ℕ) (hn : 0 < n) (omega : ℝ) (a5f : 0 < omega) :
    ∃ kappa : ℝ, 0 < kappa ∧
      ∀ (M : Type u) [Qc M]
        [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
        [T3Space M] [SecondCountableTopology M] [Qf M] [Qi M]
        [CompactSpace M] (T : ℝ) (_hT : 0 < T)
        (F : bY n M (Icc 0 T)),
        (∀ q, (F.connection 0).iQ q ≤ 1) →
        (∀ q, ENNReal.ofReal omega ≤
          m7 (F.metric 0) ((F.metric 0).ball q 1)) →
        ∀ t ∈ Icc 0 (min T (1 / (32 * (n : ℝ)^6))),
        ∀ (p : M) (r : ℝ), 0 < r → r ≤ 1 →
          ENNReal.ofReal (kappa * r ^ n) ≤
            m7 (F.metric t) ((F.metric t).ball p r) := by
  let delta : ℝ := 1 / (32 * (n : ℝ)^6)
  let C : ℝ := Real.exp (2 * (n : ℝ) * delta)
  let v : ℝ := (RiemannianMetric.axf n /
    RiemannianMetric.akE n 1 1) * omega
  have hdelta : 0 < delta := by have : 0 < (n : ℝ) := Nat.cast_pos.mpr hn; positivity
  have hC : 1 ≤ C := Real.one_le_exp (mul_nonneg (by positivity) hdelta.le)
  have hCp : 0 < C := Real.exp_pos _
  have hv : 0 < v := mul_pos
    (div_pos (RiemannianMetric.bzK n)
      (RiemannianMetric.bl1 hn (by norm_num) (by norm_num))) a5f
  refine ⟨v / C ^ (2 * n), div_pos hv (pow_pos hCp _), ?_⟩
  intro M _ _ _ _ _ _ _ _ T hT F oC z9 t ht p r hr hr1
  have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have u6o : t ≤ delta := ht.2.trans (min_le_right _ _)
  have hnorm (q : M) (w : Qb (𝓡 n) q) :=
    aaH.tangentNorm_comparison_at_of_curvature_bound F (by exact ⟨le_rfl, hT.le⟩)
      htT ht.1 (by norm_num : (0 : ℝ) ≤ 2) q
      (fun s hs => gxv hn hT F oC s
        ⟨hs.1, hs.2.trans ht.2⟩ q) w
  have hexp : Real.exp ((n : ℝ) * 2 * (t - 0)) ≤ C := by
    apply Real.exp_le_exp.mpr
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  apply calibrated_ball_lower_bound_of_tangentNorm_comparison (F.metric 0) (F.metric t) p
    hC hv.le hr hr1
  · intro q w
    exact (hnorm q w).2.trans
      (mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _))
  · intro q w
    have h := mul_le_mul_of_nonneg_left (hnorm q w).1
      (Real.exp_pos ((n : ℝ) * 2 * (t - 0))).le
    have he : Real.exp ((n : ℝ) * 2 * (t - 0)) *
        Real.exp (-(n : ℝ) * 2 * (t - 0)) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    rw [← mul_assoc, he, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _))
  · intro s hs hs1
    exact u6p (F.metric 0) (F.connection 0) p
      hn (by norm_num) a5f oC (z9 p) hs hs1
end PoincareMT.Generalized.asS
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH
  (hY7 jy4)
end PoincareMT.M04
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qh M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
omit [T3Space M] [Qh M] in
private theorem norm_smul (g : RiemannianMetric n M) (p : M)
    (a : ℝ) (v : Qa ℝ (Fin n)) :
    g.cV p (a • v) = |a| * g.cV p v := by
  simp only [cV, map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
private theorem lHS (g : RiemannianMetric n M)
    (hc : mC g) (p q : M) {r : ℝ} (hr : 0 < r)
    (hd : g.edist p q = ENNReal.ofReal r) :
    ∃ α : ℝ → M, ∃ v : Qa ℝ (Fin n),
      g.og α (Icc (0 : ℝ) 1) ∧ α 0 = p ∧ α 1 = q ∧
      Qq (fun t => extChartAt (𝓡 n) p (α t)) v 0 ∧
      g.cV p v = r ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        g.edist (α s) (α t) = ENNReal.ofReal (|s - t| * r) := by
  obtain ⟨ε, hε, α, hα, hα0, hα1, hmin⟩ :=
    g.bzJ hc p q
  have h0 : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
  have hv := (hα.aQV h0 p
    (by rw [hα0]; exact mem_extChartAt_source p)).1
  have aB7 := hα.bxn hε hα0 hv hmin
  have hn : g.cV p (deriv (fun t => extChartAt (𝓡 n) p (α t)) 0) = r := by
    rw [hd] at aB7
    exact (ENNReal.ofReal_eq_ofReal_iff (Real.sqrt_nonneg _) hr.le).mp aB7
  refine ⟨α, _, (fun t ht => hα t ⟨by linarith [ht.1], by linarith [ht.2]⟩),
    hα0, hα1, hv, hn, ?_⟩
  intro s hs t ht
  rw [hmin s hs t ht, hd, ENNReal.ofReal_mul (abs_nonneg _)]
omit [T3Space M] [Qh M] in
private theorem pi9 {g : RiemannianMetric n M}
    {α β : ℝ → M} {J : Set ℝ} {t : ℝ}
    (hα : g.og α J) (ht : t ∈ J) (heq : β =ᶠ[𝓝 t] α) :
    g.og β {t} := by
  intro u hu
  have hut : u = t := hu
  subst u
  obtain ⟨p, q, v, h⟩ := hα t ht
  refine ⟨p, q, v, ?_⟩
  filter_upwards [h, heq] with s hs he
  exact ⟨he.trans hs.1, hs.2⟩
theorem lHT
    (g : RiemannianMetric n M) (hc : mC g)
    {p z q : M} {a s : ℝ} (ha : 0 < a) (hs : s ∈ Icc (0 : ℝ) a)
    (hpz : g.edist p z = ENNReal.ofReal s)
    (hzq : g.edist z q = ENNReal.ofReal (a - s))
    (hpq : g.edist p q = ENNReal.ofReal a) :
    ∃ γ : ℝ → M, g.og γ (Icc 0 a) ∧
      γ 0 = p ∧ γ s = z ∧ γ a = q ∧
      (∀ t ∈ Icc 0 a,
        g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1) ∧
      ∀ u ∈ Icc 0 a, ∀ v ∈ Icc 0 a,
        g.edist (γ u) (γ v) = ENNReal.ofReal |u - v| := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qx (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have pja : ∃ γ : ℝ → M, g.og γ (Icc 0 a) ∧
      γ 0 = p ∧ γ a = q ∧
      (∀ t ∈ Icc 0 a,
        g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1) ∧
      ∀ u ∈ Icc 0 a, ∀ v ∈ Icc 0 a,
        g.edist (γ u) (γ v) = ENNReal.ofReal |u - v| := by
    obtain ⟨α, w, hα, hα0, hα1, hw, hn, hmin⟩ := lHS g hc p q ha hpq
    let γ : ℝ → M := fun t => α (a⁻¹ * t)
    have htime (t : ℝ) (ht : t ∈ Icc (0 : ℝ) a) : a⁻¹ * t ∈ Icc (0 : ℝ) 1 := by
      rw [← div_eq_inv_mul]
      exact ⟨div_nonneg ht.1 ha.le, (div_le_one ha).mpr ht.2⟩
    have hγ : g.og γ (Icc 0 a) := fun t ht =>
      hα.comp_mul a⁻¹ t (htime t ht)
    have hγ0 : γ 0 = p := by simp [γ, hα0]
    have hd : Qq (fun t => extChartAt (𝓡 n) p (γ t)) (a⁻¹ • w) 0 := by
      have hw' : Qq (fun t => extChartAt (𝓡 n) p (α t)) w (a⁻¹ * 0) := by
        simpa using hw
      simpa only [γ, Function.comp_def, mul_one] using
        hw'.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_mul a⁻¹)
    have hs0 : g.cV (γ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) = 1 := by
      rw [← Poincare.aCt.eH6 g hγ
        (by simp [ha.le]) hγ0 hd, norm_smul, abs_of_pos (inv_pos.mpr ha), hn,
        inv_mul_cancel₀ ha.ne']
    refine ⟨γ, hγ, hγ0, by simp [γ, ha.ne', hα1], ?_, ?_⟩
    · intro t ht
      exact (Poincare.aCt.enu g hγ ht
        (by simp [ha.le])).trans hs0
    · intro u hu v hv
      change g.edist (α (a⁻¹ * u)) (α (a⁻¹ * v)) = _
      rw [hmin _ (htime u hu) _ (htime v hv), ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr ha)]
      congr 1
      field_simp
  by_cases hs0 : s = 0
  · have wq5 : p = z := by
      apply edist_eq_zero.mp
      change g.edist p z = 0
      simpa [hs0] using hpz
    obtain ⟨γ, hγ, hγ0, hγa, oM, hmin⟩ := pja
    exact ⟨γ, hγ, hγ0, by simpa [hs0, hγ0] using wq5, hγa, oM, hmin⟩
  by_cases hsa : s = a
  · have wq6 : z = q := by
      apply edist_eq_zero.mp
      change g.edist z q = 0
      simpa [hsa] using hzq
    obtain ⟨γ, hγ, hγ0, hγa, oM, hmin⟩ := pja
    exact ⟨γ, hγ, hγ0, by simpa [hsa, hγa] using wq6.symm, hγa, oM, hmin⟩
  have agR : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
  have hslt : s < a := lt_of_le_of_ne hs.2 hsa
  have has : 0 < a - s := sub_pos.mpr hslt
  obtain ⟨α, v, hα, hα0, hα1, hv, hvn, fkF⟩ := lHS g hc z p agR
    (by simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_comm] using hpz)
  obtain ⟨β, w, hβ, hβ0, hβ1, hw, hwn, dTy⟩ := lHS g hc z q has hzq
  have atY := g.fb2 z
    hα hβ hα0 hβ0 hv hw (hvn ▸ agR) (hwn ▸ has)
    (fun u hu t ht => by simpa only [hvn] using (fkF u hu t ht).le)
    (fun u hu t ht => by simpa only [hwn] using (dTy u hu t ht).le)
    (by simpa only [hα1, hβ1, hvn, hwn, add_sub_cancel] using hpq)
  rw [hvn, hwn] at atY
  let left : ℝ → M := fun t => α ((-s⁻¹) * t + 1)
  let right : ℝ → M := fun t => β ((a - s)⁻¹ * t - (a - s)⁻¹ * s)
  have hl0 : left s = z := by simp [left, agR.ne', hα0]
  have hr0 : right s = z := by simp [right, hβ0]
  have hl : g.og left (Icc 0 s) := by
    intro t ht
    apply hα.bip (-s⁻¹) 1 t
    have hdiv : s⁻¹ * t ≤ 1 := by rw [← div_eq_inv_mul]; exact (div_le_one agR).mpr ht.2
    constructor <;> nlinarith [mul_nonneg (inv_pos.mpr agR).le ht.1]
  have hr : g.og right (Icc s a) := by
    intro t ht
    apply hβ.bip (a - s)⁻¹ (-((a - s)⁻¹ * s)) t
    change (a - s)⁻¹ * t + -((a - s)⁻¹ * s) ∈ Icc (0 : ℝ) 1
    have heq : (a - s)⁻¹ * t + -((a - s)⁻¹ * s) = (t - s) / (a - s) := by ring
    rw [heq]
    exact ⟨div_nonneg (sub_nonneg.mpr ht.1) has.le,
      (div_le_one has).mpr (by linarith [ht.2])⟩
  have hld : Qq (fun t => extChartAt (𝓡 n) z (left t)) ((-s⁻¹) • v) s := by
    have hv' : Qq (fun t => extChartAt (𝓡 n) z (α t)) v ((-s⁻¹) * s + 1) := by
      simpa [agR.ne'] using hv
    simpa only [left, Function.comp_def, mul_one, id_eq] using
      hv'.scomp s (((hasDerivAt_id s).const_mul (-s⁻¹)).add_const 1)
  have hrd : Qq (fun t => extChartAt (𝓡 n) z (right t)) ((a - s)⁻¹ • w) s := by
    have hw' : Qq (fun t => extChartAt (𝓡 n) z (β t)) w
        ((a - s)⁻¹ * s - (a - s)⁻¹ * s) := by simpa using hw
    simpa only [right, Function.comp_def, mul_one, id_eq] using
      hw'.scomp s (((hasDerivAt_id s).const_mul (a - s)⁻¹).sub_const ((a - s)⁻¹ * s))
  have heq : left =ᶠ[𝓝 s] right := by
    have hl' : g.og left {s} := by
      intro t ht
      have ht' : t = s := ht
      subst t
      exact hl s ⟨agR.le, le_rfl⟩
    have hr' : g.og right {s} := by
      intro t ht
      have ht' : t = s := ht
      subst t
      exact hr s ⟨le_rfl, hslt.le⟩
    apply hl'.dNj hr'
      (by simp : s ∈ ({s} : Set ℝ)) z
      (by rw [hl0]; exact mem_extChartAt_source z) (hl0.trans hr0.symm)
    rw [hld.deriv, hrd.deriv, atY, neg_smul]
  let γ : ℝ → M := fun t => if t ≤ s then left t else right t
  have hlocal : ∀ t ∈ Icc 0 a,
      (t ≤ s ∧ γ =ᶠ[𝓝 t] left) ∨ (s ≤ t ∧ γ =ᶠ[𝓝 t] right) := by
    intro t ht
    rcases lt_trichotomy t s with hlt | rfl | hgt
    · left
      refine ⟨hlt.le, ?_⟩
      filter_upwards [eventually_lt_nhds hlt] with u hu
      simp only [γ, if_pos hu.le]
    · left
      refine ⟨le_rfl, ?_⟩
      filter_upwards [heq] with u hu
      dsimp [γ]
      split_ifs <;> simp_all
    · right
      refine ⟨hgt.le, ?_⟩
      filter_upwards [eventually_gt_nhds hgt] with u hu
      simp only [γ, if_neg (not_le.mpr hu)]
  have hγ : g.og γ (Icc 0 a) := by
    intro t ht
    rcases hlocal t ht with ⟨hts, he⟩ | ⟨hst, he⟩
    · exact pi9 hl ⟨ht.1, hts⟩ he t rfl
    · exact pi9 hr ⟨hst, ht.2⟩ he t rfl
  have hγ0 : γ 0 = p := by simp [γ, agR.le, left, hα1]
  have hγs : γ s = z := by simp [γ, hl0]
  have hγa : γ a = q := by
    simp only [γ, if_neg (not_le.mpr hslt), right]
    rw [← mul_sub, inv_mul_cancel₀ has.ne', hβ1]
  have hγd : Qq (fun t => extChartAt (𝓡 n) z (γ t)) ((-s⁻¹) • v) s := by
    have he : γ =ᶠ[𝓝 s] left := by
      filter_upwards [heq] with u hu
      dsimp [γ]
      split_ifs <;> simp_all
    exact hld.congr_of_eventuallyEq (he.fun_comp _)
  have oM : ∀ t ∈ Icc 0 a,
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1 := by
    intro t ht
    rw [Poincare.aCt.enu g hγ ht hs,
      ← Poincare.aCt.eH6 g hγ hs hγs hγd,
      norm_smul, abs_neg, abs_of_pos (inv_pos.mpr agR), hvn,
      inv_mul_cancel₀ agR.ne']
  refine ⟨γ, hγ, hγ0, hγs, hγa, oM, ?_⟩
  have j4 {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) a) (hv : v ∈ Icc (0 : ℝ) a) :=
    Poincare.aCt.fDK g hγ oM hu hv
  have yI : ∀ u ∈ Icc (0 : ℝ) a, ∀ v ∈ Icc (0 : ℝ) a, u ≤ v →
      g.edist (γ u) (γ v) = ENNReal.ofReal (v - u) := by
    intro u hu v hv huv
    have hh := Poincare.b9C.n9r
      (a := p) (b := q) (c := γ u) (A := u) (B := a - u)
      (x := γ u) (y := γ v)
      (s := 0) (t := v - u) (by simp) hu.1 (sub_nonneg.mpr huv)
      (by linarith [hv.2])
    apply (by simpa only [zero_add] using hh)
    · change g.edist p q = _
      simpa only [add_sub_cancel] using hpq
    · change g.edist p (γ u) ≤ _
      simpa only [hγ0, zero_sub, abs_neg, abs_of_nonneg hu.1, mul_one, sub_zero] using
        j4 (u := 0) ⟨le_rfl, ha.le⟩ hu
    · simp
    · change g.edist (γ u) (γ v) ≤ _
      simpa only [mul_one, abs_of_nonpos (sub_nonpos.mpr huv), neg_sub] using j4 hu hv
    · change g.edist (γ v) q ≤ _
      simpa only [hγa, mul_one, abs_of_nonpos (sub_nonpos.mpr hv.2), neg_sub,
        sub_sub_sub_cancel_right] using j4 (v := a) hv ⟨ha.le, le_rfl⟩
  intro u hu v hv
  rcases le_total u v with huv | hvu
  · simpa only [abs_of_nonpos (sub_nonpos.mpr huv), neg_sub] using yI u hu v hv huv
  · simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_comm,
      abs_of_nonneg (sub_nonneg.mpr hvu)] using yI v hv u hu hvu
theorem evA
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hsec : D.ahW)
    {α β : ℝ → M} {p : M} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα0 : α 0 = p) (hβ0 : β 0 = p)
    (fkF : ∀ u ∈ Icc (0 : ℝ) a, ∀ v ∈ Icc (0 : ℝ) a,
      g.edist (α u) (α v) = ENNReal.ofReal |u - v|)
    (dTy : ∀ u ∈ Icc (0 : ℝ) b, ∀ v ∈ Icc (0 : ℝ) b,
      g.edist (β u) (β v) = ENNReal.ofReal |u - v|) :
    ∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) b,
      s ^ 2 + t ^ 2 - 2 * s * t *
        ((a ^ 2 + b ^ 2 - (g.edist (α a) (β b)).toReal ^ 2) / (2 * a * b)) ≤
          (g.edist (α s) (β t)).toReal ^ 2 := by
  intro s hs t ht
  have hK9 (u : ℝ) (hu : u ∈ Icc (0 : ℝ) a) :
      g.edist p (α u) = ENNReal.ofReal u := by
    simpa only [hα0, zero_sub, abs_neg, abs_of_nonneg hu.1] using
      fkF 0 ⟨le_rfl, ha.le⟩ u hu
  have hLX (u : ℝ) (hu : u ∈ Icc (0 : ℝ) b) :
      g.edist p (β u) = ENNReal.ofReal u := by
    simpa only [hβ0, zero_sub, abs_neg, abs_of_nonneg hu.1] using
      dTy 0 ⟨le_rfl, hb.le⟩ u hu
  obtain ⟨γ, hγ, hγ0, hγs, hγa, bRT, bgH⟩ :=
    g.lHT hc ha hs (hK9 s hs)
      (by simpa only [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub] using
        fkF s hs a ⟨ha.le, le_rfl⟩) (hK9 a ⟨ha.le, le_rfl⟩)
  obtain ⟨σ, hσ, hσ0, hσt, hσb, emW, d2W⟩ :=
    g.lHT hc hb ht (hLX t ht)
      (by simpa only [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] using
        dTy t ht b ⟨hb.le, le_rfl⟩) (hLX b ⟨hb.le, le_rfl⟩)
  simpa only [hγs, hσt, hγa, hσb] using
    (g.tqJ D hc hsec ha hb hγ hσ hγ0 hσ0
      bRT emW bgH d2W).2 s hs t ht
theorem wq8
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hsec : D.ahW)
    {α β : ℝ → M} {p : M} {a : ℝ} (ha : 0 < a)
    (hα0 : α 0 = p) (hβ0 : β 0 = p)
    (fkF : ∀ u ∈ Icc (0 : ℝ) a, ∀ v ∈ Icc (0 : ℝ) a,
      g.edist (α u) (α v) = ENNReal.ofReal |u - v|)
    (dTy : ∀ u ∈ Icc (0 : ℝ) a, ∀ v ∈ Icc (0 : ℝ) a,
      g.edist (β u) (β v) = ENNReal.ofReal |u - v|) :
    ∀ s ∈ Icc (0 : ℝ) a,
      (s / a) ^ 2 * (g.edist (α a) (β a)).toReal ^ 2 ≤
        (g.edist (α s) (β s)).toReal ^ 2 := by
  intro s hs
  have hh := g.evA D hc hsec ha ha
    hα0 hβ0 fkF dTy s hs s hs
  calc
    _ = s ^ 2 + s ^ 2 - 2 * s * s *
        ((a ^ 2 + a ^ 2 - (g.edist (α a) (β a)).toReal ^ 2) / (2 * a * a)) := by
      field_simp
      ring
    _ ≤ _ := hh
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter
open scoped Topology Manifold ContDiff Bundle ENNReal
namespace Poincare.air.Splitting
theorem wxl
    {L D : ℕ → ℝ} (hL : ∀ i, 0 < L i) (hD : ∀ i, 0 < D i)
    (dpw : Tendsto L atTop atTop) (dDU : Tendsto D atTop atTop)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ s : ℕ → ℝ, (∀ i, 0 < s i ∧ K * s i ≤ L i ∧ 2 * s i ≤ D i) ∧
      Tendsto s atTop atTop ∧ Tendsto (fun i => s i / L i) atTop (𝓝 0) := by
  let s := fun i => min (Real.sqrt (L i)) (min (L i / (K + 1)) (D i / 2))
  have hs (i : ℕ) : 0 < s i :=
    lt_min (Real.sqrt_pos.mpr (hL i))
      (lt_min (div_pos (hL i) (by linarith)) (div_pos (hD i) (by norm_num)))
  have hsL (i : ℕ) : s i ≤ L i / (K + 1) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hsD (i : ℕ) : s i ≤ D i / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have yT := Real.tendsto_sqrt_atTop.comp dpw
  have wxm := dpw.atTop_div_const (by linarith : 0 < K + 1)
  have wxn := dDU.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hstop : Tendsto s atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [yT.eventually_ge_atTop b, wxm.eventually_ge_atTop b,
      wxn.eventually_ge_atTop b] with i hi hj hk
    exact le_min hi (le_min hj hk)
  refine ⟨s, fun i => ⟨hs i, ?_, by linarith [hsD i]⟩, hstop, ?_⟩
  · have h := (le_div_iff₀ (by linarith : 0 < K + 1)).mp (hsL i)
    nlinarith [hs i]
  · apply squeeze_zero (fun i => div_nonneg (hs i).le (hL i).le) (fun i => ?_)
      (tendsto_const_nhds.div_atTop yT : Tendsto (fun i => 1 / Real.sqrt (L i)) atTop (𝓝 0))
    calc
      s i / L i ≤ Real.sqrt (L i) / L i :=
        div_le_div_of_nonneg_right (min_le_left _ _) (hL i).le
      _ = 1 / Real.sqrt (L i) := by
        have agR : Real.sqrt (L i) ≠ 0 := (Real.sqrt_pos.mpr (hL i)).ne'
        field_simp [agR, (hL i).ne']
        exact Real.sq_sqrt (hL i).le
end Poincare.air.Splitting
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M] [Qs M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem wxo
    (g : RiemannianMetric n M) (hcomplete : mC g)
    (p : M) (q y : ℕ → M) (r Q : ℕ → ℝ)
    (hr : ∀ i, 0 < r i) (hQ : ∀ i, 0 < Q i)
    (hd : ∀ i, 0 < (g.edist p (q i)).toReal)
    (acH : ∀ i, (g.edist p (q i)).toReal ≤ (g.edist (q i) (y i)).toReal)
    (dDU : Tendsto (fun i => (g.edist p (q i)).toReal * Real.sqrt (Q i)) atTop atTop)
    (dpw : Tendsto (fun i => r i * Real.sqrt (Q i)) atTop atTop)
    (hcos : Tendsto (fun i =>
      ((g.edist p (q i)).toReal ^ 2 + (g.edist (q i) (y i)).toReal ^ 2 -
        (g.edist p (y i)).toReal ^ 2) /
          (2 * (g.edist p (q i)).toReal * (g.edist (q i) (y i)).toReal)) atTop (𝓝 (-1)))
    {K : ℝ} (hK : 0 ≤ K)
    (mK : ∀ i (minus plus : ℝ → M) (A B : ℝ), 0 < A → 0 < B →
      minus 0 = q i → minus A = p → plus 0 = q i → plus B = y i →
      (∀ s ∈ Icc (0 : ℝ) A, ∀ t ∈ Icc (0 : ℝ) A,
        ((ac3 g (Q i) (hQ i)).edist (minus s) (minus t)).toReal = |s - t|) →
      (∀ s ∈ Icc (0 : ℝ) B, ∀ t ∈ Icc (0 : ℝ) B,
        ((ac3 g (Q i) (hQ i)).edist (plus s) (plus t)).toReal = |s - t|) →
      ∀ s ∈ Icc (0 : ℝ) A, ∀ t ∈ Icc (0 : ℝ) B,
        s ^ 2 + t ^ 2 - 2 * s * t *
          ((A ^ 2 + B ^ 2 - ((ac3 g (Q i) (hQ i)).edist p (y i)).toReal ^ 2) /
            (2 * A * B)) ≤
          ((ac3 g (Q i) (hQ i)).edist (minus s) (plus t)).toReal ^ 2) :
    let G := fun i => ac3 g (Q i) (hQ i)
    ∃ s : ℕ → ℝ, ∃ minus plus : ℕ → ℝ → M,
      (∀ i, 0 < s i ∧ K * s i ≤ r i * Real.sqrt (Q i)) ∧
      Tendsto (fun i => s i / (r i * Real.sqrt (Q i))) atTop (𝓝 0) ∧
      Tendsto (fun i => s i / 2) atTop atTop ∧
      (∀ i, minus i 0 = q i ∧ plus i 0 = q i ∧
        minus i (s i / 2) ∈ (G i).ball (q i) (s i) ∧
        plus i (s i / 2) ∈ (G i).ball (q i) (s i)) ∧
      (∀ i, ∀ a ∈ Icc (0 : ℝ) (s i / 2), ∀ b ∈ Icc (0 : ℝ) (s i / 2),
        ((G i).edist (minus i a) (minus i b)).toReal = |a - b|) ∧
      (∀ i, ∀ a ∈ Icc (0 : ℝ) (s i / 2), ∀ b ∈ Icc (0 : ℝ) (s i / 2),
        ((G i).edist (plus i a) (plus i b)).toReal = |a - b|) ∧
      Tendsto (fun i =>
        ((s i / 2) ^ 2 + (s i / 2) ^ 2 -
          ((G i).edist (minus i (s i / 2)) (plus i (s i / 2))).toReal ^ 2) /
            (2 * (s i / 2) * (s i / 2))) atTop (𝓝 (-1)) := by
  let G := fun i => ac3 g (Q i) (hQ i)
  let A := fun i => ((G i).edist (q i) p).toReal
  let B := fun i => ((G i).edist (q i) (y i)).toReal
  have hcomm (g' : RiemannianMetric n M) (x z : M) :
      (g'.edist x z).toReal = (g'.edist z x).toReal := by
    let := g'.toMetricSpace
    exact dist_comm x z
  have hdist (i : ℕ) (x z : M) :
      ((G i).edist x z).toReal = Real.sqrt (Q i) * (g.edist x z).toReal := by
    rw [beT, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have hA (i : ℕ) : A i = (g.edist p (q i)).toReal * Real.sqrt (Q i) := by
    dsimp only [A]
    rw [hdist, hcomm g (q i) p, mul_comm]
  have hAp (i : ℕ) : 0 < A i := by rw [hA]; exact mul_pos (hd i) (Real.sqrt_pos.mpr (hQ i))
  have hAB (i : ℕ) : A i ≤ B i := by
    rw [hA, show B i = Real.sqrt (Q i) * (g.edist (q i) (y i)).toReal from hdist i _ _]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (acH i) (Real.sqrt_nonneg (Q i))
  have hBp (i : ℕ) : 0 < B i := (hAp i).trans_le (hAB i)
  have jLY : Tendsto A atTop atTop := dDU.congr (fun i => (hA i).symm)
  obtain ⟨s, hs, hstop, cQ⟩ := Poincare.air.Splitting.wxl
    (fun i => mul_pos (hr i) (Real.sqrt_pos.mpr (hQ i))) hAp dpw jLY hK
  have kF (i : ℕ) : 0 < s i / 2 := div_pos (hs i).1 (by norm_num)
  have cm5 (i : ℕ) : s i / 2 ≤ A i := by linarith [(hs i).2.2, (hs i).1]
  have eaK (i : ℕ) : s i / 2 ≤ B i := (cm5 i).trans (hAB i)
  choose minus hm0 ipu cuH using fun i =>
    (G i).fTH
      (cj3 g (Q i) (hQ i) hcomplete) (q i) p (hAp i)
  choose plus hp0 dDT hpmin using fun i =>
    (G i).fTH
      (cj3 g (Q i) (hQ i) hcomplete) (q i) (y i) (hBp i)
  have aec (i : ℕ) : ∀ a ∈ Icc (0 : ℝ) (s i / 2), ∀ b ∈ Icc (0 : ℝ) (s i / 2),
      ((G i).edist (minus i a) (minus i b)).toReal = |a - b| :=
    fun a ha b hb => cuH i a ⟨ha.1, ha.2.trans (cm5 i)⟩ b ⟨hb.1, hb.2.trans (cm5 i)⟩
  have aeB (i : ℕ) : ∀ a ∈ Icc (0 : ℝ) (s i / 2), ∀ b ∈ Icc (0 : ℝ) (s i / 2),
      ((G i).edist (plus i a) (plus i b)).toReal = |a - b| :=
    fun a ha b hb => hpmin i a ⟨ha.1, ha.2.trans (eaK i)⟩ b ⟨hb.1, hb.2.trans (eaK i)⟩
  have hleft (i : ℕ) : ((G i).edist (q i) (minus i (s i / 2))).toReal = s i / 2 := by
    rw [← hm0 i, aec i 0 ⟨le_rfl, (kF i).le⟩ (s i / 2) ⟨(kF i).le, le_rfl⟩,
      zero_sub, abs_neg, abs_of_pos (kF i)]
  have hright (i : ℕ) : ((G i).edist (q i) (plus i (s i / 2))).toReal = s i / 2 := by
    rw [← hp0 i, aeB i 0 ⟨le_rfl, (kF i).le⟩ (s i / 2) ⟨(kF i).le, le_rfl⟩,
      zero_sub, abs_neg, abs_of_pos (kF i)]
  let jMJ := fun i =>
    (A i ^ 2 + B i ^ 2 - ((G i).edist p (y i)).toReal ^ 2) / (2 * A i * B i)
  have wxp : Tendsto jMJ atTop (𝓝 (-1)) := by
    apply hcos.congr
    intro i
    symm
    dsimp only [jMJ, A, B]
    rw [hcomm (G i) (q i) p]
    exact g.wxq (Q i) (hQ i) p (q i) (y i)
  let jMK := fun i =>
    ((s i / 2) ^ 2 + (s i / 2) ^ 2 -
      ((G i).edist (minus i (s i / 2)) (plus i (s i / 2))).toReal ^ 2) /
        (2 * (s i / 2) * (s i / 2))
  have jG (i : ℕ) : -1 ≤ jMK i := by
    have htri : ((G i).edist (minus i (s i / 2)) (plus i (s i / 2))).toReal ≤ s i / 2 + s i / 2 := by
      let := (G i).toMetricSpace
      have h := dist_triangle (minus i (s i / 2)) (q i) (plus i (s i / 2))
      change ((G i).edist _ _).toReal ≤ ((G i).edist _ _).toReal + ((G i).edist _ _).toReal at h
      rwa [hcomm (G i) _ (q i), hleft, hright] at h
    dsimp only [jMK]
    apply (le_div_iff₀ (mul_pos (mul_pos (by norm_num) (kF i)) (kF i))).mpr
    nlinarith [pow_le_pow_left₀ ENNReal.toReal_nonneg htri 2]
  have j4 (i : ℕ) : jMK i ≤ jMJ i := by
    have hcmp := mK i (minus i) (plus i) (A i) (B i) (hAp i) (hBp i)
      (hm0 i) (ipu i) (hp0 i) (dDT i) (cuH i) (hpmin i)
      (s i / 2) ⟨(kF i).le, cm5 i⟩ (s i / 2) ⟨(kF i).le, eaK i⟩
    dsimp only [jMK]
    apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num) (kF i)) (kF i))).mpr
    change _ - 2 * (s i / 2) * (s i / 2) * jMJ i ≤ _ at hcmp
    nlinarith
  refine ⟨s, minus, plus, (fun i => ⟨(hs i).1, (hs i).2.1⟩), cQ,
    hstop.atTop_div_const (by norm_num), ?_, aec, aeB,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds wxp jG j4⟩
  intro i
  refine ⟨hm0 i, hp0 i, ?_, ?_⟩
  · apply (ENNReal.lt_ofReal_iff_toReal_lt ((G i).edist_ne_top _ _)).mpr
    rw [hleft]
    linarith [(hs i).1]
  · apply (ENNReal.lt_ofReal_iff_toReal_lt ((G i).edist_ne_top _ _)).mpr
    rw [hright]
    linarith [(hs i).1]
set_option maxHeartbeats 800000 in
theorem wxr
    (g : RiemannianMetric n M) (hcomplete : mC g)
    (p : M) (q : ℕ → M) (r Q : ℕ → ℝ)
    (hr : ∀ i, 0 < r i) (hQ : ∀ i, 0 < Q i)
    (dTF : Tendsto (fun i => (g.edist p (q i)).toReal) atTop atTop)
    (dDU : Tendsto (fun i => (g.edist p (q i)).toReal * Real.sqrt (Q i)) atTop atTop)
    (dpw : Tendsto (fun i => r i * Real.sqrt (Q i)) atTop atTop)
    (cQ : Tendsto (fun i => r i / (g.edist p (q i)).toReal) atTop (𝓝 0))
    {K : ℝ} (hK : 0 ≤ K)
    (lJa : ∀ (x y : M) (ε₁ ε₂ : ℝ) (γ₁ γ₂ : ℝ → M)
      (v w : TangentSpace (𝓡 n) p), 0 < ε₁ → 0 < ε₂ →
      g.og γ₁ (Ioo (-ε₁) (1 + ε₁)) →
      g.og γ₂ (Ioo (-ε₂) (1 + ε₂)) →
      γ₁ 0 = p → γ₁ 1 = x → γ₂ 0 = p → γ₂ 1 = y →
      (∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
        g.edist (γ₁ a) (γ₁ b) = ENNReal.ofReal |a - b| * g.edist p x) →
      (∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
        g.edist (γ₂ a) (γ₂ b) = ENNReal.ofReal |a - b| * g.edist p y) →
      HasDerivAt (fun t => extChartAt (𝓡 n) p (γ₁ t)) ((g.edist p x).toReal • v) 0 →
      HasDerivAt (fun t => extChartAt (𝓡 n) p (γ₂ t)) ((g.edist p y).toReal • w) 0 →
      (g.edist x y).toReal ^ 2 ≤ (g.edist p x).toReal ^ 2 + (g.edist p y).toReal ^ 2 -
        2 * (g.edist p x).toReal * (g.edist p y).toReal * g.inner p v w)
    (mK : ∀ i j (minus plus : ℝ → M) (A B : ℝ), 0 < A → 0 < B →
      minus 0 = q i → minus A = p → plus 0 = q i → plus B = q j →
      (∀ s ∈ Icc (0 : ℝ) A, ∀ t ∈ Icc (0 : ℝ) A,
        ((ac3 g (Q i) (hQ i)).edist (minus s) (minus t)).toReal = |s - t|) →
      (∀ s ∈ Icc (0 : ℝ) B, ∀ t ∈ Icc (0 : ℝ) B,
        ((ac3 g (Q i) (hQ i)).edist (plus s) (plus t)).toReal = |s - t|) →
      ∀ s ∈ Icc (0 : ℝ) A, ∀ t ∈ Icc (0 : ℝ) B,
        s ^ 2 + t ^ 2 - 2 * s * t *
          ((A ^ 2 + B ^ 2 - ((ac3 g (Q i) (hQ i)).edist p (q j)).toReal ^ 2) /
            (2 * A * B)) ≤
          ((ac3 g (Q i) (hQ i)).edist (minus s) (plus t)).toReal ^ 2) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun i => r (σ i) / (g.edist p (q (σ i))).toReal) atTop (𝓝 0) ∧
      ∃ (ε : ℕ → ℝ) (γ : ℕ → ℝ → M)
        (v : ℕ → TangentSpace (𝓡 n) p) (dpu : TangentSpace (𝓡 n) p),
        (∀ i, 0 < ε i ∧ g.og (γ i) (Ioo (-ε i) (1 + ε i)) ∧
          γ i 0 = p ∧ γ i 1 = q (σ i) ∧
          (∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
            g.edist (γ i a) (γ i b) = ENNReal.ofReal |a - b| * g.edist p (q (σ i))) ∧
          HasDerivAt (fun t => extChartAt (𝓡 n) p (γ i t))
            ((g.edist p (q (σ i))).toReal • v i) 0 ∧
          g.cV p (v i) = 1 ∧ 0 < (g.edist p (q (σ i))).toReal) ∧
        Tendsto v atTop (𝓝 dpu) ∧ g.cV p dpu = 1 ∧
        ∃ k : ℕ → ℕ, (∀ i, i ≤ k i) ∧
          (∀ i, (g.edist p (q (σ i))).toReal * ((i : ℝ) + 2) + 1 ≤
            (g.edist p (q (σ (k i)))).toReal) ∧
          let G := fun i => ac3 g (Q (σ i)) (hQ (σ i))
          ∃ s : ℕ → ℝ, ∃ minus plus : ℕ → ℝ → M,
            (∀ i, 0 < s i ∧ K * s i ≤ r (σ i) * Real.sqrt (Q (σ i))) ∧
            Tendsto (fun i => s i / (r (σ i) * Real.sqrt (Q (σ i)))) atTop (𝓝 0) ∧
            Tendsto (fun i => s i / 2) atTop atTop ∧
            (∀ i, minus i 0 = q (σ i) ∧ plus i 0 = q (σ i) ∧
              minus i (s i / 2) ∈ (G i).ball (q (σ i)) (s i) ∧
              plus i (s i / 2) ∈ (G i).ball (q (σ i)) (s i)) ∧
            (∀ i, ∀ a ∈ Icc (0 : ℝ) (s i / 2), ∀ b ∈ Icc (0 : ℝ) (s i / 2),
              ((G i).edist (minus i a) (minus i b)).toReal = |a - b|) ∧
            (∀ i, ∀ a ∈ Icc (0 : ℝ) (s i / 2), ∀ b ∈ Icc (0 : ℝ) (s i / 2),
              ((G i).edist (plus i a) (plus i b)).toReal = |a - b|) ∧
            Tendsto (fun i =>
              ((s i / 2) ^ 2 + (s i / 2) ^ 2 -
                ((G i).edist (minus i (s i / 2)) (plus i (s i / 2))).toReal ^ 2) /
                  (2 * (s i / 2) * (s i / 2))) atTop (𝓝 (-1)) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let := g.toMetricSpace
  obtain ⟨σ, hσ, ε, γ, v, dpu, z4, hv, bOj, alQ⟩ :=
    g.wxg hcomplete p q dTF
  have kH (i j : ℕ) : dist (q (σ i)) (q (σ j)) ^ 2 ≤
      dist p (q (σ i)) ^ 2 + dist p (q (σ j)) ^ 2 -
        2 * dist p (q (σ i)) * dist p (q (σ j)) * inner ℝ (v i) (v j) := by
    rcases z4 i with ⟨hiε, wxs, hi0, hi1, lJb, wxt, _hinorm, _hipos⟩
    rcases z4 j with ⟨hjε, wxu, hj0, hj1, fTV, lJc, _hjnorm, _hjpos⟩
    exact lJa (q (σ i)) (q (σ j)) (ε i) (ε j) (γ i) (γ j) (v i) (v j)
      hiε hjε wxs wxu hi0 hi1 hj0 hj1 lJb fTV wxt lJc
  obtain ⟨k, hk, acH, hcos⟩ :=
    Poincare.air.Splitting.wxv
      p (fun i => q (σ i)) v (fun i => (z4 i).2.2.2.2.2.2.2)
      alQ hv bOj kH
  have dL3 (i : ℕ) : (g.edist p (q (σ i))).toReal ≤
      (g.edist (q (σ i)) (q (σ (k i)))).toReal := by
    have htri := dist_triangle p (q (σ i)) (q (σ (k i)))
    have hn := mul_nonneg (dist_nonneg : 0 ≤ dist p (q (σ i)))
      (Nat.cast_nonneg i : 0 ≤ (i : ℝ))
    change dist p (q (σ i)) ≤ dist (q (σ i)) (q (σ (k i)))
    nlinarith [acH i]
  obtain ⟨s, minus, plus, hs, aEn, hstop, hbase, aec, aeB, hangle⟩ :=
    g.wxo hcomplete p (fun i => q (σ i))
      (fun i => q (σ (k i))) (fun i => r (σ i)) (fun i => Q (σ i))
      (fun i => hr (σ i)) (fun i => hQ (σ i)) (fun i => (z4 i).2.2.2.2.2.2.2)
      dL3 (dDU.comp hσ.tendsto_atTop) (dpw.comp hσ.tendsto_atTop) hcos hK
      (fun i => mK (σ i) (σ (k i)))
  exact ⟨σ, hσ, cQ.comp hσ.tendsto_atTop, ε, γ, v, dpu,
    z4, hv, bOj, k, hk, acH, s, minus, plus, hs, aEn, hstop,
    hbase, aec, aeB, hangle⟩
end PoincareMT.RiemannianMetric
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
theorem woY
    {m : ℕ} {M : Type u} [Qc M] [T3Space M]
    [Qd (Qa ℝ (Fin (m + 1))) M]
    [Qe (𝓡 (m + 1)) ∞ M] {J : Set ℝ}
    (hC : kD.{u}) (F : bY (m + 1) M J)
    {a t₀ : ℝ} (hm : 0 < m) (hJ : Icc a t₀ ⊆ interior J)
    (hcomplete : ∀ t ∈ Icc a t₀, mC (F.metric t))
    (yZ : ∀ t ∈ Icc a t₀, ∀ x : M,
      (F.connection t).aaO x)
    (p : M) (r : ℝ) {L α : ℝ} (hL : 0 < L) (hα : 0 < α)
    (jg : (4 * ((m + 1 : ℕ) : ℝ) + 32) * α ≤ L)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Icc a t₀) {x₁ : M}
    (hx₁ : x₁ ∈ (F.metric t₁).ball p r)
    (ap3 : α ≤ (F.connection t₁).aF x₁ * (t₁ - a))
    (aby : ((F.metric t₁).edist p x₁).toReal +
      2 * L / Real.sqrt ((F.connection t₁).aF x₁) < r) :
    ∃ τ ∈ Icc a t₁, ∃ y ∈ (F.metric τ).ball p r,
      ∃ Q : ℝ, Q = (F.connection τ).aF y ∧
        0 < Q ∧ (F.connection t₁).aF x₁ ≤ Q ∧
        α ≤ Q * (τ - a) ∧
        ((F.metric τ).edist p y).toReal + 2 * L / Real.sqrt Q ≤
          ((F.metric t₁).edist p x₁).toReal +
            2 * L / Real.sqrt ((F.connection t₁).aF x₁) ∧
        ∀ s ∈ Icc (τ - α / (2 * Q)) τ, ∀ z : M,
          (F.metric τ).edist y z ≤ ENNReal.ofReal (L / (4 * Real.sqrt Q)) →
          (F.connection s).aF z ≤ 4 * Q := by
  have m5 (t : ℝ) (ht : t ∈ Icc a t₀) (x : M)
      (v : Qb (𝓡 (m + 1)) x) : 0 ≤ (F.connection t).e4 x v v :=
    ((F.connection t).aH9
      (hC.acO (m + 1) M (F.metric t) (F.connection t)) x (yZ t ht x) v).1
  have ht₀ : t₀ ∈ Icc a t₀ := ⟨ht₁.1.trans ht₁.2, le_rfl⟩
  obtain ⟨τ, hτ, y, hy, Q, aoW, hQ, hQ₁, woZ, hrad, hlocal⟩ :=
    wn3 hC F hJ
      (hcomplete t₀ ht₀) m5 p r hL.le hα ht₁ hx₁ ap3
  refine ⟨τ, hτ, y, hy, Q, aoW, hQ, hQ₁, woZ, hrad, ?_⟩
  let q := Real.sqrt Q
  let d := ((F.metric τ).edist p y).toReal
  let R := d + L / q
  let r₀ := d + L / (4 * q)
  let a' := τ - α / (2 * Q)
  have hq : 0 < q := Real.sqrt_pos.mpr hQ
  have hq2 : q ^ 2 = Q := Real.sq_sqrt hQ.le
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hR : 0 < R := by dsimp only [R]; positivity
  have hr₀ : 0 ≤ r₀ := by dsimp only [r₀]; positivity
  have hτ₀ : τ ∈ Icc a t₀ := ⟨hτ.1, hτ.2.trans ht₁.2⟩
  have htime : α / (2 * Q) ≤ τ - a := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * Q)).mpr
    nlinarith [mul_nonneg hQ.le (sub_nonneg.mpr hτ.1)]
  have ha' : a ≤ a' := by dsimp only [a']; linarith
  have wo0 : a' ≤ τ := sub_le_self _ (by positivity)
  have hsub : Icc a' τ ⊆ Icc a t₀ :=
    Icc_subset_Icc ha' hτ₀.2
  have hRr : R < r := by
    have piB := hrad.trans_lt aby
    have hLq : 0 < L / q := div_pos hL hq
    change d + 2 * L / q < r at piB
    rw [mul_div_assoc] at piB
    dsimp only [R]
    linarith
  have wo1 (s : ℝ) (hs : s ∈ Icc a' τ) (z : M)
      (hz : z ∈ (F.metric s).ball p R) (v : Qb (𝓡 (m + 1)) z) :
      (F.connection s).e4 z v v ≤ (4 * Q) * (F.metric s).inner z v v := by
    have wo2 : ((F.metric s).edist p z).toReal < R := by
      exact (ENNReal.toReal_lt_of_lt_ofReal hz)
    have aYy : z ∈ (F.metric s).ball p r :=
      hz.trans_le (ENNReal.ofReal_le_ofReal hRr.le)
    have hscalar := hlocal s hs z aYy wo2.le
    have h := ((F.connection s).aH9
      (hC.acO (m + 1) M (F.metric s) (F.connection s)) z
        (yZ s (hsub hs) z) v).2
    have hinner : 0 ≤ (F.metric s).inner z v v := by
      by_cases hv : v = 0
      · subst v; simp
      · exact ((F.metric s).pos z v hv).le
    exact h.trans (mul_le_mul_of_nonneg_right hscalar hinner)
  have o8 : r₀ + (4 * ((m + 1 : ℕ) : ℝ) * q + 8 * (4 * Q) / q) * (τ - a') < R := by
    have heq : (4 * ((m + 1 : ℕ) : ℝ) * q + 8 * (4 * Q) / q) * (τ - a') =
        (4 * ((m + 1 : ℕ) : ℝ) + 32) * α / (2 * q) := by
      dsimp only [a']
      rw [← hq2]
      field_simp
      ring
    rw [heq]
    have hbound := div_le_div_of_nonneg_right jg (by positivity : 0 ≤ 2 * q)
    have hstrict : L / (4 * q) + L / (2 * q) < L / q := by
      field_simp
      nlinarith
    dsimp only [r₀, R]
    linarith
  intro s hs z hz
  have hpz : (F.metric τ).edist p z ≤ ENNReal.ofReal r₀ := by
    let : Bundle.RiemannianBundle (Qb (𝓡 (m + 1)) : M → Type _) :=
      ⟨(F.metric τ).toRiemannianMetric⟩
    have dld : (F.metric τ).edist p y ≠ ⊤ := ne_top_of_lt hy
    calc
      (F.metric τ).edist p z ≤ (F.metric τ).edist p y + (F.metric τ).edist y z :=
        Manifold.riemannianEDist_triangle
      _ ≤ ENNReal.ofReal d + ENNReal.ofReal (L / (4 * q)) := by
        rw [ENNReal.ofReal_toReal dld]
        exact _root_.add_le_add le_rfl hz
      _ = ENNReal.ofReal r₀ := (ENNReal.ofReal_add hd (by positivity)).symm
  obtain ⟨_, hzR⟩ := jLR hC F hm wo0 (hsub.trans hJ)
    (fun t ht => hcomplete t (hsub ht)) (fun t ht => m5 t (hsub ht)) p
    (by positivity : 0 ≤ 4 * Q) hq hr₀ wo1 o8 s hs z hpz
  have aYy : z ∈ (F.metric s).ball p r :=
    hzR.trans_le (ENNReal.ofReal_le_ofReal hRr.le)
  exact hlocal s hs z aYy (ENNReal.toReal_lt_of_lt_ofReal hzR).le
theorem wo3
    {m : ℕ} {M : Type u} [Qc M] [T3Space M]
    [Qd (Qa ℝ (Fin (m + 1))) M]
    [Qe (𝓡 (m + 1)) ∞ M] {J : Set ℝ}
    (hC : kD.{u}) (F : bY (m + 1) M J)
    {a t₀ : ℝ} (hm : 0 < m) (hJ : Icc a t₀ ⊆ interior J)
    (hcomplete : ∀ t ∈ Icc a t₀, mC (F.metric t))
    (yZ : ∀ t ∈ Icc a t₀, ∀ x : M,
      (F.connection t).aaO x)
    (p : M) {r A : ℝ} (hr : 0 < r) (hA : 0 < A)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Icc a t₀) {x₁ : M}
    (hx₁ : (F.metric t₁).edist p x₁ ≤ ENNReal.ofReal (r / 4))
    (abo : (64 * (((m + 1 : ℕ) : ℝ) + 8) * A / r) ^ 2 <
      (F.connection t₁).aF x₁)
    (ap3 : 2 * A ≤ (F.connection t₁).aF x₁ * (t₁ - a)) :
    ∃ τ ∈ Icc a t₁, ∃ y ∈ (F.metric τ).ball p (r / 2),
      ∃ Q : ℝ, Q = (F.connection τ).aF y ∧
        0 < Q ∧ (F.connection t₁).aF x₁ ≤ Q ∧
        2 * A ≤ Q * (τ - a) ∧
        ∀ s ∈ Icc (τ - A / Q) τ, ∀ z : M,
          (F.metric τ).edist y z ≤ ENNReal.ofReal (A / Real.sqrt Q) →
          (F.connection s).aF z ≤ 4 * Q := by
  let L := 8 * (((m + 1 : ℕ) : ℝ) + 8) * A
  have hL : 0 < L := by dsimp only [L]; positivity
  have hR₁ : 0 < (F.connection t₁).aF x₁ :=
    (sq_nonneg _).trans_lt abo
  have hq₁ : 0 < Real.sqrt ((F.connection t₁).aF x₁) :=
    Real.sqrt_pos.mpr hR₁
  have aqD : 8 * L / r < Real.sqrt ((F.connection t₁).aF x₁) := by
    have hbase : 0 ≤ 8 * L / r := by positivity
    have hsq : (8 * L / r) ^ 2 < (F.connection t₁).aF x₁ := by
      convert abo using 1
      dsimp only [L]
      ring
    nlinarith [Real.sq_sqrt hR₁.le]
  have aed : 2 * L / Real.sqrt ((F.connection t₁).aF x₁) < r / 4 := by
    have h := (div_lt_iff₀ hr).mp aqD
    apply (div_lt_iff₀ hq₁).mpr
    nlinarith
  have hdist : ((F.metric t₁).edist p x₁).toReal ≤ r / 4 := by
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ r / 4)] using
      ENNReal.toReal_mono                  ENNReal.ofReal_ne_top hx₁
  have apn : x₁ ∈ (F.metric t₁).ball p r :=
    hx₁.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith))
  have aby : ((F.metric t₁).edist p x₁).toReal +
      2 * L / Real.sqrt ((F.connection t₁).aF x₁) < r / 2 := by
    linarith
  obtain ⟨τ, hτ, y, hy, Q, aoW, hQ, hQ₁, hQt, hrad, hlocal⟩ :=
    woY hC F hm hJ hcomplete yZ p r hL
      (by positivity : 0 < 2 * A)
      (by dsimp only [L]; nlinarith : (4 * ((m + 1 : ℕ) : ℝ) + 32) * (2 * A) ≤ L)
      ht₁ apn ap3 (aby.trans (by linarith))
  have kF8 : y ∈ (F.metric τ).ball p (r / 2) := by
    have dld : (F.metric τ).edist p y ≠ ⊤ := ne_top_of_lt hy
    have gwC := hrad.trans_lt aby
    have hpos : 0 ≤ 2 * L / Real.sqrt Q := by positivity
    change (F.metric τ).edist p y < ENNReal.ofReal (r / 2)
    rw [← ENNReal.ofReal_toReal dld]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < r / 2)).mpr (by linarith)
  refine ⟨τ, hτ, y, kF8, Q, aoW, hQ, hQ₁, hQt, ?_⟩
  intro s hs z hz
  have htime : 2 * A / (2 * Q) = A / Q := by ring
  have jg : A / Real.sqrt Q ≤ L / (4 * Real.sqrt Q) := by
    have aCV : 4 * A ≤ L := by
      dsimp only [L]
      nlinarith [mul_nonneg (show 0 ≤ ((m + 1 : ℕ) : ℝ) by positivity) hA.le]
    calc
      A / Real.sqrt Q = (4 * A) / (4 * Real.sqrt Q) := by ring
      _ ≤ L / (4 * Real.sqrt Q) := div_le_div_of_nonneg_right aCV (by positivity)
  exact hlocal s (by rwa [htime]) z (hz.trans (ENNReal.ofReal_le_ofReal jg))
end PoincareMT.bY
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
theorem piA
    {m : ℕ} {M : Type u} [Qc M]
    [Qf M] [Qi M] [T3Space M] [SecondCountableTopology M]
    [Qd (Qa ℝ (Fin (m + 1))) M]
    [Qe (𝓡 (m + 1)) ∞ M] {J : Set ℝ}
    (hC : ai0.{u}) (F : bY (m + 1) M J)
    {a b S r ρ L : ℝ} (hm : 0 < m) (hab : a ≤ b)
    (hJ : Icc a b ⊆ interior J)
    (hcomplete : ∀ t ∈ Icc a b, mC (F.metric t))
    (yZ : ∀ t ∈ Icc a b, ∀ x : M,
      (F.connection t).aaO x)
    (hS : 0 ≤ S) (p : M)
    (hscalar : ∀ t ∈ Icc a b, ∀ x ∈ (F.metric b).ball p L,
      (F.connection t).aF x ≤ S)
    (hr : 0 < r)
    (o8 : r + (4 * ((m + 1 : ℕ) : ℝ) + 8 * S) * (b - a) < ρ)
    (hρ : ρ ≤ L) :
    (F.metric b).e6 ((F.metric b).ball p r) ≤
      (F.metric a).e6 ((F.metric a).ball p ρ) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hD (t : ℝ) : (F.connection t).adt :=
    hC.acO (m + 1) M (F.metric t) (F.connection t)
  have m5 (t : ℝ) (ht : t ∈ Icc a b) (x : M)
      (v : Qb (𝓡 (m + 1)) x) : 0 ≤ (F.connection t).e4 x v v :=
    ((F.connection t).aH9
      (hD t) x (yZ t ht x) v).1
  have j4 (t : ℝ) (ht : t ∈ Icc a b) (x : M)
      (hx : x ∈ (F.metric t).ball p ρ) (v : Qb (𝓡 (m + 1)) x) :
      (F.connection t).e4 x v v ≤ S * (F.metric t).inner x v v := by
    have lHm : x ∈ (F.metric b).ball p ρ :=
      F.c2c hJ p ρ ht hb ht.2
        (fun s hs y _ w => m5 s hs y w) hx
    have hxL : x ∈ (F.metric b).ball p L :=
      lt_of_lt_of_le lHm (ENNReal.ofReal_le_ofReal hρ)
    have hv : 0 ≤ (F.metric t).inner x v v := by
      by_cases hv : v = 0
      · subst v; simp
      · exact ((F.metric t).pos x v hv).le
    exact ((F.connection t).aH9
      (hD t) x (yZ t ht x) v).2.trans
        (mul_le_mul_of_nonneg_right (hscalar t ht x hxL) hv)
  have hsub : (F.metric b).ball p r ⊆ (F.metric a).ball p ρ := by
    intro x hx
    have h := F.jLR hC hm hab hJ hcomplete m5 p hS
      (by norm_num : 0 < (1 : ℝ)) hr.le j4
      (by simpa only [mul_one, div_one] using o8) a ha x
      (show (F.metric b).edist p x ≤ ENNReal.ofReal r from hx.le)
    exact h.2
  let : Bundle.RiemannianBundle (Qb (𝓡 (m + 1)) : M → Type _) :=
    ⟨(F.metric b).toRiemannianMetric⟩
  let : Qx (Qa ℝ (Fin (m + 1)))
      (Qb (𝓡 (m + 1)) : M → Type _) :=
    ⟨⟨(F.metric b).inner, (F.metric b).toContinuousRiemannianMetric.continuous,
      fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 (m + 1)) M
  have hmeas : MeasurableSet ((F.metric b).ball p r) :=
    (isOpen_lt (continuous_const.edist continuous_id) continuous_const).measurableSet
  have nT := F.phV hJ
    (fun t _ => hD t) hmeas
    ((F.metric b).aLd (hcomplete b hb) p r)
    subset_closure (fun t ht x _ => Finset.sum_nonneg (fun i _ => m5 t ht x _))
    ha hb hab
  apply (ENNReal.toReal_le_toReal
    ((F.metric b).b44 (hcomplete b hb) p r)
    ((F.metric a).b44 (hcomplete a ha) p ρ)).mp
  exact nT.trans (ENNReal.toReal_mono
    ((F.metric a).b44 (hcomplete a ha) p ρ)
    (measure_mono hsub))
theorem woW
    {m : ℕ} {M : Type u} [Qc M]
    [Qf M] [Qi M] [T3Space M] [SecondCountableTopology M]
    [Qd (Qa ℝ (Fin (m + 1))) M]
    [Qe (𝓡 (m + 1)) ∞ M] {J : Set ℝ}
    (hC : ai0.{u}) (F : bY (m + 1) M J)
    (hm : 0 < m) (hJ : Icc (-1 : ℝ) 0 ⊆ interior J)
    (hcomplete : ∀ t ∈ Icc (-1 : ℝ) 0, mC (F.metric t))
    (yZ : ∀ t ∈ Icc (-1 : ℝ) 0, ∀ x : M,
      (F.connection t).aaO x)
    (p : M)
    (hscalar : ∀ t ∈ Icc (-1 : ℝ) 0,
      ∀ x ∈ (F.metric 0).ball p (64 * (((m + 1 : ℕ) : ℝ) + 8)),
        (F.connection t).aF x ≤ 4)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 0) :
    (F.metric 0).e6 ((F.metric 0).ball p 1) ≤
      (F.metric t).e6
        ((F.metric t).ball p (4 * ((m + 1 : ℕ) : ℝ) + 34)) := by
  have hsub : Icc t 0 ⊆ Icc (-1 : ℝ) 0 :=
    fun _ hs => ⟨ht.1.trans hs.1, hs.2⟩
  apply F.piA hC hm ht.2
    (fun _ hs => hJ (hsub hs)) (fun s hs => hcomplete s (hsub hs))
    (fun s hs => yZ s (hsub hs)) (by norm_num : 0 ≤ (4 : ℝ)) p
    (fun s hs => hscalar s (hsub hs)) (by norm_num : 0 < (1 : ℝ))
  · have hn : 0 ≤ ((m + 1 : ℕ) : ℝ) := by positivity
    have h := mul_le_mul_of_nonneg_left (show 0 - t ≤ 1 by linarith [ht.1])
      (show 0 ≤ 4 * ((m + 1 : ℕ) : ℝ) + 8 * 4 by positivity)
    linarith
  · have hn : 0 ≤ ((m + 1 : ℕ) : ℝ) := by positivity
    linarith
end PoincareMT.bY
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology Bundle
universe u
namespace PoincareMT.bY
variable {m : ℕ} {M : Type u} [Qc M] [T3Space M]
  [Qd (Qa ℝ (Fin (m + 1))) M]
  [Qe (𝓡 (m + 1)) ∞ M] {J : Set ℝ}
theorem wnT
    (c2d : kD.{u}) (F : bY (m + 1) M J)
    {a t r Λ scale δ d₀ A B C Q : ℝ} (ht : t ∈ interior J) (hm : 0 < m)
    (hcomplete : mC (F.metric t))
    (m5 : ∀ y : M, ∀ w : Qb (𝓡 (m + 1)) y,
      0 ≤ (F.connection t).e4 y w w)
    (hΛ : 0 ≤ Λ) (jg : 0 < scale) (p x : M)
    (hx : x ∈ (F.metric t).ball p r) (hpx : p ≠ x)
    (j4 : ∀ y ∈ (F.metric t).ball p r, ∀ w : Qb (𝓡 (m + 1)) y,
      (F.connection t).e4 y w w ≤ Λ * (F.metric t).inner y w w)
    (lG8 : ∀ s ∈ Icc a t, ∀ w : Qb (𝓡 (m + 1)) x,
      0 ≤ (F.connection s).e4 x w w)
    {χ : ℝ → ℝ} (hχ : Qm ℝ ∞ χ) (hanti : Antitone χ)
    (lG9 : ∀ z, 0 ≤ χ z) (hδ : 0 < δ)
    (hflat : ∀ z, z ≤ 1 → χ z = 1) (hd₀ : 0 ≤ d₀)
    (hA₀ : 0 ≤ A) (hB₀ : 0 ≤ B) (hC₀ : 0 ≤ C)
    (hA : ∀ z, deriv χ z ^ 2 ≤ A * χ z)
    (hB : ∀ z, -B ≤ deriv (deriv χ) z) (hC : ∀ z, -C ≤ deriv χ z)
    (hQ : (F.connection t).aF x ≤ Q)
    (hpos : 0 < χ ((((F.metric t).edist p x).toReal - d₀) / δ) *
      (F.connection t).aF x)
    (hmax : IsLocalMax (fun y =>
      χ ((((F.metric t).edist p y).toReal - d₀) / δ) *
        (F.connection t).aF y) x) :
    ∃ (v : ℝ → ℝ) (d : ℝ),
      v t = χ ((((F.metric t).edist p x).toReal - d₀) / δ) *
        (F.connection t).aF x ∧
      (∀ᶠ s in 𝓝[Icc a t] t,
        v s ≤ χ ((((F.metric s).edist p x).toReal - d₀) / δ) *
          (F.connection s).aF x) ∧
      Qq v d t ∧
      d ≤ 2 * Q * (χ ((((F.metric t).edist p x).toReal - d₀) / δ) *
        (F.connection t).aF x) +
        Q * (C * (4 * ((m + 1 : ℕ) : ℝ) * scale + 8 * Λ / scale) / δ +
          (B + 2 * A + 2 * (m : ℝ) * C) / δ ^ 2) := by
  have ph0 : 0 < χ ((((F.metric t).edist p x).toReal - d₀) / δ) :=
    lt_of_le_of_ne (lG9 _) (by
      intro hz
      rw [← hz, zero_mul] at hpos
      exact (lt_irrefl 0) hpos)
  obtain ⟨U, φ, hU, hxU, hφ, heq, hle, evv, alz⟩ :=
    F.wnU ht hm hcomplete m5 hΛ jg
      p x hx hpx (ne_top_of_lt hx) j4 hχ hanti hδ hflat hd₀ hA hB hC ph0
  have wnV (y : M) : 0 ≤ (F.connection t).aF y :=
    Finset.sum_nonneg (fun _ _ => m5 y _)
  have wnW (s : ℝ) (hs : s ∈ Icc a t) : 0 ≤ (F.connection s).aF x :=
    Finset.sum_nonneg (fun _ _ => lG8 s hs _)
  have hlocal : IsLocalMax
      (fun y => φ t y * (F.connection t).aF y) x := by
    filter_upwards [hU.mem_nhds hxU, hmax] with y hy hmy
    calc
      φ t y * (F.connection t).aF y ≤
          χ ((((F.metric t).edist p y).toReal - d₀) / δ) *
            (F.connection t).aF y :=
        mul_le_mul_of_nonneg_right (hle t y hy) (wnV y)
      _ ≤ χ ((((F.metric t).edist p x).toReal - d₀) / δ) *
          (F.connection t).aF x := hmy
      _ = φ t x * (F.connection t).aF x := by rw [heq]
  have er9 := (c2d.ay4 (m + 1) M J F t (interior_subset ht) x).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)
  let v : ℝ → ℝ := fun s => φ s x * (F.connection s).aF x
  have hv : DifferentiableAt ℝ v t := evv.mul er9.differentiableAt
  refine ⟨v, deriv v t, by simp only [v, heq], ?_, hv.hasDerivAt, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_le_mul_of_nonneg_right (hle s x hxU) (wnW s hs)
  · have hb := F.wnX
      c2d ht x φ hU hxU hφ evv (by simpa only [heq] using ph0)
      (m5 x) hlocal hQ (by positivity) alz
    simpa only [v, heq] using hb
theorem wnR
    (c2d : kD.{u}) (F : bY (m + 1) M J)
    {a t r Λ scale δ d₀ A B C Q : ℝ} (ht : t ∈ interior J) (hm : 0 < m)
    (hcomplete : mC (F.metric t))
    (m5 : ∀ y : M, ∀ w : Qb (𝓡 (m + 1)) y,
      0 ≤ (F.connection t).e4 y w w)
    (hΛ : 0 ≤ Λ) (jg : 0 < scale) (p x : M)
    (hx : x ∈ (F.metric t).ball p r)
    (j4 : ∀ y ∈ (F.metric t).ball p r, ∀ w : Qb (𝓡 (m + 1)) y,
      (F.connection t).e4 y w w ≤ Λ * (F.metric t).inner y w w)
    (lG8 : ∀ s ∈ Icc a t, ∀ w : Qb (𝓡 (m + 1)) x,
      0 ≤ (F.connection s).e4 x w w)
    {χ : ℝ → ℝ} (hχ : Qm ℝ ∞ χ) (hanti : Antitone χ)
    (lG9 : ∀ z, 0 ≤ χ z) (hδ : 0 < δ)
    (hflat : ∀ z, z ≤ 1 → χ z = 1) (hd₀ : 0 ≤ d₀)
    (hA₀ : 0 ≤ A) (hB₀ : 0 ≤ B) (hC₀ : 0 ≤ C)
    (hA : ∀ z, deriv χ z ^ 2 ≤ A * χ z)
    (hB : ∀ z, -B ≤ deriv (deriv χ) z) (hC : ∀ z, -C ≤ deriv χ z)
    (hQ : (F.connection t).aF x ≤ Q)
    (hpos : 0 < χ ((((F.metric t).edist p x).toReal - d₀) / δ) *
      (F.connection t).aF x)
    (hmax : IsLocalMax (fun y =>
      χ ((((F.metric t).edist p y).toReal - d₀) / δ) *
        (F.connection t).aF y) x) :
    ∃ (v : ℝ → ℝ) (d : ℝ),
      v t = χ ((((F.metric t).edist p x).toReal - d₀) / δ) *
        (F.connection t).aF x ∧
      (∀ᶠ s in 𝓝[Icc a t] t,
        v s ≤ χ ((((F.metric s).edist p x).toReal - d₀) / δ) *
          (F.connection s).aF x) ∧
      Qq v d t ∧
      d ≤ 2 * Q * (χ ((((F.metric t).edist p x).toReal - d₀) / δ) *
        (F.connection t).aF x) +
        Q * (C * (4 * ((m + 1 : ℕ) : ℝ) * scale + 8 * Λ / scale) / δ +
          (B + 2 * A + 2 * (m : ℝ) * C) / δ ^ 2) := by
  by_cases hpx : p = x
  · subst x
    have hself (s : ℝ) : ((F.metric s).edist p p).toReal = 0 := by
      let : Bundle.RiemannianBundle (Qb (𝓡 (m + 1)) : M → Type _) :=
        ⟨(F.metric s).toRiemannianMetric⟩
      change (Manifold.riemannianEDist (𝓡 (m + 1)) p p).toReal = 0
      simp only [Manifold.riemannianEDist_self, ENNReal.toReal_zero]
    have hcenter (s : ℝ) : χ ((((F.metric s).edist p p).toReal - d₀) / δ) = 1 := by
      apply hflat
      rw [hself]
      exact (div_le_one hδ).mpr (by linarith)
    have iJ : ∀ᶠ y in 𝓝 p, ((F.metric t).edist p y).toReal < δ := by
      exact (PoincareMT.RiemannianMetric.ph1
        (F.metric t) p p (by
          let : Bundle.RiemannianBundle (Qb (𝓡 (m + 1)) : M → Type _) :=
            ⟨(F.metric t).toRiemannianMetric⟩
          change (Manifold.riemannianEDist (𝓡 (m + 1)) p p) ≠ ⊤
          rw [Manifold.riemannianEDist_self]
          exact ENNReal.zero_ne_top)).eventually
        (eventually_lt_nhds (by simpa only [hself] using hδ))
    have hlocal : IsLocalMax (F.connection t).aF p := by
      apply hmax.congr
      filter_upwards [iJ] with y hy
      rw [hflat _ ((div_le_one hδ).mpr (by linarith)), one_mul]
    have eaz : 0 ≤ (F.connection t).aF p :=
      Finset.sum_nonneg (fun _ _ => m5 p _)
    have ae6U : 0 ≤ Q := eaz.trans hQ
    have er9 := (c2d.ay4 (m + 1) M J F t (interior_subset ht) p).hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht)
    have ab7 := (F.connection t).laplacian_nonpos_of_isLocalMax
      (c2d.acO (m + 1) M (F.metric t) (F.connection t)).atH
      hlocal
    have hderiv := F.phZ
      c2d ht p (m5 p)
    have aQ9 := mul_le_mul_of_nonneg_right hQ eaz
    refine ⟨fun s => (F.connection s).aF p,
      deriv (fun s => (F.connection s).aF p) t,
      by rw [hcenter, one_mul], ?_, er9.differentiableAt.hasDerivAt, ?_⟩
    · filter_upwards [] with s
      rw [hcenter, one_mul]
    · rw [hcenter, one_mul]
      have alz : 0 ≤ Q *
          (C * (4 * ((m + 1 : ℕ) : ℝ) * scale + 8 * Λ / scale) / δ +
            (B + 2 * A + 2 * (m : ℝ) * C) / δ ^ 2) := by positivity
      nlinarith only [hderiv, ab7, aQ9, alz]
  · exact F.wnT
      c2d ht hm hcomplete m5 hΛ jg p x hx hpx j4 lG8
      hχ hanti lG9 hδ hflat hd₀ hA₀ hB₀ hC₀ hA hB hC hQ hpos hmax
end PoincareMT.bY
end
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
theorem wn9
    {m : ℕ} {M : Type u} [Qc M]
    [Qf M] [Qi M] [T3Space M] [SecondCountableTopology M]
    [Qd (Qa ℝ (Fin (m + 1))) M]
    [Qe (𝓡 (m + 1)) ∞ M] {J : Set ℝ}
    (hC : ai0.{u}) (F : bY (m + 1) M J)
    {a b S r : ℝ} (hm : 0 < m) (hab : a ≤ b)
    (hJ : Icc a b ⊆ interior J)
    (hcomplete : ∀ t ∈ Icc a b, mC (F.metric t))
    (yZ : ∀ t ∈ Icc a b, ∀ x : M,
      (F.connection t).aaO x)
    (hS : 0 ≤ S)
    (hscalar : ∀ t ∈ Icc a b, ∀ x : M, (F.connection t).aF x ≤ S)
    (p : M) (hr : 0 < r) :
    ((F.metric b).e6 ((F.metric b).ball p r)).toReal ≤
      ((F.metric a).e6
        ((F.metric a).ball p (r + (4 * ((m + 1 : ℕ) : ℝ) + 8 * S) * (b - a) + 1))).toReal := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hD (t : ℝ) : (F.connection t).adt :=
    hC.acO (m + 1) M (F.metric t) (F.connection t)
  have m5 (t : ℝ) (ht : t ∈ Icc a b) (x : M)
      (v : Qb (𝓡 (m + 1)) x) : 0 ≤ (F.connection t).e4 x v v :=
    ((F.connection t).aH9
      (hD t) x (yZ t ht x) v).1
  have j4 (t : ℝ) (ht : t ∈ Icc a b) (x : M)
      (v : Qb (𝓡 (m + 1)) x) :
      (F.connection t).e4 x v v ≤ S * (F.metric t).inner x v v := by
    have hv : 0 ≤ (F.metric t).inner x v v := by
      by_cases hv : v = 0
      · subst v; simp
      · exact ((F.metric t).pos x v hv).le
    exact ((F.connection t).aH9
      (hD t) x (yZ t ht x) v).2.trans
        (mul_le_mul_of_nonneg_right (hscalar t ht x) hv)
  have hsub : (F.metric b).ball p r ⊆
      (F.metric a).ball p (r + (4 * ((m + 1 : ℕ) : ℝ) + 8 * S) * (b - a) + 1) := by
    intro x hx
    have h := F.jLR hC hm hab hJ hcomplete m5 p hS
      (by norm_num : 0 < (1 : ℝ)) hr.le
      (fun t ht x _ v => j4 t ht x v)
      (r := r + (4 * ((m + 1 : ℕ) : ℝ) + 8 * S) * (b - a) + 1)
      (by simp only [mul_one, div_one]; linarith) a ha x
      (show (F.metric b).edist p x ≤ ENNReal.ofReal r from hx.le)
    exact h.2
  let : Bundle.RiemannianBundle (Qb (𝓡 (m + 1)) : M → Type _) :=
    ⟨(F.metric b).toRiemannianMetric⟩
  let : Qx (Qa ℝ (Fin (m + 1)))
      (Qb (𝓡 (m + 1)) : M → Type _) :=
    ⟨⟨(F.metric b).inner, (F.metric b).toContinuousRiemannianMetric.continuous,
      fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 (m + 1)) M
  have hmeas : MeasurableSet ((F.metric b).ball p r) :=
    (isOpen_lt (continuous_const.edist continuous_id) continuous_const).measurableSet
  have nT := F.phV hJ
    (fun t _ => hD t) hmeas
    ((F.metric b).aLd (hcomplete b hb) p r)
    subset_closure (fun t ht x _ => Finset.sum_nonneg (fun i _ => m5 t ht x _))
    ha hb hab
  exact nT.trans (ENNReal.toReal_mono
    ((F.metric a).b44 (hcomplete a ha) p _)
    (measure_mono hsub))
end PoincareMT.bY
end
section
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.grQ
open amv cfq gry
  c88 dO1 lAj
universe u v
section v35
variable {iota : Type v} {B : Type u} [Countable iota]
  [Qk B] [Qu ℝ B]
  {T : ℝ} (lambda : iota → NNReal)
def bqo : State iota →L[ℝ] State iota :=
  ContinuousLinearMap.id ℝ (State iota) - aIe lambda 2
theorem o51 (x : State iota) (i : iota) :
    bqo lambda x i = (lambda i : ℝ) / (1 + (lambda i : ℝ)) * x i := by
  change x i - (bqk lambda 2 i)⁻¹ * x i = _
  rw [gBv]
  have hden : 1 + (lambda i : ℝ) ≠ 0 := by positivity
  field_simp
  ring
def dci (hT : 0 ≤ T) (q : State iota × aiB iota T) :
    bLr iota T :=
  ContinuousMap.const (Icc (0 : ℝ) T) (aea lambda q.1) +
    c89 hT lambda q.2
def eRX (hT : 0 ≤ T) (q : State iota × aiB iota T) :
    aiB iota T :=
  bIg hT (ContinuousMap.const (Icc (0 : ℝ) T) q.1) +
    awD hT lambda q.2
theorem o9b (hT : 0 ≤ T) :
    Qm ℝ ∞ (dci lambda hT) := by
  exact ((ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T) :
    State iota →L[ℝ] bLr iota T).contDiff.comp
      ((aea lambda).contDiff.comp contDiff_fst)).add
    ((c89 hT lambda).contDiff.comp contDiff_snd)
theorem v36 (hT : 0 ≤ T) :
    Qm ℝ ∞ (eRX lambda hT) := by
  exact ((bIg hT).contDiff.comp
    ((ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T) :
      State iota →L[ℝ] bLr iota T).contDiff.comp contDiff_fst)).add
    ((awD hT lambda).contDiff.comp contDiff_snd)
@[simp] theorem o9c (hT : 0 ≤ T) (F : aiB iota T) :
    dci lambda hT (0, F) = c89 hT lambda F := by
  simp [dci]
@[simp] theorem v37 (hT : 0 ≤ T) (F : aiB iota T) :
    eRX lambda hT (0, F) = awD hT lambda F := by
  simp [eRX]
def dcj (hT : 0 ≤ T)
    (q : (B × State iota) × aiB iota T) :
    C(Icc (0 : ℝ) T, B × State iota) :=
  (ContinuousLinearMap.inl ℝ B (State iota)).compLeftContinuous ℝ (Icc (0 : ℝ) T)
      (ContinuousMap.const (Icc (0 : ℝ) T) q.1.1) +
    (ContinuousLinearMap.inr ℝ B (State iota)).compLeftContinuous ℝ (Icc (0 : ℝ) T)
      (dci lambda hT (q.1.2, q.2))
@[simp] theorem o9d (hT : 0 ≤ T)
    (q : (B × State iota) × aiB iota T) (t : Icc (0 : ℝ) T) :
    dcj lambda hT q t = (q.1.1, dci lambda hT (q.1.2, q.2) t) := by
  simp [dcj]
theorem v38 (hT : 0 ≤ T) :
    Qm ℝ ∞ (dcj (B := B) lambda hT) := by
  exact (((ContinuousLinearMap.inl ℝ B (State iota)).compLeftContinuous ℝ
    (Icc (0 : ℝ) T)).contDiff.comp
      ((ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T) :
        B →L[ℝ] C(Icc (0 : ℝ) T, B)).contDiff.comp
          (contDiff_fst.comp contDiff_fst))).add
    (((ContinuousLinearMap.inr ℝ B (State iota)).compLeftContinuous ℝ
      (Icc (0 : ℝ) T)).contDiff.comp
        ((o9b lambda hT).comp
          ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)))
variable (A : C(State iota, State iota →L[ℝ] State iota))
  (b : C(State iota, State iota)) (Delta : C(B × State iota, State iota))
def eRY (hT : 0 ≤ T)
    (q : (B × State iota) × aiB iota T) : aiB iota T :=
  eLr hT (ContinuousLinearMap.id ℝ (State iota →L[ℝ] State iota))
      (A.comp (dci lambda hT (q.1.2, q.2))) (eRX lambda hT (q.1.2, q.2)) +
    bIg hT (b.comp (dci lambda hT (q.1.2, q.2))) +
    bIg hT (Delta.comp (dcj lambda hT q)) -
    bIg hT (ContinuousMap.const (Icc (0 : ℝ) T) (bqo lambda q.1.2))
theorem v39 (hT : 0 ≤ T)
    (hA : Qm ℝ ∞ (A : State iota → State iota →L[ℝ] State iota))
    (hb : Qm ℝ ∞ (b : State iota → State iota))
    (aOs : Qm ℝ ∞ (Delta : B × State iota → State iota)) :
    Qm ℝ ∞ (eRY lambda A b Delta hT) := by
  have harg : Qm ℝ ∞ (fun q : (B × State iota) × aiB iota T =>
      (q.1.2, q.2)) := (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  have htrace : Qm ℝ ∞ (fun q : (B × State iota) × aiB iota T =>
      dci lambda hT (q.1.2, q.2)) := by
    simpa only [Function.comp_def] using (o9b lambda hT).comp harg
  have tW : Qm ℝ ∞ (fun q : (B × State iota) × aiB iota T =>
      eRX lambda hT (q.1.2, q.2)) := by
    simpa only [Function.comp_def] using (v36 lambda hT).comp harg
  have hAc : Qm ℝ ∞ (fun q : (B × State iota) × aiB iota T =>
      A.comp (dci lambda hT (q.1.2, q.2))) := by
    simpa only [Function.comp_def] using
      (gCb (Icc (0 : ℝ) T) A hA).comp htrace
  have hbc : Qm ℝ ∞ (fun q : (B × State iota) × aiB iota T =>
      b.comp (dci lambda hT (q.1.2, q.2))) := by
    simpa only [Function.comp_def] using
      (gCb (Icc (0 : ℝ) T) b hb).comp htrace
  let e : ULift.{max u v} (State iota) ≃L[ℝ] State iota := ContinuousLinearEquiv.ulift
  let jJy : C(B × State iota, ULift.{max u v} (State iota)) :=
    ⟨fun z => e.symm (Delta z), e.symm.continuous.comp Delta.continuous⟩
  let down : C(Icc (0 : ℝ) T, ULift.{max u v} (State iota)) →L[ℝ] bLr iota T :=
    e.toContinuousLinearMap.compLeftContinuous ℝ (Icc (0 : ℝ) T)
  have lBS : Qm ℝ ∞ (jJy : B × State iota → ULift.{max u v} (State iota)) :=
    e.symm.contDiff.comp aOs
  have dlG : Qm ℝ ∞ (fun q : (B × State iota) × aiB iota T =>
      jJy.comp (dcj lambda hT q)) := by
    simpa only [Function.comp_def] using
      (gCb (Icc (0 : ℝ) T) jJy lBS).comp
        (v38 (B := B) lambda hT)
  have hdc : Qm ℝ ∞ (fun q : (B × State iota) × aiB iota T =>
      Delta.comp (dcj lambda hT q)) := by
    have heq : (fun q : (B × State iota) × aiB iota T =>
        down (jJy.comp (dcj lambda hT q))) =
        (fun q => Delta.comp (dcj lambda hT q)) := by
      funext q
      apply ContinuousMap.ext
      intro t
      change e (e.symm (Delta (dcj lambda hT q t))) =
        Delta (dcj lambda hT q t)
      exact e.apply_symm_apply _
    simpa only [Function.comp_def, heq] using down.contDiff.comp dlG
  have aqD : Qm ℝ ∞ (fun q : (B × State iota) × aiB iota T =>
      ContinuousMap.const (Icc (0 : ℝ) T) (bqo lambda q.1.2)) := by
    change ContDiff ℝ ∞ (fun q : (B × State iota) × aiB iota T =>
      (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T) :
        State iota →L[ℝ] bLr iota T) (bqo lambda q.1.2))
    simpa only [Function.comp_def] using
      (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T) :
        State iota →L[ℝ] bLr iota T).contDiff.comp
          ((bqo lambda).contDiff.comp (contDiff_snd.comp contDiff_fst))
  have htop : Qm ℝ ∞ (fun q : (B × State iota) × aiB iota T =>
      eLr hT (ContinuousLinearMap.id ℝ (State iota →L[ℝ] State iota))
        (A.comp (dci lambda hT (q.1.2, q.2)))
        (eRX lambda hT (q.1.2, q.2))) := by
    simpa only [Function.comp_def] using
      (((eLr hT
        (ContinuousLinearMap.id ℝ (State iota →L[ℝ] State iota))).contDiff.comp hAc).clm_apply
          tW)
  have jG : Qm ℝ ∞ (fun q : (B × State iota) × aiB iota T =>
      bIg (E := State iota) hT (b.comp (dci lambda hT (q.1.2, q.2)))) := by
    simpa only [Function.comp_def] using
      (bIg (E := State iota) hT).contDiff.comp hbc
  have bHJ : Qm ℝ ∞ (fun q : (B × State iota) × aiB iota T =>
      bIg (E := State iota) hT (Delta.comp (dcj lambda hT q))) := by
    simpa only [Function.comp_def] using
      (bIg (E := State iota) hT).contDiff.comp hdc
  have nT : Qm ℝ ∞ (fun q : (B × State iota) × aiB iota T =>
      bIg (E := State iota) hT
        (ContinuousMap.const (Icc (0 : ℝ) T) (bqo lambda q.1.2))) := by
    simpa only [Function.comp_def] using
      (bIg (E := State iota) hT).contDiff.comp aqD
  change ContDiff ℝ ∞ (fun q : (B × State iota) × aiB iota T =>
    eLr hT (ContinuousLinearMap.id ℝ (State iota →L[ℝ] State iota))
      (A.comp (dci lambda hT (q.1.2, q.2))) (eRX lambda hT (q.1.2, q.2)) +
    bIg (E := State iota) hT (b.comp (dci lambda hT (q.1.2, q.2))) +
    bIg (E := State iota) hT (Delta.comp (dcj lambda hT q)) -
    bIg (E := State iota) hT
      (ContinuousMap.const (Icc (0 : ℝ) T) (bqo lambda q.1.2)))
  exact ((htop.add jG).add bHJ).sub nT
theorem v4a (hT : 0 ≤ T) (aOs : ∀ z, Delta (0, z) = 0)
    (F : aiB iota T) :
    eRY lambda A b Delta hT ((0, 0), F) = ilk lambda A b hT F := by
  have hcomp : Delta.comp (dcj lambda hT ((0, 0), F)) = 0 := by
    apply ContinuousMap.ext
    intro t
    change Delta (dcj lambda hT ((0, 0), F) t) = 0
    rw [o9d, o9c]
    exact aOs _
  simp only [eRY, o9c, v37, hcomp,
    map_zero, ContinuousMap.const_zero, add_zero, sub_zero, ilk]
theorem v4b [CompleteSpace B]
    (hA : ContDiff ℝ ∞ (A : State iota → State iota →L[ℝ] State iota))
    (hb : ContDiff ℝ ∞ (b : State iota → State iota))
    (aOs : ContDiff ℝ ∞ (Delta : B × State iota → State iota))
    (lBT : ∀ z, Delta (0, z) = 0)
    {rho : ℝ} (jD : 0 < rho) (C C0 : NNReal)
    (aPp : cI4 lambda rho C C0
      (fun x => A (aea lambda x) x + b (aea lambda x))) :
    let N := dSL lambda jD
      (fun x => A (aea lambda x) x + b (aea lambda x))
      C C0 aPp
    ∃ T : ℝ, ∃ hT : 0 < T, T ≤ 1 ∧ ∃ F : aiB iota T,
      N.a8U hT.le F = F ∧ ‖F‖ ≤ N.boR / 3 ∧
      ‖F‖ < N.boR ∧
      ∃ u : B × State iota → aiB iota T,
        u 0 = F ∧ ContDiffAt ℝ ∞ u 0 ∧
        (∀ᶠ q in 𝓝 0, eRY lambda A b Delta hT.le (q, u q) = u q) ∧
        (∀ᶠ q in 𝓝 (0, F),
          eRY lambda A b Delta hT.le q = q.2 ↔ u q.1 = q.2) ∧
        (∀ᶠ q in 𝓝 0, ‖u q‖ < N.boR) := by
  let N := dSL lambda jD
    (fun x => A (aea lambda x) x + b (aea lambda x))
    C C0 aPp
  obtain ⟨T, hT, hT1, F, hfix, apq, hstrict, zO⟩ := N.v29
  have hzero (G : aiB iota T) (hG : ‖G‖ ≤ N.boR) :
      eRY lambda A b Delta hT.le (0, G) = N.a8U hT.le G :=
    (v4a lambda A b Delta hT.le lBT G).trans
      (o57 lambda A b hT.le hT1 jD C C0 aPp G hG)
  obtain ⟨u, hu, hsmooth, eRZ, hunique⟩ :=
    ogx (eRY lambda A b Delta hT.le)
      (by simp : (∞ : ℕ∞ω) ≠ 0)
      (v39 lambda A b Delta hT.le hA hb aOs).contDiffAt
      ((hzero F hstrict.le).trans hfix) hstrict
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
      (by
        intro G H hG hH
        rw [hzero G hG, hzero H hH]
        exact zO G H hG hH)
  refine ⟨T, hT, hT1, F, hfix, apq, hstrict, u, hu, hsmooth, eRZ, hunique, ?_⟩
  have hmem : Metric.ball (0 : aiB iota T) N.boR ∈ 𝓝 (u 0) :=
    Metric.isOpen_ball.mem_nhds (by simpa only [hu, Metric.mem_ball, dist_zero_right] using hstrict)
  simpa only [Metric.mem_ball, dist_zero_right] using hsmooth.continuousAt.eventually hmem
end v35
section v4c
open aw8 byw c1P c1L
  anS bI6 c1I fRv
  o8K jJp eRw
  aUD
variable {n : ℕ} {M : Type u} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M] [SecondCountableTopology M] [Qf M] [Qi M]
  {g0 : RiemannianMetric n M} (d : Data g0)
  (L : aXl d.charts)
  (A : eRL (n := n) (M := M))
local notation "StateD" => State d.awV
local notation "BackgroundD" r:max =>
  aMF (M := M) (iota := Fin d.ai1) (2 * r + 2)
theorem vVA (k : ℕ)
    (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qb (𝓡 n) x), h x v w = h x w v) :
    bqo d.ale (d.aqv (k + 2) h hsymm) =
      d.aqv k (bdV d.fields d.charts g0 h)
        (doS d.fields d.charts g0 h hsymm) := by
  have r7 := d.o9e h hsymm
  dsimp only [byw.Data.ilD] at r7
  have ab7 : fSb (V := ↥d.bXn) (H := ↥d.bC4)
      d.bXo (d.aZS h hsymm)
      (d.aZS (bdV d.fields d.charts g0 h)
        (doS d.fields d.charts g0 h hsymm)) ↔
      ∀ j : d.awV,
        d.bfT.repr
            (d.aZS (bdV d.fields d.charts g0 h)
              (doS d.fields d.charts g0 h hsymm)) j =
          (d.ale j : ℝ) *
            d.bfT.repr (d.aZS h hsymm) j := by
    dsimp only [byw.Data.bfT, byw.Data.ale]
    apply o9f (V := ↥d.bXn) (H := ↥d.bC4)
      d.bXo
    all_goals first
      | exact d.eRH
      | exact d.fjk
      | exact d.gBR
  apply lp.ext
  funext i
  have hcoeff := ab7.mp r7 i
  change d.bfT.repr
      (d.aZS (bdV d.fields d.charts g0 h)
        (doS d.fields d.charts g0 h hsymm)) i =
    (d.ale i : ℝ) * d.bfT.repr (d.aZS h hsymm) i
    at hcoeff
  rw [o51]
  change (d.ale i : ℝ) / (1 + (d.ale i : ℝ)) *
      (bqk d.ale (k + 2) i *
        d.bfT.repr (d.aZS h hsymm) i) =
    bqk d.ale k i * d.bfT.repr
      (d.aZS (bdV d.fields d.charts g0 h)
        (doS d.fields d.charts g0 h hsymm)) i
  rw [hcoeff, o9g, gBv]
  have hden : 1 + (d.ale i : ℝ) ≠ 0 := by positivity
  field_simp
theorem lBU {background g : RiemannianMetric n M}
    (D : aO g) (B : aO background) (B0 : aO g0)
    (x : M) (v w : Qb (𝓡 n) x) :
    (baQ D B - baQ D B0) x v w =
      (baQ D B - baQ D B0) x w v := by
  change baQ D B x v w - baQ D B0 x v w =
    baQ D B x w v - baQ D B0 x w v
  rw [dC1 D B x v w, dC1 D B0 x v w]
def lBV (r p : ℕ) (hpr : 2 * p ≤ r)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
    (Psi : BackgroundD r ×
      (aMF (M := M) (iota := Fin d.ai1) (r + 1) ×
        a1P (iota := Fin d.ai1) d.charts.measure (2 * r + 1)) →
      cbx (iota := Fin d.ai1) A d.charts.measure (2 * r))
    (q : BackgroundD r × StateD) : StateD :=
  b6m d r (dSV d.fields A g0 d.charts.measure (2 * r)
    (Psi (q.1, b1N d L r p hpr hp q.2, d9Z d L r q.2)))
theorem v4d (r p : ℕ) (hpr : 2 * p ≤ r)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
    (Psi : BackgroundD r ×
      (aMF (M := M) (iota := Fin d.ai1) (r + 1) ×
        a1P (iota := Fin d.ai1) d.charts.measure (2 * r + 1)) →
      cbx (iota := Fin d.ai1) A d.charts.measure (2 * r))
    (aMq : Qm ℝ ∞ Psi) :
    Qm ℝ ∞ (lBV d L A r p hpr hp Psi) := by
  exact (b6m d r).contDiff.comp
    ((dSV d.fields A g0 d.charts.measure (2 * r)).contDiff.comp
      (aMq.comp (contDiff_fst.prodMk
        (((b1N d L r p hpr hp).contDiff.comp contDiff_snd).prodMk
          ((d9Z d L r).contDiff.comp contDiff_snd)))))
include L A in
theorem v4e (r p : ℕ) (hpr : 2 * p ≤ r)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ))) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ rho : ℝ, 0 < rho ∧
      ∃ Delta : BackgroundD r × StateD → StateD,
        Qm ℝ ∞ Delta ∧ (∀ z, Delta (0, z) = 0) ∧
        ∀ QB : BackgroundD r, ‖QB‖ < delta →
          ∀ (background g : RiemannianMetric n M) (D : aO g)
            (B : aO background) (B0 : aO g0)
            (h : alv (n := n) (M := M))
            (hsymm : ∀ (x : M) (v w : Qb (𝓡 n) x), h x v w = h x w v),
          (∀ ab w (hw : w.length ≤ 2 * r + 2) x,
            QB ab (aui w hw) x = aiC d.fields w
              (a1O d.fields background g0 ab) x) →
          (∀ (x : M) (v w : Qb (𝓡 n) x),
            g.inner x v w = g0.inner x v w + h x v w) →
          ‖d.aqv (2 * r + 1) h hsymm‖ ≤ rho →
          Delta (QB, d.aqv (2 * r + 1) h hsymm) =
            d.aqv (2 * r)
              (baQ D B - baQ D B0)
              (lBU D B B0) := by
  obtain ⟨delta, hdelta, Psi, aMq, bWb, lBI⟩ :=
    v22 d.fields g0 d.charts.measure A d.bXm
      (2 * r) (r + 1) (by omega)
  let rho : ℝ := (delta / (‖b1N d L r p hpr hp‖ + 1)) / 2
  have hden : 0 < ‖b1N d L r p hpr hp‖ + 1 := by positivity
  have jD : 0 < rho := half_pos (div_pos hdelta hden)
  have cQ (z : StateD) (hz : ‖z‖ ≤ rho) : ‖b1N d L r p hpr hp z‖ < delta := by
    have b93 : ‖z‖ < delta / (‖b1N d L r p hpr hp‖ + 1) :=
      hz.trans_lt (half_lt_self (div_pos hdelta hden))
    have ad7 := (lt_div_iff₀ hden).mp b93
    have hop := (b1N d L r p hpr hp).le_opNorm z
    nlinarith [norm_nonneg z]
  refine ⟨delta, hdelta, rho, jD, lBV d L A r p hpr hp Psi,
    v4d d L A r p hpr hp Psi aMq, ?_, ?_⟩
  · intro z
    simp only [lBV, bWb, map_zero]
  · intro QB cR9 background g D B B0 h hsymm hQB d7 hnorm
    let QC := b1N d L r p hpr hp (d.aqv (2 * r + 1) h hsymm)
    let HC := d9Z d L r (d.aqv (2 * r + 1) h hsymm)
    have hQC : ∀ ab w (hw : w.length ≤ r + 1) x,
        QC ab (aui w hw) x = aiC d.fields w
          (a1O d.fields g g0 ab) x := by
      intro ab w hw x
      rw [iml d g h d7 ab]
      exact lBN d L r p hpr hp h hsymm ab w hw x
    have hHC : ∀ ab w (hw : w.length ≤ 2 * r + 1),
        HC ab (aui w hw) =ᵐ[d.charts.measure] aiC d.fields w
          (a1O d.fields g g0 ab) := by
      intro ab w hw
      rw [iml d g h d7 ab]
      exact lBW d L r h hsymm ab w hw
    have hQ := lBI QB cR9 QC (cQ _ hnorm) HC background g hQB hQC hHC
    apply jI8 d r _
      (baQ D B - baQ D B0)
      (lBU D B B0)
    intro ab word hw
    exact v2Z d.fields g0 d.charts.measure A
      (Psi (QB, QC, HC)) background g D B B0 hQ ab word hw
structure fi9 (r : ℕ) where
  coefficient : StateD → StateD →L[ℝ] StateD
  lower : StateD → StateD
  correction : BackgroundD r × StateD → StateD
  eRy : Qm ℝ ∞ coefficient
  a9X : Qm ℝ ∞ lower
  jH8 : Qm ℝ ∞ correction
  v4f : coefficient 0 = 0
  o9h : ∀ z, correction (0, z) = 0
  radius : ℝ
  radius_pos : 0 < radius
  eRz : ℝ
  o6g : 0 < eRz
  aI9 : NNReal
  aOp : NNReal
  mixed : cI4 d.ale radius aI9 aOp
    (fun x => coefficient (aea d.ale x) x +
      lower (aea d.ale x))
  jH9 :
    ∀ (g : RiemannianMetric n M) (D : aO g) (B0 : aO g0)
      (h : alv (n := n) (M := M))
      (hsymm : ∀ (x : M) (v w : Qb (𝓡 n) x), h x v w = h x w v),
    (∀ (x : M) (v w : Qb (𝓡 n) x),
      g.inner x v w = g0.inner x v w + h x v w) →
    ‖d.aqv (2 * r + 1) h hsymm‖ ≤ radius →
    coefficient (aea d.ale
        (d.aqv (2 * r + 2) h hsymm))
        (d.aqv (2 * r + 2) h hsymm) +
      lower (aea d.ale
        (d.aqv (2 * r + 2) h hsymm)) =
      d.jJz (2 * r) D B0 h hsymm
  o55 :
    ∀ QB : BackgroundD r, ‖QB‖ < eRz →
      ∀ (background g : RiemannianMetric n M) (D : aO g)
        (B : aO background) (B0 : aO g0)
        (h : alv (n := n) (M := M))
        (hsymm : ∀ (x : M) (v w : Qb (𝓡 n) x), h x v w = h x w v),
      (∀ ab w (hw : w.length ≤ 2 * r + 2) x,
        QB ab (aui w hw) x = aiC d.fields w
          (a1O d.fields background g0 ab) x) →
      (∀ (x : M) (v w : Qb (𝓡 n) x),
        g.inner x v w = g0.inner x v w + h x v w) →
      ‖d.aqv (2 * r + 1) h hsymm‖ ≤ radius →
      correction (QB, d.aqv (2 * r + 1) h hsymm) =
        d.aqv (2 * r)
          (baQ D B - baQ D B0)
          (lBU D B B0)
include L A in
theorem v2s (r p : ℕ) (hpr : 2 * p ≤ r)
    (hp : (n : ℝ) < 2 * (2 * (p : ℝ))) {jJA : ℝ} (j4 : 0 < jJA) :
    ∃ K : fi9 d r, K.radius ≤ jJA := by
  obtain ⟨Aop, b, hA, hb, hA0, aWb, cOX, C, C0, aPp, hEq⟩ :=
    v4g d L A r p hpr hp
  obtain ⟨delta, hdelta, o9i, v4h, Delta, aOs, lBT, v4i⟩ :=
    v4e d L A r p hpr hp
  let rho : ℝ := min aWb (min o9i jJA)
  have jD : 0 < rho := lt_min cOX (lt_min v4h j4)
  have hbase : rho ≤ aWb := min_le_left _ _
  have bn1 : rho ≤ o9i := (min_le_right _ _).trans (min_le_left _ _)
  have apz : rho ≤ jJA := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨{
    coefficient := Aop
    lower := b
    correction := Delta
    eRy := hA
    a9X := hb
    jH8 := aOs
    v4f := hA0
    o9h := lBT
    radius := rho
    radius_pos := jD
    eRz := delta
    o6g := hdelta
    aI9 := C
    aOp := C0
    mixed := fun x y hx hy => aPp x y (hx.trans hbase) (hy.trans hbase)
    jH9 := fun g D B0 h hsymm d7 cQ =>
      hEq g D B0 h hsymm d7 (cQ.trans hbase)
    o55 := fun QB hQB background g D B B0 h hsymm hQ d7 cQ =>
      v4i QB hQB background g D B B0 h hsymm hQ d7 (cQ.trans bn1)
  }, apz⟩
namespace fi9
variable {d} {r : ℕ} (K : fi9 d r)
def gBz : C(StateD, StateD →L[ℝ] StateD) :=
  ⟨K.coefficient, K.eRy.continuous⟩
def gBA : C(StateD, StateD) := ⟨K.lower, K.a9X.continuous⟩
def lAm : C(BackgroundD r × StateD, StateD) :=
  ⟨K.correction, K.jH8.continuous⟩
def bvU : gBT d.ale :=
  dSL d.ale K.radius_pos
    (fun x => K.coefficient (aea d.ale x) x +
      K.lower (aea d.ale x))
    K.aI9 K.aOp K.mixed
def forcing {T : ℝ} (hT : 0 ≤ T) :
    (BackgroundD r × StateD) × aiB d.awV T → aiB d.awV T :=
  eRY d.ale K.gBz K.gBA K.lAm hT
theorem o59 : 2 * K.bvU.boR < K.radius :=
  o6T d.ale K.radius_pos
    (fun x => K.coefficient (aea d.ale x) x +
      K.lower (aea d.ale x))
    K.aI9 K.aOp K.mixed
theorem v13
    (g : RiemannianMetric n M) (D : aO g) (B0 : aO g0)
    (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qb (𝓡 n) x), h x v w = h x w v)
    (d7 : ∀ (x : M) (v w : Qb (𝓡 n) x),
      g.inner x v w = g0.inner x v w + h x v w)
    (cQ : ‖d.aqv (2 * r + 1) h hsymm‖ ≤ K.radius) :
    K.bvU.toFun (d.aqv (2 * r + 2) h hsymm) =
      d.jJz (2 * r) D B0 h hsymm := by
  have hJ : aea d.ale
      (d.aqv (2 * r + 2) h hsymm) =
      d.aqv (2 * r + 1) h hsymm := by
    simpa only [Nat.add_assoc] using
      ili d (2 * r + 1) h hsymm
  rw [bvU, o6S d.ale K.radius_pos
    (fun x => K.coefficient (aea d.ale x) x +
      K.lower (aea d.ale x))
    K.aI9 K.aOp K.mixed (by rw [hJ]; exact cQ)]
  exact K.jH9 g D B0 h hsymm d7 cQ
theorem vWd :
    ∃ T : ℝ, ∃ hT : 0 < T, T ≤ 1 ∧ ∃ F : aiB d.awV T,
      K.bvU.a8U hT.le F = F ∧
      ‖F‖ ≤ K.bvU.boR / 3 ∧ ‖F‖ < K.bvU.boR ∧
      ∃ u : BackgroundD r × StateD → aiB d.awV T,
        u 0 = F ∧ Ql ℝ ∞ u 0 ∧
        (∀ᶠ q in 𝓝 0, K.forcing hT.le (q, u q) = u q) ∧
        (∀ᶠ q in 𝓝 (0, F), K.forcing hT.le q = q.2 ↔ u q.1 = q.2) ∧
        (∀ᶠ q in 𝓝 0, ‖u q‖ < K.bvU.boR) :=
  v4b d.ale K.gBz K.gBA K.lAm
    K.eRy K.a9X K.jH8 K.o9h
    K.radius_pos K.aI9 K.aOp K.mixed
end fi9
end v4c
section Representatives
variable {iota B : Type*} [Countable iota] [Qk B] [Qu ℝ B]
  {T : ℝ} (lambda : iota → NNReal)
theorem v4j (hT : 0 ≤ T) (kappa : State iota) (F : aiB iota T) :
    eRX lambda hT (kappa, F) =ᵐ[aeL T]
      fun t => kappa + awD hT lambda F t := by
  let K : bLr iota T := ContinuousMap.const (Icc (0 : ℝ) T) kappa
  filter_upwards [fH4 hT K,
    Lp.coeFn_add (bIg hT K) (awD hT lambda F),
    ae_restrict_mem measurableSet_Ioc] with t hK hadd ht
  change (bIg hT K + awD hT lambda F) t = _
  rw [hadd, Pi.add_apply, hK ⟨ht.1.le, ht.2⟩]
  rfl
theorem vVK
    (A : C(State iota, State iota →L[ℝ] State iota))
    (b : C(State iota, State iota)) (Delta : C(B × State iota, State iota))
    (hT : 0 ≤ T) (QB : B) (kappa : State iota) (F : aiB iota T) :
    eRY lambda A b Delta hT ((QB, kappa), F) =ᵐ[aeL T] fun t =>
      A (aea lambda (kappa + awD hT lambda F t))
          (kappa + awD hT lambda F t) +
        b (aea lambda (kappa + awD hT lambda F t)) +
        Delta (QB, aea lambda (kappa + awD hT lambda F t)) -
        bqo lambda kappa := by
  let ev := ContinuousLinearMap.id ℝ (State iota →L[ℝ] State iota)
  let Z := dci lambda hT (kappa, F)
  let H := eRX lambda hT (kappa, F)
  let AP := A.comp Z
  let BP := b.comp Z
  let DP := Delta.comp (dcj lambda hT ((QB, kappa), F))
  let KP : bLr iota T :=
    ContinuousMap.const (Icc (0 : ℝ) T) (bqo lambda kappa)
  let top := product hT ev AP H
  let lower := bIg hT BP
  let correction := bIg hT DP
  let seed := bIg hT KP
  filter_upwards [jpO hT ev AP H,
    fH4 hT BP, fH4 hT DP, fH4 hT KP,
    Lp.coeFn_add top lower, Lp.coeFn_add (top + lower) correction,
    Lp.coeFn_sub (top + lower + correction) seed,
    v4j lambda hT kappa F, grP hT lambda F,
    ae_restrict_mem measurableSet_Ioc]
      with t htop jG bHJ aqD hadd hadd' hsub tW htrace ht
  have hmem : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
  have hZ : Z ⟨t, hmem⟩ =
      aea lambda (kappa + awD hT lambda F t) := by
    change aea lambda kappa + bSt hT lambda F ⟨t, hmem⟩ = _
    rw [map_add, htrace hmem]
  change (top + lower + correction - seed) t = _
  rw [hsub, Pi.sub_apply, hadd', Pi.add_apply, hadd, Pi.add_apply,
    htop hmem, jG hmem, bHJ hmem, aqD hmem]
  simp only [AP, BP, DP, KP, ContinuousMap.comp_apply, ContinuousMap.const_apply,
    o9d]
  change A (Z ⟨t, hmem⟩) (H t) + b (Z ⟨t, hmem⟩) +
    Delta (QB, Z ⟨t, hmem⟩) - bqo lambda kappa = _
  rw [hZ, tW]
end Representatives
section v4k
open aw8 byw c1L anS
  bI6 c1I fRv
end v4k
end PoincareMT.grQ
end
end
section
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators ENNReal
namespace PoincareMT.jIb
open aw8 byw cgR aUD
  bI6 fRl ik8
  gBo lz9
  h1G o6h amv
variable {n : ℕ} {M : Type*} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M] [Qf M] [Qi M]
  {g0 : RiemannianMetric n M} (d : Data g0)
  (L : aXl d.charts)
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "I" => 𝓡 n
variable (r p : ℕ) (hpr : p ≤ r) (hp : (n : ℝ) < 2 * (2 * (p : ℝ)))
def gBC (ab : d.agP) : State d.awV →L[ℝ] C(M, ℝ) :=
  fRy d L ab (2 * r) p [] (by simp only [List.length_nil]; omega) hp
def cI0 (ab : d.agP) (x : M) : State d.awV →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ x).comp (gBC d L r p hpr hp ab)
theorem jIc
    (h : alv (n := n) (M := M))
    (hs : ∀ (x : M) (v w : Qb I x), h x v w = h x w v)
    (ab : d.agP) (x : M) :
    cI0 d L r p hpr hp ab x (d.aqv (2 * r) h hs) =
      aps d.fields h ab x :=
  o6i d L ab (2 * r) p []
    (by simp only [List.length_nil]; omega) hp h hs x
def lAp (z : State d.awV) (x : M) : Coefficients (Fin d.ai1) :=
  WithLp.toLp 2 (fun ab : d.agP => cI0 d L r p hpr hp ab x z)
def db7 (z : State d.awV) (x : M) :
    Qb I x →L[ℝ] Qb I x →L[ℝ] ℝ :=
  c1N g0 d.fields x (lAp d L r p hpr hp z x)
def db8 (x : M) (v w : Qb I x) : State d.awV →L[ℝ] ℝ :=
  ∑ ab : d.agP,
    (g0.inner x (d.fields ab.1 x) v * g0.inner x (d.fields ab.2 x) w) •
      cI0 d L r p hpr hp ab x
theorem fjb (z : State d.awV) (x : M)
    (v w : Qb I x) :
    db8 d L r p hpr hp x v w z = db7 d L r p hpr hp z x v w := by
  classical
  rw [db7, fjc]
  simp only [db8, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro ab _
  change _ = cI0 d L r p hpr hp ab x z *
    g0.inner x (d.fields ab.1 x) v * g0.inner x (d.fields ab.2 x) w
  ring
theorem vWe
    (h : alv (n := n) (M := M))
    (hs : ∀ (x : M) (v w : Qb I x), h x v w = h x w v) (x : M) :
    db7 d L r p hpr hp (d.aqv (2 * r) h hs) x = h x := by
  have heq : lAp d L r p hpr hp
      (d.aqv (2 * r) h hs) x = probes d.fields h x := by
    ext ab
    exact jIc d L r p hpr hp h hs ab x
  rw [db7, heq]
  exact ilp g0 d.fields d.bXm h x
theorem gBD
    (h : alv (n := n) (M := M))
    (hs : ∀ (x : M) (v w : Qb I x), h x v w = h x w v)
    (x : M) (v w : Qb I x) :
    db8 d L r p hpr hp x v w (d.aqv (2 * r) h hs) = h x v w := by
  rw [fjb, vWe]
theorem o6j (z : State d.awV) (ab : d.agP) (x : M) :
    db7 d L r p hpr hp z x (d.fields ab.1 x) (d.fields ab.2 x) =
      cI0 d L r p hpr hp ab x z := by
  obtain ⟨h, hs, hlim⟩ := fRp d L r z
  have hleft := ((db8 d L r p hpr hp x (d.fields ab.1 x)
    (d.fields ab.2 x)).continuous.tendsto z).comp hlim
  have hright := ((cI0 d L r p hpr hp ab x).continuous.tendsto z).comp hlim
  have hid (j : ℕ) : db8 d L r p hpr hp x (d.fields ab.1 x) (d.fields ab.2 x)
      (d.aqv (2 * r) (h j) (hs j)) =
      cI0 d L r p hpr hp ab x (d.aqv (2 * r) (h j) (hs j)) := by
    rw [gBD, jIc]
    rfl
  rw [← fjb]
  exact tendsto_nhds_unique (by simpa only [Function.comp_def, hid] using hleft) hright
theorem vWf (z : State d.awV) (x : M)
    (v w : Qb I x) :
    db7 d L r p hpr hp z x v w = db7 d L r p hpr hp z x w v := by
  obtain ⟨h, hs, hlim⟩ := fRp d L r z
  have hleft := ((db8 d L r p hpr hp x v w).continuous.tendsto z).comp hlim
  have hright := ((db8 d L r p hpr hp x w v).continuous.tendsto z).comp hlim
  have hid (j : ℕ) : db8 d L r p hpr hp x v w
      (d.aqv (2 * r) (h j) (hs j)) =
      db8 d L r p hpr hp x w v
        (d.aqv (2 * r) (h j) (hs j)) := by
    rw [gBD, gBD]
    exact hs j x v w
  rw [← fjb, ← fjb]
  exact tendsto_nhds_unique (by simpa only [Function.comp_def, hid] using hleft) hright
theorem vWg (dQ : Qw I I M M ∞) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hdom : d.charts.measure.map dQ ≤ C • d.charts.measure)
    (z : State d.awV) (x : M) (v w : Qb I x) :
    db7 d L r p hpr hp (aTA d dQ hC hdom L r z) x v w =
      db7 d L r p hpr hp z (dQ x)
        (mfderiv I I dQ x v) (mfderiv I I dQ x w) := by
  obtain ⟨h, hs, hlim⟩ := fRp d L r z
  have hleft := ((db8 d L r p hpr hp x v w).continuous.tendsto _).comp
    (((aTA d dQ hC hdom L r).continuous.tendsto z).comp hlim)
  have hright := ((db8 d L r p hpr hp (dQ x)
    (mfderiv I I dQ x v) (mfderiv I I dQ x w)).continuous.tendsto z).comp hlim
  have hid (j : ℕ) : db8 d L r p hpr hp x v w
      (aTA d dQ hC hdom L r (d.aqv (2 * r) (h j) (hs j))) =
      db8 d L r p hpr hp (dQ x) (mfderiv I I dQ x v) (mfderiv I I dQ x w)
        (d.aqv (2 * r) (h j) (hs j)) := by
    rw [gBr, gBD,
      gBD, fRm]
  rw [← fjb, ← fjb]
  exact tendsto_nhds_unique (by simpa only [Function.comp_def, hid] using hleft) hright
theorem vWh (dQ : Qw I I M M ∞) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hdom : d.charts.measure.map dQ ≤ C • d.charts.measure)
    (z : State d.awV) (ab : d.agP) (x : M) :
    cI0 d L r p hpr hp ab (dQ x) z =
      ∑ cd : d.agP,
        (db2 d dQ.symm ab.1 cd.1 x *
          db2 d dQ.symm ab.2 cd.2 x) *
        cI0 d L r p hpr hp cd x (aTA d dQ hC hdom L r z) := by
  classical
  let v := dSz.aXk dQ (d.fields ab.1) x
  let w := dSz.aXk dQ (d.fields ab.2) x
  have hvalue := vWg d L r p hpr hp dQ hC hdom z x v w
  dsimp only [v, w] at hvalue
  rw [dSz.dbZ, dSz.dbZ,
    o6j] at hvalue
  rw [← hvalue, db7, fjc]
  apply Finset.sum_congr rfl
  intro cd _
  change cI0 d L r p hpr hp cd x (aTA d dQ hC hdom L r z) *
      g0.inner x (d.fields cd.1 x) v * g0.inner x (d.fields cd.2 x) w = _
  simp only [db2, cgS]
  change _ = (g0.inner x (d.fields cd.1 x) v * g0.inner x (d.fields cd.2 x) w) * _
  ring
section Paths
variable {K : Type*} [Qc K] [CompactSpace K]
def o6k (ab : d.agP) (x : M) :
    C(K, State d.awV) →L[ℝ] C(K, ℝ) :=
  (cI0 d L r p hpr hp ab x).compLeftContinuous ℝ K
def b1K (z : C(K, State d.awV)) (ab : d.agP) (x : M) : C(K, ℝ) :=
  o6k d L r p hpr hp ab x z
@[simp] theorem ae4k (z : C(K, State d.awV))
    (ab : d.agP) (x : M) (t : K) :
    b1K d L r p hpr hp z ab x t = gBC d L r p hpr hp ab (z t) x := rfl
variable {P : Type*} [Qk P] [Qu ℝ P]
def jId (dQ : P → Qw I I M M ∞)
    (orbit : P → C(K, State d.awV)) (ab : d.agP) (x : M)
    (a : P) : C(K, ℝ) :=
  ∑ cd : d.agP,
    (db2 d (dQ a).symm ab.1 cd.1 x *
      db2 d (dQ a).symm ab.2 cd.2 x) •
      b1K d L r p hpr hp (orbit a) cd x
theorem o6l {U : Set P} (hU : IsOpen U) (h0 : 0 ∈ U)
    (dQ : P → Qw I I M M ∞)
    (aaV : Qg (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => dQ q.1 q.2) (U ×ˢ univ))
    (hInv : Qg (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => (dQ q.1).symm q.2) (U ×ˢ univ))
    (i j : Fin d.ai1) (x : M) :
    Ql ℝ ∞ (fun a => db2 d (dQ a).symm i j x) 0 := by
  have wL : Qg (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => ((dQ q.1).symm).symm q.2) (U ×ˢ univ) := by
    exact aaV
  have h := o5O d (fun a => (dQ a).symm) hInv wL i j
  have sO := h.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
    (fun a ha => ⟨ha, mem_univ x⟩)
  exact (sO.contMDiffAt (hU.mem_nhds h0)).contDiffAt
theorem vWi {U : Set P} (hU : IsOpen U) (h0 : 0 ∈ U)
    (dQ : P → Qw I I M M ∞)
    (aaV : Qg (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => dQ q.1 q.2) (U ×ˢ univ))
    (hInv : Qg (𝓘(ℝ, P).prod I) I ∞
      (fun q : P × M => (dQ q.1).symm q.2) (U ×ˢ univ))
    (orbit : P → C(K, State d.awV)) (amZ : Ql ℝ ∞ orbit 0)
    (ab : d.agP) (x : M) :
    Ql ℝ ∞ (jId d L r p hpr hp dQ orbit ab x) 0 := by
  apply ContDiffAt.sum
  intro cd _
  let A : C(K, State d.awV) →L[ℝ] C(K, ℝ) :=
    o6k d L r p hpr hp cd x
  have abf : Ql ℝ ∞
      (fun a => b1K d L r p hpr hp (orbit a) cd x) 0 := by
    simpa only [Function.comp_def, A, b1K] using (A.contDiff.contDiffAt.comp 0 amZ)
  exact ((o6l d hU h0 dQ aaV hInv ab.1 cd.1 x).mul
    (o6l d hU h0 dQ aaV hInv ab.2 cd.2 x)).smul abf
theorem vWj {dQ : P → Qw I I M M ∞}
    {orbit : P → C(K, State d.awV)}
    (z : C(K, State d.awV)) (a : P) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hdom : d.charts.measure.map (dQ a) ≤ C • d.charts.measure)
    (amZ : ∀ t : K, orbit a t = aTA d (dQ a) hC hdom L r (z t))
    (ab : d.agP) (x : M) :
    jId d L r p hpr hp dQ orbit ab x a =
      b1K d L r p hpr hp z ab (dQ a x) := by
  classical
  ext t
  simp only [jId, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul]
  change (∑ cd : d.agP, _ * cI0 d L r p hpr hp cd x (orbit a t)) = _
  simp only [amZ t]
  exact (vWh d L r p hpr hp (dQ a) hC hdom (z t) ab x).symm
theorem vWk (z : C(K, State d.awV)) (x : M)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (h0 : 0 ∈ U)
    (dQ : (Fin n → ℝ) → Qw I I M M ∞)
    (aaV : Qg (𝓘(ℝ, Fin n → ℝ).prod I) I ∞
      (fun q : (Fin n → ℝ) × M => dQ q.1 q.2) (U ×ˢ univ))
    (hInv : Qg (𝓘(ℝ, Fin n → ℝ).prod I) I ∞
      (fun q : (Fin n → ℝ) × M => (dQ q.1).symm q.2) (U ×ˢ univ))
    (inv : E → (Fin n → ℝ)) (hinv : Ql ℝ ∞ inv (extChartAt I x x))
    (eRC : inv (extChartAt I x x) = 0)
    (hright : ∀ᶠ y in 𝓝 (extChartAt I x x), dQ (inv y) x = (extChartAt I x).symm y)
    (orbit : (Fin n → ℝ) → C(K, State d.awV))
    (hsmooth : Ql ℝ ∞ orbit 0)
    {V : Set (Fin n → ℝ)} (hV : V ∈ 𝓝 0) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hdom : ∀ a ∈ V, d.charts.measure.map (dQ a) ≤ C • d.charts.measure)
    (amZ : ∀ a (ha : a ∈ V) (t : K),
      orbit a t = aTA d (dQ a) hC (hdom a ha) L r (z t))
    (ab : d.agP) :
    ContMDiffAt I 𝓘(ℝ, C(K, ℝ)) ∞ (b1K d L r p hpr hp z ab) x := by
  let Q := jId d L r p hpr hp dQ orbit ab x
  have hQ : Ql ℝ ∞ Q (inv (extChartAt I x x)) := by
    rw [eRC]
    exact vWi d L r p hpr hp hU h0 dQ aaV hInv
      orbit hsmooth ab x
  have htend : Tendsto inv (𝓝 (extChartAt I x x)) (𝓝 0) := by
    simpa only [eRC] using hinv.continuousAt.tendsto
  have heq : (fun y => b1K d L r p hpr hp z ab ((extChartAt I x).symm y)) =ᶠ[
      𝓝 (extChartAt I x x)] (fun y => Q (inv y)) := by
    filter_upwards [hright, htend hV] with y hy hyV
    rw [← hy]
    exact (vWj d L r p hpr hp z (inv y) hC (hdom _ hyV)
      (amZ _ hyV) ab x).symm
  rw [contMDiffAt_iff_source]
  exact ((hQ.comp (extChartAt I x x) hinv).congr_of_eventuallyEq heq).contMDiffAt.contMDiffWithinAt
def cSa (z : C(K, State d.awV))
    (ag1 : ∀ ab : d.agP,
      Qo I 𝓘(ℝ, C(K, ℝ)) ∞ (b1K d L r p hpr hp z ab))
    (t : K) : alv (n := n) (M := M) :=
  fi0 g0 d.fields (lAp d L r p hpr hp (z t))
    (fun ab => (ContinuousMap.evalCLM ℝ t).contMDiff.comp (ag1 ab))
@[simp] theorem vWl (z : C(K, State d.awV))
    (ag1 : ∀ ab : d.agP,
      Qo I 𝓘(ℝ, C(K, ℝ)) ∞ (b1K d L r p hpr hp z ab))
    (t : K) (x : M) :
    cSa d L r p hpr hp z ag1 t x = db7 d L r p hpr hp (z t) x := rfl
theorem dSF (z : C(K, State d.awV))
    (ag1 : ∀ ab : d.agP,
      Qo I 𝓘(ℝ, C(K, ℝ)) ∞ (b1K d L r p hpr hp z ab))
    (t : K) (x : M) (v w : Qb I x) :
    cSa d L r p hpr hp z ag1 t x v w =
      cSa d L r p hpr hp z ag1 t x w v :=
  vWf d L r p hpr hp (z t) x v w
theorem lAq (z : C(K, State d.awV))
    (ag1 : ∀ ab : d.agP,
      Qo I 𝓘(ℝ, C(K, ℝ)) ∞ (b1K d L r p hpr hp z ab))
    (t : K) (ab : d.agP) (x : M) :
    aps d.fields (cSa d L r p hpr hp z ag1 t) ab x =
      b1K d L r p hpr hp z ab x t :=
  o6j d L r p hpr hp (z t) ab x
def jIe (z : C(K, State d.awV))
    (V W : (x : M) → Qb I x) (x : M) : C(K, ℝ) :=
  ∑ ab : d.agP,
    (g0.inner x (d.fields ab.1 x) (V x) * g0.inner x (d.fields ab.2 x) (W x)) •
      b1K d L r p hpr hp z ab x
theorem vWm (z : C(K, State d.awV))
    (V W : (x : M) → Qb I x) (x : M) (t : K) :
    jIe d L r p hpr hp z V W x t =
      db7 d L r p hpr hp (z t) x (V x) (W x) := by
  classical
  rw [jIe, db7, fjc]
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro ab _
  change (g0.inner x (d.fields ab.1 x) (V x) * g0.inner x (d.fields ab.2 x) (W x)) *
      cI0 d L r p hpr hp ab x (z t) =
      cI0 d L r p hpr hp ab x (z t) *
        g0.inner x (d.fields ab.1 x) (V x) * g0.inner x (d.fields ab.2 x) (W x)
  ring
theorem o6m {S : Set M} (V : (x : M) → Qb I x)
    (hV : Qg I ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, V x⟩ : TangentBundle I M)) S) (a : Fin d.ai1) :
    Qg I 𝓘(ℝ, ℝ) ∞ (fun x => g0.inner x (d.fields a x) (V x)) S := by
  have hpair := ContMDiffOn.clm_bundle_apply₂
    (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := Qb I) (E₂ := Qb I) (E₃ := fun _ : M => ℝ)
    (b := id) (ψ := fun x => g0.inner x) g0.contMDiff.contMDiffOn
    (d.fields a).contMDiff.contMDiffOn hV
  intro x hx
  exact (Bundle.contMDiffWithinAt_totalSpace.mp (hpair x hx)).2
theorem vWn (z : C(K, State d.awV))
    (ag1 : ∀ ab : d.agP,
      Qo I 𝓘(ℝ, C(K, ℝ)) ∞ (b1K d L r p hpr hp z ab))
    {S : Set M} (V W : (x : M) → Qb I x)
    (hV : Qg I ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, V x⟩ : TangentBundle I M)) S)
    (hW : Qg I ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, W x⟩ : TangentBundle I M)) S) :
    Qg I 𝓘(ℝ, C(K, ℝ)) ∞ (jIe d L r p hpr hp z V W) S := by
  apply contMDiffOn_finsetSum
  intro ab _
  exact ((o6m d V hV ab.1).mul
    (o6m d W hW ab.2)).smul (ag1 ab).contMDiffOn
def lAr (z : C(K, State d.awV))
    (base : M) (i j : Fin n) (x : M) : C(K, ℝ) :=
  jIe d L r p hpr hp z (anS.oX base i)
    (anS.oX base j) x
theorem vWo (z : C(K, State d.awV))
    (base : M) (i j : Fin n) (x : M) (t : K) :
    lAr d L r p hpr hp z base i j x t =
      db7 d L r p hpr hp (z t) x
        (anS.oX base i x) (anS.oX base j x) :=
  vWm d L r p hpr hp z _ _ x t
theorem vWp (z : C(K, State d.awV))
    (ag1 : ∀ ab : d.agP,
      Qo I 𝓘(ℝ, C(K, ℝ)) ∞ (b1K d L r p hpr hp z ab))
    (base : M) (i j : Fin n) :
    Qg I 𝓘(ℝ, C(K, ℝ)) ∞ (lAr d L r p hpr hp z base i j)
      (chartAt E base).source :=
  vWn d L r p hpr hp z ag1 _ _
    (anS.aXO base i)
    (anS.aXO base j)
theorem vWq (z : C(K, State d.awV))
    (lAs : ∀ (U : Set (Fin n → ℝ)), IsOpen U → 0 ∈ U →
      ∀ (dQ : (Fin n → ℝ) → Qw I I M M ∞),
        dQ 0 = Diffeomorph.refl I M ∞ →
        Qg (𝓘(ℝ, Fin n → ℝ).prod I) I ∞
          (fun q : (Fin n → ℝ) × M => dQ q.1 q.2) (U ×ˢ univ) →
        Qg (𝓘(ℝ, Fin n → ℝ).prod I) I ∞
          (fun q : (Fin n → ℝ) × M => (dQ q.1).symm q.2) (U ×ˢ univ) →
        ∃ V : Set (Fin n → ℝ), V ∈ 𝓝 0 ∧
          ∃ (C : ℝ≥0∞) (hC : C ≠ ⊤)
            (hdom : ∀ a ∈ V, d.charts.measure.map (dQ a) ≤ C • d.charts.measure)
            (orbit : (Fin n → ℝ) → C(K, State d.awV)),
            Ql ℝ ∞ orbit 0 ∧
              ∀ a (ha : a ∈ V) (t : K),
                orbit a t = aTA d (dQ a) hC (hdom a ha) L r (z t))
    (ab : d.agP) :
    Qo I 𝓘(ℝ, C(K, ℝ)) ∞ (b1K d L r p hpr hp z ab) := by
  intro x
  obtain ⟨U, hU, h0, dQ, bi2, aaV, hInv, inv, hinv, eRC, hright⟩ :=
    vWr (n := n) x
  obtain ⟨V, hV, C, hC, hdom, orbit, hsmooth, amZ⟩ :=
    lAs U hU h0 dQ bi2 aaV hInv
  exact vWk d L r p hpr hp z x hU h0 dQ aaV hInv
    inv hinv eRC (hright.mono fun _ hy => hy.2) orbit hsmooth hV hC hdom amZ ab
end Paths
end PoincareMT.jIb
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
namespace ip1
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M]
theorem lhg
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (F : bY 3 M (Set.Ico a b))
    (jo : kD.{u})
    (oC : b4s (F.connection a) a) :
    ibh a b F := by
  exact yVp ha hab F jo oC
theorem pnR
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (F : bY 3 M (Set.Ico a b))
    (oC : b4s (F.connection a) a) :
    ibh a b F := by
  exact lhg ha hab F aXQ oC
end ip1
end PoincareMT
end
section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u v
namespace PoincareMT.aaE.Variation.Geometry
open aaE.aun
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local instance yWA : Qk (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance yWB : Qu ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance variationActionBilinGroup :
    Qk (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance yWC :
    Qu ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
set_option maxHeartbeats 800000 in
theorem drA {X : Type v}
    [Qk X] [Qu ℝ X] {S : Set X} {J : Set ℝ}
    (F : bY n M J) (time : X → ℝ) (α : X → M)
    (V W : ∀ z, Qb (𝓡 n) (α z))
    (htime : Qg (𝓘(ℝ, X)) (𝓘(ℝ, ℝ)) ∞ time S)
    (hα : Qg (𝓘(ℝ, X)) (𝓡 n) ∞ α S)
    (hV : Qg (𝓘(ℝ, X)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α z) (V z)) S)
    (hW : Qg (𝓘(ℝ, X)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α z) (W z)) S)
    (hmem : MapsTo time S J) :
    Qg (𝓘(ℝ, X)) (𝓘(ℝ, ℝ)) ∞
      (fun z ↦ (F.metric (time z)).inner (α z) (V z) (W z)) S := by
  have d7 := F.smooth.comp (htime.prodMk hα) (fun z hz ↦ ⟨hmem hz, mem_univ _⟩)
  have hp := d7.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hV hW
  intro z hz
  simpa only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
    using (Bundle.contMDiffWithinAt_totalSpace.mp (hp z hz)).2
def aME {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (z : ℝ × ℝ) : ℝ :=
  axb F T (fun s ↦ V.wJ s z.2) z.1
def cC2 {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (u : ℝ) : ℝ :=
  ∫ s in Real.sqrt τ₁..Real.sqrt τ₂, aME V (s, u)
theorem qgJ {J : Set ℝ} {F : bY n M J}
    {T τ : ℝ} {p : adA F T 0 τ}
    (V : aqx F T 0 τ p) (u : ℝ) :
    cC2 V u =
      chR F T τ (fun s => V.wJ s u) := by
  simp only [cC2, Real.sqrt_zero, chR, aME]
set_option maxHeartbeats 1000000 in
theorem b6e {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (aoS : Qo (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => 2 * z.1 ^ 2 *
        (F.connection (T - z.1 ^ 2)).aF z.2))
    {p : adA F T τ₁ τ₂} (V : aqx F T τ₁ τ₂ p) :
    Qt ℝ ∞ (aME V)
      (abF τ₁ τ₂ ×ˢ V.afZ) := by
  let S := abF τ₁ τ₂ ×ˢ V.afZ
  let H := fun z : ℝ × ℝ ↦ V.wJ z.1 z.2
  have hH : Qg (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞ H S := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact V.azM.mono V.aA2
  have hA : Qg (𝓘(ℝ, ℝ × ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : ℝ × ℝ ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (H z)
        (jV (n := n) (fun r ↦ H (r, z.2)) z.1)) S := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (j1p V.aKW H V.azM).mono V.aA2
  have ht : Qg (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × ℝ ↦ T - z.1 ^ 2) S :=
    (contDiff_const.sub (contDiff_fst.pow 2)).contMDiff.contMDiffOn
  have hmem : MapsTo (fun z : ℝ × ℝ ↦ T - z.1 ^ 2) S J := by
    intro z hz
    apply p.agF
    have hz0 : 0 ≤ z.1 := (Real.sqrt_nonneg τ₁).trans hz.1.1
    constructor
    · nlinarith [Real.sq_sqrt p.nonnegative, Real.sqrt_nonneg τ₁, hz.1.1]
    · nlinarith [Real.sq_sqrt (p.nonnegative.trans p.ordered.le), Real.sqrt_nonneg τ₂, hz.1.2]
  have hg := (drA F (fun z : ℝ × ℝ ↦ T - z.1 ^ 2) H
    (fun z ↦ jV (n := n) (fun r ↦ H (r, z.2)) z.1)
    (fun z ↦ jV (n := n) (fun r ↦ H (r, z.2)) z.1) ht hH hA hA hmem).contDiffOn
  have hV := (aoS.comp_contMDiffOn
    (contDiff_fst.contMDiff.contMDiffOn.prodMk hH)).contDiffOn
  exact hV.add (contDiffOn_const.mul hg)
theorem ml2 {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (aoS : Qo (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => 2 * z.1 ^ 2 *
        (F.connection (T - z.1 ^ 2)).aF z.2))
    {p : adA F T τ₁ τ₂} (V : aqx F T τ₁ τ₂ p)
    {u : ℝ} (hu : u ∈ V.afZ) :
    Qq (cC2 V)
      (∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
        a2O (abF τ₁ τ₂) V.afZ
          (aME V) (s, u)) u := by
  have h := dzE (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
    isOpen_Ioo (aME V) (b6e aoS V) hu
  exact h
theorem zav {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (aoS : Qo (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => 2 * z.1 ^ 2 *
        (F.connection (T - z.1 ^ 2)).aF z.2))
    {p : adA F T τ₁ τ₂} (V : aqx F T τ₁ τ₂ p)
    {u : ℝ} (hu : u ∈ V.afZ) :
    Qq (fun v ↦ deriv (cC2 V) v)
      (∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
        a2O (abF τ₁ τ₂) V.afZ
          (a2O (abF τ₁ τ₂) V.afZ
            (aME V)) (s, u)) u := by
  have hC : UniqueDiffOn ℝ (abF τ₁ τ₂) :=
    uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
  have hd := dzE (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
    isOpen_Ioo (a2O (abF τ₁ τ₂) V.afZ
      (aME V))
    (b0C hC isOpen_Ioo _
      (b6e aoS V)) hu
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
  exact (ml2 aoS V hv).deriv
def cA7 {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (s : ℝ) : ℝ :=
  (F.metric (T - s ^ 2)).inner (V.ac1 s)
    (acy (n := n) V.ac1 (abF τ₁ τ₂) s)
    (atq V s)
set_option maxHeartbeats 1000000 in
theorem gzZ {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) :
    Qt ℝ ∞ (cA7 V) (abF τ₁ τ₂) := by
  let C := abF τ₁ τ₂
  let U := (fun s : ℝ ↦ (s, (0 : ℝ))) ⁻¹' V.awH
  have hU : IsOpen U := V.aKW.preimage (continuous_id.prodMk continuous_const)
  have hCU : C ⊆ U := fun s hs ↦
    V.aA2 ⟨hs, neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have hC : UniqueDiffOn ℝ C := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
  have hα : Qg (𝓘(ℝ, ℝ)) (𝓡 n) ∞ V.ac1 U :=
    V.azM.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun s hs ↦ hs)
  have hA : Qg (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (V.ac1 s)
        (acy (n := n) V.ac1 C s)) C := by
    apply ((drB hU V.ac1 hα (1 : ℝ)).mono hCU).congr
    intro s hs
    apply congrArg (fun w : Qb (𝓡 n) (V.ac1 s) ↦
      Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (V.ac1 s) w)
    unfold acy
    rw [mfderivWithin_eq_mfderiv (hC.uniqueMDiffOn s hs)
      (((hα s (hCU hs)).contMDiffAt (hU.mem_nhds (hCU hs))).mdifferentiableAt (by simp))]
  have ht : Qg (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞ (fun s : ℝ ↦ T - s ^ 2) C :=
    (contDiff_const.sub (contDiff_id.pow 2)).contMDiff.contMDiffOn
  have hmem : MapsTo (fun s : ℝ ↦ T - s ^ 2) C J := by
    intro s hs
    apply p.agF
    have hs0 : 0 ≤ s := (Real.sqrt_nonneg τ₁).trans hs.1
    constructor
    · nlinarith [Real.sq_sqrt p.nonnegative, Real.sqrt_nonneg τ₁, hs.1]
    · nlinarith [Real.sq_sqrt (p.nonnegative.trans p.ordered.le), Real.sqrt_nonneg τ₂, hs.2]
  exact (drA F (fun s : ℝ ↦ T - s ^ 2) V.ac1
    (acy (n := n) V.ac1 C) (atq V)
    ht (hα.mono hCU) hA ((iEe V).mono hCU) hmem).contDiffOn
end PoincareMT.aaE.Variation.Geometry
end
end
section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Bundle intervalIntegral ENNReal
universe u
namespace PoincareMT.aaE.aun
theorem qg7 {m : ℕ} (t : Fin (m + 1) → ℝ)
    (ht : Monotone t) (f : ℝ → ℝ)
    (hf : Qn f volume (t 0) (t (Fin.last m))) :
    (∑ i : Fin m, ∫ s in t i.castSucc..t i.succ, f s) =
      ∫ s in t 0..t (Fin.last m), f s := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have fO : Qn f volume (t 0) (t (Fin.last m).castSucc) :=
      hf.mono_set (by
        rw [uIcc_of_le (ht (Fin.zero_le _)),
          uIcc_of_le (ht (Fin.zero_le _))]
        exact Icc_subset_Icc le_rfl (ht (Fin.le_last _)))
    have hlast : Qn f volume
        (t (Fin.last m).castSucc) (t (Fin.last (m + 1))) :=
      let zbF : (Fin.last m).castSucc ≤ Fin.last (m + 1) := by
        simpa only [Fin.succ_last] using Fin.castSucc_le_succ (Fin.last m)
      hf.mono_set (by
        rw [uIcc_of_le (ht zbF),
          uIcc_of_le (ht (Fin.zero_le _))]
        exact Icc_subset_Icc (ht (Fin.zero_le _)) le_rfl)
    have hsum := ih (fun i => t i.castSucc) (ht.comp (fun _ _ hij => hij)) fO
    simpa only [Fin.castSucc_zero, Fin.succ_last] using
      hsum ▸ intervalIntegral.integral_add_adjacent_intervals fO hlast
variable {n : ℕ} {M : Type u} [Qv M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem eWB {J : Set ℝ} (F : bY n M J)
    (T : ℝ) {a b : ℝ} (hab : a ≤ b) (x : M) (α : ℝ → M)
    (hreg : Qg (𝓘(ℝ, ℝ)) (𝓡 n) 1 α (Ioo a b))
    (hsrc : MapsTo α (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source)
    (aoS : Qr
      (fun s => 2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (α s)) (Icc a b))
    (hint : Qn (axb F T α) volume a b)
    (v : aKq (Qa ℝ (Fin n)) a b)
    (hv : (v : ℝ → Qa ℝ (Fin n)) =ᵐ[volume.restrict (Icc a b)]
      deriv ((extChartAt (𝓡 n) x) ∘ α)) :
    (∫ s in a..b, a4H F T x (s, α s) (v s) (v s)) +
      (∫ s in a..b, 2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (α s)) =
      ∫ s in a..b, axb F T α s := by
  let V := fun s => 2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (α s)
  have hV : Qn V volume a b := aoS.intervalIntegrable_of_Icc hab
  have aOh : (∫ s in a..b, a4H F T x (s, α s) (v s) (v s)) =
      ∫ s in a..b, axb F T α s - V s := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    have hmem : ∀ᵐ s ∂volume.restrict (Icc a b), s ∈ Ioo a b := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hv, hmem] with s hs hsI
    rw [hs]
    have hdiff := ((hreg s hsI).contMDiffAt (isOpen_Ioo.mem_nhds hsI)).mdifferentiableAt
      (by norm_num)
    change (1 / 2 : ℝ) * bBb (F.metric (T - s ^ 2)) x (α s)
      (deriv ((extChartAt (𝓡 n) x) ∘ α) s) (deriv ((extChartAt (𝓡 n) x) ∘ α) s) = _
    rw [f1z _ (hsrc (Ioo_subset_Icc_self hsI)) hdiff]
    simp only [axb, apu, V, add_sub_cancel_left]
  rw [aOh, intervalIntegral.integral_sub hint hV, sub_add_cancel]
theorem j2a {J : Set ℝ} (F : bY n M J)
    (T : ℝ) {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (hab : ∀ i, a i ≤ b i) (x : ι → M)
    (K : ι → Set M) (hK : ∀ i, Qp (K i))
    (hsrc : ∀ i, K i ⊆ (chartAt (Qa ℝ (Fin n)) (x i)).source)
    (htime : ∀ i s, s ∈ Icc (a i) (b i) → T - s ^ 2 ∈ J)
    (aoS : ∀ i, Qr
      (fun z : ℝ × M => 2 * z.1 ^ 2 * (F.connection (T - z.1 ^ 2)).aF z.2)
      (Icc (a i) (b i) ×ˢ K i))
    (α : ℕ → ℝ → M) (γ : ℝ → M)
    (hα : ∀ i k, Qr (α k) (Icc (a i) (b i)))
    (hγ : ∀ i, Qr γ (Icc (a i) (b i)))
    (hαK : ∀ i k, MapsTo (α k) (Icc (a i) (b i)) (K i))
    (hγK : ∀ i, MapsTo γ (Icc (a i) (b i)) (K i))
    (hlim : ∀ i, TendstoUniformlyOn α γ atTop (Icc (a i) (b i)))
    (v : ∀ i, ℕ → aKq (Qa ℝ (Fin n)) (a i) (b i))
    (w : ∀ i, aKq (Qa ℝ (Fin n)) (a i) (b i))
    (C : ι → ℝ) (hbound : ∀ i k, ‖v i k‖ ≤ C i)
    (aaj : ∀ i, ∀ l : aKq (Qa ℝ (Fin n)) (a i) (b i) →L[ℝ] ℝ,
      Tendsto (fun k => l (v i k)) atTop (𝓝 (l (w i))))
    (action : ℕ → ℝ) (L : ℝ) (afT : Tendsto action atTop (𝓝 L))
    (zQ : ∀ k,
      (∑ i, ((∫ s in a i..b i, a4H F T (x i) (s, α k s)
          (v i k s) (v i k s)) +
        ∫ s in a i..b i, 2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (α k s)))
        ≤ action k) :
    (∑ i, ((∫ s in a i..b i, a4H F T (x i) (s, γ s)
        (w i s) (w i s)) +
      ∫ s in a i..b i, 2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (γ s))) ≤ L := by
  classical
  let B i k s := a4H F T (x i) (s, α k s)
  let D i s := a4H F T (x i) (s, γ s)
  have bka (i : ι) (k : ℕ) : Qr (B i k) (Icc (a i) (b i)) :=
    (cT4 F T (x i) (htime i) (hsrc i)).comp
      (continuousOn_id.prodMk (hα i k)) (fun s hs => ⟨hs, hαK i k hs⟩)
  have dOL (i : ι) : Qr (D i) (Icc (a i) (b i)) :=
    (cT4 F T (x i) (htime i) (hsrc i)).comp
      (continuousOn_id.prodMk (hγ i)) (fun s hs => ⟨hs, hγK i hs⟩)
  have hB (i : ι) (k : ℕ) :
      MemLp (B i k) ∞ (volume.restrict (Icc (a i) (b i))) :=
    bJE (f := B i k) (a := a i) (b := b i) (bka i k)
  have hD (i : ι) : MemLp (D i) ∞ (volume.restrict (Icc (a i) (b i))) :=
    bJE (f := D i) (a := a i) (b := b i) (dOL i)
  have hcoeff (i : ι) : TendstoUniformlyOn (B i) (D i) atTop (Icc (a i) (b i)) :=
    dd8 (hK i) _
      (cT4 F T (x i) (htime i) (hsrc i)) α γ
      (Eventually.of_forall (hαK i)) (hγK i) (hlim i)
  let V : ℝ × M → ℝ := fun z =>
    2 * z.1 ^ 2 * (F.connection (T - z.1 ^ 2)).aF z.2
  have bE9 (i : ι) : Tendsto (fun k => ∫ s in a i..b i, V (s, α k s)) atTop
      (𝓝 (∫ s in a i..b i, V (s, γ s))) := by
    apply TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    · apply Eventually.of_forall
      intro k
      rw [uIcc_of_le (hab i)]
      exact (aoS i).comp (continuousOn_id.prodMk (hα i k))
        (fun s hs => ⟨hs, hαK i k hs⟩)
    · rw [uIcc_of_le (hab i)]
      exact dd8 (hK i) V (aoS i) α γ
        (Eventually.of_forall (hαK i)) (hγK i) (hlim i)
  have ahM (i : ι) (f : ℝ → ℝ) :
      (∫ s, f s ∂volume.restrict (Icc (a i) (b i))) = ∫ s in a i..b i, f s := by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (hab i)]
  have ajC := zbB a b B D hB hD
    (fun i => by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact miU F T (x i) s (hsrc i (hγK i hs)))
    hcoeff v w C hbound aaj
    (fun k => ∑ i, ∫ s in a i..b i, V (s, α k s)) action
    (∑ i, ∫ s in a i..b i, V (s, γ s)) L
    (tendsto_finsetSum Finset.univ (fun i _ => bE9 i)) afT (by
      intro k
      simpa only [ahM, ← Finset.sum_add_distrib, B, V] using zQ k)
  simpa only [ahM, ← Finset.sum_add_distrib, D, V] using ajC
end PoincareMT.aaE.aun
end
section
set_option backward.isDefEq.respectTransparency true
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Bundle intervalIntegral ENNReal
universe u
namespace PoincareMT.aaE.aun
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem j19 {ι : Type*} [Fintype ι]
    (g : RiemannianMetric n M) (a b : ι → ℝ) (hab : ∀ i, a i ≤ b i)
    (x : ι → M) (K : ι → Set M) (hK : ∀ i, Qp (K i))
    (hsrc : ∀ i, K i ⊆ (chartAt (Qa ℝ (Fin n)) (x i)).source)
    (α : ℕ → ℝ → M) (γ : ℝ → M)
    (hα : ∀ i k, Qr (α k) (Icc (a i) (b i)))
    (hreg : ∀ i k, Qg (𝓘(ℝ, ℝ)) (𝓡 n) 1 (α k) (Ioo (a i) (b i)))
    (hαK : ∀ i k, MapsTo (α k) (Icc (a i) (b i)) (K i))
    (hγK : ∀ i, MapsTo γ (Icc (a i) (b i)) (K i))
    (hpoint : ∀ i s, s ∈ Icc (a i) (b i) →
      Tendsto (fun k => α k s) atTop (𝓝 (γ s)))
    (hE : ∀ i k, Qn (apu g (α k)) volume (a i) (b i))
    (C : ι → ℝ) (hbound : ∀ i k, (∫ s in a i..b i, apu g (α k) s) ≤ C i) :
    ∃ (v : ∀ i, ℕ → aKq (Qa ℝ (Fin n)) (a i) (b i))
      (w : ∀ i, aKq (Qa ℝ (Fin n)) (a i) (b i))
      (B : ι → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ i k, ‖v i k‖ ≤ B i ∧
        (v i k : ℝ → Qa ℝ (Fin n)) =ᵐ[volume.restrict (Icc (a i) (b i))]
          deriv ((extChartAt (𝓡 n) (x i)) ∘ α k)) ∧
      (∀ i, ∀ s ∈ Icc (a i) (b i),
        extChartAt (𝓡 n) (x i) (γ s) = extChartAt (𝓡 n) (x i) (γ (a i)) +
          ∫ r in a i..s, w i r) ∧
      ∀ i, ∀ l : aKq (Qa ℝ (Fin n)) (a i) (b i) →L[ℝ] ℝ,
        Tendsto (fun k => l (v i (φ k))) atTop (𝓝 (l (w i))) := by
  classical
  choose c hc dzW using fun i => iD4 g (x i) (hK i) (hsrc i)
  choose hLp ckJ using fun i k =>
    dzW i (hab i) (α k) (hreg i k) (hαK i k) (hE i k) (hbound i k)
  let v : ∀ i, ℕ → aKq (Qa ℝ (Fin n)) (a i) (b i) :=
    fun i k => (hLp i k).toLp (deriv ((extChartAt (𝓡 n) (x i)) ∘ α k))
  let : Fact ((2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) := ⟨by norm_num⟩
  let (i : ι) : TopologicalSpace.SeparableSpace
      (aKq (Qa ℝ (Fin n)) (a i) (b i)) := inferInstance
  obtain ⟨φ, hφ, w, aaj⟩ := iBf v
    (fun i => Real.sqrt ((c i)⁻¹ * C i)) ckJ
  refine ⟨v, w, (fun i => Real.sqrt ((c i)⁻¹ * C i)), φ, hφ,
    (fun i k => ⟨ckJ i k, (hLp i k).coeFn_toLp⟩), ?_, fun i => (aaj i).2⟩
  intro i s hs
  apply zby
    (fun k => (extChartAt (𝓡 n) (x i)) ∘ α (φ k))
    ((extChartAt (𝓡 n) (x i)) ∘ γ) (fun k => v i (φ k)) (w i) _ _ (aaj i).2 hs
  · intro k r hr
    have iEC : ∀ t ∈ Icc (a i) (b i),
        α (φ k) t ∈ (chartAt (Qa ℝ (Fin n)) (x i)).source := by
      intro t ht
      exact (hsrc i) (hαK i (φ k) ht)
    apply qg5
      ((continuousOn_extChartAt (I := 𝓡 n) (x i)).comp (hα i (φ k))
        (fun t ht => by simpa only [extChartAt_source] using iEC t ht)) _
      (hLp i (φ k)) hr
    intro t ht
    have hm := ((hreg i (φ k) t ht).contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt
      (by norm_num)
    exact ((mdifferentiableAt_extChartAt
      (iEC t (Ioo_subset_Icc_self ht))).comp t hm).differentiableAt.hasDerivAt
  · intro t ht
    have aG9 : γ t ∈ (extChartAt (𝓡 n) (x i)).source := by
      simpa only [extChartAt_source] using hsrc i (hγK i ht)
    exact ((continuousAt_extChartAt' aG9).tendsto.comp
      (hpoint i t ht)).comp hφ.tendsto_atTop
end PoincareMT.aaE.aun
end
section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.aaE.aun
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem b2E {a b s : ℝ} (_ha : 0 ≤ a)
    (hs : s ∈ Ioo (Real.sqrt a) (Real.sqrt b)) :
    0 < s ∧ s ^ 2 ∈ Ioo a b := by
  have hpos : 0 < s := (Real.sqrt_nonneg a).trans_lt hs.1
  exact ⟨hpos, Real.lt_sq_of_sqrt_lt hs.1, (Real.lt_sqrt hpos.le).mp hs.2⟩
theorem gAr {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {g r : ℝ → ℝ}
    (hr : Qn r volume (Real.sqrt a) (Real.sqrt b))
    (heq : ∀ s ∈ Ioo (Real.sqrt a) (Real.sqrt b), r s = g (s ^ 2) * (2 * s)) :
    Qn g volume a b := by
  have yT : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have hnonneg : ∀ s ∈ uIoo (Real.sqrt a) (Real.sqrt b), 0 ≤ 2 * s := by
    intro s hs
    rw [uIoo_of_le yT] at hs
    exact mul_nonneg (by norm_num) ((Real.sqrt_nonneg a).trans hs.1.le)
  have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (f := fun s : ℝ => s ^ 2) (f' := fun s => 2 * s) (g := g)
    (continuous_id.pow 2).continuousOn (fun s _ => by simpa using hasDerivAt_pow 2 s)
    hnonneg
  have adx : Qn (fun s => g (s ^ 2) * (2 * s)) volume
      (Real.sqrt a) (Real.sqrt b) := by
    apply hr.congr_uIoo
    intro s hs
    rw [uIoo_of_le yT] at hs
    exact heq s hs
  simpa only [Real.sq_sqrt ha, Real.sq_sqrt (ha.trans hab)] using hiff.mp adx
theorem gL6 {J : Set ℝ} {F : bY n M J}
    {T a b : ℝ} (p : adA F T a b) :
    ag4 F T a b p.curve =
      ∫ s in Real.sqrt a..Real.sqrt b,
        aBX F T p.curve (s ^ 2) * (2 * s) := by
  have hle := Real.sqrt_le_sqrt p.ordered.le
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := Real.sqrt a) (b := Real.sqrt b)
    (f := fun s : ℝ => s ^ 2) (f' := fun s => 2 * s)
    (g := aBX F T p.curve) (continuous_id.pow 2).continuousOn
    (fun s _ => by simpa using hasDerivAt_pow 2 s)
    (fun s hs => by
      rw [min_eq_left hle, max_eq_right hle] at hs
      exact mul_nonneg (by norm_num) ((Real.sqrt_nonneg a).trans hs.1.le))
  simpa only [Real.sq_sqrt p.nonnegative,
    Real.sq_sqrt (p.nonnegative.trans p.ordered.le), Function.comp_def,
    ag4] using hsub.symm
omit [Qe (𝓡 n) ∞ M] in
theorem iEQ {a b : ℝ} (ha : 0 ≤ a) (α : ℝ → M)
    (hα : Qg (𝓘(ℝ, ℝ)) (𝓡 n) 1 α (Ioo (Real.sqrt a) (Real.sqrt b))) :
    Qg (𝓘(ℝ, ℝ)) (𝓡 n) 1 (fun τ ↦ α (Real.sqrt τ)) (Ioo a b) := by
  have yT : Qg (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) 1 Real.sqrt (Ioo a b) := by
    intro τ hτ
    exact (Real.contDiffAt_sqrt (ne_of_gt (ha.trans_lt hτ.1))).contMDiffAt.contMDiffWithinAt
  exact hα.comp yT (fun τ hτ ↦
    ⟨Real.sqrt_lt_sqrt ha hτ.1, Real.sqrt_lt_sqrt (ha.trans hτ.1.le) hτ.2⟩)
theorem gMg {J : Set ℝ} (F : bY n M J)
    (T : ℝ) {a b : ℝ} (ha : 0 ≤ a) (α : ℝ → M)
    (hα : Qg (𝓘(ℝ, ℝ)) (𝓡 n) 1 α (Ioo (Real.sqrt a) (Real.sqrt b)))
    {s : ℝ} (hs : s ∈ Ioo (Real.sqrt a) (Real.sqrt b)) :
    axb F T α s =
      aBX F T (fun τ ↦ α (Real.sqrt τ)) (s ^ 2) * (2 * s) := by
  let δ : ℝ → M := fun τ ↦ α (Real.sqrt τ)
  have hpos := (b2E ha hs).1
  have hτ := (b2E ha hs).2
  have hδ := ((iEQ ha α hα) (s ^ 2) hτ).contMDiffAt
    (isOpen_Ioo.mem_nhds hτ)
  have iJ : α =ᶠ[𝓝 s] fun r ↦ δ (r ^ 2) := by
    filter_upwards [Ioi_mem_nhds hpos] with r hr
    simp only [δ, Real.sqrt_sq hr.le]
  have abx : jV (n := n) α s = (2 * s) • jV (n := n) δ (s ^ 2) := by
    have heq : jV (n := n) α s = jV (n := n) (fun r ↦ δ (r ^ 2)) s := by
      unfold jV
      rw [iJ.mfderiv_eq]
      rfl
    exact heq.trans (edJ (hδ.mdifferentiableAt one_ne_zero))
  change axb F T α s = aBX F T δ (s ^ 2) * (2 * s)
  unfold axb aBX
  rw [Real.sqrt_sq hpos.le, iJ.eq_of_nhds]
  simp only [abx, map_smul, smul_apply, smul_eq_mul]
  ring
noncomputable def dFj {J : Set ℝ} (F : bY n M J)
    (T a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hT : T ∈ J)
    (htime : ∀ τ ∈ Icc a b, T - τ ∈ J)
    (α : ℝ → M) (hcont : Qr α (Icc (Real.sqrt a) (Real.sqrt b)))
    (hreg : Qg (𝓘(ℝ, ℝ)) (𝓡 n) 1 α (Ioo (Real.sqrt a) (Real.sqrt b)))
    (hint : Qn (axb F T α) volume (Real.sqrt a) (Real.sqrt b)) :
    adA F T a b where
  curve := fun τ ↦ α (Real.sqrt τ)
  nonnegative := ha
  ordered := hab
  bhj := hT
  agF := htime
  continuous := hcont.comp Real.continuous_sqrt.continuousOn
    (fun _ hτ ↦ ⟨Real.sqrt_le_sqrt hτ.1, Real.sqrt_le_sqrt hτ.2⟩)
  regular := iEQ ha α hreg
  a1G := gAr ha hab.le hint
    (fun _ hs ↦ gMg F T ha α hreg hs)
theorem fnH {J : Set ℝ} (F : bY n M J)
    (T a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hT : T ∈ J)
    (htime : ∀ τ ∈ Icc a b, T - τ ∈ J)
    (α : ℝ → M) (hcont : Qr α (Icc (Real.sqrt a) (Real.sqrt b)))
    (hreg : Qg (𝓘(ℝ, ℝ)) (𝓡 n) 1 α (Ioo (Real.sqrt a) (Real.sqrt b)))
    (hint : Qn (axb F T α) volume (Real.sqrt a) (Real.sqrt b)) :
    ag4 F T a b (dFj F T a b ha hab hT htime α hcont hreg hint).curve =
      (∫ s in Real.sqrt a..Real.sqrt b, axb F T α s) := by
  rw [gL6]
  apply intervalIntegral.integral_congr_Ioo_of_le (Real.sqrt_le_sqrt hab.le)
  intro s hs
  exact (gMg F T ha α hreg hs).symm
end PoincareMT.aaE.aun
end
section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaE.aun
theorem dkt {E : Type*} [Qk E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ v : E, v ≠ 0 → 0 < B v v) :
    IsUnit (InnerProductSpace.continuousLinearMapOfBilin B) := by
  rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  by_contra hne
  change InnerProductSpace.continuousLinearMapOfBilin B v = 0 at hv
  have hpos := hB v hne
  have hval := InnerProductSpace.continuousLinearMapOfBilin_apply B v v
  rw [hv, inner_zero_left] at hval
  exact (ne_of_gt hpos) hval.symm
theorem cyC {E : Type*} [Qk E] [Qu ℝ E]
    (A : E →L[ℝ] E) (hunit : IsUnit A) (v : E) : Ring.inverse A (A v) = v := by
  have h := congrArg (fun L : E →L[ℝ] E ↦ L v) (Ring.inverse_mul_cancel A hunit)
  exact h
theorem d3Z {X E : Type*} [Qk X] [Qu ℝ X]
    [Qk E] [Qu ℝ E] [CompleteSpace E]
    {S : Set X} (A : X → E →L[ℝ] E) (hA : Qt ℝ ∞ A S)
    (hunit : ∀ x ∈ S, IsUnit (A x)) : Qt ℝ ∞ (fun x ↦ Ring.inverse (A x)) S := by
  intro x hx
  obtain ⟨u, hu⟩ := hunit x hx
  exact (hu ▸ contDiffAt_ringInverse ℝ u).comp_contDiffWithinAt x (hA x hx)
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem iiI (g : RiemannianMetric n M) {x y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (v w : Qa ℝ (Fin n)) : bBb g x y v w = bBb g x y w v := by
  rw [cCW g hy, cCW g hy]
  exact g.symm _ _ _
set_option synthInstance.maxHeartbeats 800000 in
theorem j13 {J : Set ℝ} (F : bY n M J) (x : M) :
    Qg ((𝓘(ℝ, ℝ)).prod (𝓡 n))
      (𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M ↦ bBb (F.metric z.1) x z.2)
      (J ×ˢ (chartAt (Qa ℝ (Fin n)) x).source) := by
  let e := trivializationAt
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (fun z : M ↦ Qb (𝓡 n) z →L[ℝ] Qb (𝓡 n) z →L[ℝ] ℝ) x
  have he : MapsTo (fun z : ℝ × M ↦ Bundle.TotalSpace.mk'
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
      z.2 ((F.metric z.1).inner z.2))
      (J ×ˢ (chartAt (Qa ℝ (Fin n)) x).source) e.source := by
    intro z hz
    apply (Bundle.Trivialization.mem_source e).mpr
    change z.2 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source ∩
      ((chartAt (Qa ℝ (Fin n)) x).source ∩ univ)
    exact ⟨hz.2, hz.2, mem_univ _⟩
  have hsmooth := F.smooth.mono
    (prod_mono (Subset.rfl : J ⊆ J)
      (subset_univ (chartAt (Qa ℝ (Fin n)) x).source))
  simpa only [bBb, e] using
    ((Bundle.Trivialization.contMDiffOn_iff (e := e) he).mp hsmooth).2
def aVU {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M) :
    Set (ℝ × Qa ℝ (Fin n)) :=
  interior ((fun s : ℝ ↦ T - s ^ 2) ⁻¹' J) ×ˢ (extChartAt (𝓡 n) x).target
theorem aTO {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M) :
    IsOpen (aVU F T x) :=
  isOpen_interior.prod (isOpen_extChartAt_target (I := 𝓡 n) x)
noncomputable def ac9 {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M)
    (z : ℝ × Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
  bBb (F.metric (T - z.1 ^ 2)) x ((extChartAt (𝓡 n) x).symm z.2)
noncomputable def ay9 {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M)
    (z : ℝ × Qa ℝ (Fin n)) : ℝ :=
  2 * z.1 ^ 2 * (F.connection (T - z.1 ^ 2)).aF ((extChartAt (𝓡 n) x).symm z.2)
theorem bhO {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M) :
    Qt ℝ ∞ (ac9 F T x) (aVU F T x) := by
  have htime : Qg (𝓘(ℝ, ℝ × Qa ℝ (Fin n))) (𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × Qa ℝ (Fin n) ↦ T - z.1 ^ 2) (aVU F T x) :=
    (contDiff_const.sub (contDiff_fst.pow 2)).contMDiff.contMDiffOn
  have hpoint : Qg (𝓘(ℝ, ℝ × Qa ℝ (Fin n))) (𝓡 n) ∞
      (fun z : ℝ × Qa ℝ (Fin n) ↦ (extChartAt (𝓡 n) x).symm z.2)
      (aVU F T x) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) x).comp
      contDiff_snd.contMDiff.contMDiffOn (fun _ hz ↦ hz.2)
  apply ContMDiffOn.contDiffOn
  apply (j13 F x).comp (htime.prodMk hpoint)
  intro z hz
  refine ⟨?_, ?_⟩
  · have cuF : z.1 ∈ ((fun r : ℝ => T - r ^ 2) ⁻¹' J) := interior_subset hz.1
    exact cuF
  · simpa only [extChartAt_source] using (extChartAt (𝓡 n) x).map_target hz.2
theorem cKA {J : Set ℝ} (F : bY n M J)
    (T : ℝ)
    (aoS : Qo (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => 2 * z.1 ^ 2 *
        (F.connection (T - z.1 ^ 2)).aF z.2)) (x : M) :
    Qt ℝ ∞ (ay9 F T x) (aVU F T x) := by
  have hpoint : Qg (𝓘(ℝ, ℝ × Qa ℝ (Fin n))) (𝓡 n) ∞
      (fun z : ℝ × Qa ℝ (Fin n) => (extChartAt (𝓡 n) x).symm z.2)
      (aVU F T x) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) x).comp
      contDiff_snd.contMDiff.contMDiffOn (fun _ hz => hz.2)
  exact (aoS.comp_contMDiffOn
    (contDiff_fst.contMDiff.contMDiffOn.prodMk hpoint)).contDiffOn
theorem drD {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M)
    {z : ℝ × Qa ℝ (Fin n)} (hz : z ∈ aVU F T x)
    (v : Qa ℝ (Fin n)) (hv : v ≠ 0) : 0 < ac9 F T x z v v := by
  apply eug _ _ v hv
  simpa only [extChartAt_source] using (extChartAt (𝓡 n) x).map_target hz.2
theorem eXr {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M)
    {z : ℝ × Qa ℝ (Fin n)} (hz : z ∈ aVU F T x)
    (v w : Qa ℝ (Fin n)) :
    ac9 F T x z v w = ac9 F T x z w v := by
  apply iiI _ _ v w
  simpa only [extChartAt_source] using (extChartAt (𝓡 n) x).map_target hz.2
noncomputable def aGl {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M)
    (z : ℝ × Qa ℝ (Fin n)) : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
  InnerProductSpace.continuousLinearMapOfBilin (ac9 F T x z)
theorem f1F {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M)
    {z : ℝ × Qa ℝ (Fin n)} (hz : z ∈ aVU F T x) :
    IsUnit (aGl F T x z) :=
  dkt _ (drD F T x hz)
theorem iEP {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M) :
    Qt ℝ ∞ (aGl F T x) (aVU F T x) := by
  unfold aGl InnerProductSpace.continuousLinearMapOfBilin
  exact contDiffOn_const.clm_comp (bhO F T x)
theorem iEM {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M) :
    Qt ℝ ∞ (fun z ↦ Ring.inverse (aGl F T x z)) (aVU F T x) :=
  d3Z _ (iEP F T x)
    (fun _ hz ↦ f1F F T x hz)
end PoincareMT.aaE.aun
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qh M]
theorem pvF
    {S : akq 3 M}
    {G : apL S}
    (input : eR1 G) :
    jJH input := by
  cases input with
  | edK C => exact zc9 C
  | cSl model => exact ⟨⟨.cSl model, rfl⟩⟩
  | edL q =>
    obtain ⟨transport⟩ := zda q
    exact ⟨zdb q transport⟩
end PoincareMT
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.al3
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
variable {S : ℕ → d5.{0} 3} {g : ∀ k, ℝ → (S k).metric}
  {p : ∀ k, (S k).carrier} {T : ℝ}
theorem zgH
    (G : al3 S g p T)
    (hE : ∀ᶠ i in atTop, Nonempty
      ((S (G.subsequence i)).carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Qa ℝ (Fin 3)))
    (Φ : e8 → G.f9.carrier)
    (hΦ : Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ) :
    ¬ ∀ q t, Φ (-q, t) = Φ (q, t) := by
  intro heven
  have hK : Qp (Φ '' (univ ×ˢ Icc (-1 : ℝ) 1)) :=
    (isCompact_univ.prod isCompact_Icc).image hΦ.contMDiff.continuous
  obtain ⟨j, hj⟩ := G.aoZ hK
  obtain ⟨i, hji, ⟨d⟩⟩ := ((eventually_ge_atTop j).and hE).exists
  have hmono : Monotone G.exhaustion :=
    monotone_nat_of_le_succ G.aM9
  have hmem (z : e8) (hz : z ∈ univ ×ˢ Ioo (-1 : ℝ) 1) :
      Φ z ∈ G.exhaustion i :=
    hmono hji (hj (mem_image_of_mem Φ ⟨hz.1, hz.2.1.le, hz.2.2.le⟩))
  let F : e8 → Qa ℝ (Fin 3) :=
    d ∘ G.embedding i ∘ Φ
  apply Poincare.Manifold.spY
    (a := 1) zero_lt_one F
  · intro q t _
    change d (G.embedding i (Φ (-q, t))) = d (G.embedding i (Φ (q, t)))
    rw [heven q t]
  · intro z
    have hemb := G.aRj i ⟨Φ z, hmem z z.property⟩
    exact ((hΦ z).comp (𝓡 3) _ hemb).comp (𝓡 3) _
      (d.isLocalDiffeomorph _)
variable {C : Type*} [Qc C]
  [Qd (Qa ℝ (Fin 2)) C]
theorem zgI
    (G : al3 S g p T)
    (hE : ∀ᶠ i in atTop, Nonempty
      ((S (G.subsequence i)).carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Qa ℝ (Fin 3)))
    (e : (C × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ G.f9.carrier)
    (q : aZ → C) (hq : Qj (𝓡 2) (𝓡 2) ∞ q) :
    ¬ ∀ x, q (-x) = q x := by
  intro zgJ
  let Φ : e8 → G.f9.carrier := e ∘ Prod.map q id
  have hprod : Qj ((𝓡 2).prod 𝓘(ℝ, ℝ))
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (Prod.map q id) :=
    hq.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
  have hΦ : Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ :=
    fun z => (hprod z).comp (𝓡 3) _ (e.isLocalDiffeomorph _)
  apply G.zgH hE Φ hΦ
  intro x t
  change e (q (-x), t) = e (q x, t)
  rw [zgJ x]
variable [Qe (𝓡 2) ∞ C] [T2Space C] [T3Space C]
  [Qh C] [CompactSpace C]
theorem zgK
    (G : al3 S g p T)
    (hE : ∀ᶠ i in atTop, Nonempty
      ((S (G.subsequence i)).carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Qa ℝ (Fin 3)))
    (gC : RiemannianMetric 2 C) (D : aO gC)
    (aeV : aC7 gC D)
    (e : (C × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ G.f9.carrier)
    (d7 : ∀ (z : C × ℝ) (v w : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
      (G.m4.metric 0).inner (e z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
          gC.inner z.1 v.1 w.1 + v.2 * w.2) :
    0 < (G.m4.connection 0).aF G.base ∧
      ∃ (Φ : e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ G.f9.carrier)
        (q : aZ), Φ (q, 0) = G.base ∧
        (fun z v w => (G.m4.connection 0).aF G.base *
          oP (G.m4.metric 0) Φ z v w) = ada 0 := by
  obtain ⟨hR, oq | ⟨q, _, _, hlocal, _, hfibers⟩⟩ :=
    p6I gC (G.m4.metric 0)
      D (G.m4.connection 0) aeV e d7 G.base
  · exact ⟨hR, oq⟩
  · exact False.elim (G.zgI hE e q hlocal
      (fun x => ((hfibers x (-x)).mpr (Or.inr rfl)).symm))
end PoincareMT.al3
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bY.Splitting
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem qjb (D : aO g)
    (hcard : ∀ x, Nat.card (am7 D ⁻¹' {x}) = 2)
    (p q : auR D) :
    am7 D p = am7 D q ↔
      q = p ∨ q = bGC D p := by
  classical
  let A := am7 D ⁻¹' {am7 D p}
  have hA : A.ncard = 2 := hcard _
  have hfinite : A.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hsub : {p, bGC D p} ⊆ A := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> rfl
  have heq : {p, bGC D p} = A :=
    Set.eq_of_subset_of_ncard_le hsub (by
      rw [hA, Set.ncard_pair (jKK D p).symm]) hfinite
  constructor
  · intro h
    have hq : q ∈ A := h.symm
    rw [← heq] at hq
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hq
  · rintro (rfl | rfl) <;> rfl
theorem zhv (D : aO g)
    {p q : auR D} (hq : q ∈ connectedComponent p)
    (hp : bGC D p ∈ connectedComponent p) :
    bGC D q ∈ connectedComponent p := by
  have h := (iF3 D).mapsTo_connectedComponent p hq
  rwa [← connectedComponent_eq hp] at h
theorem zhw
    [ConnectedSpace M] (D : aO g)
    (hc : IsCoveringMap (am7 D))
    (hcard : ∀ x, Nat.card (am7 D ⁻¹' {x}) = 2)
    (p : auR D)
    (hp : bGC D p ∉ connectedComponent p) :
    letI := azN D hc
    let C := Poincare.atD (EuclideanSpace ℝ (Fin n)) p
    Function.Injective (fun q : C => am7 D q.1) := by
  let := azN D hc
  dsimp only
  intro a b hab
  rcases (qjb D hcard a.1 b.1).mp hab with he | he
  · exact Subtype.ext he.symm
  · have hr : bGC D a.1 ∈ connectedComponent
        (bGC D p) :=
      (iF3 D).mapsTo_connectedComponent p a.2
    rw [← he] at hr
    have heq := (connectedComponent_eq b.2).trans (connectedComponent_eq hr).symm
    exact (hp (heq.symm ▸ mem_connectedComponent)).elim
theorem zhx
    [ConnectedSpace M] (D : aO g)
    (hc : IsCoveringMap (am7 D))
    (hcard : ∀ x, Nat.card (am7 D ⁻¹' {x}) = 2)
    (p : auR D)
    (hp : bGC D p ∉ connectedComponent p) :
    letI := azN D hc
    letI := aEW D hc
    let C := Poincare.atD (EuclideanSpace ℝ (Fin n)) p
    ∃ e : C ≃ₘ⟮𝓡 n, 𝓡 n⟯ M, ∀ q, e q = am7 D q.1 := by
  let := azN D hc
  let := aEW D hc
  let e := (fj5 D hc p)
    |>.diffeomorphOfBijective
      ⟨zhw D hc hcard p hp,
        ivd D hc hcard p⟩
  exact ⟨e, fun _ => rfl⟩
end PoincareMT.bY.Splitting
end
end
section
noncomputable section
open Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle
namespace PoincareMT.bY.Splitting
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
theorem qjp
    (g : RiemannianMetric 2 M) (q : aZ → M)
    (hq : Qj (𝓡 2) (𝓡 2) ∞ q) (hbij : Function.Bijective q)
    (d7 : ∀ x u v, g.inner (q x)
      (mfderiv (𝓡 2) (𝓡 2) q x u) (mfderiv (𝓡 2) (𝓡 2) q x v) =
        2 * (ady 2).inner x u v) :
    ∃ s : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ,
      ∀ x (u v : Qb (𝓡 2) x),
        g.inner x u v = 2 * (ady 2).inner (s x)
          (mfderiv (𝓡 2) (𝓡 2) s x u) (mfderiv (𝓡 2) (𝓡 2) s x v) := by
  let e := hq.diffeomorphOfBijective hbij
  have cOm (y : aZ) (a b : Qb (𝓡 2) y) :
      g.inner (e y) (mfderiv (𝓡 2) (𝓡 2) e y a) (mfderiv (𝓡 2) (𝓡 2) e y b) =
        2 * (ady 2).inner y a b := d7 y a b
  refine ⟨e.symm, ?_⟩
  intro x u v
  have hcomp : e ∘ e.symm = id := funext e.apply_symm_apply
  have hd := mfderiv_comp x (e.contMDiff.mdifferentiable (by simp) _)
    (e.symm.contMDiff.mdifferentiable (by simp) x)
  rw [hcomp, mfderiv_id] at hd
  have hder (w : Qb (𝓡 2) x) :
      mfderiv (𝓡 2) (𝓡 2) e (e.symm x)
        (mfderiv (𝓡 2) (𝓡 2) e.symm x w) = w := by
    exact congrArg (fun f => f w) hd.symm
  have hm := cOm (e.symm x) (mfderiv (𝓡 2) (𝓡 2) e.symm x u)
    (mfderiv (𝓡 2) (𝓡 2) e.symm x v)
  rw [hder, hder, e.apply_symm_apply] at hm
  exact hm
variable [T2Space M] [T3Space M] [Qh M] [CompactSpace M]
theorem zhU
    {g : RiemannianMetric 2 M} (D : aO g) {φ : M → ℝ}
    (hφ : Qo (𝓡 2) 𝓘(ℝ, ℝ) 2 φ)
    (adR : ∀ x, ∀ u v : Qb (𝓡 2) x,
      D.e4 x u v + D.k8 φ x u v = (1 / 2 : ℝ) * g.inner x u v)
    (aeV : aC7 g D) :
    (∃ s : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ,
      ∀ x (u v : Qb (𝓡 2) x),
        g.inner x u v = 2 * (ady 2).inner (s x)
          (mfderiv (𝓡 2) (𝓡 2) s x u) (mfderiv (𝓡 2) (𝓡 2) s x v)) ∨
    ∃ q : aZ → M,
      Qo (𝓡 2) (𝓡 2) ∞ q ∧ Function.Surjective q ∧
      Qj (𝓡 2) (𝓡 2) ∞ q ∧ Qy q ∧
      (∀ x (u v : Qb (𝓡 2) x),
        g.inner (q x) (mfderiv (𝓡 2) (𝓡 2) q x u)
          (mfderiv (𝓡 2) (𝓡 2) q x v) = 2 * (ady 2).inner x u v) ∧
      ∀ x y, q x = q y ↔ y = x ∨ y = -x := by
  obtain ⟨q, hq, hsurj, hlocal, hcover, d7⟩ :=
    qjq D hφ adR aeV
  let h := ac3 g (1 / 2) (by norm_num)
  have hunit (x : ajl 2) (u v : Qb (𝓡 2) x) :
      h.inner (q x) (mfderiv (𝓡 2) (𝓡 2) q x u)
        (mfderiv (𝓡 2) (𝓡 2) q x v) = (ady 2).inner x u v := by
    change (1 / 2 : ℝ) * g.inner (q x) (mfderiv (𝓡 2) (𝓡 2) q x u)
      (mfderiv (𝓡 2) (𝓡 2) q x v) = _
    rw [d7]
    ring
  rcases mmW h q hlocal hunit with hinj | hpair
  · exact Or.inl (qjp
      g q hlocal ⟨hinj, hsurj⟩ d7)
  · exact Or.inr ⟨q, hq, hsurj, hlocal, hcover, d7, hpair⟩
theorem ziB
    {g : RiemannianMetric 2 M} (D : aO g) {φ : M → ℝ}
    (hφ : Qo (𝓡 2) 𝓘(ℝ, ℝ) 2 φ)
    (adR : ∀ x, ∀ u v : Qb (𝓡 2) x,
      D.e4 x u v + D.k8 φ x u v = (1 / 2 : ℝ) * g.inner x u v)
    (aeV : aC7 g D)
    (σ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M)
    (hσ : ∀ x u v, g.inner (σ x)
      (mfderiv (𝓡 2) (𝓡 2) σ x u) (mfderiv (𝓡 2) (𝓡 2) σ x v) =
        g.inner x u v)
    (hfree : ∀ x, σ x ≠ x) :
    ∃ s : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ,
      ∀ x (u v : Qb (𝓡 2) x),
        g.inner x u v = 2 * (ady 2).inner (s x)
          (mfderiv (𝓡 2) (𝓡 2) s x u) (mfderiv (𝓡 2) (𝓡 2) s x v) := by
  obtain ⟨q, _, hsurj, hlocal, _, d7⟩ :=
    qjq D hφ adR aeV
  let h := ac3 g (1 / 2) (by norm_num)
  have hunit (x : ajl 2) (u v : Qb (𝓡 2) x) :
      h.inner (q x) (mfderiv (𝓡 2) (𝓡 2) q x u)
        (mfderiv (𝓡 2) (𝓡 2) q x v) = (ady 2).inner x u v := by
    change (1 / 2 : ℝ) * g.inner (q x) (mfderiv (𝓡 2) (𝓡 2) q x u)
      (mfderiv (𝓡 2) (𝓡 2) q x v) = _
    rw [d7]
    ring
  have evI (x : M) (u v : Qb (𝓡 2) x) :
      h.inner (σ x) (mfderiv (𝓡 2) (𝓡 2) σ x u)
        (mfderiv (𝓡 2) (𝓡 2) σ x v) = h.inner x u v := by
    change (1 / 2 : ℝ) * g.inner (σ x) (mfderiv (𝓡 2) (𝓡 2) σ x u)
      (mfderiv (𝓡 2) (𝓡 2) σ x v) = (1 / 2 : ℝ) * g.inner x u v
    rw [hσ]
  have hinj := ziC h q hlocal hsurj hunit σ evI hfree
  exact qjp g q hlocal ⟨hinj, hsurj⟩ d7
end PoincareMT.bY.Splitting
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
noncomputable def l6t {F : kW.{u}} {T : ℝ}
    (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier]
    (P : dq5 F (F.event T hT).kQ)
    (z : (F.slice (F.event T hT).kQ).carrier)
    (hz : z ∈ connectedComponent (P.point
      ⟨(F.event T hT).kQ, (F.event T hT).ayz, le_rfl⟩))
    (y : (F.slice T).carrier) (hret : z ∈ interior (F.event T hT).acu)
    (aGe : (F.event T hT).abT.map z ∈ connectedComponent y) :
    dq5 F T := by
  classical
  let E := F.event T hT
  let p : ∀ s : Icc (0 : ℝ) T, (F.slice s.1).carrier := fun s =>
    if hsT : s.1 = T then hsT.symm ▸ y
    else if hsa : s.1 ≤ E.kQ then P.point ⟨s.1, s.2.1, hsa⟩
    else E.abr ⟨s.1, (lt_of_not_ge hsa).le, lt_of_le_of_ne s.2.2 hsT⟩ z
  have old (s : Icc (0 : ℝ) T) (hsa : s.1 ≤ E.kQ) :
      p s = P.point ⟨s.1, s.2.1, hsa⟩ := by
    simp only [p, dif_neg (ne_of_lt (hsa.trans_lt E.ag9)), dif_pos hsa]
  have pre (s : Icc (0 : ℝ) T) (hsT : s.1 ≠ T) (hsa : ¬ s.1 ≤ E.kQ) :
      p s = E.abr
        ⟨s.1, (lt_of_not_ge hsa).le, lt_of_le_of_ne s.2.2 hsT⟩ z := by
    simp only [p, dif_neg hsT, dif_neg hsa]
  have terminal : p ⟨T, E.ayz.trans E.ag9.le, le_rfl⟩ = y := by
    simp only [p, ↓reduceDIte]
  refine {
    afN := F.aJc.out F.zero_mem (F.aiI hT)
    point := p
    regular := ?_
    inherited := ?_ }
  · intro c d hcd hK hfree s t hs ht
    let B := F.am3 c d hcd hK hfree
    by_cases hsT : s.1 = T
    · have htT : t.1 = T := by
        by_contra htT
        exact Set.disjoint_left.mp hfree hT
          ⟨ht.1.trans_lt (lt_of_le_of_ne t.2.2 htT), hsT ▸ hs.2⟩
      have hst : s = t := Subtype.ext (hsT.trans htT.symm)
      subst t
      rfl
    by_cases htT : t.1 = T
    · exact False.elim (Set.disjoint_left.mp hfree hT
        ⟨hs.1.trans_lt (lt_of_le_of_ne s.2.2 hsT), htT ▸ ht.2⟩)
    have cross (s t : Icc (0 : ℝ) T) (hs : s.1 ∈ Icc c d) (ht : t.1 ∈ Icc c d)
        (htT : t.1 ≠ T) (hsa : s.1 ≤ E.kQ) (hta : ¬ t.1 ≤ E.kQ) :
        ConnectedComponents.mk ((B.identify ⟨s.1, hs⟩).symm (p s)) =
          ConnectedComponents.mk ((B.identify ⟨t.1, ht⟩).symm (p t)) := by
      have er2 : E.kQ ∈ Icc c d :=
        ⟨hs.1.trans hsa, (lt_of_not_ge hta).le.trans ht.2⟩
      have hP := P.regular c d hcd hK hfree
        ⟨s.1, s.2.1, hsa⟩ ⟨E.kQ, E.ayz, le_rfl⟩ hs er2
      have hZ := gJw (B.identify ⟨E.kQ, er2⟩).symm.continuous
        (ConnectedComponents.coe_eq_coe'.mpr hz)
      have hE := pUy F hT hcd hK hfree E.kQ t.1 er2 ht
        ⟨le_rfl, E.ag9⟩ ⟨(lt_of_not_ge hta).le, lt_of_le_of_ne t.2.2 htT⟩ z
      change (B.identify ⟨E.kQ, er2⟩).symm
          (E.abr ⟨E.kQ, le_rfl, E.ag9⟩ z) =
        (B.identify ⟨t.1, ht⟩).symm
          (E.abr ⟨t.1, (lt_of_not_ge hta).le, lt_of_le_of_ne t.2.2 htT⟩ z) at hE
      rw [E.clU z] at hE
      rw [old s hsa, pre t htT hta]
      exact hP.trans (hZ.symm.trans (congrArg ConnectedComponents.mk hE))
    by_cases hsa : s.1 ≤ E.kQ
    · by_cases hta : t.1 ≤ E.kQ
      · rw [old s hsa, old t hta]
        exact P.regular c d hcd hK hfree
          ⟨s.1, s.2.1, hsa⟩ ⟨t.1, t.2.1, hta⟩ hs ht
      · exact cross s t hs ht htT hsa hta
    · by_cases hta : t.1 ≤ E.kQ
      · exact (cross t s ht hs hsT hta hsa).symm
      · rw [pre s hsT hsa, pre t htT hta]
        exact congrArg ConnectedComponents.mk
          (pUy F hT hcd hK hfree s.1 t.1 hs ht
            ⟨(lt_of_not_ge hsa).le, lt_of_le_of_ne s.2.2 hsT⟩
            ⟨(lt_of_not_ge hta).le, lt_of_le_of_ne t.2.2 htT⟩ z)
  · intro s hs hpost
    let := hpost
    by_cases hsT : s.1 = T
    · have fZv : s = ⟨T, E.ayz.trans E.ag9.le, le_rfl⟩ :=
        Subtype.ext hsT
      subst s
      refine ⟨z, ?_, hret, ?_⟩
      · rwa [old _ le_rfl]
      · rwa [terminal]
    · have hsa : s.1 ≤ E.kQ := by
        by_contra hsa
        exact Set.disjoint_left.mp (x8k F hT) hs
          ⟨lt_of_not_ge hsa, lt_of_le_of_ne s.2.2 hsT⟩
      have hpre : (F.event s.1 hs).kQ ≤ E.kQ :=
        (F.event s.1 hs).ag9.le.trans hsa
      obtain ⟨x, hx, hxi, hxr⟩ := P.inherited ⟨s.1, s.2.1, hsa⟩ hs hpost
      refine ⟨x, ?_, hxi, ?_⟩
      · rwa [old _ hpre]
      · rwa [old _ hsa]
theorem x8l {F : kW.{u}} {T : ℝ}
    (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier]
    (P : dq5 F (F.event T hT).kQ)
    (z : (F.slice (F.event T hT).kQ).carrier)
    (hz : z ∈ connectedComponent (P.point
      ⟨(F.event T hT).kQ, (F.event T hT).ayz, le_rfl⟩))
    (y : (F.slice T).carrier) (hret : z ∈ interior (F.event T hT).acu)
    (aGe : (F.event T hT).abT.map z ∈ connectedComponent y) :
    (l6t hT P z hz y hret aGe).point
      ⟨T, F.ao7 (F.aiI hT), le_rfl⟩ = y := by
  simp only [l6t, ↓reduceDIte]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
noncomputable def l6x {F : kW.{u}} {a b : ℝ}
    (P : dq5 F a) (ha0 : 0 ≤ a) (hab : a < b)
    (hJ : Icc a b ⊆ F.vO) (hfree : Disjoint F.lG (Ioc a b))
    (y : (F.slice a).carrier)
    (hy : y ∈ connectedComponent (P.point ⟨a, ha0, le_rfl⟩)) :
    dq5 F b := by
  classical
  let S := F.am3 a b hab hJ hfree
  let p : ∀ s : Icc (0 : ℝ) b, (F.slice s.1).carrier := fun s =>
    if hs : s.1 ≤ a then P.point ⟨s.1, s.2.1, hs⟩
    else S.identify ⟨s.1, (lt_of_not_ge hs).le, s.2.2⟩ y
  refine {
    afN := ?_
    point := p
    regular := ?_
    inherited := ?_ }
  · intro t ht
    by_cases hta : t ≤ a
    · exact P.afN ⟨ht.1, hta⟩
    · exact hJ ⟨(lt_of_not_ge hta).le, ht.2⟩
  · intro c d hcd hK aGM s t hs ht
    let B := F.am3 c d hcd hK aGM
    have cross (s t : Icc (0 : ℝ) b) (hs : s.1 ∈ Icc c d) (ht : t.1 ∈ Icc c d)
        (hsa : s.1 ≤ a) (hta : ¬ t.1 ≤ a) :
        ConnectedComponents.mk ((B.identify ⟨s.1, hs⟩).symm (p s)) =
          ConnectedComponents.mk ((B.identify ⟨t.1, ht⟩).symm (p t)) := by
      have er2 : a ∈ Icc c d := ⟨hs.1.trans hsa, (lt_of_not_ge hta).le.trans ht.2⟩
      have hP := P.regular c d hcd hK aGM
        ⟨s.1, s.2.1, hsa⟩ ⟨a, ha0, le_rfl⟩ hs er2
      have hY := gJw (B.identify ⟨a, er2⟩).symm.continuous
        (ConnectedComponents.coe_eq_coe'.mpr hy)
      have hS := pUH F hcd hK aGM hab hJ hfree a t.1
        er2 ht ⟨le_rfl, hab.le⟩ ⟨(lt_of_not_ge hta).le, t.2.2⟩ y
      change (B.identify ⟨a, er2⟩).symm (S.identify ⟨a, le_rfl, hab.le⟩ y) =
        (B.identify ⟨t.1, ht⟩).symm
          (S.identify ⟨t.1, (lt_of_not_ge hta).le, t.2.2⟩ y) at hS
      rw [S.bqI y] at hS
      simpa only [p, dif_pos hsa, dif_neg hta] using
        hP.trans (hY.symm.trans (congrArg ConnectedComponents.mk hS))
    by_cases hsa : s.1 ≤ a
    · by_cases hta : t.1 ≤ a
      · simpa only [p, dif_pos hsa, dif_pos hta] using
          P.regular c d hcd hK aGM ⟨s.1, s.2.1, hsa⟩ ⟨t.1, t.2.1, hta⟩ hs ht
      · exact cross s t hs ht hsa hta
    · by_cases hta : t.1 ≤ a
      · exact (cross t s ht hs hta hsa).symm
      · simpa only [p, dif_neg hsa, dif_neg hta] using congrArg ConnectedComponents.mk
          (pUH F hcd hK aGM hab hJ hfree s.1 t.1 hs ht
            ⟨(lt_of_not_ge hsa).le, s.2.2⟩ ⟨(lt_of_not_ge hta).le, t.2.2⟩ y)
  · intro s hs hpost
    let := hpost
    have hsa : s.1 ≤ a := by
      by_contra h
      exact Set.disjoint_left.mp hfree hs ⟨lt_of_not_ge h, s.2.2⟩
    have hpre : (F.event s.1 hs).kQ ≤ a := (F.event s.1 hs).ag9.le.trans hsa
    simpa only [p, dif_pos hsa, dif_pos hpre] using
      P.inherited ⟨s.1, s.2.1, hsa⟩ hs hpost
theorem x8z {F : kW.{u}} {a b : ℝ}
    (P : dq5 F a) (ha0 : 0 ≤ a) (hab : a < b)
    (hJ : Icc a b ⊆ F.vO) (hfree : Disjoint F.lG (Ioc a b))
    (y : (F.slice a).carrier)
    (hy : y ∈ connectedComponent (P.point ⟨a, ha0, le_rfl⟩)) :
    (l6x P ha0 hab hJ hfree y hy).point
        ⟨b, ha0.trans hab.le, le_rfl⟩ =
      (F.am3 a b hab hJ hfree).identify ⟨b, hab.le, le_rfl⟩ y := by
  simp only [l6x, not_le.mpr hab, ↓reduceDIte]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
noncomputable def gJx {F : kW.{u}} {T : ℝ}
    (P : dq5 F T) (C0 : aAY (F.slice 0))
    (s : Icc (0 : ℝ) T) : aAY (F.slice s.1) := by
  classical
  exact if h : s.1 = 0 then h.symm ▸ C0
    else jW8 (F.aLV s.1 (P.afN s.2)) (P.point s)
theorem pUG {F : kW.{u}} {T : ℝ}
    (P : dq5 F T) (C0 : aAY (F.slice 0)) (hT : 0 ≤ T) :
    gJx P C0 ⟨0, le_rfl, hT⟩ = C0 := by
  simp only [gJx, ↓reduceDIte]
theorem pUB {F : kW.{u}} {T : ℝ}
    (P : dq5 F T) (C0 : aAY (F.slice 0))
    (hC0 : range C0.inclusion = univ)
    (hconn : IsConnected (univ : Set (F.slice 0).carrier)) (s : Icc (0 : ℝ) T) :
    range (gJx P C0 s).inclusion = connectedComponent (P.point s) := by
  classical
  by_cases hs : s.1 = 0
  · obtain ⟨s, hs0, hsT⟩ := s
    dsimp at hs
    subst s
    rw [pUG P C0 hsT, hC0]
    let : Qh (F.slice 0).carrier := connectedSpace_iff_univ.mpr hconn
    exact (PreconnectedSpace.connectedComponent_eq_univ _).symm
  · rw [gJx, dif_neg hs]
    exact pUE (F.aLV s.1 (P.afN s.2)) (P.point s)
theorem x8A {A B : l5.{u}}
    (P : aAY A) (Q : aAY B)
    (d : Qw (𝓡 3) (𝓡 3) A.carrier B.carrier ∞)
    (x : A.carrier) (y : B.carrier)
    (hP : range P.inclusion = connectedComponent x)
    (hQ : range Q.inclusion = connectedComponent y)
    (h : ConnectedComponents.mk (d x) = ConnectedComponents.mk y) :
    ∃ e : Qw (𝓡 3) (𝓡 3) P.carrier.carrier Q.carrier.carrier ∞,
      ∀ z, Q.inclusion (e z) = d (P.inclusion z) := by
  have hf (z : P.carrier.carrier) : d (P.inclusion z) ∈ range Q.inclusion := by
    rw [hQ]
    have hz : P.inclusion z ∈ connectedComponent x := hP ▸ mem_range_self z
    exact ConnectedComponents.coe_eq_coe'.mp
      ((gJw d.continuous (ConnectedComponents.coe_eq_coe'.mpr hz)).trans h)
  have wL : ConnectedComponents.mk (d.symm y) = ConnectedComponents.mk x := by
    have h' := gJw d.symm.continuous h.symm
    simpa only [d.symm_apply_apply] using h'
  have hg (z : Q.carrier.carrier) : d.symm (Q.inclusion z) ∈ range P.inclusion := by
    rw [hP]
    have hz : Q.inclusion z ∈ connectedComponent y := hQ ▸ mem_range_self z
    exact ConnectedComponents.coe_eq_coe'.mp
      ((gJw d.symm.continuous (ConnectedComponents.coe_eq_coe'.mpr hz)).trans
        wL)
  exact ⟨pUx P Q d hf hg,
    x8i P Q d hf hg⟩
theorem x8p {F : kW.{u}} {T : ℝ}
    (P : dq5 F T)
    (C : ∀ s : Icc (0 : ℝ) T, aAY (F.slice s.1))
    (hC : ∀ s, range (C s).inclusion = connectedComponent (P.point s))
    (a b : Icc (0 : ℝ) T) (hab : a.1 < b.1)
    (hfree : Disjoint F.lG (Ioc a.1 b.1)) :
    ∃ e : Qw (𝓡 3) (𝓡 3) (C a).carrier.carrier (C b).carrier.carrier ∞,
      ∀ x, (C b).inclusion (e x) =
        (F.am3 a.1 b.1 hab
          (fun _u hu => P.afN ⟨a.2.1.trans hu.1, hu.2.trans b.2.2⟩) hfree).transport
          ⟨a.1, le_rfl, hab.le⟩ ⟨b.1, hab.le, le_rfl⟩ ((C a).inclusion x) := by
  let hJ : Icc a.1 b.1 ⊆ F.vO :=
    fun _u hu => P.afN ⟨a.2.1.trans hu.1, hu.2.trans b.2.2⟩
  let S := F.am3 a.1 b.1 hab hJ hfree
  let d := (S.identify ⟨a.1, le_rfl, hab.le⟩).symm.trans
    (S.identify ⟨b.1, hab.le, le_rfl⟩)
  apply x8A (C a) (C b) d (P.point a) (P.point b) (hC a) (hC b)
  have h := P.regular a.1 b.1 hab hJ hfree a b ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩
  have h' := gJw (S.identify ⟨b.1, hab.le, le_rfl⟩).continuous h
  change ConnectedComponents.mk
      (S.identify ⟨b.1, hab.le, le_rfl⟩ ((S.identify ⟨a.1, le_rfl, hab.le⟩).symm (P.point a))) =
    ConnectedComponents.mk
      (S.identify ⟨b.1, hab.le, le_rfl⟩ ((S.identify ⟨b.1, hab.le, le_rfl⟩).symm (P.point b))) at h'
  simpa only [d, Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.apply_symm_apply] using h'
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open Proofs.je
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
noncomputable def fXM (N : d9 g)
    {epsilon lambda c : ℝ} (hepsilon : 0 < epsilon)
    (dqH : epsilon < 1 / 2) (aaY : 0 < lambda)
    (hdomain : ∀ s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
      lambda * s + c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (q : aZ) (hscalar :
      0 < N.connection.aF (N.cO (q, c)))
    (lZ : acF epsilon 0 (fun z v w =>
      N.connection.aF (N.cO (q, c)) *
        oP g (N.cO ∘ ayO lambda c) z v w)) :
    d9 g := by
  let x := N.cO (q, c)
  let r := N.connection.aF x ^ (-1 / 2 : ℝ)
  let carrier := N.region (c - lambda * epsilon⁻¹) (c + lambda * epsilon⁻¹)
  let coordinate := lZv N aaY hdomain
  let aMl := N.cO ∘ ayO lambda c
  let inverse := btW lambda c ∘ N.dD
  let sphere := aMl '' (univ ×ˢ ({0} : Set ℝ))
  have hzero : (0 : ℝ) ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr hepsilon), inv_pos.mpr hepsilon⟩
  have o7 : IsOpen carrier := N.cuS _ _
  have hmap (z : axX epsilon) :
      (coordinate z : M) = aMl (z.1, (z.2 : ℝ)) := by
    exact pKw N aaY hdomain z
  have hcenter : x ∈ sphere := by
    refine ⟨(q, 0), ⟨mem_univ _, rfl⟩, ?_⟩
    simp only [aMl, Function.comp_apply, ayO,
      mul_zero, zero_add]
    rfl
  have aaW : sphere ⊆ carrier := by
    rintro y ⟨z, hz, rfl⟩
    have hz0 : z.2 = 0 := hz.2
    have a9M : c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      simpa only [mul_zero, zero_add] using hdomain 0 hzero
    change N.cO (z.1, lambda * z.2 + c) ∈ carrier
    rw [hz0, mul_zero, zero_add]
    refine ⟨N.a4z a9M, ?_⟩
    rw [N.cnq a9M]
    constructor <;> nlinarith [aaY, inv_pos.mpr hepsilon]
  have hr : r⁻¹ ^ 2 = N.connection.aF x := by
    dsimp [r, x]
    rw [inv_pow, ← Real.rpow_mul_natCast hscalar.le (-1 / 2) 2]
    norm_num [Real.rpow_neg_one]
  let N' : d9 g := {
    epsilon := epsilon
    epsilon_pos := hepsilon
    aiJ := dqH
    scale := r
    iO := Real.rpow_pos_of_pos hscalar _
    center := x
    connection := N.connection
    aiy := hscalar
    aye := rfl
    carrier := carrier
    rO := o7
    coordinate := coordinate
    cO := aMl
    cO_eq := fun z => hmap z
    acz := xD8 N hdomain
    dD := inverse
    aa3 := fun y hy =>
      xD7 N aaY hy
    dD_left := fun z =>
      xD6 N aaY hdomain z
    dD_right := fun y hy =>
      (coordinate.apply_symm_apply ⟨y, hy⟩)
    afX := xD9 N epsilon lambda c
    lK := sphere
    amF := rfl
    aay := hcenter
    abQ := aaW
    aj0 := by
      refine ⟨?_⟩
      simpa only [aMl, hr] using lZ }
  exact N'
theorem xBX (N : d9 g)
    {epsilon lambda c : ℝ} (hepsilon : 0 < epsilon)
    (dqH : epsilon < 1 / 2) (aaY : 0 < lambda)
    (hdomain : ∀ s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
      lambda * s + c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (q : aZ) (hscalar :
      0 < N.connection.aF (N.cO (q, c)))
    (lZ : acF epsilon 0 (fun z v w =>
      N.connection.aF (N.cO (q, c)) *
        oP g (N.cO ∘ ayO lambda c) z v w)) :
    (fXM N hepsilon dqH aaY hdomain q hscalar lZ).center =
      N.cO (q, c) := by
  rfl
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
open nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => n6
private theorem xxk
    {f k g : V → ℝ} {x : V} (hf : Ql ℝ ∞ f x)
    (hk : Ql ℝ ∞ k x) (hg : Ql ℝ ∞ g x) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => f y - g y) x‖ ≤
      ‖iteratedFDeriv ℝ j (fun y => f y - k y) x‖ +
        ‖iteratedFDeriv ℝ j (fun y => k y - g y) x‖ := by
  change ‖iteratedFDeriv ℝ j (f - g) x‖ ≤
    ‖iteratedFDeriv ℝ j (f - k) x‖ + ‖iteratedFDeriv ℝ j (k - g) x‖
  rw [iteratedFDeriv_sub_apply (hf.of_le (by exact_mod_cast le_top))
      (hg.of_le (by exact_mod_cast le_top)),
    iteratedFDeriv_sub_apply (hf.of_le (by exact_mod_cast le_top))
      (hk.of_le (by exact_mod_cast le_top)),
    iteratedFDeriv_sub_apply (hk.of_le (by exact_mod_cast le_top))
      (hg.of_le (by exact_mod_cast le_top))]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _
theorem pH4
    {M : Type u} [Qc M] [Qd E₃ M]
    [Qe (𝓡 3) ∞ M] [T3Space M]
    {a b : ℝ} (hab : a < b) (F : bY 3 M (Icc a b))
    {g0 : RiemannianMetric 3 M} (N : d9 g0)
    {lambda : ℝ} (aaY : lambda ∈ Ioo (0 : ℝ) 1)
    {X : Type*} [Qc X] {T Q c : X → ℝ} {p0 : X}
    (hT : Qz T p0) (hQ : Qz Q p0) (hc : Qz c p0)
    (hc0 : c p0 = 0) (hQ0 : 0 < Q p0)
    (acR : a < T p0 - (Q p0)⁻¹) (htop : T p0 < b)
    (m : ℕ) (hm : m ≤ Nat.floor N.epsilon⁻¹) {rho : ℝ} (jD : 0 < rho) :
    ∀ᶠ p in 𝓝 p0, 0 < Q p ∧ |c p| < (1 - lambda) * N.epsilon⁻¹ ∧
      ∀ u ∈ Icc (-1 : ℝ) 0, T p + u / Q p ∈ Icc a b ∧
        ∀ q : aZ, ∀ z ∈ Icc (-N.epsilon⁻¹) N.epsilon⁻¹,
          ∀ j ≤ m, ∀ i l : Fin 3,
            ‖iteratedFDeriv ℝ j (fun y =>
              Q p * vh
                  (awJ lambda (c p)
                    (oP (F.metric (T p + u / Q p)) N.cO))
                  (chartAt E₂ q) y i l -
                Q p0 * vh
                  (awJ lambda 0
                    (oP (F.metric (T p0 + u / Q p0)) N.cO))
                  (chartAt E₂ q) y i l) (0, z)‖ < rho := by
  have oQ : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have oT : lambda * N.epsilon⁻¹ < N.epsilon⁻¹ := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right aaY.2 oQ
  obtain ⟨R, hleft, hR⟩ := exists_between oT
  have g9y : lambda ∈ Icc (0 : ℝ) 1 := ⟨aaY.1.le, aaY.2.le⟩
  obtain ⟨D, hD, xxl⟩ := xwt
    hab F N g9y hleft.le hR m
  let L := |Q p0| + 1
  have hL : 0 < L := by dsimp only [L]; positivity
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hden : 0 < 2 * (2 * L + D + 1) := by positivity
  let eta := min 1 (rho / (2 * (2 * L + D + 1)))
  have jh : 0 < eta := lt_min zero_lt_one (div_pos jD hden)
  have a0o : eta ≤ 1 := min_le_left _ _
  have aed : (2 * L + D) * eta < rho := by
    have h := (le_div_iff₀ hden).mp (min_le_right 1 (rho / (2 * (2 * L + D + 1))))
    change eta * (2 * (2 * L + D + 1)) ≤ rho at h
    nlinarith only [h, jh, mul_nonneg hL.le jh.le, mul_nonneg hD0 jh.le]
  obtain ⟨jRC, it8, ag1⟩ := xxm
    hab F N g9y hleft hR m jh
  obtain ⟨jKT, csb, htime⟩ := xwu
    hab F N g9y hleft.le hR m hm jh
  have lB := pH5 hT hQ hQ0 acR htop csb
  have hbase := lB.self_of_nhds
  have c1l : ∀ᶠ p in 𝓝 p0, |Q p - Q p0| < eta :=
    (hQ.sub continuousAt_const).abs.eventually
      (Iio_mem_nhds (by
        change |Q p0 - Q p0| < eta
        simpa only [sub_self, abs_zero] using jh))
  have bAO : ∀ᶠ p in 𝓝 p0, |c p| < jRC :=
    hc.abs.eventually (Iio_mem_nhds (by simpa only [hc0, abs_zero] using it8))
  filter_upwards [lB, c1l, bAO] with p hp hQp hcp
  have hsp := ag1 (c p) hcp
  have aby : |c p| < (1 - lambda) * N.epsilon⁻¹ := by
    nlinarith only [hsp.1, hR]
  have hzero : |(0 : ℝ)| < (1 - lambda) * N.epsilon⁻¹ := by
    rw [abs_zero]
    exact mul_pos (sub_pos.mpr aaY.2) oQ
  have bsX : |Q p| ≤ L := by
    have h := abs_sub_abs_le_abs_sub (Q p) (Q p0)
    dsimp only [L]
    linarith only [h, hQp, a0o]
  refine ⟨hp.1, aby, ?_⟩
  intro u hu
  have hs : T p + u / Q p ∈ Icc a b := Ioo_subset_Icc_self (hp.2 u hu).1
  have hs0 : T p0 + u / Q p0 ∈ Icc a b := Ioo_subset_Icc_self (hbase.2 u hu).1
  refine ⟨hs, ?_⟩
  intro q z hz j hj i l
  let f : V → ℝ := fun y => vh
    (awJ lambda (c p)
      (oP (F.metric (T p + u / Q p)) N.cO)) (chartAt E₂ q) y i l
  let k : V → ℝ := fun y => vh
    (awJ lambda 0
      (oP (F.metric (T p + u / Q p)) N.cO)) (chartAt E₂ q) y i l
  let g : V → ℝ := fun y => vh
    (awJ lambda 0
      (oP (F.metric (T p0 + u / Q p0)) N.cO)) (chartAt E₂ q) y i l
  have hf : Ql ℝ ∞ f (0, z) := lXK
    N _ lambda (c p) q z i l
      (dE2 N.epsilon_pos aaY aby hz)
  have hk : Ql ℝ ∞ k (0, z) := lXK
    N _ lambda 0 q z i l (dE2 N.epsilon_pos aaY hzero hz)
  have hg : Ql ℝ ∞ g (0, z) := lXK
    N _ lambda 0 q z i l (dE2 N.epsilon_pos aaY hzero hz)
  have hfk : ‖iteratedFDeriv ℝ j (fun y => f y - k y) (0, z)‖ < eta :=
    hsp.2 _ hs q z hz j hj i l
  have hkg : ‖iteratedFDeriv ℝ j (fun y => k y - g y) (0, z)‖ < eta :=
    htime _ hs _ hs0 (hp.2 u hu).2 q z hz j hj i l
  have hfg : ‖iteratedFDeriv ℝ j (fun y => f y - g y) (0, z)‖ ≤ 2 * eta :=
    (xxk hf hk hg j).trans
      (by linarith only [hfk, hkg])
  have hgD : ‖iteratedFDeriv ℝ j g (0, z)‖ ≤ D := xxl _ hs0 q z hz j hj i l
  change ‖iteratedFDeriv ℝ j (fun y => Q p * f y - Q p0 * g y) (0, z)‖ < rho
  apply (jTc hf hg (Q p) (Q p0) j).trans_lt
  calc
    _ ≤ L * (2 * eta) + eta * D := add_le_add
      (mul_le_mul bsX hfg (norm_nonneg _) hL.le)
      (mul_le_mul hQp.le hgD (norm_nonneg _) jh.le)
    _ = (2 * L + D) * eta := by ring
    _ < rho := aed
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
theorem xlK (hC : kD.{u})
    {F : kW.{u}} {O : adG F} {T0 r : ℝ}
    (hT0 : 0 ≤ T0) (hold : apl F (Ico 0 T0) r)
    (aKA : ¬ apl F (abg O) r) :
    ∃ t ∈ Ico T0 O.H, apl F (Ico 0 t) r ∧
      ∃ (b : ℝ) (htb : t < b) (hJ : Icc t b ⊆ F.vO)
        (hfree : Disjoint F.lG (Ioc t b)), b < O.H ∧
        let S := F.am3 t b htb hJ hfree
        ∃ x : (F.slice t).carrier,
          r⁻¹ ^ 2 ≤ (F.connection t).aF x ∧
          ∃ times : ℕ → Icc t b, ∃ points : ℕ → (F.slice t).carrier,
            Antitone (fun n => (times n).val) ∧
            Tendsto (fun n => (times n).val) atTop (𝓝 t) ∧
            Tendsto points atTop (𝓝 x) ∧
            ∀ n, r⁻¹ ^ 2 ≤ (F.connection (times n).val).aF
                (S.identify (times n) (points n)) ∧
              ¬ ajR F (times n).val
                (S.identify (times n) (points n))
                F.parameters.epsilon F.parameters.C := by
  classical
  obtain ⟨t, ht, htF, aya, q, pEk, lVy, lVz⟩ :=
    xlJ hT0 hold aKA
  obtain ⟨b, htb, hbH, hfree⟩ := rH.dpK F htF ht.2
  have hJ : Icc t b ⊆ F.vO := by
    intro s hs
    exact O.adn ⟨(hT0.trans ht.1).trans hs.1, hs.2.trans_lt hbH⟩
  let S := F.am3 t b htb hJ hfree
  have xlL (n : ℕ) : t ≤ q n := pEk.le_of_tendsto lVy n
  obtain ⟨N, hN⟩ := eventually_atTop.mp (lVy.eventually (Iio_mem_nhds htb))
  let times : ℕ → Icc t b := fun n =>
    ⟨q (n + N), xlL _, (hN (n + N) (by omega)).le⟩
  have xlM : Antitone (fun n => (times n).val) := by
    intro m n hmn
    exact pEk (Nat.add_le_add_right hmn N)
  have xlN : Tendsto (fun n => (times n).val) atTop (𝓝 t) :=
    lVy.comp (tendsto_add_atTop_nat N)
  choose xlO hscalar hbad using fun n => (lVz (n + N)).2
  let pulled : ℕ → (F.slice t).carrier := fun n =>
    (S.identify (times n)).symm (xlO n)
  obtain ⟨x, _, phi, jw, gBy⟩ :=
    (F.aLV t htF).tendsto_subseq (fun n => mem_univ (pulled n))
  have pEl : Tendsto (fun n => (times (phi n)).val) atTop (𝓝 t) :=
    xlN.comp jw.tendsto_atTop
  have hpair : Tendsto (fun n => ((times (phi n)).val, pulled (phi n))) atTop
      (𝓝 (t, x)) := pEl.prodMk_nhds gBy
  have ars : Tendsto (fun n => ((times (phi n)).val, pulled (phi n))) atTop
      (𝓝[Icc t b ×ˢ (univ : Set (F.slice t).carrier)] (t, x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair
      (Eventually.of_forall fun n => ⟨(times (phi n)).property, mem_univ _⟩)
  have afe :=
    (hC.azp 3 (F.slice t).carrier (Icc t b) S.flow).continuousOn
  have xlP :=
    (afe (t, x) ⟨⟨le_rfl, htb.le⟩, mem_univ x⟩).tendsto.comp ars
  have xlQ (n : ℕ) :
      r⁻¹ ^ 2 ≤ (S.flow.connection (times (phi n)).val).aF (pulled (phi n)) := by
    rw [← rH.lLu F S (times (phi n)) (pulled (phi n))]
    simpa only [pulled, Diffeomorph.apply_symm_apply] using hscalar (phi n)
  have abE : r⁻¹ ^ 2 ≤ (F.connection t).aF x := by
    have h := ge_of_tendsto xlP (Eventually.of_forall xlQ)
    have heq := rH.lLu F S ⟨t, ⟨le_rfl, htb.le⟩⟩ x
    rw [S.bqI] at heq
    rw [heq]
    exact h
  refine ⟨t, ht, aya, b, htb, hJ, hfree, hbH, x, abE,
    times ∘ phi, pulled ∘ phi, xlM.comp_monotone jw.monotone,
    pEl, gBy, ?_⟩
  intro n
  simpa only [Function.comp_apply, pulled, S, Diffeomorph.apply_symm_apply] using
    And.intro (hscalar (phi n)) (hbad (phi n))
end PoincareMT.Proofs.je
end
section
open Set Metric
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.je
theorem xOd
    {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [Qf M] [Qi M] [T2Space M] [T3Space M] [Qh M]
    {g : RiemannianMetric 3 M} (N : d9 g)
    (hcomplete : mC g) (hsec : N.connection.ahW)
    (hepsilon : N.epsilon ≤ 1 / 100)
    (c : OpenPartialHomeomorph M (Qa ℝ (Fin 3)))
    (w7 : N.carrier ⊆ c.source) {r : ℝ} (hr : 0 < r)
    (htarget : closedBall (0 : Qa ℝ (Fin 3)) r ⊆ c.target)
    (hball : c '' N.carrier ⊆ ball 0 r) (o z : M)
    (ho : o ∉ c.symm '' ball 0 r) (hz : z ∉ c.symm '' ball 0 r)
    (aMf : (g.edist N.center o).toReal ^ 2 + (g.edist N.center z).toReal ^ 2 ≤
      (g.edist o z).toReal ^ 2) : False := by
  let := g.toMetricSpace
  have hcenter := N.abQ N.aay
  have oL : N.carrier ⊆ c.symm '' ball 0 r := by
    intro x hx
    exact ⟨c x, hball (mem_image_of_mem c hx), c.left_inv (w7 hx)⟩
  have xPw : N.center ≠ o := fun h => ho (h ▸ oL hcenter)
  have xPx : N.center ≠ z := fun h => hz (h ▸ oL hcenter)
  have ha : 0 < (g.edist N.center o).toReal := dist_pos.mpr xPw
  have hb : 0 < (g.edist N.center z).toReal := dist_pos.mpr xPx
  obtain ⟨gamma, axj, gvj, kN, jVf, jVh⟩ :=
    g.cGa hcomplete N.center o ha
  obtain ⟨sigma, bb1, l2i, oO, jVg, jVi⟩ :=
    g.cGa hcomplete N.center z hb
  have kF : N.cO ''
      (univ ×ˢ Icc (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2)) ⊆ N.carrier := by
    intro x hx
    have hi := inv_pos.mpr N.epsilon_pos
    exact ((N.bPx (by linarith) (by linarith)).mp hx).1
  obtain ⟨s, hs, t, ht, ca2, a0p, fnJ, ix7, _, _, atY⟩ :=
    xOg N hcomplete hsec hepsilon ha hb kN oO
      axj bb1 jVf jVg jVh jVi
      (by rw [gvj]; exact fun hx => ho (oL (kF hx)))
      (by rw [l2i]; exact fun hx => hz (oL (kF hx)))
      (by simpa only [gvj, l2i] using aMf)
  obtain ⟨A, hA, _, dFm, bej, iaN⟩ :=
    xPs N c w7 hr htarget
      ((image_mono N.abQ).trans hball)
  have hgs := fnJ ⟨hs.1.le, le_rfl⟩
  have hst := ix7 ⟨ht.1.le, le_rfl⟩
  have fYC : gamma (g.edist N.center o).toReal ∉ A := by
    rw [gvj]
    exact fun hx => ho (dFm hx)
  have fYD : sigma (g.edist N.center z).toReal ∉ A := by
    rw [l2i]
    exact fun hx => hz (dFm hx)
  have pOq (hin : gamma s ∈ A) : False :=
    pOe N hA bej ⟨hs.1.le, hs.2⟩
      kN.contMDiffOn.continuousOn axj jVh ca2 hin fYC
  have pOr (hin : sigma t ∈ A) : False :=
    pOe N hA bej ⟨ht.1.le, ht.2⟩
      oO.contMDiffOn.continuousOn bb1 jVi a0p hin fYD
  rcases iaN with abH | mo
  · by_cases hsign : (N.dD (gamma s)).2 < 0
    · exact pOq (abH
        ⟨hgs, (N.aa3 _ hgs).2.1, hsign⟩)
    · have d4C : (N.dD (sigma t)).2 < 0 := by
        by_contra hnot
        exact not_lt_of_ge (mul_nonneg (le_of_not_gt hsign) (le_of_not_gt hnot)) atY
      exact pOr (abH
        ⟨hst, (N.aa3 _ hst).2.1, d4C⟩)
  · by_cases hsign : 0 < (N.dD (gamma s)).2
    · exact pOq (mo
        ⟨hgs, hsign, (N.aa3 _ hgs).2.2⟩)
    · have d4C : 0 < (N.dD (sigma t)).2 := by
        by_contra hnot
        exact not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos
          (le_of_not_gt hsign) (le_of_not_gt hnot)) atY
      exact pOr (mo
        ⟨hst, d4C, (N.aa3 _ hst).2.2⟩)
end PoincareMT.je
end
section
open Set VectorField
open scoped Manifold ContDiff Bundle
namespace PoincareMT.je
open bY.Splitting Poincare.Geometry.Manifold.ahV
theorem xpj
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g)
    (cover : eSl D) (p : auR D) :
    letI := azN D cover.covering
    letI := aEW D cover.covering
    let C := Poincare.atD (EuclideanSpace ℝ (Fin 3)) p
    let gC := (b6W D cover.covering).aFF p
    let W := mpullback (𝓡 3) (𝓡 3) (Subtype.val : C → auR D)
      (iu7 D cover.covering)
    let projection := fun q : C => am7 D q.val
    ∀ q : C,
      (∀ v w : TangentSpace (𝓡 3) q, gC.inner q v w = g.inner (projection q)
        (mfderiv (𝓡 3) (𝓡 3) projection q v) (mfderiv (𝓡 3) (𝓡 3) projection q w)) ∧
      (∀ v w : TangentSpace (𝓡 3) q,
        gC.abj.jW q v w v w = D.jW (projection q)
          (mfderiv (𝓡 3) (𝓡 3) projection q v) (mfderiv (𝓡 3) (𝓡 3) projection q w)
          (mfderiv (𝓡 3) (𝓡 3) projection q v) (mfderiv (𝓡 3) (𝓡 3) projection q w)) ∧
      gC.abj.e4 q (W q) (W q) = 0 ∧
      gC.abj.iQ q = D.iQ (projection q) := by
  let := azN D cover.covering
  let := aEW D cover.covering
  let C := Poincare.atD (EuclideanSpace ℝ (Fin 3)) p
  let g' := b6W D cover.covering
  let gC := g'.aFF p
  let W0 := iu7 D cover.covering
  let W := mpullback (𝓡 3) (𝓡 3) (Subtype.val : C → auR D) W0
  let projection := fun q : C => am7 D q.val
  have r8 := bAQ D cover.covering
  have hi := Poincare.auM (𝓡 3) C
  have hlocal := fj5 D cover.covering p
  have hd (q : C) (v : EuclideanSpace ℝ (Fin 3)) :
      mfderiv (𝓡 3) (𝓡 3) projection q v =
        mfderiv (𝓡 3) (𝓡 3) (am7 D) q.val v := by
    have hh := mfderiv_comp q ((r8 q.val).mdifferentiableAt (by simp))
      ((hi q).mdifferentiableAt (by simp))
    have he := congrArg (fun L => L v) hh
    change mfderiv (𝓡 3) (𝓡 3) projection q v =
      mfderiv (𝓡 3) (𝓡 3) (am7 D) q.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : C → auR D) q v) at he
    rw [bVA] at he
    exact he
  have hm (q : C) (v w : TangentSpace (𝓡 3) q) :
      gC.inner q v w = g.inner (projection q)
        (mfderiv (𝓡 3) (𝓡 3) projection q v) (mfderiv (𝓡 3) (𝓡 3) projection q w) := by
    change g'.inner q.val
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : C → auR D) q v)
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : C → auR D) q w) = _
    rw [bVA, bVA, hd, hd]
    rfl
  have hpush (q : C) : mfderiv (𝓡 3) (𝓡 3) projection q (W q) = q.val.val.snd := by
    have hinv : (mfderiv (𝓡 3) (𝓡 3) (am7 D) q.val).IsInvertible :=
      ⟨r8.mfderivToContinuousLinearEquiv (by simp) q.val, rfl⟩
    rw [hd, show W q = W0 q.val from jS4 C W0 q]
    exact hinv.self_apply_inverse _
  dsimp only
  intro q
  refine ⟨hm q, ?_, ?_, ?_⟩
  · intro v w
    exact gC.abj.bdj D isOpen_univ
      hlocal.contMDiff.contMDiffOn (fun y _ => hm y) (mem_univ q) v w v w
  · have he := gC.abj.bgB D isOpen_univ
      hlocal.contMDiff.contMDiffOn (fun y _ => hm y) (mem_univ q) (W q) (W q)
    rw [hpush] at he
    exact he.trans (q.val.property.2 q.val.val.snd)
  · exact gC.abj.bj7 D isOpen_univ
      hlocal.contMDiff.contMDiffOn (fun y _ => hm y) (mem_univ q)
end PoincareMT.je
end
section
open Set TopologicalSpace
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.je
open bY.Splitting
theorem pFi
    {M : Type*} [Qc M] (U : ℕ → Opens M)
    (hmono : Monotone fun i => (U i : Set M))
    (hcover : (⋃ i, (U i : Set M)) = univ) (p x y : M) :
    ∃ i, p ∈ U i ∧ x ∈ U i ∧ y ∈ U i := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm ▸ mem_univ p)
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover.symm ▸ mem_univ x)
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover.symm ▸ mem_univ y)
  exact ⟨max i (max j k), hmono (le_max_left _ _) hi,
    hmono ((le_max_left _ _).trans (le_max_right _ _)) hj,
    hmono ((le_max_right _ _).trans (le_max_right _ _)) hk⟩
theorem xoK
    {M : Type u} [Qc M] [T2Space M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g)
    (hC : kD.{u})
    {ι : Type*} (U : ι → Opens M) [∀ i, Qh (U i)]
    (tau : ι → ℝ) (kB : ∀ i, 0 < tau i)
    (F : ∀ i, bY 3 (U i) (Icc (-tau i) 0))
    (d7 : ∀ i (y : U i) (v w : Qb (𝓡 3) y),
      ((F i).metric 0).inner y v w = g.inner y.val v w)
    (yZ : ∀ i t, t ∈ Icc (-tau i) 0 → ∀ y,
      ((F i).connection t).aaO y)
    (p : M) (hscalar : D.aF p ≠ 0)
    (x : M) (v w : Qb (𝓡 3) x)
    (hv : g.inner x v v = 1) (hw : g.inner x w w = 1)
    (hvw : g.inner x v w = 0) (hzero : D.jW x v w v w = 0)
    (hcover : ∀ y : M, ∃ i, p ∈ U i ∧ x ∈ U i ∧ y ∈ U i) :
    (∀ y, at3 D y = 1) ∧
      (∀ y : M, ∃ (O : Set M) (V : (z : M) → Qb (𝓡 3) z),
        IsOpen O ∧ y ∈ O ∧
        Qg (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ (T% V) O ∧
        ∀ z ∈ O, g.inner z (V z) (V z) = 1 ∧
          (∀ u, D.e4 z (V z) u = 0) ∧ ∀ u, D.connection V z u = 0) ∧
      Nonempty (eSl D) := by
  have hrank := xoL D hC U tau kB F d7 yZ
    p hscalar x v w hv hw hvw hzero hcover
  have hsec : ∀ i t, t ∈ Icc (-tau i) 0 →
      ((F i).connection t).ahW :=
    fun i t ht y =>
      ((F i).connection t).aLF
        y (yZ i t ht y)
  have af9 (y : M) : ∃ i, y ∈ U i := by
    obtain ⟨i, _, _, hy⟩ := hcover y
    exact ⟨i, hy⟩
  have hlocal := xoM D hC hrank U tau kB F
    d7 hsec af9
  refine ⟨hrank, hlocal, xoN D hrank ?_⟩
  intro y
  obtain ⟨O, V, hO, hy, hV, hn⟩ := hlocal y
  exact ⟨O, V, hO, hy, hV, fun z hz => ⟨(hn z hz).1, (hn z hz).2.1⟩⟩
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure eyc : Prop where
  dpJ : ∀ {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M],
      a6O 3 M
  pUX : ∀ {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M],
    ∀ a b : ℝ, 0 ≤ a → a < b → ∀ F : bY 3 M (Set.Ico a b),
      b4s (F.connection a) a → ibh a b F
theorem eyc.x95
    (P : eyc.{u}) {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    (g : RiemannianMetric 3 M) (D : aO g)
    (a : ℝ) (ha : 0 ≤ a) (aLl : b4s D a) :
    ∃ b : ℝ≥0∞, ENNReal.ofReal a < b ∧
      ∃ F : bY 3 M {t : ℝ | a ≤ t ∧ ENNReal.ofReal t < b},
        F.metric a = g ∧
        (∀ t ∈ {s : ℝ | a ≤ s ∧ ENNReal.ofReal s < b},
          b4s (F.connection t) t) ∧
        (∀ c : ℝ, a < c → ∀ G : bY 3 M (Set.Ico a c),
          G.metric a = g → ENNReal.ofReal c ≤ b) ∧
        (b ≠ ⊤ → ∀ C s : ℝ, s < b.toReal →
          ∃ t ∈ Set.Ioo (max a s) b.toReal, ∃ x : M,
            C < (F.connection t).iQ x) := by
  obtain ⟨A⟩ := alE.dd1.x96 P.dpJ g
  refine ⟨ENNReal.ofReal a + alE.dd1.lifetime g,
    alE.dd1.x9X A a,
    alE.dd1.fZD P.dpJ.2.1 A a ha,
    alE.dd1.pVg P.dpJ.2.1 A a ha, ?_,
    ?_, alE.dd1.x9Z P.dpJ A a ha⟩
  · exact alE.dd1.x97 P.dpJ.2.1 A a ha
      (fun b hab F => P.pUX a b ha hab F)
      (alE.dd1.x98 P.dpJ.2.1 A a ha D aLl)
  · intro c hac G hG
    exact alE.dd1.x9Y ha hac G hG
theorem eyc.dpz (P : eyc.{u})
    (F : kW.{u}) (W : al9 F) :
    Nonempty (apc W) := by
  refine ⟨alE.bnc.data W (fun t _ ht => ?_)⟩
  let : CompactSpace (F.slice t).carrier :=
    isCompact_univ_iff.mp (F.aLV t (W.afN ht))
  exact P.dpJ
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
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
def yeA (U : ℝ) (hU : U ∈ F.lG)
    (hU' : U ∈ (flow I V hV).lG) [Nonempty (F.slice U).carrier]
    [Nonempty ((flow I V hV).slice U).carrier]
    (i : Fin (F.event U hU).w6) (N : bPS F U hU i) :
    bPS (flow I V hV) U hU' i := by
  let E := extension I V hV
  have hUT : U < T := (I.azJ ▸ F.aiI hU).2
  refine {
    cylinder := E.c2r N.cylinder
    gEc := ?_
    comparison := ?_ }
  · intro s hs ht x hx
    have hident := ajG.fZ2 F T (ba5 (F.slice 0))
      (bcB (F.metric 0) T) U hU hUT ⟨_, ht⟩ ((F.event U hU).aaA.inverse x)
    have yQ := ajG.pXq F T (ba5 (F.slice 0))
      (bcB (F.metric 0) T) U hU hUT x
    exact (congrArg (E.identify _ (N.cylinder.afN ⟨s, hs, rfl⟩))
      (N.gEc s hs ht x hx)).trans
        (hident.symm.trans (congrArg
          ((ajG.cnZ F T (ba5 (F.slice 0)) (bcB (F.metric 0) T)
            U hU hUT).abr ⟨_, ht⟩) yQ.symm))
  · apply aiP.congr (B' := fun s => if s = 0 then
        fun z v w => ((F.event U hU).vP i).b9.scale⁻¹ ^ 2 *
          oP (F.event U hU).ani
            ((F.event U hU).vP i).b9.cO z v w
      else azP N.cylinder ((F.event U hU).vP i).b9.cO s)
      ?_ N.comparison
    intro s hs z hz v w
    by_cases hzero : s = 0
    · simp only [if_pos hzero]
      rfl
    · have hsi : s ∈ Ioo (-1 : ℝ) 0 := ⟨hs.1, lt_of_le_of_ne hs.2 hzero⟩
      have hz' : z.2 ∈ Ioo (-((F.event U hU).vP i).b9.epsilon⁻¹)
          ((F.event U hU).vP i).b9.epsilon⁻¹ := by
        simpa only [(F.event U hU).bTL i] using hz
      have jU := ((F.event U hU).vP i).b9.cO_eq (z.1, ⟨z.2, hz'⟩)
      have hmem : ((F.event U hU).vP i).b9.cO z ∈
          ((F.event U hU).vP i).b9.carrier :=
        jU ▸ (((F.event U hU).vP i).b9.coordinate (z.1, ⟨z.2, hz'⟩)).property
      simp only [if_neg hzero, azP, dif_pos hsi]
      exact E.eaX N.cylinder ((F.event U hU).vP i).b9.rO
        s hsi (((F.event U hU).vP i).b9.cO z) hmem _ _
end PoincareMT.alE.cKj
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aCQ
variable {S : l5.{u}} {g : RiemannianMetric 3 S.carrier}
  {K : agd} {g₀ : k5} {I : aPV K g}
  (R : aCQ g₀ I)
include R in
theorem yga :
    I.b9.lK ⊆ closure (I.aAn : Set S.carrier) := by
  intro x hx
  have hy : R.collapse x ∈ closure (R.collapse '' (I.aAn : Set S.carrier)) := by
    change R.collapse x ∈ closure (R.collapse '' I.b9.region (-I.b9.epsilon⁻¹) 0)
    rw [← R.dqp]
    apply frontier_subset_closure
    rw [frontier_compl, R.pXW]
    exact mem_image_of_mem _ hx
  have h := mem_closure_image (R.l8A hy) hy
  have hsub : R.bm5 ''
      (R.collapse '' (I.aAn : Set S.carrier)) ⊆ I.aAn := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rwa [R.b6U (I.cvn hz)]
  have h' := closure_mono hsub h
  rwa [R.b6U (I.dFG hx)] at h'
end PoincareMT.aCQ
namespace PoincareMT.alE.Terminal.Gluing
variable {ι : Type u} [Countable ι] {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {K : agd}
  {g₀ : k5} (I : ι → aPV K g)
  (R : ∀ i, aCQ g₀ (I i)) (U : Opens S.carrier) (hU : Nonempty U)
  (hd : Pairwise (fun i j => Disjoint ((I i).aAn : Set S.carrier)
    ((I j).aAn : Set S.carrier)))
  (hc : ∀ i, Disjoint (U : Set S.carrier) (I i).b9.lK)
  (ach : Pairwise (fun i j => Disjoint (I i).b9.carrier (I j).b9.carrier))
  (hUn : ∀ i, (U : Set S.carrier) ∩ (I i).b9.carrier = (I i).aAn)
include R hUn in
omit [Countable ι] in
theorem l8L (i : ι) :
    (I i).b9.lK ⊆ closure (U : Set S.carrier) := by
  apply (R i).yga.trans
  apply closure_mono
  rw [← hUn i]
  exact inter_subset_left
theorem ygb (i : ι) :
    Disjoint (range (b2w I R U hU hd hc))
      (bQi I R U hU hd hc i).carrier := by
  apply Set.disjoint_left.mpr
  rintro y ⟨x, rfl⟩ ⟨z, hz, heq⟩
  have hx := (jX1 I R U hU hd hc i x).mp ⟨z, heq⟩
  have hzx : z = (R i).collapse x.val :=
    (dra I R U hU hd hc i).injective
      (heq.trans (eWe I R U hU hd hc i x hx))
  have hout : (R i).collapse x.val ∉
      closure ((R i).at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4)) := by
    change (R i).collapse x.val ∈
      (closure ((R i).at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4)))ᶜ
    rw [(R i).dqp]
    exact mem_image_of_mem _ hx
  exact hout (hzx ▸ hz)
theorem ygc :
    range (b2w I R U hU hd hc) ⊆ foJ I R U hU hd hc := by
  intro x hx hnot
  obtain ⟨i, hi⟩ := mem_iUnion.mp hnot
  exact Set.disjoint_left.mp (ygb I R U hU hd hc i)
    hx (interior_subset hi)
include hUn in
theorem ygd : foJ I R U hU hd hc =
    range (b2w I R U hU hd hc) ∪
      ⋃ i, blo I R U hU hd hc i '' ((R i).collapse '' (I i).b9.lK) := by
  apply Subset.antisymm
  · intro y hy
    rcases jXZ I R U hU hd hc y with hyU | ⟨i, z, rfl⟩
    · exact Or.inl hyU
    · have hz := Set.eq_univ_iff_forall.mp (R i).lTM z
      rcases hz with ⟨x, hx, rfl⟩ | hz
      · have hxU : x ∈ U := by
          have hn : x ∈ (U : Set S.carrier) ∩ (I i).b9.carrier := (hUn i).symm ▸ hx
          exact hn.1
        exact Or.inl ⟨⟨x, hxU⟩, eWe I R U hU hd hc i ⟨x, hxU⟩ hx⟩
      · exact Or.inr (mem_iUnion.mpr ⟨i,
          (pXX I R U hU hd hc i).subset
            ⟨hy, mem_image_of_mem _ hz⟩⟩)
  · rintro y (hy | hy)
    · exact ygc I R U hU hd hc hy
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      exact ((pXX I R U hU hd hc i).superset hi).1
variable (cW : frontier (U : Set S.carrier) ⊆ ⋃ i, (I i).b9.lK)
include ach hUn cW in
theorem l8M :
    aRt I R U hU hd hc '' closure (U : Set S.carrier) =
      foJ I R U hU hd hc := by
  rw [ygd I R U hU hd hc hUn]
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    by_cases hxU : x ∈ U
    · exact Or.inl ⟨⟨x, hxU⟩, (jYd I R U hU hd hc ach hUn ⟨x, hxU⟩).symm⟩
    · have hxf : x ∈ frontier (U : Set S.carrier) := by
        rw [frontier, U.isOpen.interior_eq]
        exact ⟨hx, hxU⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (cW hxf)
      exact Or.inr (mem_iUnion.mpr ⟨i, (R i).collapse x, mem_image_of_mem _ hi,
        (fZ6 I R U hU hd hc ach hUn i x
          ((I i).dFG hi)).symm⟩)
  · rintro y (⟨x, rfl⟩ | hy)
    · exact ⟨x.val, subset_closure x.property,
        jYd I R U hU hd hc ach hUn x⟩
    · obtain ⟨i, _, ⟨x, hx, rfl⟩, rfl⟩ := mem_iUnion.mp hy
      exact ⟨x, l8L I R U hUn i hx,
        fZ6 I R U hU hd hc ach hUn i x
          ((I i).dFG hx)⟩
include R hU hd hc ach hUn cW in
theorem pXY : interior (closure (U : Set S.carrier)) = U := by
  refine Subset.antisymm ?_ (interior_maximal subset_closure U.isOpen)
  intro x hx
  by_contra hxU
  have hxf : x ∈ frontier (U : Set S.carrier) := by
    rw [frontier, U.isOpen.interior_eq]
    exact ⟨interior_subset hx, hxU⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (cW hxf)
  have hmap := (iAO I R U hU hd hc ach hUn cW).mapsTo_interior hx
  change aRt I R U hU hd hc x ∈
    interior (aRt I R U hU hd hc '' closure (U : Set S.carrier)) at hmap
  rw [l8M I R U hU hd hc ach hUn cW] at hmap
  have hcap : aRt I R U hU hd hc x ∈ (bQi I R U hU hd hc i).carrier := by
    apply frontier_subset_closure.trans (bQi I R U hU hd hc i).cBG.isClosed.closure_subset
    rw [l8K, fZ6 I R U hU hd hc ach hUn i x
      ((I i).dFG hi)]
    exact mem_image_of_mem _ (mem_image_of_mem _ hi)
  exact Set.disjoint_left.mp (yge I R U hU hd hc i) hmap hcap
include R hU hd hc ach hUn cW in
theorem ygf : frontier (closure (U : Set S.carrier)) =
    ⋃ i, (I i).b9.lK := by
  rw [frontier, closure_closure, pXY I R U hU hd hc ach hUn cW]
  refine Subset.antisymm ?_ ?_
  · intro x hx
    apply cW
    rwa [frontier, U.isOpen.interior_eq]
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨l8L I R U hUn i hi,
      fun hxU => Set.disjoint_left.mp (hc i) hxU hi⟩
end PoincareMT.alE.Terminal.Gluing
end
end
section
noncomputable section
open Set TopologicalSpace Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.alE.Terminal.Gluing
variable {ι : Type u} [Countable ι] {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {K : agd}
  {g₀ : k5} (I : ι → aPV K g)
  (R : ∀ i, aCQ g₀ (I i)) (U : Opens S.carrier) (hU : Nonempty U)
  (hd : Pairwise (fun i j => Disjoint ((I i).aAn : Set S.carrier)
    ((I j).aAn : Set S.carrier)))
  (hc : ∀ i, Disjoint (U : Set S.carrier) (I i).b9.lK)
  (ach : Pairwise (fun i j => Disjoint (I i).b9.carrier (I j).b9.carrier))
  (hUn : ∀ i, (U : Set S.carrier) ∩ (I i).b9.carrier = (I i).aAn)
include ach hUn in
theorem yfH :
    ∃ e : ((iAQ I R U hU hd hc)ᶜ : Set (vY I R U hU hd hc).carrier) → S.carrier,
      IsOpenEmbedding e := by
  obtain ⟨e, he, -⟩ := Poincare.Gluing.gJ3
    (pXK I R U hU hd hc)
    (pXL I R U)
    (yfF I R U hU hd hc ach hUn)
  let a := Homeomorph.setCongr (yfI I R U hU hd hc).symm
  exact ⟨e ∘ a, he.comp a.isOpenEmbedding⟩
include ach hUn in
theorem yfJ [Finite ι]
    (hS : chd S) :
    chd (vY I R U hU hd hc) := by
  obtain ⟨e, he⟩ := yfH I R U hU hd hc ach hUn
  exact yfK
    (yfL I R U hU hd hc) he hS
end PoincareMT.alE.Terminal.Gluing
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.alE.Terminal
variable {G : uO.{u}} {T : ℝ}
  {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qi M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
theorem pVT (H : zX G T M)
    (Q : arM H) :
    aUJ (Q.extension.extended.connection T) T := by
  have hT0 : 0 ≤ T := (H.dU2 H.reference.fYL).trans
    H.reference.ag9.le
  have hp (x : (Q.extension.extended.slice T).carrier) :=
    aEd.l2P aXQ.toCalculus
      H Q.extension ((Q.extension.extended.aXf T).mp ⟨x⟩)
  exact ⟨hT0, fun x _ => (hp x).2.2.1 x, fun x _ => (hp x).2.2.2 x⟩
end PoincareMT.alE.Terminal
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.alE.bpd
def pYk {A : kW.{u}} {U : ℝ}
    {hU : U ∈ A.lG} [Nonempty (A.slice U).carrier]
    (K : amG A.n5 A.aj5 A.parameters A.slice A.metric U)
    (heq : K = A.event U hU) (i : Fin K.w6)
    (cylinder : rJ A K.terminal U ((K.vP i).b9.scale⁻¹ ^ 2)
      (Ioo (-1 : ℝ) 0) (K.vP i).b9.carrier)
    (href : ∀ s hs, ∀ ht : U + s / (K.vP i).b9.scale⁻¹ ^ 2 ∈ Ico K.kQ U,
      ∀ x ∈ (K.vP i).b9.carrier,
        cylinder.forward s hs x = K.abr
          ⟨U + s / (K.vP i).b9.scale⁻¹ ^ 2, ht⟩ (K.aaA.inverse x))
    (hcomp : aiP (A.parameters.delta U) (Ioc (-1 : ℝ) 0)
      (fun s => if s = 0 then fun z v w => (K.vP i).b9.scale⁻¹ ^ 2 *
        oP K.ani (K.vP i).b9.cO z v w
      else azP cylinder (K.vP i).b9.cO s)) :
    bPS A U hU (Fin.cast (congrArg (fun K => K.w6) heq) i) := by
  subst K
  exact ⟨cylinder, href, hcomp⟩
variable {F : kW.{u}} {T : ℝ} (I : aGo F T)
  (C : l5.{u}) {B : ℝ≥0∞}
  (R : bY 3 C.carrier {t : ℝ | T ≤ t ∧ ENNReal.ofReal t < B})
  (E : amG F.n5 F.aj5 F.parameters
    (ajG.slice F T C R) (ajG.metric F T C R) T)
  [Nonempty C.carrier] (hC : Qp (univ : Set C.carrier))
  (hRP : chd C) (hB : ENNReal.ofReal T < B)
  (aBT : B ≠ ⊤ → ∀ L s : ℝ, s < B.toReal →
    ∃ t ∈ Ioo (max T s) B.toReal, ∃ x : C.carrier,
      L < (R.connection t).iQ x)
  (hE : ∀ a b hab hJ hfree, ∀ s t : ℝ, ∀ hs : s ∈ Icc a b, ∀ ht : t ∈ Icc a b,
    ∀ hs' : s ∈ Ico E.kQ T, ∀ ht' : t ∈ Ico E.kQ T, ∀ x,
      (ajG.bAT F T C R I.azJ hab hJ hfree).transport
        ⟨s, hs⟩ ⟨t, ht⟩ (E.abr ⟨s, hs'⟩ x) = E.abr ⟨t, ht'⟩ x)
theorem yhH (U : ℝ) (hU : U ∈ F.lG)
    (hU' : U ∈ (flow I C R E hC hRP hB aBT hE).lG)
    [Nonempty ((flow I C R E hC hRP hB aBT hE).slice U).carrier] :
    ∀ i, Nonempty (bPS (flow I C R E hC hRP hB aBT hE) U hU' i) := by
  let := I.b2v U (F.aiI hU)
  let A := extension I C R E hC hRP hB aBT hE
  have hUT : U < T := (I.azJ ▸ F.aiI hU).2
  let K := ajG.cnZ F T C R U hU hUT
  have hK : K = (flow I C R E hC hRP hB aBT hE).event U hU' :=
    (foN I C R E U hU hU').symm
  have hcount := congrArg (fun K => K.w6) hK
  intro j
  let i : Fin (F.event U hU).w6 := Fin.cast hcount.symm j
  obtain ⟨N⟩ := I.admissible.eTe U hU i
  have hN : Nonempty (bPS (flow I C R E hC hRP hB aBT hE)
      U hU' (Fin.cast hcount i)) := by
    refine ⟨pYk (A := flow I C R E hC hRP hB aBT hE)
      (U := U) (hU := hU') K hK i (A.c2r N.cylinder) ?_ ?_⟩
    · intro s hs ht x hx
      have hident := ajG.fZ2 F T C R U hU hUT
        ⟨_, ht⟩ ((F.event U hU).aaA.inverse x)
      have yQ := ajG.pXq F T C R U hU hUT x
      exact (congrArg (A.identify _ (N.cylinder.afN ⟨s, hs, rfl⟩))
        (N.gEc s hs ht x hx)).trans
          (hident.symm.trans (congrArg (K.abr ⟨_, ht⟩) yQ.symm))
    · apply aiP.congr (B' := fun s => if s = 0 then
          fun z v w => ((F.event U hU).vP i).b9.scale⁻¹ ^ 2 *
            oP (F.event U hU).ani
              ((F.event U hU).vP i).b9.cO z v w
        else azP N.cylinder ((F.event U hU).vP i).b9.cO s)
        ?_ N.comparison
      intro s hs z hz v w
      by_cases hzero : s = 0
      · simp only [if_pos hzero]
        rfl
      · have hsi : s ∈ Ioo (-1 : ℝ) 0 := ⟨hs.1, lt_of_le_of_ne hs.2 hzero⟩
        have hz' : z.2 ∈ Ioo (-((F.event U hU).vP i).b9.epsilon⁻¹)
            ((F.event U hU).vP i).b9.epsilon⁻¹ := by
          simpa only [(F.event U hU).bTL i] using hz
        have jU := ((F.event U hU).vP i).b9.cO_eq (z.1, ⟨z.2, hz'⟩)
        have hmem : ((F.event U hU).vP i).b9.cO z ∈
            ((F.event U hU).vP i).b9.carrier :=
          jU ▸ (((F.event U hU).vP i).b9.coordinate (z.1, ⟨z.2, hz'⟩)).property
        simp only [if_neg hzero, azP, dif_pos hsi]
        exact A.eaX N.cylinder ((F.event U hU).vP i).b9.rO
          s hsi (((F.event U hU).vP i).b9.cO z) hmem _ _
  simpa only [i, Fin.cast_cast, Fin.cast_refl, id_eq] using hN
end PoincareMT.alE.bpd
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qf M] [Qi M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
theorem arM.ybv
    (Q : arM H) (K : Set (Q.extension.extended.slice T).carrier)
    (hK : Qp K) (a : ℝ) (ha : ∀ z ∈ K, a < Q.arD z) :
    ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧
      ∀ t ∈ Ico s T, ∀ z ∈ K, a < H.reference.scalar t (Q.bek z) := by
  let tT : Ioc H.reference.kQ T := ⟨T, H.reference.ag9, le_rfl⟩
  have hu : ∀ᶠ t : Ioc H.reference.kQ T in 𝓝 tT, ∀ z ∈ K,
      a < Q.extension.extended.scalar (Q.cCz (t, z)) := by
    apply hK.eventually_forall_of_forall_eventually
    intro z hz
    have hTa : a < (Q.extension.extended.scalar ∘ Q.cCz) (tT, z) := by
      simpa only [Function.comp_apply, tT, Q.pVU] using ha z hz
    exact Q.pVV.continuousAt.eventually (Ioi_mem_nhds hTa)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨s, hs, hsT⟩ := exists_between
    (max_lt H.reference.ag9 (sub_lt_self T hδ))
  have bcL := (le_max_left H.reference.kQ (T - δ)).trans_lt hs
  refine ⟨s, bcL, hsT, ?_⟩
  intro t ht z hz
  have foz : H.reference.kQ < t := bcL.trans_le ht.1
  have hdist : dist (⟨t, foz, ht.2.le⟩ : Ioc H.reference.kQ T) tT < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
    have := (le_max_right H.reference.kQ (T - δ)).trans_lt hs
    linarith [ht.1]
  have h := hball hdist z hz
  change a < Q.extension.extended.scalar
    (Q.cCz (⟨t, foz, ht.2.le⟩, z)) at h
  rwa [Q.pVW t ⟨foz, ht.2.le⟩ ht.2 z] at h
theorem arM.pVX
    (Q : arM H) (U : Set M) (hU : IsOpen U) (a : ℝ)
    (ha : ∀ z, Q.bek z ∉ U → a < Q.arD z) :
    ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧
      ∀ t ∈ Ico s T, ∀ x : M, x ∉ U → a < H.reference.scalar t x := by
  let g9 : kD.{u} := aXQ
  let K := max (H.r₀⁻¹ ^ 2) a + 1
  have jD : 0 < H.r₀⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr H.cnQ)
  have bS6 : H.r₀⁻¹ ^ 2 ≤ K := by dsimp [K]; linarith [le_max_left (H.r₀⁻¹ ^ 2) a]
  have haK : a < K := by dsimp [K]; linarith [le_max_right (H.r₀⁻¹ ^ 2) a]
  have hK : 0 < K := jD.trans_le bS6
  let δ := 1 / (4 * (H.awW + 1) * K)
  have hδ : 0 < δ := by dsimp [δ]; positivity [H.bGd]
  obtain ⟨b, hb, hbT, hcompact⟩ := H.pRW g9 (2 * K)
  obtain ⟨s, hs, hsT⟩ := exists_between (max_lt hbT (sub_lt_self T hδ))
  have hbs : b < s := (le_max_left b (T - δ)).trans_lt hs
  have bcL : H.reference.kQ < s := hb.trans hbs
  have tO : T - s < δ := by
    have := (le_max_right b (T - δ)).trans_lt hs
    linarith
  let A := {x | H.reference.scalar s x ≤ 2 * K} \ U
  have hA : Qp A := (hcompact s ⟨hbs.le, hsT⟩).1.inter_right hU.isClosed_compl
  have eVP : A ⊆ range Q.bek := by
    rw [Q.eVz]
    exact fun x hx => (hcompact s ⟨hbs.le, hsT⟩).2 hx.1
  have bBP : Qp (Q.bek ⁻¹' A) :=
    Q.gIP.isEmbedding.isInducing.isCompact_preimage' hA eVP
  obtain ⟨r, hr, hrT, htail⟩ := Q.ybv
    (Q.bek ⁻¹' A) bBP a (fun z hz => ha z hz.2)
  refine ⟨max s r, bcL.trans_le (le_max_left s r), max_lt hsT hrT, ?_⟩
  intro t ht x hxU
  apply lt_of_not_ge
  intro nW
  have hst : s ≤ t := (le_max_left s r).trans ht.1
  have hrt : r ≤ t := (le_max_right s r).trans ht.1
  have hcont : Qr (fun z => H.reference.scalar z x) (Icc s t) :=
    (H.iy9 g9 x).mono
      (fun z hz => ⟨bcL.le.trans hz.1, hz.2.trans_lt ht.2⟩)
  have hbound := aho.pRS
    H.bGd.le jD bS6 hcont (nW.trans_lt haK)
    (fun z hz => H.izc x z
      ⟨bcL.trans hz.1, hz.2.trans ht.2⟩)
    ((sub_le_sub_right ht.2.le s).trans_lt tO) s ⟨le_rfl, hst⟩
  have hxA : x ∈ A := ⟨hbound.le, hxU⟩
  obtain ⟨z, hz⟩ := eVP hxA
  have hzA : z ∈ Q.bek ⁻¹' A := by
    simpa only [mem_preimage, hz] using hxA
  have hgt := htail t ⟨hrt, ht.2⟩ z hzA
  rw [hz] at hgt
  exact hgt.not_ge nW
namespace aGO
variable {L : bjx H} {N : btY H}
  {F : kW.{u}} {I : aGo F T}
  (B : aGO H L N I)
include B
theorem l7j : Topology.IsOpenEmbedding B.bhE := by
  let t : Ico H.reference.kQ T := ⟨H.reference.kQ, le_rfl, H.reference.ag9⟩
  let s : Ico I.akS.start T :=
    ⟨H.reference.kQ, B.cvk.le, H.reference.ag9⟩
  have heq : B.bhE = B.aL3 t ∘ I.akS.identify s :=
    funext B.l6Q
  rw [heq]
  exact (B.aL3 t).toHomeomorph.isOpenEmbedding.comp
    (I.akS.identify s).toHomeomorph.isOpenEmbedding
theorem ybw
    (D : Set (F.slice I.akS.start).carrier) (hD : IsOpen D)
    (lP : I.bjz ⊆ D) (a : ℝ) (ha : a < I.rho⁻¹ ^ 2) :
    ∃ s : ℝ, I.akS.start < s ∧ s < T ∧
      ∀ t ∈ Ico s T, ∀ x : (F.slice I.akS.start).carrier,
        x ∉ D → a < (I.akS.flow.connection t).aF x := by
  have yP : ∀ z, N.limit.bek z ∉ B.bhE '' D →
      a < N.limit.arD z := by
    intro z hz
    apply ha.trans
    apply lt_of_not_ge
    intro nW
    have hsource : N.limit.bek z ∈ B.bhE '' I.bjz := by
      rw [B.fUx]
      exact ⟨N.limit.eVz ▸ mem_range_self z, z, rfl, nW⟩
    exact hz (image_mono lP hsource)
  obtain ⟨s, hs, hsT, htail⟩ := N.limit.pVX
    (B.bhE '' D) (B.l7j.isOpenMap D hD) a yP
  refine ⟨s, B.cvk.trans hs, hsT, ?_⟩
  intro t ht x hx
  rw [← B.jXt t ⟨hs.le.trans ht.1, ht.2⟩ x]
  apply htail t ht (B.bhE x)
  rintro ⟨y, hy, heq⟩
  exact hx (B.l7j.injective heq ▸ hy)
theorem ybx (hempty : I.bjz = ∅) (x : M) :
    ∃ a : ℝ, I.rho⁻¹ ^ 2 < a ∧ ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧
      ∀ t ∈ Ico s T, a < H.reference.scalar t x := by
  classical
  by_cases hx : x ∈ H.reference.anV
  · have hx' : x ∈ range N.limit.bek := by
      rwa [N.limit.eVz]
    obtain ⟨z, rfl⟩ := hx'
    obtain ⟨a, ha, haz⟩ := exists_between (B.pVY hempty z)
    exact ⟨a, ha, N.limit.yby z a haz⟩
  · obtain ⟨s, hs, hsT, htail⟩ := H.xZX
      aXQ (I.rho⁻¹ ^ 2 + 1)
    exact ⟨I.rho⁻¹ ^ 2 + 1, by linarith, s, hs, hsT, fun t ht => htail t ht x hx⟩
theorem ybz (hempty : I.bjz = ∅)
    (a : ℝ) (ha : a < I.rho⁻¹ ^ 2) :
    ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧
      ∀ t ∈ Ico s T, ∀ x : M, a < H.reference.scalar t x := by
  simpa using N.limit.pVX ∅ isOpen_empty a
    (fun z _ => ha.trans (B.pVY hempty z))
theorem ybA (hempty : I.bjz = ∅)
    (x : (F.slice I.akS.start).carrier) :
    ∃ a : ℝ, I.rho⁻¹ ^ 2 < a ∧ ∃ s : ℝ, I.akS.start ≤ s ∧ s < T ∧
      ∀ t ∈ Ico s T, a < (I.akS.flow.connection t).aF x := by
  obtain ⟨a, ha, s, hs, hsT, htail⟩ :=
    B.ybx hempty (B.bhE x)
  refine ⟨a, ha, s, (B.cvk.trans hs).le, hsT, ?_⟩
  intro t ht
  rw [← B.jXt t ⟨hs.le.trans ht.1, ht.2⟩ x]
  exact htail t ht
theorem pVZ (hempty : I.bjz = ∅)
    (a : ℝ) (ha : a < I.rho⁻¹ ^ 2) :
    ∃ s : ℝ, I.akS.start ≤ s ∧ s < T ∧
      ∀ t ∈ Ico s T, ∀ x : (F.slice I.akS.start).carrier,
        a < (I.akS.flow.connection t).aF x := by
  obtain ⟨s, hs, hsT, htail⟩ := B.ybz hempty a ha
  refine ⟨s, (B.cvk.trans hs).le, hsT, ?_⟩
  intro t ht x
  rw [← B.jXt t ⟨hs.le.trans ht.1, ht.2⟩ x]
  exact htail t ht (B.bhE x)
end aGO
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.bPT
variable (F : kW.{u}) {a : ℝ} (ha : a ∈ F.vO)
    [IsEmpty (F.slice a).carrier]
theorem amQ (h : ai7 F) : ai7 (flow F ha) := by
  intro t ht
  by_cases hta : t ≤ a
  · have aR4 : t ∈ F.vO :=
      F.aJc.out F.zero_mem ha ⟨ht, hta⟩
    change aUJ (F.connection (min t a)) t
    rw [min_eq_left hta]
    exact h t aR4
  · let : IsEmpty ((flow F ha).slice t).carrier :=
      lJQ F ha (lt_of_not_ge hta).le
    refine ⟨ht, ?_, ?_⟩
    · intro x
      exact isEmptyElim x
    · intro x
      exact isEmptyElim x
theorem canonical (m13 : avd.{u} 3)
    (h : evO F) : evO (flow F ha) := by
  intro t ht x
  let : Nonempty (slice F a t).carrier := ⟨x⟩
  have hta : t < a := pm1 F a
  have aR4 : t ∈ F.vO :=
    F.aJc.out F.zero_mem ha ⟨ht, hta.le⟩
  have hJ : ({t} : Set ℝ) ⊆ F.vO := by
    intro s hs
    have hs' : s = t := mem_singleton_iff.mp hs
    subst s
    exact aR4
  have hold : apl F {t} (F.parameters.r t) := by
    intro s hs cA8
    have hs' : s = t := mem_singleton_iff.mp hs
    subst s
    exact h t cA8
  exact (extension F ha).lJZ m13 hJ hold t (mem_singleton t) ht x
theorem asd (m13 : avd.{u} 3)
    (h : evP F) : evP (flow F ha) := by
  intro t ht x
  let : Nonempty (slice F a t).carrier := ⟨x⟩
  have hta : t < a := pm1 F a
  have aR4 : t ∈ F.vO :=
    F.aJc.out F.zero_mem ha ⟨ht, hta.le⟩
  have hJ : ({t} : Set ℝ) ⊆ F.vO := by
    intro s hs
    have hs' : s = t := mem_singleton_iff.mp hs
    subst s
    exact aR4
  have hold : cBJ F {t} (F.parameters.kappa t) := by
    intro s hs cA8
    have hs' : s = t := mem_singleton_iff.mp hs
    subst s
    exact h t cA8
  exact (extension F ha).lJ0 m13 hJ hold t (mem_singleton t) ht x
end PoincareMT.bPT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT
private theorem gKw : Monotone wO := by
  intro i j hij
  exact div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hij) (by norm_num)
private theorem yr8 {K : agd}
    {p : afC K} {F : kW.{u}} {O : adG F}
    (hstart : wO p.i ≤ O.H) {j : ℕ} (hj : j ≤ p.i)
    {t : ℝ} (ht : t ∈ auk j) (ht0 : 0 ≤ t) :
    t ∈ abg O := by
  have htj : t < wO j := by
    unfold auk at ht
    split at ht
    · rename_i hj
      simpa only [hj] using ht.2
    · exact ht.2
  exact ⟨ht0, (htj.trans_le (gKw hj)).trans_le hstart⟩
theorem apF.yr9
    {K : agd} {p : afC K}
    {F : kW.{u}} {O : adG F}
    (old : apF p F O) (E : aC8 F)
    (O' : adG E.extended)
    (hstart : wO p.i ≤ O.H)
    (m13 : avd.{u} 3)
    (aGd : ayj E.extended)
    (aLl : ai7 E.extended) : apF p E.extended O' := by
  have hold (j : Fin (p.i + 1)) (hj : j.val ≤ p.i) {t : ℝ}
      (ht : t ∈ abg O' ∩ auk j.val) :
      t ∈ abg O ∩ auk j.val :=
    ⟨yr8 hstart hj ht.2 ht.1.1, ht.2⟩
  refine {
    alW := E.alW.trans old.alW
    aZ0 := E.aZ0.trans old.aZ0
    aaX := ?_
    C_eq := ?_
    admissible := aGd
    amQ := fun t _ ht => aLl t ht
    canonical := ?_
    asd := ?_
    eaY := ?_
    dD5 := ?_
    dD6 := ?_
    eaZ := ?_
  }
  · simpa only [E.a1T] using old.aaX
  · simpa only [E.a1T] using old.C_eq
  · intro j hj
    exact E.lJZ m13 (fun _ ht => O.adn (hold j hj ht).1)
      (fun t ht htF => old.canonical j hj t (hold j hj ht) htF)
  · intro j hj
    exact E.lJ0 m13 (fun _ ht => O.adn (hold j hj ht).1)
      (fun t ht htF => old.asd j hj t (hold j hj ht) htF)
  · intro j hj t ht
    simpa only [E.a1T] using old.eaY j hj t (hold j hj ht)
  · intro j hj t ht
    simpa only [E.a1T] using old.dD5 j hj t (hold j hj ht)
  · intro j hj t ht
    simpa only [E.a1T] using old.dD6 j hj t (hold j hj ht)
  · intro j hj t ht
    simpa only [E.a1T] using old.eaZ j hj t (hold j hj ht)
theorem cKg.yr2
    {K : agd} {p : afC K}
    {F : kW.{u}} {O : adG F} {T : ℝ}
    {I : aGo F T} (branch : cKg I)
    (old : apF p F O)
    (O' : adG branch.conclusion.extension.extended)
    (hstart : wO p.i ≤ O.H)
    (m13 : avd.{u} 3) :
    apF p branch.conclusion.extension.extended O' :=
  old.yr9 branch.conclusion.extension O' hstart m13
    branch.conclusion.admissible branch.conclusion.amQ
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set MeasureTheory
namespace PoincareMT.Proofs.wI
theorem yld {A z : ℝ} (hz : z ∈ Icc 0 A) :
    Real.sinh z ≤ Real.cosh A * z := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x (_hx : x ∈ Icc (0 : ℝ) A) =>
      (Real.hasDerivAt_sinh x).hasDerivWithinAt)
    (fun x (hx : x ∈ Ico (0 : ℝ) A) => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos x)]
      exact Real.cosh_strictMonoOn.monotoneOn hx.1 (hz.1.trans hz.2) hx.2.le) z hz
  simpa only [Real.sinh_zero, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg (Real.sinh_nonneg_iff.mpr hz.1)] using h
theorem ylf {A R t : ℝ} (hA : 0 < A) (hR : 0 < R)
    (ht : t ∈ Icc 0 R) :
    RiemannianMetric.aI6 ((A / R) ^ 2) t ≤ Real.cosh A * t := by
  have hQ : 0 < A / R := div_pos hA hR
  have hz : (A / R) * t ∈ Icc (0 : ℝ) A := by
    refine ⟨mul_nonneg hQ.le ht.1, ?_⟩
    calc
      (A / R) * t ≤ (A / R) * R := mul_le_mul_of_nonneg_left ht.2 hQ.le
      _ = A := div_mul_cancel₀ A hR.ne'
  rw [RiemannianMetric.aI6, if_neg (pow_ne_zero 2 hQ.ne'), Real.sqrt_sq hQ.le]
  apply (div_le_iff₀ hQ).mpr
  simpa only [mul_left_comm, mul_assoc, mul_comm] using yld hz
theorem ylg {A R : ℝ} (hA : 0 < A) (hR : 0 < R) :
    RiemannianMetric.akE 3 ((A / R) ^ 2) R ≤
      Real.cosh A ^ 2 * RiemannianMetric.axf 3 * R ^ 3 := by
  have aDT : ∀ t ∈ Icc (0 : ℝ) R,
      RiemannianMetric.aI6 ((A / R) ^ 2) t ^ 2 ≤ Real.cosh A ^ 2 * t ^ 2 := by
    intro t ht
    simpa only [mul_pow] using pow_le_pow_left₀
      (RiemannianMetric.d2E (sq_nonneg _) ht.1)
      (ylf hA hR ht) 2
  have bED := intervalIntegral.integral_mono_on hR.le
    (RiemannianMetric.d2D 3 ((A / R) ^ 2) 0 R)
    ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 R) aDT
  calc
    RiemannianMetric.akE 3 ((A / R) ^ 2) R ≤
        3 * RiemannianMetric.axf 3 *
          ∫ t in (0 : ℝ)..R, Real.cosh A ^ 2 * t ^ 2 :=
      mul_le_mul_of_nonneg_left bED
        (mul_nonneg (by norm_num) (RiemannianMetric.cF1 3))
    _ = _ := by rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
theorem pZw {A R s k : ℝ}
    (hA : 0 < A) (hR : 0 < R) (hs : 0 < s) (hk : 0 < k) :
    (Real.cosh A)⁻¹ ^ 2 * k * s ^ 3 ≤
      RiemannianMetric.cza 3 ((A / R) ^ 2) R (k * R ^ 3) s := by
  have hw := RiemannianMetric.bzK 3
  have hc := Real.cosh_pos A
  have hden := RiemannianMetric.bl1 (by norm_num : 1 ≤ 3)
    (sq_nonneg (A / R)) hR
  have hnum := RiemannianMetric.oON
    (by norm_num : 1 ≤ 3) (sq_nonneg (A / R)) hs.le
  calc
    (Real.cosh A)⁻¹ ^ 2 * k * s ^ 3 =
        (RiemannianMetric.axf 3 * s ^ 3 /
          (Real.cosh A ^ 2 * RiemannianMetric.axf 3 * R ^ 3)) *
            (k * R ^ 3) := by
      field_simp [hw.ne', hc.ne', hR.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div₀ (RiemannianMetric.bl1 (by norm_num : 1 ≤ 3)
        (sq_nonneg (A / R)) hs).le hnum hden
        (ylg hA hR)) (by positivity)
end PoincareMT.Proofs.wI
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.Proofs.wI
noncomputable def ixM : ℝ := cCp / 256
theorem pM3 : 0 < ixM :=
  div_pos ivD (by norm_num)
theorem ylh (q : aZ) (a : ℝ) :
    MeasurableSet (iA8 q a) := by
  have hball : MeasurableSet (b6X.ball q a) := by
    change MeasurableSet {y : aZ |
      b6X.edist q y < ENNReal.ofReal a}
    simp_rw [b6X, beT,
      Poincare.Geometry.Riemannian.akh.cGd
        (by norm_num : 1 ≤ (2 : ℕ))]
    apply IsOpen.measurableSet
    apply isOpen_lt _ continuous_const
    exact (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
      (ENNReal.continuous_ofReal.comp (by fun_prop))
  exact hball.prod measurableSet_Ioo
theorem yli (q : aZ) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) :
    ENNReal.ofReal (cCp * a ^ 2 * (2 * a)) ≤
      cBw (iA8 q a) := by
  rw [iA8, ior, Measure.prod_prod,
    Real.volume_Ioo, sub_neg_eq_add]
  rw [ENNReal.ofReal_mul (mul_nonneg ivD.le (sq_nonneg a))]
  simpa only [two_mul] using
    mul_le_mul' (pGX q ha ha1) (le_refl (ENNReal.ofReal (2 * a)))
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qf M] [Qi M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M} (N : d9 g)
theorem ylj (q : aZ)
    (hq : N.cO (q, 0) = N.center) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) :
    ENNReal.ofReal (N.scale ^ 3 * cCp * a ^ 3 / 4) ≤
      g.e6 (g.ball N.center (4 * N.scale * a)) := by
  have cmb := N.iO
  have hroot : 1 / 2 ≤ Real.sqrt (1 - N.epsilon) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 - N.epsilon by linarith [N.aiJ]),
      Real.sqrt_nonneg (1 - N.epsilon), N.aiJ]
  have xg : ENNReal.ofReal (N.scale / 2) ^ 3 ≤
      ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon)) ^ 3 := by
    gcongr
    nlinarith
  have amm := N.ion (ylh q a)
    (lW8 N q ha1)
  have h := (mul_le_mul' xg (yli q ha ha1)).trans
    (amm.1.trans (measure_mono (ykv N q hq ha ha1)))
  rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ N.scale / 2),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (N.scale / 2) ^ 3)] at h
  have heq : N.scale ^ 3 * cCp * a ^ 3 / 4 =
      (N.scale / 2) ^ 3 * (cCp * a ^ 2 * (2 * a)) := by ring
  rw [heq]
  exact h
theorem l1g {s : ℝ} (hs : 0 < s)
    (jg : s ≤ 3 * N.scale) :
    ENNReal.ofReal (ixM * s ^ 3) ≤
      g.e6 (g.ball N.center s) := by
  have cmb := N.iO
  obtain ⟨⟨q, z⟩, ⟨_, hz⟩, hq⟩ := N.amF ▸ N.aay
  have hz0 : z = 0 := hz
  subst z
  let a := s / (4 * N.scale)
  have ha : 0 < a := div_pos hs (mul_pos (by norm_num) N.iO)
  have ha1 : a ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * N.scale)).mpr
    linarith [N.iO]
  have heq : 4 * N.scale * a = s := by dsimp [a]; field_simp [cmb.ne']
  have h := ylj N q hq ha ha1
  rw [heq] at h
  convert h using 1
  congr 1
  unfold ixM
  dsimp [a]
  field_simp [cmb.ne']
  ring
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
namespace PoincareMT.M36
export PoincareMT.adY (jR5 eu2)
end PoincareMT.M36
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.wI
theorem pZx {r : ℝ} (hr : 0 < r) (azm : r ≤ 1 / 200) :
    Real.exp 4 ≤ 4 * r⁻¹ ^ 2 := by
  have hexp : Real.exp 4 < 81 := by
    have hpow := pow_lt_pow_left₀ (Real.exp_one_lt_three) (Real.exp_pos 1).le
      (by norm_num : (4 : ℕ) ≠ 0)
    have heq : Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by
      calc
        Real.exp 4 = Real.exp ((4 : ℝ) * 1) := by norm_num
        _ = _ := Real.exp_nat_mul 1 4
    rw [heq]
    norm_num at hpow ⊢
    exact hpow
  have hinv : (200 : ℝ) ≤ r⁻¹ := by
    have h := one_div_le_one_div_of_le hr azm
    norm_num at h
    exact h
  nlinarith [sq_nonneg (r⁻¹ - 200)]
theorem ixw (P : aBn.{u})
    {F : kW.{u}} {t r : ℝ}
    (ab5 : aUJ (F.connection t) t)
    (hr : 0 < r) (azm : r ≤ 1 / 200)
    (x : (F.slice t).carrier)
    (hscalar : (F.connection t).aF x ≤ 4 * r⁻¹ ^ 2) :
    (F.connection t).iQ x ≤ 52 * r⁻¹ ^ 2 := by
  have h := gHb P ab5 (Set.mem_univ x)
  have hmax : max ((F.connection t).aF x) (Real.exp 4) ≤ 4 * r⁻¹ ^ 2 :=
    max_le hscalar (pZx hr azm)
  nlinarith
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.Proofs.wI
theorem bro (j : ℕ) : 1 / 32 ≤ wO j := by
  exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    (by norm_num)
theorem l9L (j : ℕ) :
    wO (j + 1) = 2 * wO j := by
  unfold wO
  rw [pow_succ]
  ring
theorem gIl {K : agd}
    (p : afC K) :
    wO p.i = 2 * wO (p.i - 1) := by
  have hi : p.i - 1 + 1 = p.i := Nat.sub_add_cancel p.i_pos
  simpa only [hi] using l9L (p.i - 1)
theorem gIk {K : agd}
    (p : afC K) {T : ℝ}
    (bT7 : wO p.i ≤ T)
    (bo9 : T ≤ wO (p.i + 1)) :
    1 / 32 ≤ T - wO (p.i - 1) ∧
      2 * wO (p.i - 1) ≤ T ∧
      T ≤ 4 * wO (p.i - 1) := by
  rw [gIl p] at bT7
  rw [l9L, gIl p] at bo9
  refine ⟨?_, bT7, ?_⟩ <;> linarith [bro (p.i - 1)]
theorem pL1 {K : agd}
    (p : afC K) {T tau : ℝ}
    (bT7 : wO p.i ≤ T)
    (bo9 : T ≤ wO (p.i + 1))
    (kB : tau ∈ Icc (3 * (T - wO (p.i - 1)) / 4)
      (7 * (T - wO (p.i - 1)) / 8)) :
    tau ∈ Icc (max (p.setup.epsilon ^ 2) (T - wO p.i))
      (T - wO (p.i - 1) - p.setup.epsilon ^ 2) ∧
      T - tau < wO p.i := by
  obtain ⟨_, htwo, aCV⟩ := gIk p bT7 bo9
  have ko := yl3
    (bro (p.i - 1)) htwo aCV p.setup.epsilon_pos.le
    (p.setup.a3g.trans (min_le_left _ _)) kB
  rw [← gIl p] at ko
  refine ⟨ko, ?_⟩
  rw [gIl p]
  linarith [kB.1, bro (p.i - 1)]
theorem pMk {K : agd}
    (p : afC K) {T tau : ℝ}
    (kB : tau ≤ T - wO (p.i - 1) - p.setup.epsilon ^ 2)
    (aeP : T - tau < wO p.i) :
    Icc (T - tau - p.setup.epsilon ^ 2) (T - tau) ⊆ auk p.i := by
  rw [auk, if_neg (Nat.ne_of_gt p.i_pos)]
  intro t ht
  exact ⟨by linarith [ht.1], ht.2.trans_lt aeP⟩
theorem ccb.ymJ (P : aBn.{u})
    {K : agd} (p : afC K)
    {F : kW.{u}} {O : adG F}
    (old : apF p F O)
    {D : bcN F O} (H : ccb D)
    (bT7 : wO p.i ≤ D.time)
    (bo9 : D.time ≤ wO (p.i + 1))
    (bnb : blj H.e9.geometry.toacL
      D.time (wO (p.i - 1))
      ((H.e9.geometry.ag2 D.time).identification H.center).val)
    (M : dUS H.e9.geometry.toacL
      D.time (wO (p.i - 1))
      ((H.e9.geometry.ag2 D.time).identification H.center).val
      bnb) :
    ∃ endpoint : H.e9.geometry.toacL.Point,
      ∃ path : zH H.e9.geometry.toacL D.time 0
        (D.time - wO (p.i - 1))
        ((H.e9.geometry.ag2 D.time).identification H.center).val
        endpoint,
        ajV path ∧
        ag5 H.e9.geometry.toacL path ≤
          3 * Real.sqrt (D.time - wO (p.i - 1)) ∧
        ∃ tau : ℝ,
          tau ∈ Icc (max (p.setup.epsilon ^ 2) (D.time - wO p.i))
            (D.time - wO (p.i - 1) - p.setup.epsilon ^ 2) ∧
          D.time - tau < wO p.i ∧
          afA H.e9.geometry.toacL.wC
            (path.curve tau) < (p.r (Fin.last p.i))⁻¹ ^ 2 := by
  obtain ⟨hS, _, _⟩ := gIk p bT7 bo9
  have hstart : wO (p.i - 1) < D.time := by linarith
  obtain ⟨endpoint, path, hmin, afT, _⟩ := M.pLY hstart
  have ecF : D.time - wO (p.i - 1) ≤ D.time := by
    linarith [bro (p.i - 1)]
  have ko :
      Icc (D.time - (D.time - wO (p.i - 1))) D.time ⊆
        H.e9.history.generalized.interval := by
    rw [H.e9.history.aPg]
    intro t ht
    change 0 ≤ t ∧ t ≤ D.time
    refine ⟨?_, ht.2⟩
    linarith [ht.1, bro (p.i - 1)]
  have hscalar := l9w P old H.e9 path
    D.agF ecF ko
  obtain ⟨tau, kB, nW⟩ := pLZ path (sq_nonneg _)
    (pL0 p hS) hscalar afT
  obtain ⟨l0y, ymK⟩ := pL1 p bT7 bo9 kB
  exact ⟨endpoint, path, hmin, afT, tau, l0y, ymK, nW⟩
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped intervalIntegral
namespace PoincareMT.Proofs.wI
theorem ylY {tau d H C : ℝ} {density : ℝ → ℝ}
    (kB : 0 ≤ tau) (hd : 0 ≤ d) (hH : tau + d ≤ H) (hC : 0 ≤ C)
    (hint : Qn density volume (Real.sqrt tau) (Real.sqrt (tau + d)))
    (hbound : ∀ s ∈ Ioo (Real.sqrt tau) (Real.sqrt (tau + d)),
      density s ≤ 2 * s ^ 2 * C) :
    (∫ s in Real.sqrt tau..Real.sqrt (tau + d), density s) ≤ Real.sqrt H * d * C := by
  have hab : Real.sqrt tau ≤ Real.sqrt (tau + d) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right hd)
  have hlin : Qn (fun s : ℝ => 2 * s * (Real.sqrt H * C)) volume
      (Real.sqrt tau) (Real.sqrt (tau + d)) :=
    ((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable _ _
  have hpoint (s : ℝ) (hs : s ∈ Ioo (Real.sqrt tau) (Real.sqrt (tau + d))) :
      density s ≤ 2 * s * (Real.sqrt H * C) := by
    have hs0 : 0 ≤ s := (Real.sqrt_nonneg tau).trans hs.1.le
    have hsH : s ≤ Real.sqrt H := hs.2.le.trans (Real.sqrt_le_sqrt hH)
    have hmul := mul_le_mul_of_nonneg_left hsH (by positivity : 0 ≤ 2 * s * C)
    nlinarith [hbound s hs]
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hab hint hlin hpoint
  have heq : (∫ s in Real.sqrt tau..Real.sqrt (tau + d),
      2 * s * (Real.sqrt H * C)) = Real.sqrt H * d * C := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_id,
      Real.sq_sqrt (add_nonneg kB hd), Real.sq_sqrt kB]
    ring
  exact h.trans_eq heq
theorem yl0 {B r : ℝ} (hB : 1 ≤ B) (hr : 0 < r) :
    a60 B r *
      (4 * r⁻¹ ^ 2 + 8 * bJB B r ^ 2 / a60 B r ^ 2) ≤
        (129 / 512 : ℝ) := by
  have hd := fYp hB hr
  have hs := ymx hB hr
  have hk : 8 * bJB B r ^ 2 / a60 B r ≤ 1 / 4 := by
    apply (div_le_iff₀ hd).mpr
    linarith [pZO hB hr]
  have heq : a60 B r *
      (4 * r⁻¹ ^ 2 + 8 * bJB B r ^ 2 / a60 B r ^ 2) =
        4 * r⁻¹ ^ 2 * a60 B r +
          8 * bJB B r ^ 2 / a60 B r := by
    field_simp [hd.ne']
  rw [heq]
  linarith
end PoincareMT.Proofs.wI
end
section
open Set Filter
open scoped Manifold ContDiff Topology
open PoincareMT.adY
namespace PoincareMT.M45
open M36
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
variable {M : Type*} [Qc M] [Qd E M]
  [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem p04 (N : d9 g) (q : aZ) (s : ℝ)
    {y : M} (hy : y ∈ N.carrier) :
    cTk N q s y ∈ aL0 N s := by
  have h := (N.aa3 y hy).2
  simpa only [cTk, aL0, mem_ofPred_eq,
    ahr, ContinuousLinearMap.coe_comp,
    ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_snd',
    sub_add_cancel] using h
theorem maE (N : d9 g) (q : aZ) (s : ℝ)
    {y : M} (hy : y ∈ N.carrier)
    (lC : (N.dD y).1 ∈ (chartAt E2 q).source) :
    aku N q s (cTk N q s y) = y := by
  unfold aku aw9 cTk
  simp only [Function.comp_apply, aDs, ahr,
    ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', sub_add_cancel]
  rw [(chartAt E2 q).left_inv lC]
  exact bk7 N hy
theorem yqI (N : d9 g) {y : M}
    (hy : y ∈ N.carrier) :
    aku N (N.dD y).1 (N.dD y).2 ∘
        cTk N (N.dD y).1 (N.dD y).2
      =ᶠ[𝓝 y] id := by
  have hN := (dEf N hy).continuousAt
  have hc : ∀ᶠ z in 𝓝 y, (N.dD z).1 ∈
      (chartAt E2 (N.dD y).1).source :=
    hN.fst.preimage_mem_nhds ((chartAt E2 (N.dD y).1).open_source.mem_nhds
      (mem_chart_source E2 (N.dD y).1))
  filter_upwards [N.rO.mem_nhds hy, hc] with z hz hzc
  exact maE N _ _ hz hzc
theorem yqJ (N : d9 g) {y : M}
    (hy : y ∈ N.carrier) :
    aku N (N.dD y).1 (N.dD y).2 0 = y := by
  rw [cJg]
  exact bk7 N hy
theorem yqK (N : d9 g) {y : M}
    (hy : y ∈ N.carrier) :
    let K := cTk N (N.dD y).1 (N.dD y).2
    K y = 0 ∧ ContMDiffAt (𝓡 3) (𝓡 3) ∞ K y ∧
      (mfderiv (𝓡 3) (𝓡 3) K y).IsInvertible := by
  let q := (N.dD y).1
  let s := (N.dD y).2
  let K := cTk N q s
  let L := aku N q s
  have hs : 0 ∈ aL0 N s :=
    bmU N (N.aa3 y hy).2
  have hL : L 0 = y := yqJ N hy
  have hK : K y = 0 := by
    rw [← hL]
    exact fmM N q s hs
  have hKs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ K y := by
    rw [← hL]
    exact fWQ N q s hs
  have hLs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ L (K y) := by
    rw [hK]
    exact a9g N q s hs
  have hi := fUF
    (hKs.mdifferentiableAt (by simp)) (hLs.mdifferentiableAt (by simp))
    (yqI N hy)
  let D : E →L[ℝ] E := mfderiv (𝓡 3) (𝓡 3) K y
  have hb : Function.Bijective D := ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) rfl).mp hi⟩
  exact ⟨hK, hKs, ⟨ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2), rfl⟩⟩
end PoincareMT.M45
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.a1Y
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {epsilon beta : ℝ} (I : a1Y.{u} epsilon beta)
set_option backward.isDefEq.respectTransparency false in
theorem maF (x : I.eU8.carrier)
    (hx : x ∈ I.aG7.carrier) :
    (mfderiv (𝓡 3) (𝓡 3) I.identify x).IsInvertible := by
  have hb := (I.aWE.metric (-I.aBI)).aXJ
    (I.cu9.metric (-I.aBI)) x (I.exb x hx)
  let D : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) I.identify x
  exact ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hb.1)
    (LinearMap.range_eq_top.mpr hb.2), rfl⟩
theorem p05 :
    I.aNh.b9.connection.aF I.aNh.b9.center =
      (I.aWE.connection (-I.aBI)).aF I.center := by
  have h := rH.iqG
    (I.aWE.connection (-I.aBI))
    (I.cu9.connection (-I.aBI))
    I.aG7.rO I.dE6 (I.maF)
    (fun x hx v w => (I.exb x hx v w).symm) I.aG7.aCc
  simpa only [I.pJj, I.aNh.a9U] using h.1
theorem jYY :
    I.aNh.b9.scale ^ 2 =
      ((I.aWE.connection (-I.aBI)).aF I.center)⁻¹ := by
  rw [I.aNh.b9.aye,
    ← Real.rpow_mul_natCast I.aNh.b9.aiy.le (-1 / 2) 2]
  norm_num only [show (-1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  rw [I.p05]
end PoincareMT.a1Y
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.M45
open aaI
theorem yqL {n : ℕ} {a T b : ℝ}
    (hTb : T < b) {U : Set (Qa ℝ (Fin n))}
    (hU : IsOpen U) {f g : ℝ × Qa ℝ (Fin n) → aaT n}
    (hf : Qt ℝ ∞ f (Ioc a T ×ˢ U))
    (hg : Qt ℝ ∞ g (Icc T b ×ˢ U))
    (hjoin : ∀ x ∈ U, f (T, x) = g (T, x))
    (hfinv : ∀ p ∈ Ioc a T ×ˢ U, (f p).IsInvertible)
    (hginv : ∀ p ∈ Icc T b ×ˢ U, (g p).IsInvertible)
    (hfeq : ∀ t ∈ Ioo a T, ∀ x ∈ U,
      Qq (fun s => f (s, x))
        (a5C n (aax (fun y => f (t, y)) x)) t)
    (hgeq : ∀ t ∈ Ioo T b, ∀ x ∈ U,
      Qq (fun s => g (s, x))
        (a5C n (aax (fun y => g (t, y)) x)) t) :
    Qt ℝ ∞ (fun p => if p.1 < T then f p else g p) (Ioo a b ×ˢ U) := by
  let B : ℝ × Qa ℝ (Fin n) → aaT n :=
    fun p => if p.1 < T then f p else g p
  have hsmooth : Qt ℝ ∞ B ((Ioo a b \ {T}) ×ˢ U) := by
    intro p hp
    have hne : p.1 ≠ T := by simpa only [mem_singleton_iff] using hp.1.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := (hf.mono (prod_mono Ioo_subset_Ioc_self Subset.rfl)).contDiffAt
        ((isOpen_Ioo.prod hU).mem_nhds ⟨⟨hp.1.1.1, hlt⟩, hp.2⟩)
      have heq : B =ᶠ[𝓝 p] f := by
        filter_upwards [(continuous_fst.isOpen_preimage _ isOpen_Iio).mem_nhds hlt] with q hq
        exact if_pos hq
      exact (h.congr_of_eventuallyEq heq).contDiffWithinAt
    · have h := (hg.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)).contDiffAt
        ((isOpen_Ioo.prod hU).mem_nhds ⟨⟨hgt, hp.1.1.2⟩, hp.2⟩)
      have heq : B =ᶠ[𝓝 p] g := by
        filter_upwards [(continuous_fst.isOpen_preimage _ isOpen_Ioi).mem_nhds hgt] with q hq
        exact if_neg (not_lt_of_gt hq)
      exact (h.congr_of_eventuallyEq heq).contDiffWithinAt
  have oD (t : ℝ) (ht : t ∈ Ioo a b) : Qt ℝ ∞ (fun x => B (t, x)) U := by
    by_cases h : t < T
    · simpa only [B, if_pos h, Function.comp_def, id_eq] using hf.comp
        (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨⟨ht.1, h.le⟩, hx⟩)
    · simpa only [B, if_neg h, Function.comp_def, id_eq] using hg.comp
        (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨⟨le_of_not_gt h, ht.2.le⟩, hx⟩)
  have qO (m : ℕ) : Qr
      (fun p => iteratedFDeriv ℝ m (fun x => B (p.1, x)) p.2) (Ioo a b ×ˢ U) :=
    (yqM hTb hU hf hg hjoin m).mono (prod_mono Ioo_subset_Ioc_self Subset.rfl)
  have hinv (p : ℝ × Qa ℝ (Fin n)) (hp : p ∈ Ioo a b ×ˢ U) :
      (B p).IsInvertible := by
    by_cases h : p.1 < T
    · simpa only [B, if_pos h] using hfinv p ⟨⟨hp.1.1, h.le⟩, hp.2⟩
    · simpa only [B, if_neg h] using hginv p ⟨⟨le_of_not_gt h, hp.1.2.le⟩, hp.2⟩
  apply rH.pqZ isOpen_Ioo hU (finite_singleton T)
    hsmooth oD qO hinv
  intro t ht hnot x hx
  have hne : t ≠ T := by simpa only [mem_singleton_iff] using hnot
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have heq : (fun s => B (s, x)) =ᶠ[𝓝 t] (fun s => f (s, x)) := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact if_pos hs
    simpa only [B, if_pos hlt] using
      (hfeq t ⟨ht.1, hlt⟩ x hx).congr_of_eventuallyEq heq
  · have heq : (fun s => B (s, x)) =ᶠ[𝓝 t] (fun s => g (s, x)) := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact if_neg (not_lt_of_gt hs)
    simpa only [B, if_neg (not_lt_of_gt hgt)] using
      (hgeq t ⟨hgt, ht.2⟩ x hx).congr_of_eventuallyEq heq
end PoincareMT.M45
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle Topology
open PoincareMT.adY
namespace PoincareMT.M45
open M36
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "IC" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem iBv
    {M : Type*} [Qc M]
    [Qd E M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (f : e8 → M)
    (q : aZ) (s : ℝ) (p : E)
    (hf : ContMDiffAt IC (𝓡 3) ∞ f (aw9 q s p)) :
    g.c7 (f ∘ aw9 q s) p =
      amj (oP g f) q s p := by
  apply cg4
  intro i j
  rw [amj, bMn]
  have jU : aqK p + (0, s) =
      (aDs p, ahr p + s) := by
    apply Prod.ext
    · exact add_zero _
    · rfl
  rw [jU]
  have hd := mfderiv_comp p (hf.mdifferentiableAt (by simp))
    ((dcx q s p).mdifferentiableAt (by simp))
  have hP (k : Fin 3) : aDs (EuclideanSpace.basisFun (Fin 3) ℝ k) =
      (oK k).1 :=
    congrArg Prod.fst (b1T k)
  change g.inner _
      (mfderiv (𝓡 3) (𝓡 3) (f ∘ aw9 q s) p
        (EuclideanSpace.basisFun (Fin 3) ℝ i))
      (mfderiv (𝓡 3) (𝓡 3) (f ∘ aw9 q s) p
        (EuclideanSpace.basisFun (Fin 3) ℝ j)) = _
  rw [hd]
  change g.inner (f (aw9 q s p))
      (mfderiv IC (𝓡 3) f (aw9 q s p)
        (mfderiv (𝓡 3) IC (aw9 q s) p
          (EuclideanSpace.basisFun (Fin 3) ℝ i)))
      (mfderiv IC (𝓡 3) f (aw9 q s p)
        (mfderiv (𝓡 3) IC (aw9 q s) p
          (EuclideanSpace.basisFun (Fin 3) ℝ j))) = _
  rw [cJh, cJh]
  simp only [vh, oP,
    bXy, hP]
  rfl
theorem yqU (B : abl)
    (q : aZ) (p : n6) (i j : Fin 3) :
    amj B q 0 (aqK.symm p)
        (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      vh B (chartAt (Qa ℝ (Fin 2)) q) p i j := by
  rw [amj, bMn]
  simp only [ContinuousLinearEquiv.apply_symm_apply, Prod.mk_zero_zero, add_zero]
end PoincareMT.M45
end
section
set_option maxSynthPendingDepth 16
open Set
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.M45
open PoincareMT.rH PoincareMT.aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance afmv :
    Qk (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afmw :
    Qu ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afmx :
    Qk (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afmy :
    Qu ℝ (afh 3) := Prod.normedSpace
noncomputable local instance afmz :
    Qk (Fin 3 → afh 3) := Pi.normedAddCommGroup
noncomputable local instance afmA :
    Qu ℝ (Fin 3 → afh 3) := Pi.normedSpace
noncomputable local instance afmB :
    Qk (byL 3) := Prod.normedAddCommGroup
noncomputable local instance afmC :
    Qu ℝ (byL 3) := Prod.normedSpace
theorem ype {J : byL 3}
    (hJ : J.1.1.IsInvertible) (i : Fin 3) :
    Qz (fun K : byL 3 => fUI K i) J := by
  have hD := ((ctD hJ).fderiv_right
    (m := ∞) (by simp)).continuousAt
  exact (hD.comp continuousAt_fst).clm_apply
    ((continuous_apply i).continuousAt.comp continuousAt_snd.fst)
theorem ypf (L : E →L[ℝ] ℝ) (v : E) :
    |L v| ≤ (∑ i, |L (EuclideanSpace.basisFun (Fin 3) ℝ i)|) * ‖v‖ := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have heq : L v = ∑ i, inner ℝ (b i) v * L (b i) := by
    calc
      L v = L (∑ i, inner ℝ (b i) v • b i) := congrArg L (b.sum_repr' v).symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  rw [heq, Finset.sum_mul]
  calc
    _ ≤ ∑ i, |inner ℝ (b i) v * L (b i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |L (b i)| * ‖v‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa only [Real.norm_eq_abs, b.norm_eq_one, one_mul] using
        norm_inner_le_norm (𝕜 := ℝ) (b i) v
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem ypg (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : RiemannianMetric 3 E) (D : aO g) (x : E),
      ‖a6Y g.jd x‖ ≤ B →
      (∀ v : E, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ g.inner x v v) →
      ∀ v : E, g.inner x v v = 1 → |fderiv ℝ D.aF x v| ≤ C := by
  let : FiniteDimensional ℝ (aaT 3) := by infer_instance
  let : FiniteDimensional ℝ (E →L[ℝ] aaT 3) := by infer_instance
  let : FiniteDimensional ℝ (E →L[ℝ] E →L[ℝ] aaT 3) := by infer_instance
  let : FiniteDimensional ℝ (afh 3) := by infer_instance
  let : FiniteDimensional ℝ (Fin 3 → afh 3) := by infer_instance
  let : FiniteDimensional ℝ (Fin 3 → Fin 3 → afh 3) := by infer_instance
  let : FiniteDimensional ℝ (byL 3) := by infer_instance
  let : ProperSpace (byL 3) :=
    FiniteDimensional.proper ℝ (byL 3)
  let K : Set (byL 3) :=
    {J | ‖J‖ ≤ B ∧ ∀ v : E, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ J.1.1 v v}
  have hK : Qp K := by
    apply Metric.isCompact_iff_isClosed_bounded.mpr
    constructor
    · apply (isClosed_le continuous_norm continuous_const).inter
      change IsClosed {J : byL 3 |
        ∀ v : E, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ J.1.1 v v}
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro v
      exact isClosed_le continuous_const
        ((continuous_fst.fst.clm_apply continuous_const).clm_apply continuous_const)
    · exact isBounded_iff_forall_norm_le.mpr ⟨B, fun _ hJ => hJ.1⟩
  let f (J : byL 3) : ℝ := ∑ i, |fUI J i|
  have hf : Qr f K := by
    intro J hJ
    have hi := aF4.bu6
      (show (0 : ℝ) < 1 / 2 by norm_num) hJ.2
    have hcont : Qz f J := tendsto_finsetSum _ fun i _ =>
      (ype hi i).abs
    exact hcont.continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  refine ⟨2 * max C 1, mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one
    (le_max_right _ _)), ?_⟩
  intro g D x qO hell v hv
  have aB7 : ‖v‖ ≤ 2 := by
    have h := hell v
    rw [hv] at h
    nlinarith [norm_nonneg v]
  have hsum : (∑ i, |fderiv ℝ D.aF x
      (EuclideanSpace.basisFun (Fin 3) ℝ i)|) ≤ max C 1 := by
    have h := hC _ ⟨qO, hell⟩
    have hnonneg : 0 ≤ f (a6Y g.jd x) :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg] at h
    dsimp only [f] at h
    simp_rw [ppG D] at h
    exact h.trans (le_max_left _ _)
  calc
    _ ≤ (∑ i, |fderiv ℝ D.aF x
        (EuclideanSpace.basisFun (Fin 3) ℝ i)|) * ‖v‖ :=
      ypf _ _
    _ ≤ max C 1 * 2 := mul_le_mul hsum aB7 (norm_nonneg _)
      (le_trans zero_le_one (le_max_right _ _))
    _ = _ := mul_comm _ _
theorem p0i (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : RiemannianMetric 3 E) (D : aO g) (x : E),
      (∀ j ≤ 4, ‖iteratedFDeriv ℝ j g.jd x‖ ≤ B) →
      (∀ v : E, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ g.inner x v v) →
      ∀ v : E, g.inner x v v = 1 → |fderiv ℝ D.aF x v| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := ypg B
  refine ⟨C, hC, ?_⟩
  intro g D x qO hell
  exact hbound g D x
    (lLw (g.afL x) qO) hell
end PoincareMT.M45
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology
universe u
open PoincareMT.adY
namespace PoincareMT.M45
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem iBr (N : d9 g) {a b : ℝ}
    (ha : -N.epsilon⁻¹ ≤ a) (hb : b ≤ N.epsilon⁻¹) :
    N.region a b = N.cO '' (univ ×ˢ Ioo a b) := by
  ext x
  constructor
  · intro hx
    exact ⟨N.dD x, ⟨mem_univ _, hx.2⟩, M36.bk7 N hx.1⟩
  · rintro ⟨z, hz, rfl⟩
    have hdom : z ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
      ⟨hz.1, ha.trans_lt hz.2.1, hz.2.2.trans_le hb⟩
    refine ⟨M36.b6y N z hdom, ?_⟩
    simpa only [M36.bPV N z hdom, mem_Ioo] using hz.2
theorem jYU (N : d9 g) {a b : ℝ}
    (ha : -N.epsilon⁻¹ ≤ a) (hab : a < b) (hb : b ≤ N.epsilon⁻¹) :
    IsConnected (N.region a b) := by
  let : Qh aZ := Subtype.connectedSpace
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
      (0 : Qa ℝ (Fin 3)) zero_le_one)
  have hdom : (univ ×ˢ Ioo a b : Set amy) ⊆
      univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    fun _ hz => ⟨hz.1, ha.trans_lt hz.2.1, hz.2.2.trans_le hb⟩
  rw [iBr N ha hb]
  exact (isConnected_univ.prod (isConnected_Ioo hab)).image _
    (N.acz.continuousOn.mono hdom)
theorem p0x (N : d9 g) {a b : ℝ}
    (ha : -N.epsilon⁻¹ ≤ a) (hab : a < b) (hb : b ≤ N.epsilon⁻¹)
    (ha0 : a ≤ 0) (hb0 : 0 ≤ b) :
    N.lK ⊆ closure (N.region a b) := by
  intro x hx
  rw [N.amF] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  have hpos := inv_pos.mpr N.epsilon_pos
  have hdom : z ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    refine ⟨hz.1, ?_⟩
    rw [show z.2 = 0 from hz.2]
    exact ⟨neg_lt_zero.mpr hpos, hpos⟩
  rw [iBr N ha hb]
  apply (M36.cSZ N hdom).continuousAt.continuousWithinAt.mem_closure_image
  rw [closure_prod_eq, closure_univ, closure_Ioo hab.ne]
  exact ⟨mem_univ _, (show z.2 = 0 from hz.2).symm ▸ ⟨ha0, hb0⟩⟩
theorem ypS (N : d9 g) :
    N.carrier ⊆ N.region (-N.epsilon⁻¹) 0 ∪ N.lK ∪
      N.region 0 N.epsilon⁻¹ := by
  intro x hx
  have hb := (N.aa3 x hx).2
  rcases lt_trichotomy (N.dD x).2 0 with h | h | h
  · exact Or.inl (Or.inl ⟨hx, hb.1, h⟩)
  · exact Or.inl (Or.inr ((M36.b2a N).mpr ⟨hx, h⟩))
  · exact Or.inr ⟨hx, h, hb.2⟩
theorem ypT (N : d9 g) :
    Disjoint (N.region (-N.epsilon⁻¹) 0) N.lK ∧
      Disjoint (N.region 0 N.epsilon⁻¹) N.lK := by
  constructor <;> apply Set.disjoint_left.mpr
  · intro x hx hxB
    have hzero := ((M36.b2a N).mp hxB).2
    exact (ne_of_lt hx.2.2) hzero
  · intro x hx hxB
    have hzero := ((M36.b2a N).mp hxB).2
    exact (ne_of_gt hx.2.1) hzero
theorem p0y [Qs M]
    (N : d9 g) {K : Set M} (hK : IsClosed K)
    (hinterior : (interior K).Nonempty) (kZ : K ≠ univ)
    (hB : frontier K = N.lK) :
    (N.region (-N.epsilon⁻¹) 0 ⊆ interior K ∧ N.region 0 N.epsilon⁻¹ ⊆ Kᶜ) ∨
      (N.region (-N.epsilon⁻¹) 0 ⊆ Kᶜ ∧ N.region 0 N.epsilon⁻¹ ⊆ interior K) := by
  have hpos := inv_pos.mpr N.epsilon_pos
  have chy := ypT N
  apply Poincare.Topology.ypU hK N.rO
    hinterior kZ
  · simpa only [hB] using N.abQ
  · simpa only [hB] using ypS N
  · exact (jYU N le_rfl (neg_lt_zero.mpr hpos) hpos.le).isPreconnected
  · exact (jYU N (neg_nonpos.mpr hpos.le) hpos le_rfl).isPreconnected
  · simpa only [hB] using chy.1
  · simpa only [hB] using chy.2
end PoincareMT.M45
end
section
set_option maxSynthPendingDepth 12
open scoped ContDiff BigOperators Topology
namespace PoincareMT.adY
open PoincareMT.aaI
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem xfI :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ s ∈ Set.Icc (0 : ℝ) 2, ∀ b : Bool, ∀ k : ℕ, k ≤ 2 →
      ‖iteratedFDeriv ℝ k
        (fun p : E₃ => if b then chG (ahr p + s)
          else 1 - chG (ahr p + s)) 0‖ ≤ A := by
  classical
  let e := EuclideanSpace.basisFun (Fin 3) ℝ 2
  have he : ahr e = 1 := by
    dsimp [e]
    rw [bXy]
    rfl
  let f : Bool → E₃ → ℝ := fun b p =>
    if b then chG (ahr p)
      else 1 - chG (ahr p)
  have hf (b : Bool) : Qm ℝ ∞ (f b) := by
    cases b
    · exact contDiff_const.sub (iuw.comp ahr.contDiff)
    · exact iuw.comp ahr.contDiff
  have hc (a : Bool × Fin 3) : Continuous
      (fun s : ℝ => iteratedFDeriv ℝ (a.2 : ℕ) (f a.1) (s • e)) :=
    ((hf a.1).continuous_iteratedFDeriv
      (by exact_mod_cast (le_top : ((a.2 : ℕ) : ℕ∞) ≤ ⊤))).comp
      (continuous_id.smul continuous_const)
  choose C hC using fun a : Bool × Fin 3 =>
    (isCompact_Icc : Qp (Set.Icc (0 : ℝ) 2)).exists_bound_of_continuousOn
      (hc a).continuousOn
  let A := 1 + ∑ a : Bool × Fin 3, max (C a) 0
  have hsum : 0 ≤ ∑ a : Bool × Fin 3, max (C a) 0 :=
    Finset.sum_nonneg (fun a _ => le_max_right _ _)
  refine ⟨A, by dsimp [A]; linarith only [hsum], ?_⟩
  intro s hs b k hk
  have heq : (fun p : E₃ => if b then chG (ahr p + s)
        else 1 - chG (ahr p + s)) =
      fun p => f b (p + s • e) := by
    funext p
    simp only [f, map_add, map_smul, smul_eq_mul, he, mul_one]
  rw [heq, iteratedFDeriv_comp_add_right, zero_add]
  let a : Bool × Fin 3 := (b, ⟨k, by omega⟩)
  have ha : C a ≤ A := by
    calc
      C a ≤ max (C a) 0 := le_max_left _ _
      _ ≤ ∑ j : Bool × Fin 3, max (C j) 0 :=
        Finset.single_le_sum (fun j _ => le_max_right _ _) (Finset.mem_univ a)
      _ ≤ A := by dsimp [A]; linarith
  exact (hC a s hs).trans ha
noncomputable def fmC (epsilon : ℝ) (H : E₃ → aaT 3)
    (s : ℝ) (p : E₃) : aaT 3 :=
  chG (ahr p + s) • H p +
    (1 - chG (ahr p + s)) •
      ((1 - 6 * epsilon) • asv p)
theorem xfJ (epsilon s : ℝ) {H : E₃ → aaT 3}
    (hH : Ql ℝ ∞ H 0) : Ql ℝ ∞ (fmC epsilon H s) 0 := by
  have ha : Ql ℝ ∞ (fun p : E₃ => chG (ahr p + s)) 0 :=
    iuw.contDiffAt.comp 0
      (ahr.contDiff.contDiffAt.add contDiffAt_const)
  exact (ha.smul hH).add ((contDiffAt_const.sub ha).smul
    (cmW.contDiffAt.const_smul (1 - 6 * epsilon)))
theorem xfK (epsilon s : ℝ) (H : E₃ → aaT 3) :
    (fun p => fmC epsilon H s p - asv p) =
      fun p => chG (ahr p + s) • (H p - asv p) -
        (6 * epsilon) •
          ((1 - chG (ahr p + s)) • asv p) := by
  funext p
  unfold fmC
  module
theorem xfL :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ epsilon : ℝ, 0 < epsilon →
      ∀ B : abl, acF epsilon 0 B →
      2 ≤ ⌊epsilon⁻¹⌋₊ → ∀ z : e8,
      z.2 ∈ Set.Icc (0 : ℝ) 2 → z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹ →
      ‖aax
          (fmC epsilon (amj B z.1 z.2) z.2) 0 -
        b19‖ ≤ K * epsilon := by
  obtain ⟨A, hA, aix⟩ := xfI
  let M := ‖b19‖
  let K := 4 * A * (810 + 6 * M)
  have hAn : 0 ≤ A := le_trans zero_le_one hA
  have hMn : 0 ≤ M := norm_nonneg _
  refine ⟨max K 1, le_max_right _ _, ?_⟩
  intro epsilon hepsilon B hB horder z hz2 hz
  let H := amj B z.1 z.2
  let a : E₃ → ℝ := fun p => chG (ahr p + z.2)
  have ha : Ql ℝ ∞ a 0 := iuw.contDiffAt.comp 0
    (ahr.contDiff.contDiffAt.add contDiffAt_const)
  have hH : Ql ℝ ∞ H 0 := jN9 hB z hz
  have hQ := cmW.contDiffAt (x := (0 : E₃))
  have yJ : ‖aax (fun p => H p - asv p) 0‖ ≤
      810 * epsilon := by
    rw [ewb hH hQ]
    exact lLI hepsilon hB horder z hz
  have xfM : ∀ k : ℕ, k ≤ 2 → ‖iteratedFDeriv ℝ k a 0‖ ≤ A := by
    intro k hk
    simpa [a] using aix z.2 hz2 true k hk
  have xfN : ∀ k : ℕ, k ≤ 2 →
      ‖iteratedFDeriv ℝ k (fun p => 1 - a p) 0‖ ≤ A := by
    intro k hk
    simpa [a] using aix z.2 hz2 false k hk
  have fO := pBD ha (hH.sub hQ) hAn
    (mul_nonneg (by norm_num) hepsilon.le) xfM yJ
  have kJ := pBD (contDiffAt_const.sub ha) hQ hAn hMn
    xfN (le_refl M)
  have pBE : Ql ℝ ∞ (fun p => (1 - a p) • asv p) 0 :=
    (contDiffAt_const.sub ha).smul hQ
  have nQ : aax (fmC epsilon H z.2) 0 - b19 =
      aax (fun p => a p • (H p - asv p)) 0 -
        (6 * epsilon) • aax (fun p => (1 - a p) • asv p) 0 := by
    rw [b19, ← ewb
      (xfJ epsilon z.2 hH) hQ, xfK]
    change aax
      (fun p => a p • (H p - asv p) -
        (6 * epsilon) • ((1 - a p) • asv p)) 0 = _
    calc
      _ = aax (fun p => a p • (H p - asv p)) 0 -
          aax (fun p => (6 * epsilon) •
            ((1 - a p) • asv p)) 0 :=
        ewb (ha.smul (hH.sub hQ))
          (pBE.const_smul (6 * epsilon))
      _ = _ := by rw [jOm (6 * epsilon) pBE]
  rw [nQ]
  calc
    _ ≤ ‖aax (fun p => a p • (H p - asv p)) 0‖ +
        ‖(6 * epsilon) • aax (fun p => (1 - a p) • asv p) 0‖ :=
      norm_sub_le _ _
    _ ≤ 4 * A * (810 * epsilon) + (6 * epsilon) * (4 * A * M) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) hepsilon)]
      exact add_le_add fO (mul_le_mul_of_nonneg_left kJ (by positivity))
    _ = K * epsilon := by dsimp [K]; ring
    _ ≤ max K 1 * epsilon := mul_le_mul_of_nonneg_right (le_max_left _ _) hepsilon.le
end PoincareMT.adY
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
theorem xUt
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) (hJI : Icc (-1 : ℝ) 0 ⊆ J)
    (Φ : Qw ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      e8 G.limit.rS.carrier ∞)
    (q : aZ) (hcenter : Φ (q, 0) = G.limit.base)
    {delta : ℝ} (hdelta : 0 < delta)
    (lZ : ∀ᶠ k in atTop, aiP delta (Ioc (-1 : ℝ) 0)
      (avJ (G.embedding k) Φ)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ k in atTop,
      ∃ hI : Ioc (-1 : ℝ) 0 ⊆ Icc (-G.exhaustion.time k) 0,
      ∃ N : zS (S.flow (G.subsequence k))
          (S.base (G.subsequence k)).1 delta,
        N.center = (S.base (G.subsequence k)).2 ∧
        N.scale = S.scale (G.subsequence k) ^ (-1 / 2 : ℝ) ∧
        N.carrier = aYe G k ''
          (Φ '' (univ ×ˢ Ioo (-delta⁻¹) delta⁻¹)) ∧
        N.cO = aYe G k ∘ Φ ∧
        N.dD = Φ.symm ∘ (aYe G k).symm ∧
        N.lK = (aYe G k ∘ Φ) ''
          (univ ×ˢ ({0} : Set ℝ)) ∧
        (∀ s (hs : s ∈ Ioc (-1 : ℝ) 0) y, y ∈ N.carrier →
          N.alC.aaF s hs y =
            (G.embedding k).aaF s (hI hs) ((aYe G k).symm y)) ∧
        N.carrier ⊆ S.aj2 (G.subsequence k) A := by
  let g := G.limit.flow.metric 0
  let : Qh G.limit.carrier.carrier := G.limit.connectedSpace
  let : Qv G.limit.carrier.carrier := g.toMetricSpace
  have hcompact : IsCompact (Φ '' (univ ×ˢ Icc (-delta⁻¹) delta⁻¹)) :=
    (isCompact_univ.prod isCompact_Icc).image Φ.continuous
  obtain ⟨R, hR, hball⟩ := hcompact.isBounded.subset_ball_lt 0 G.limit.base
  rw [g.toMetricSpace_ball] at hball
  have abC : Φ '' (univ ×ˢ Ioo (-delta⁻¹) delta⁻¹) ⊆ g.ball G.limit.base R :=
    (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)).trans hball
  refine ⟨2 * R, mul_pos (by norm_num) hR, ?_⟩
  filter_upwards [jVH G hR
    (by norm_num : (1 : ℝ) < 2),
    G.exhaustion.bJr (Icc (-1 : ℝ) 0) isCompact_Icc hJI, lZ]
    with k hk htime hc
  have oD : Φ '' (univ ×ˢ Ioo (-delta⁻¹) delta⁻¹) ⊆ G.exhaustion.space k := by
    rw [← eVB G k]
    exact abC.trans hk.1
  have hI : Ioc (-1 : ℝ) 0 ⊆ Icc (-G.exhaustion.time k) 0 :=
    Ioc_subset_Icc_self.trans htime
  obtain ⟨N, baI, bSY, fhF, xUu, iu9, iyG, h5D⟩ :=
    xUv G Φ q hcenter hdelta k oD hI hc
  refine ⟨hI, N, baI, bSY, fhF, xUu, iu9, iyG,
    h5D, ?_⟩
  rw [fhF]
  exact (image_mono abC).trans hk.2
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
theorem xWL
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) (hJI : Icc (-1 : ℝ) 0 ⊆ J)
    (dQ : e8 → G.limit.rS.carrier)
    (aaV : Qo ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ dQ)
    {delta : ℝ} (hdelta : 0 < delta)
    (oq : ∀ s ∈ Icc (-1 : ℝ) 0,
      oP (G.limit.flow.metric s) dQ = ada s) :
    ∀ᶠ k : ℕ in atTop, aiP delta (Ioc (-1 : ℝ) 0)
      (avJ (G.embedding k) dQ) := by
  obtain ⟨C, hC, hbound⟩ :=
    xWM delta⁻¹ ⌊delta⁻¹⌋₊
  let eta := min (1 : ℝ) (delta ^ 2 / (2 * (C + 1)))
  have hCpos : 0 < C + 1 := by linarith
  have ecr : 0 < delta ^ 2 := sq_pos_of_pos hdelta
  have jh : 0 < eta := lt_min zero_lt_one (div_pos ecr (by positivity))
  have ial : eta ≤ 1 := min_le_left _ _
  have xWN : eta ^ 2 ≤ eta := by nlinarith
  have ir3 : (C + 1) * eta ≤ delta ^ 2 / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * (C + 1) by positivity)).mp
      (min_le_right (1 : ℝ) (delta ^ 2 / (2 * (C + 1))))
    change eta * (2 * (C + 1)) ≤ delta ^ 2 at h
    nlinarith
  have hstrict : C * eta ^ 2 < delta ^ 2 := by
    calc
      C * eta ^ 2 ≤ C * eta := mul_le_mul_of_nonneg_left xWN hC
      _ ≤ (C + 1) * eta := mul_le_mul_of_nonneg_right (by linarith) jh.le
      _ ≤ delta ^ 2 / 2 := ir3
      _ < delta ^ 2 := by linarith
  filter_upwards [xWH
    G hJI dQ aaV delta⁻¹ ⌊delta⁻¹⌋₊ eta jh] with k hk
  obtain ⟨_htime, _hspace, hsmooth, qO⟩ := hk
  constructor
  · intro s hs q a b p hp
    exact (hsmooth s (Ioc_subset_Icc_self hs) q p
      (Ioo_subset_Icc_self hp.2) a b).contDiffWithinAt
  · refine ⟨C * eta ^ 2, hstrict, ?_⟩
    intro s hs z hz
    have hs' : s ∈ Icc (-1 : ℝ) 0 := Ioc_subset_Icc_self hs
    have hz' : z.2 ∈ Icc (-delta⁻¹) delta⁻¹ := Ioo_subset_Icc_self hz
    apply hbound s hs' (avJ (G.embedding k) dQ s) z hz' eta jh.le
    · intro a b
      exact (hsmooth s hs' z.1 (0, z.2) hz' a b).sub
        (a22 s z.1 a b).contDiffAt
    · intro r hr a b
      have h := qO z hz' s hs' r hr a b
      rw [oq s hs'] at h
      exact h.le
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Topology
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.M32
private noncomputable def bhA : Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1 :=
  fun s => ⟨(1 / 2 : ℝ) * s, by
    constructor <;> linarith [s.property.1, s.property.2]⟩
private theorem lEW : IsOpenEmbedding bhA := by
  let e := Homeomorph.mulLeft₀ (1 / 2 : ℝ) (by norm_num)
  have h : IsOpenEmbedding (fun s : Ioo (-1 : ℝ) 1 => (1 / 2 : ℝ) * (s : ℝ)) :=
    e.isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal
  exact IsOpenEmbedding.of_comp bhA isOpen_Ioo.isOpenEmbedding_subtypeVal h
private theorem xRZ
    {Y : Type u} [Qc Y]
    (f : aSh × Ioo (-1 : ℝ) 1 → Y) (hf : IsOpenEmbedding f) :
    ∃ g : aSh × Ioo (-1 : ℝ) 1 → Y,
      IsOpenEmbedding g ∧ ∃ K : Set Y, Qp K ∧ range g ⊆ K := by
  have hsub : Icc (-1 / 2 : ℝ) (1 / 2) ⊆ Ioo (-1 : ℝ) 1 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  let inc : Icc (-1 / 2 : ℝ) (1 / 2) → Ioo (-1 : ℝ) 1 := Set.inclusion hsub
  let c : aSh × Icc (-1 / 2 : ℝ) (1 / 2) → Y :=
    fun z => f (z.1, inc z.2)
  have hc : Continuous c :=
    hf.continuous.comp (continuous_id.prodMap (continuous_inclusion hsub))
  let g : aSh × Ioo (-1 : ℝ) 1 → Y :=
    fun z => f (z.1, bhA z.2)
  refine ⟨g, hf.comp (IsOpenEmbedding.id.prodMap lEW),
    range c, isCompact_range hc, ?_⟩
  rintro y ⟨⟨q, s⟩, rfl⟩
  have hs : (1 / 2 : ℝ) * (s : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    constructor <;> linarith [s.property.1, s.property.2]
  exact ⟨(q, ⟨(1 / 2 : ℝ) * (s : ℝ), hs⟩), rfl⟩
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
variable {M : ℕ → Type u} [∀ k, Qc (M k)]
  [∀ k, Qd (Qa ℝ (Fin 3)) (M k)]
  [∀ k, Qe (𝓡 3) ∞ (M k)] [∀ k, Qf (M k)]
  [∀ k, Qi (M k)] [∀ k, T2Space (M k)] [∀ k, T3Space (M k)]
  [∀ k, SecondCountableTopology (M k)]
  {F : ℕ → uO.{u}} {T : ℕ → ℝ}
  (H : ∀ k, zX (F k) (T k) (M k))
  (Q : ∀ k, arM (H k))
  (x : ∀ k, ((Q k).extension.extended.slice (T k)).carrier)
  (hpos : ∀ k, 0 < ((Q k).extension.extended.connection (T k)).aF (x k))
  (hdiv : Tendsto (fun k =>
    ((Q k).extension.extended.connection (T k)).aF (x k)) atTop atTop)
theorem xR0
    (jo : kD.{u}) {K B : ℝ} {accuracy : ℕ → ℝ}
    (hK : 0 < K) (hB : 0 < B)
    (aix : ∀ k, (H k).r₀⁻¹ ^ 2 < K)
    (hconstant : ∀ k, (H k).awW = B)
    (horn : ∀ k, apt (Q k).extension (accuracy k))
    (hx : ∀ k, x k ∈ (horn k).carrier)
    (fq : ∀ k, ∀ y ∈ (horn k).aa4,
      ((Q k).extension.extended.connection (T k)).aF y ≤ K)
    {J : Set ℝ}
    (G : ab9 (a10 H Q x hpos hdiv) J) :
    ¬ ∃ f : aSh × Ioo (-1 : ℝ) 1 → G.limit.carrier.carrier,
      IsOpenEmbedding f := by
  rintro ⟨f, hf⟩
  obtain ⟨l2Z, fmn, C, hC, kF⟩ := xRZ f hf
  let g := G.limit.flow.metric 0
  let : Qh G.limit.carrier.carrier := G.limit.connectedSpace
  let : Qv G.limit.carrier.carrier := g.toMetricSpace
  obtain ⟨r, hr, hCr⟩ := hC.isBounded.subset_ball_lt 0 G.limit.base
  rw [g.toMetricSpace_ball] at hCr
  have yI := jVH G hr
    (by norm_num : (1 : ℝ) < 2)
  have cTB := gIW H Q x hpos hdiv jo
    hK hB aix hconstant horn hx fq (2 * r) (by positivity)
  have xR1 := G.ahP.tendsto_atTop.eventually cTB
  obtain ⟨k, pO9, xR2⟩ := (yI.and xR1).exists
  let e := aYe G k
  have hsource (z : aSh × Ioo (-1 : ℝ) 1) : l2Z z ∈ e.source :=
    pO9.1 (hCr (kF (mem_range_self z)))
  let gDl : aSh × Ioo (-1 : ℝ) 1 → e.source :=
    fun z => ⟨l2Z z, hsource z⟩
  have bq6 : IsOpenEmbedding gDl :=
    IsOpenEmbedding.of_comp gDl e.open_source.isOpenEmbedding_subtypeVal fmn
  let l20 : aSh × Ioo (-1 : ℝ) 1 →
      ((Q (G.subsequence k)).extension.extended.slice (T (G.subsequence k))).carrier :=
    fun z => e (gDl z)
  have bpa : IsOpenEmbedding l20 := e.isOpenEmbedding_restrict.comp bq6
  have hout : range l20 ⊆ (horn (G.subsequence k)).carrier := by
    rintro y ⟨z, rfl⟩
    apply xR2
    apply pO9.2
    exact ⟨l2Z z, hCr (kF (mem_range_self z)), rfl⟩
  exact xRY (horn (G.subsequence k)) ⟨l20, bpa, hout⟩
end PoincareMT.M32
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.brk
open aaI
variable {aEB : RiemannianMetric 3 cZ} {aCD : ℕ → Type}
  [∀ k, Qc (aCD k)] [∀ k, Qd cZ (aCD k)]
  [∀ k, Qe (𝓡 3) ∞ (aCD k)] (A : brk aEB aCD)
theorem lQC (k : ℕ) (t : ℝ) :
    Qt ℝ ∞ (A.coefficients k t) (A.source k) := by
  intro x hx
  exact (((A.flow k).metric t).aii
    ((A.a4n k).contMDiffAt
      ((A.dEA k).mem_nhds hx))).contDiffWithinAt
theorem lQl (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 A.time)
    {x : cZ} (hx : x ∈ A.source k) :
    ∃ (g : RiemannianMetric 3 cZ) (D : aO g),
      aax g.jd x = aax (A.coefficients k t) x ∧
        D.iQ x ≤ A.apC 0 := by
  obtain ⟨g, D, V, hV, hxV, hVU, heq⟩ := RiemannianMetric.aIZ
    (A.dEA k) hx (A.coefficients k t)
    (A.lQC k t)
    (fun _ _ _ _ => ((A.flow k).metric t).symm _ _ _) (fun y hy v hv => by
      apply ((A.flow k).metric t).pos
      intro hz
      apply hv
      apply (A.is3 k _ hy).injective
      rw [map_zero]
      convert! hz using 1)
  refine ⟨g, D, ?_, ?_⟩
  · apply dnM
    filter_upwards [hV.mem_nhds hxV] with y hy
    exact heq y hy
  · have hnorm := D.bj7 ((A.flow k).connection t)
      hV ((A.a4n k).mono hVU)
      (fun y hy u v => congrArg (fun B => B u v) (heq y hy)) hxV
    rw [hnorm]
    exact A.itf k ht _
end PoincareMT.nD.brk
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
def fq3 : Set S2 := height ⁻¹' Icc 1 (13 / 10)
end Poincare.Manifold.kG.Saddle.Nested
end
end
