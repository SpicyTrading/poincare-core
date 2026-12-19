/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import PoincareCore.Part147
import PoincareCore.Part148
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => ContMDiff
local notation:max "Qh" => ContinuousOn
local notation:max "Qi" => NormedAddCommGroup
local notation:max "Qj" => MeasurableSpace
local notation:max "Qk" => ContMDiffAt
local notation:max "Ql" => ConnectedSpace
local notation:max "Qm" => BorelSpace
local notation:max "Qn" => HasDerivAt
local notation:max "Qo" => ContDiffAt
local notation:max "Qp" => NormedSpace
local notation:max "Qq" => IsCompact
local notation:max "Qr" => DifferentiableAt
local notation:max "Qs" => IsContinuousRiemannianBundle
local notation:max "Qt" => IsMIntegralCurveOn
local notation:max "Qu" => ContDiffOn
local notation:max "Qv" => OpenPartialHomeomorph
local notation:max "Qw" => TangentBundle
local notation:max "Qx" => MDifferentiableAt
local notation:max "Qy" => Continuous
local notation:max "Qz" => IntervalIntegrable
local notation:max "Ja" => PreconnectedSpace
local notation:max "Jb" => EMetricSpace
local notation:max "Jc" => HasDerivWithinAt
local notation:max "Jd" => LocallyCompactSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
set_option backward.isDefEq.respectTransparency true
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace PoincareMT.Proofs.M59
variable {E H X F K M : Type*}
  [Qi E] [Qp ℝ E] [FiniteDimensional ℝ E]
  [Qc H] (I : ModelWithCorners ℝ E H)
  [Qc X] [Qd H X] [Qe I ∞ X]
  [T2Space X] [NormalSpace X] [SigmaCompactSpace X]
  [Qi F] [Qp ℝ F] [Qc K]
  (J : ModelWithCorners ℝ F K) [J.Boundaryless]
  [MetricSpace M] [Qd K M] [Qe J ∞ M]
theorem aeOW
    (c : M) (b : X → ℝ) (hb : Qg I 𝓘(ℝ, ℝ) ∞ b)
    (hbc : HasCompactSupport b) (hbI : ∀ x, b x ∈ Icc (0 : ℝ) 1)
    (f : X → M) (hf : Qy f)
    (hsource : ∀ x ∈ tsupport b, f x ∈ (extChartAt J c).source)
    (p : M) {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ g : X → M, Qy g ∧ (∀ x, dist (g x) (f x) < epsilon) ∧
      (∀ x, f x = p → g x = p) ∧
      (∀ x, Qk I J ∞ f x → Qk I J ∞ g x) ∧
      ∀ x, b =ᶠ[𝓝 x] 1 → Qk I J ∞ g x := by
  let e := extChartAt J c
  let coords : X → F := fun x => e (f x)
  let U : Set X := f ⁻¹' e.source
  have hU : IsOpen U := (isOpen_extChartAt_source c).preimage hf
  have aae : Qh coords U := by
    intro x hx
    exact (((contMDiffAt_extChartAt' (by
        change f x ∈ (extChartAt J c).source at hx
        simpa only [extChartAt_source] using hx) :
      Qk J 𝓘(ℝ, F) ∞ e (f x)).continuousAt).comp
        (f := f) hf.continuousAt).continuousWithinAt
  have hsub : tsupport b ⊆ U := hsource
  have hcompact : Qq (coords '' tsupport b) := hbc.image_of_continuousOn (aae.mono hsub)
  have htarget : coords '' tsupport b ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hsource x hx)
  have hinv : ∀ z ∈ coords '' tsupport b, ContinuousAt e.symm z := by
    intro z hz
    exact ((contMDiffOn_extChartAt_symm c).contMDiffAt
      ((isOpen_extChartAt_target c).mem_nhds (htarget hz)) :
        Qk 𝓘(ℝ, F) J ∞ e.symm z).continuousAt
  obtain ⟨delta, hd, adh⟩ := aeOX e.symm hcompact
    (isOpen_extChartAt_target c) htarget hinv he
  obtain ⟨v, hv, aeOY, f7l⟩ := aeOZ I
    hbc hU hsub coords aae (e p) hd
  have aeO0 (x : X) (hx : x ∈ tsupport b) :
      dist ((1 - b x) • coords x + b x • v x) (coords x) < delta := by
    have heq : (1 - b x) • coords x + b x • v x - coords x = b x • (v x - coords x) := by
      simp only [sub_smul, one_smul, smul_sub]
      abel
    rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hbI x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hbI x).2).trans_lt
      (by simpa only [dist_eq_norm] using aeOY x hx)
  have hc (x : X) (hx : x ∈ tsupport b) :
      (1 - b x) • coords x + b x • v x ∈ e.target ∧
        dist (e.symm ((1 - b x) • coords x + b x • v x)) (f x) < epsilon := by
    have h := adh (coords x) ⟨x, hx, rfl⟩ _ (aeO0 x hx)
    simpa only [coords, e.left_inv (hsource x hx)] using h
  refine ⟨d2e J c b v f,
    aeO1 J c b v f hb.continuous hv.continuous hf hsource
      (fun x hx => (hc x hx).1), ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : b x = 0
    · rw [nI3 J c b v f hx, dist_self]
      exact he
    · simpa only [d2e, hx, if_false] using (hc x (subset_closure hx)).2
  · intro x hx
    exact aeO2 J c b v f hsource p
      (fun y hy hyp => f7l y hy (congrArg e hyp)) hx
  · intro x hx
    exact aeO3 I J c b v f hb hv hsource
      (fun y hy => (hc y hy).1) hx
  · intro x hx
    exact aeO4 I J c b v f hv hf hsource
      (fun y hy => (hc y hy).1) hx
end PoincareMT.Proofs.M59
end
section
set_option backward.isDefEq.respectTransparency true
open Bundle Set
open scoped Manifold ContDiff Topology RealInnerProductSpace
noncomputable section
universe u v
namespace PoincareMT
open Proofs.lT
theorem aeNp (z : q9) (v : aW) :
    v - ⟪z.val, v⟫ • z.val = ⟪bdp z, v⟫ • bdp z := by
  have aek : z.val 0 ^ 2 + z.val 1 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq z.val
    rw [z.property] at h
    simpa only [Fin.sum_univ_two, one_pow] using h.symm
  ext i
  fin_cases i
  · simp [bdp, PiLp.inner_apply, Fin.sum_univ_two]
    linear_combination -(v 0) * aek
  · simp [bdp, PiLp.inner_apply, Fin.sum_univ_two]
    linear_combination -(v 1) * aek
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
def dje (gamma : yW (M := M)) : yW (M := M) :=
  eIL (gamma.extension ∘ aCW) (eIM gamma)
theorem fBE (gamma : yW (M := M)) (z : q9) :
    dje gamma z = gamma z := by
  change gamma.extension (aCW z.val) = gamma z
  rw [cYc z.property, gamma.boundary]
theorem jcC (gamma : yW (M := M)) (z : q9) :
    aSw (dje gamma) z = aSw gamma z := by
  apply TotalSpace.ext
  · exact fBE gamma z
  · apply heq_of_eq
    exact gnc gamma z
theorem kEa (x : M) :
    dje (aky x) = aky x :=
  gnd rfl rfl
theorem kEe {X : Type v} [Qc X]
    {f g : X → yW (M := M)} (hg : Qy g)
    (ae5 : ∀ x z, f x z = g x z)
    (d5d : ∀ x z, aSw (f x) z = aSw (g x) z) :
    Qy f := by
  have h := (c7O g).mp hg
  apply (c7O f).mpr
  have hv : (fun x => ceG (f x)) = (fun x => ceG (g x)) :=
    funext fun x => ContinuousMap.ext (ae5 x)
  have ht : (fun x => en2 (f x)) = (fun x => en2 (g x)) :=
    funext fun x => ContinuousMap.ext (d5d x)
  exact ⟨hv ▸ h.1, ht ▸ h.2⟩
theorem sjJ : Qy (dje (M := M)) :=
  kEe continuous_id fBE jcC
theorem aeNq (gamma : yW (M := M))
    (z : q9) (i : Fin 2) :
    esF (dje gamma) z i =
      (⟨gamma z, ⟪bdp z, EuclideanSpace.basisFun (Fin 2) ℝ i⟫ •
        (aSw gamma z).2⟩ : Qw (𝓡 3) M) := by
  apply TotalSpace.ext
  · exact fBE gamma z
  · apply heq_of_eq
    change mfderiv (𝓡 2) (𝓡 3) (gamma.extension ∘ aCW) z.val
      (EuclideanSpace.basisFun (Fin 2) ℝ i) = _
    have hz0 : z.val ≠ 0 := by
      intro h
      simpa [h] using z.property
    have hrad : Qx (𝓡 2) (𝓡 2) aCW z.val :=
      (faC hz0).contMDiffAt.mdifferentiableAt (by simp)
    have hF : Qx (𝓡 2) (𝓡 3) gamma.extension
        (aCW z.val) := by
      rw [cYc z.property]
      exact (dxP gamma.regularity z).mdifferentiableAt one_ne_zero
    have hD (v : aW) :
        mfderiv (𝓡 2) (𝓡 2) aCW z.val v =
          ⟪bdp z, v⟫ • bdp z := by
      simpa +instances only [mfderiv_eq_fderiv] using!
        (Proofs.M59.aeNr z.property v).trans
          (aeNp z v)
    erw [mfderiv_comp_apply _ hF hrad, hD,
      cYc z.property, map_smul]
    rfl
theorem aeNh {X : Type v} [Qc X]
    (F : X → yW (M := M)) (hF : Qy F) (i : Fin 2) :
    Qy (fun p : X × q9 => esF (dje (F p.1)) p.2 i) := by
  have hT : Qy (fun p : X × q9 => aSw (F p.1) p.2) :=
    e9G.comp (hF.prodMap continuous_id)
  have hc : Qy (fun p : X × q9 =>
      ⟪bdp p.2, EuclideanSpace.basisFun (Fin 2) ℝ i⟫) :=
    (jih.comp continuous_snd).inner continuous_const
  have h := hT.aeNs hc
  have heq : (fun p : X × q9 => esF (dje (F p.1)) p.2 i) =
      (fun p : X × q9 =>
        (⟨F p.1 p.2, ⟪bdp p.2, EuclideanSpace.basisFun (Fin 2) ℝ i⟫ •
          (aSw (F p.1) p.2).2⟩ : Qw (𝓡 3) M)) :=
    funext fun p => aeNq (F p.1) p.2 i
  rw [heq]
  exact h
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle Topology
noncomputable section
universe u
namespace PoincareMT
variable {M N : Type u}
  [Qc M] [Qd lQ M] [Qe (𝓡 3) ∞ M]
  [Qc N] [Qd lQ N] [Qe (𝓡 3) ∞ N]
def aeNk (f : C(M, N)) (hf : Qg (𝓡 3) (𝓡 3) ∞ f)
    (L : bto f) (Gamma : beX (M := M)) :
    beX (M := N) where
  basepoint := f Gamma.basepoint
  family := fun c => L.map (Gamma.family c)
  cYb := aBg L.map (L.cto Gamma.basepoint)
    Gamma.cYb
  bCG := {
    daX := L.map.comp Gamma.bCG.daX
    d7K := fun z hz => by
      change L.map (Gamma.bCG.daX z) = _
      rw [Gamma.bCG.d7K z hz, L.cto]
    b5U := Gamma.bCG.b5U
    jz4 := Gamma.bCG.jz4
    jz5 :=
      Gamma.bCG.jz5
    jz6 := Gamma.bCG.jz6
    esE := fun z => congrArg L.map (Gamma.bCG.esE z)
    class_eq := congrArg
      (aBg L.map (L.cto Gamma.basepoint))
      Gamma.bCG.class_eq }
  continuous := L.map.continuous.comp Gamma.continuous
  jz7 := fun i => by
    have heq : (fun p : abk × q9 =>
        esF (L.map (Gamma.family p.1)) p.2 i) =
        (fun p => tangentMap (𝓡 3) (𝓡 3) f
          (esF (Gamma.family p.1) p.2 i)) := by
      funext p
      rw [aeNl hf L]
      exact aeNm f hf (Gamma.family p.1) p.2 i
    rw [heq]
    exact (hf.continuous_tangentMap (by simp)).comp (Gamma.jz7 i)
  eOE := fun c => by
    obtain ⟨extension, afe, fq⟩ := Gamma.eOE c
    refine ⟨f ∘ extension, f.continuous.comp afe, ?_⟩
    intro z
    exact (congrArg f (fq z)).trans (kEk L (Gamma.family c) z).symm
  jz8 := by
    obtain ⟨extension, afe, fq, l7⟩ := Gamma.jz8
    refine ⟨f ∘ extension, f.continuous.comp_continuousOn afe, ?_, ?_⟩
    · intro c z
      exact (congrArg f (fq c z)).trans
        (kEk L (Gamma.family c) z).symm
    · intro c
      exact (hf.of_le (by simp)).comp_contMDiffOn (l7 c)
theorem aeM8 (f : C(M, N)) (hf : Qg (𝓡 3) (𝓡 3) ∞ f)
    (L : bto f) (Gamma : beX (M := M)) :
    ∃ Delta : beX (M := N),
      (∀ c, Delta.family c = L.map (Gamma.family c)) ∧
      Delta.bCG.b5U = Gamma.bCG.b5U ∧
      bCF Delta =
        ⟨f Gamma.basepoint, aBg (n := 2) L.map
          (L.cto Gamma.basepoint) Gamma.cYb⟩ :=
  ⟨aeNk f hf L Gamma, fun _ => rfl, rfl, rfl⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Topology unitInterval
universe u
namespace PoincareMT
variable {M N : Type u}
  [Qc M] [Qd lQ M] [Qe (𝓡 3) ∞ M]
  [Qc N] [Qd lQ N] [Qe (𝓡 3) ∞ N]
theorem aeNc {f : C(M, N)} (L : bto f)
    {x : M} {F : C((Fin 2 → I), yW (M := M))}
    (hF : daW x F) :
    daW (f x) (L.map.comp F) := by
  constructor
  · intro z hz
    change L.map (F z) = _
    rw [hF.1 z hz, L.cto]
  · intro z hz
    obtain ⟨p, hp⟩ := hF.2 z hz
    refine ⟨f p, ?_⟩
    change L.map (F z) = _
    rw [hp, L.cto]
theorem aeM9 (f : C(M, N)) (L : bto f)
    (x : M) (F G : C((Fin 2 → I), yW (M := M)))
    (H : ContinuousMap.HomotopicWith F G (daW x)) :
    ContinuousMap.HomotopicWith (L.map.comp F) (L.map.comp G)
      (daW (f x)) := by
  obtain ⟨H⟩ := H
  refine ⟨{
    toHomotopy := (ContinuousMap.Homotopy.refl L.map).comp H.toHomotopy
    prop' := fun t => ?_ }⟩
  exact aeNc L (H.prop t)
end PoincareMT
end
section
set_option maxHeartbeats 1600000
open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology Bundle BigOperators
noncomputable section
universe u v
namespace PoincareMT.aw8
open aUD cgR c1P
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {iota : Type v} [Fintype iota]
variable (F : iota → akQ (n := n) (M := M))
  (d : a6P (n := n) (M := M))
def a3c (f : M → ℝ) (x : M) : ℝ :=
  ∑ i, d.dcf (F i) (ae1 (F i) f) x
theorem ilz {f : M → ℝ}
    (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (a3c F d f) := by
  classical
  apply contMDiff_finsetSum
  intro i _
  exact d.r8A (F i) (bPK hf (F i))
def aps (h : alv (n := n) (M := M)) (ab : iota × iota) (x : M) : ℝ :=
  h x (F ab.1 x) (F ab.2 x)
theorem bC3 (h : alv (n := n) (M := M)) (ab : iota × iota) :
    Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (aps F h ab) :=
  cmL h (F ab.1) (F ab.2)
def eFY (h : alv (n := n) (M := M)) (x : M) : Coefficients iota :=
  WithLp.toLp 2 (fun ab : iota × iota => a3c F d (aps F h ab) x)
theorem r8M (h : alv (n := n) (M := M))
    (ab : iota × iota) :
    Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => eFY F d h x ab) :=
  ilz F d (bC3 F h ab)
def bdV (g : RiemannianMetric n M) (h : alv (n := n) (M := M)) :
    alv (n := n) (M := M) :=
  fi0 g F (eFY F d h) (r8M F d h)
theorem o7V (g : RiemannianMetric n M)
    (h : alv (n := n) (M := M)) (x : M) :
    probes F (bdV F d g h) x =
      cNw g F x (eFY F d h x) :=
  jI6 g F (eFY F d h)
    (r8M F d h) x
theorem doS (g : RiemannianMetric n M)
    (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qb (𝓡 n) x), h x v w = h x w v)
    (x : M) (v w : Qb (𝓡 n) x) :
    bdV F d g h x v w = bdV F d g h x w v := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply adY0 (fun i => F i x) (eFY F d h x)
  intro a b
  have hp : aps F h (a, b) = aps F h (b, a) :=
    funext (fun y => hsymm y (F a y) (F b y))
  change a3c F d (aps F h (a, b)) x =
    a3c F d (aps F h (b, a)) x
  rw [hp]
theorem ad1s (g : RiemannianMetric n M)
    (hF : ∀ (x : M) (v : Qb (𝓡 n) x), (∑ i, g.inner x (F i x) v • F i x) = v)
    (k h : alv (n := n) (M := M)) (x : M) :
    inner ℝ (probes F k x) (probes F (bdV F d g h) x) =
      inner ℝ (probes F k x) (eFY F d h x) := by
  rw [o7V, ← nzp,
    r7T g F hF k x]
variable [CompactSpace M] [Qj M] [Qm M]
theorem ad1t {f η : M → ℝ}
    (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hη : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ η) :
    (∫ x, ∑ i, ae1 (F i) f x * ae1 (F i) η x ∂d.measure) =
      ∫ x, f x * a3c F d η x ∂d.measure := by
  classical
  have hleft (i : iota) : Integrable
      (fun x => ae1 (F i) f x * ae1 (F i) η x) d.measure :=
    ((bPK hf (F i)).continuous.mul
      (bPK hη (F i)).continuous).integrable_of_hasCompactSupport
        (isClosed_tsupport _).isCompact
  have hright (i : iota) : Integrable
      (fun x => f x * d.dcf (F i) (ae1 (F i) η) x) d.measure :=
    (hf.continuous.mul (d.r8A (F i)
      (bPK hη (F i))).continuous).integrable_of_hasCompactSupport
        (isClosed_tsupport _).isCompact
  calc
    _ = ∑ i, ∫ x, ae1 (F i) f x * ae1 (F i) η x ∂d.measure :=
      integral_finsetSum Finset.univ (fun i _ => hleft i)
    _ = ∑ i, ∫ x, f x * d.dcf (F i) (ae1 (F i) η) x ∂d.measure :=
      Finset.sum_congr rfl (fun i _ =>
        d.ad01 (F i) hf (bPK hη (F i)))
    _ = ∫ x, ∑ i, f x * d.dcf (F i) (ae1 (F i) η) x ∂d.measure :=
      (integral_finsetSum Finset.univ (fun i _ => hright i)).symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => (Finset.mul_sum _ _ _).symm)
theorem ad1u (k h : alv (n := n) (M := M)) (x : M) :
    inner ℝ (cSd F k x) (cSd F h x) =
      ∑ ab : iota × iota, ∑ i,
        ae1 (F i) (aps F k ab) x *
          ae1 (F i) (aps F h ab) x := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ab _
  apply Finset.sum_congr rfl
  intro i _
  change ae1 (F i) (aps F h ab) x *
      ae1 (F i) (aps F k ab) x = _
  exact mul_comm _ _
theorem ad1v (k h : alv (n := n) (M := M)) :
    (∫ x, inner ℝ (cSd F k x) (cSd F h x) ∂d.measure) =
      ∫ x, inner ℝ (probes F k x) (eFY F d h x) ∂d.measure := by
  classical
  have hleft (ab : iota × iota) : Integrable
      (fun x => ∑ i, ae1 (F i) (aps F k ab) x *
        ae1 (F i) (aps F h ab) x) d.measure := by
    apply integrable_finsetSum
    intro i _
    exact ((bPK (bC3 F k ab) (F i)).continuous.mul
      (bPK (bC3 F h ab) (F i)).continuous).integrable_of_hasCompactSupport
        (isClosed_tsupport _).isCompact
  have hright (ab : iota × iota) : Integrable
      (fun x => aps F k ab x * a3c F d (aps F h ab) x) d.measure :=
    ((bC3 F k ab).continuous.mul
      (ilz F d (bC3 F h ab)).continuous).integrable_of_hasCompactSupport
        (isClosed_tsupport _).isCompact
  calc
    _ = ∫ x, ∑ ab : iota × iota, ∑ i,
        ae1 (F i) (aps F k ab) x *
          ae1 (F i) (aps F h ab) x ∂d.measure :=
      integral_congr_ae (Eventually.of_forall (ad1u F k h))
    _ = ∑ ab : iota × iota, ∫ x, ∑ i,
        ae1 (F i) (aps F k ab) x *
          ae1 (F i) (aps F h ab) x ∂d.measure :=
      integral_finsetSum Finset.univ (fun ab _ => hleft ab)
    _ = ∑ ab : iota × iota, ∫ x,
        aps F k ab x * a3c F d (aps F h ab) x ∂d.measure :=
      Finset.sum_congr rfl (fun ab _ => ad1t F d
        (bC3 F k ab) (bC3 F h ab))
    _ = ∫ x, ∑ ab : iota × iota,
        aps F k ab x * a3c F d (aps F h ab) x ∂d.measure :=
      (integral_finsetSum Finset.univ (fun ab _ => hright ab)).symm
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      exact (kAY (probes F k x) (eFY F d h x)).symm
theorem ad1w (g : RiemannianMetric n M)
    (hF : ∀ (x : M) (v : Qb (𝓡 n) x), (∑ i, g.inner x (F i x) v • F i x) = v)
    (k h : alv (n := n) (M := M)) :
    inner ℝ (b8y F d.measure k) (b8y F d.measure h) =
      inner ℝ (bjl F d.measure k) (bjl F d.measure (bdV F d g h)) := by
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x, inner ℝ (cSd F k x) (cSd F h x) ∂d.measure := by
      apply integral_congr_ae
      filter_upwards [fAK F d.measure k, fAK F d.measure h]
        with x hk hh
      rw [hk, hh]
    _ = ∫ x, inner ℝ (probes F k x) (eFY F d h x) ∂d.measure :=
      ad1v F d k h
    _ = ∫ x, inner ℝ (probes F k x) (probes F (bdV F d g h) x) ∂d.measure :=
      integral_congr_ae (Eventually.of_forall
        (fun x => (ad1s F d g hF k h x).symm))
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [dSS F d.measure k,
        dSS F d.measure (bdV F d g h)] with x hk hh
      rw [hk, hh]
theorem r7H (g : RiemannianMetric n M)
    (hF : ∀ (x : M) (v : Qb (𝓡 n) x), (∑ i, g.inner x (F i x) v • F i x) = v)
    (h : alv (n := n) (M := M)) (z : bsf F d.measure) :
    inner ℝ z (bkY F d.measure h) =
      inner ℝ (b8z F d.measure z)
        (a9c F d.measure h + a9c F d.measure (bdV F d g h)) := by
  have heq : (fun z : bsf F d.measure =>
      inner ℝ z (bkY F d.measure h)) =
      (fun z : bsf F d.measure => inner ℝ (b8z F d.measure z)
        (a9c F d.measure h + a9c F d.measure (bdV F d g h))) := by
    apply (fRE F d.measure).equalizer
      (continuous_id.inner continuous_const)
      ((b8z F d.measure).continuous.inner continuous_const)
    funext k
    simp only [Function.comp_apply]
    change inner ℝ (cqq F d.measure k) (cqq F d.measure h) = _
    rw [WithLp.prod_inner_apply, nzk, inner_add_right]
    change inner ℝ (bjl F d.measure k) (bjl F d.measure h) +
        inner ℝ (b8y F d.measure k) (b8y F d.measure h) =
      inner ℝ (bjl F d.measure k) (bjl F d.measure h) +
        inner ℝ (bjl F d.measure k)
          (bjl F d.measure (bdV F d g h))
    rw [ad1w F d g hF k h]
  exact congrFun heq z
theorem ad1x (g : RiemannianMetric n M)
    (hF : ∀ (x : M) (v : Qb (𝓡 n) x), (∑ i, g.inner x (F i x) v • F i x) = v)
    (h : alv (n := n) (M := M)) :
    fSb (V := bsf F d.measure) (H := bjm F d.measure)
      (b8z F d.measure) (a9c F d.measure h)
      (a9c F d.measure (bdV F d g h)) := by
  apply (r8N (V := bsf F d.measure)
    (H := bjm F d.measure) _ _ _).mpr
  exact ⟨bkY F d.measure h, rfl, r7H F d g hF h⟩
section ad1y
omit [CompactSpace M] [Qj M] [Qm M]
theorem kBe {U : Set M} (hU : IsOpen U) {f : M → ℝ}
    (hf : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (V : akQ (n := n) (M := M)) :
    Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (ae1 V f) U := by
  have aks := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
  have hsec := aks.comp V.contMDiff.contMDiffOn (fun x hx => hx)
  have r8 := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp_contMDiffOn hsec
  change ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞
    (fun x => mfderivWithin (𝓡 n) 𝓘(ℝ, ℝ) f U x (V x)) U at r8
  apply r8.congr
  intro x hx
  simp only [ae1, mfderivWithin_of_isOpen hU hx]
private theorem ad1z (V : akQ (n := n) (M := M))
    {f q : M → ℝ} {x : M}
    (hf : Qx (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (hq : Qx (𝓡 n) 𝓘(ℝ, ℝ) q x) :
    ae1 V (fun y => f y + q y) x =
      ae1 V f x + ae1 V q x := by
  exact congrArg (fun L : Qb (𝓡 n) x →L[ℝ] ℝ => L (V x)) (mfderiv_add hf hq)
private theorem r8O {aXm : Type*} (s : Finset aXm)
    (V : akQ (n := n) (M := M)) (f : aXm → M → ℝ) {x : M}
    (hf : ∀ j ∈ s, Qx (𝓡 n) 𝓘(ℝ, ℝ) (f j) x) :
    ae1 V (fun y => ∑ j ∈ s, f j y) x =
      ∑ j ∈ s, ae1 V (f j) x := by
  classical
  have hd : HasMFDerivAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y => ∑ j ∈ s, f j y) x
      (∑ j ∈ s, mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (f j) x) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using
        (hasMFDerivAt_const (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) x)
    | @insert j s hj ih =>
      have heq : (fun y => ∑ k ∈ insert j s, f k y) =
          (fun y => f j y + ∑ k ∈ s, f k y) := by
        funext y
        exact Finset.sum_insert hj
      rw [heq, Finset.sum_insert hj]
      exact (hf j (Finset.mem_insert_self j s)).hasMFDerivAt.add
        (ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)))
  change (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => ∑ j ∈ s, f j y) x) (V x) =
    ∑ j ∈ s, (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (f j) x) (V x)
  rw [hd.mfderiv]
  simp only [ContinuousLinearMap.sum_apply]
  rfl
theorem ad1A (V : akQ (n := n) (M := M))
    {U : Set M} (hU : IsOpen U) {f q : M → ℝ}
    (hf : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (hq : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ q U) {x : M} (hx : x ∈ U) :
    ae1 V (ae1 V (fun y => f y * q y)) x =
      f x * ae1 V (ae1 V q) x +
        q x * ae1 V (ae1 V f) x +
          2 * ae1 V f x * ae1 V q x := by
  have hDf := kBe hU hf V
  have hDq := kBe hU hq V
  have hfd := (hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hqd := (hq.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have r8P := (hDf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have r8Q := (hDq.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have heq : ae1 V (fun y => f y * q y) =ᶠ[𝓝 x]
      (fun y => f y * ae1 V q y + q y * ae1 V f y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact d9U V
      ((hf.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
      ((hq.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
  have o9 : ae1 V (ae1 V (fun y => f y * q y)) x =
      ae1 V
        (fun y => f y * ae1 V q y + q y * ae1 V f y) x :=
    congrArg (fun L : Qb (𝓡 n) x →L[ℝ] ℝ => L (V x)) heq.mfderiv_eq
  rw [o9, ad1z V
    (f := fun y => f y * ae1 V q y)
    (q := fun y => q y * ae1 V f y) (hfd.mul r8Q) (hqd.mul r8P),
    d9U V hfd r8Q, d9U V hqd r8P]
  ring
theorem ad1B {U : Set M} (hU : IsOpen U) {f q : M → ℝ}
    (hf : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (hq : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ q U) {x : M} (hx : x ∈ U) :
    a3c F d (fun y => f y * q y) x =
      f x * a3c F d q x + q x * a3c F d f x -
        2 * ∑ i, ae1 (F i) f x * ae1 (F i) q x := by
  classical
  have hfd := (hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hqd := (hq.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  unfold a3c
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold a6P.dcf
  rw [ad1A (F i) hU hf hq hx,
    d9U (F i) hfd hqd]
  ring
theorem o7W {aXm : Type*} (s : Finset aXm)
    {U : Set M} (hU : IsOpen U) (f : aXm → M → ℝ)
    (hf : ∀ j ∈ s, Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f j) U)
    {x : M} (hx : x ∈ U) :
    a3c F d (fun y => ∑ j ∈ s, f j y) x =
      ∑ j ∈ s, a3c F d (f j) x := by
  classical
  have fO (i : iota) {y : M} (hy : y ∈ U) :
      ae1 (F i) (fun z => ∑ j ∈ s, f j z) y =
        ∑ j ∈ s, ae1 (F i) (f j) y :=
    r8O s (F i) f (fun j hj =>
      ((hf j hj).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
  have kJ (i : iota) :
      ae1 (F i) (ae1 (F i) (fun y => ∑ j ∈ s, f j y)) x =
        ∑ j ∈ s, ae1 (F i) (ae1 (F i) (f j)) x := by
    have heq : ae1 (F i) (fun y => ∑ j ∈ s, f j y) =ᶠ[𝓝 x]
        (fun y => ∑ j ∈ s, ae1 (F i) (f j) y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact fO i hy
    calc
      _ = ae1 (F i) (fun y => ∑ j ∈ s, ae1 (F i) (f j) y) x :=
        congrArg (fun L : Qb (𝓡 n) x →L[ℝ] ℝ => L (F i x)) heq.mfderiv_eq
      _ = _ := r8O s (F i) _ (fun j hj =>
        ((kBe hU (hf j hj) (F i)).contMDiffAt
          (hU.mem_nhds hx)).mdifferentiableAt (by simp))
  have hterm (i : iota) :
      d.dcf (F i) (ae1 (F i) (fun y => ∑ j ∈ s, f j y)) x =
        ∑ j ∈ s, d.dcf (F i) (ae1 (F i) (f j)) x := by
    simp only [a6P.dcf, kJ, fO i hx,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
  simp only [a3c, hterm]
  exact Finset.sum_comm
theorem ad1C {aXm : Type*} (s : Finset aXm)
    {U : Set M} (hU : IsOpen U) (c q : aXm → M → ℝ)
    (hc : ∀ j ∈ s, Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (c j) U)
    (hq : ∀ j ∈ s, Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (q j) U)
    {x : M} (hx : x ∈ U) :
    (∑ j ∈ s, c j x * a3c F d (q j) x) =
      a3c F d (fun y => ∑ j ∈ s, c j y * q j y) x -
        (∑ j ∈ s, q j x * a3c F d (c j) x) +
        2 * ∑ j ∈ s, ∑ i,
          ae1 (F i) (c j) x * ae1 (F i) (q j) x := by
  have heq :
      a3c F d (fun y => ∑ j ∈ s, c j y * q j y) x =
        ∑ j ∈ s, (c j x * a3c F d (q j) x +
          q j x * a3c F d (c j) x -
            2 * ∑ i, ae1 (F i) (c j) x * ae1 (F i) (q j) x) := by
    rw [o7W F d s hU (fun j y => c j y * q j y)
      (fun j hj => (hc j hj).mul (hq j hj)) hx]
    exact Finset.sum_congr rfl (fun j hj => ad1B F d hU (hc j hj) (hq j hj) hx)
  rw [heq]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring
private theorem ad1D (h : alv (n := n) (M := M))
    (V W : (x : M) → Qb (𝓡 n) x) {U : Set M}
    (hV : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun x => (⟨x, V x⟩ : Qw (𝓡 n) M)) U)
    (hW : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun x => (⟨x, W x⟩ : Qw (𝓡 n) M)) U) :
    Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => h x (V x) (W x)) U := by
  have hpair := h.contMDiff.contMDiffOn.clm_bundle_apply₂ hV hW
  intro x hx
  exact (Bundle.contMDiffWithinAt_totalSpace.mp (hpair x hx)).2
def fR6 (g : RiemannianMetric n M)
    (V W : (x : M) → Qb (𝓡 n) x) (ab : iota × iota) (x : M) : ℝ :=
  g.inner x (F ab.1 x) (V x) * g.inner x (F ab.2 x) (W x)
theorem o8k (g : RiemannianMetric n M)
    (hF : ∀ (x : M) (v : Qb (𝓡 n) x), (∑ i, g.inner x (F i x) v • F i x) = v)
    (h : alv (n := n) (M := M))
    (V W : (x : M) → Qb (𝓡 n) x) {U : Set M} (hU : IsOpen U)
    (hV : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun x => (⟨x, V x⟩ : Qw (𝓡 n) M)) U)
    (hW : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun x => (⟨x, W x⟩ : Qw (𝓡 n) M)) U)
    {x : M} (hx : x ∈ U) :
    bdV F d g h x (V x) (W x) =
      a3c F d (fun y => h y (V y) (W y)) x -
        (∑ ab : iota × iota, aps F h ab x *
          a3c F d (fR6 F g V W ab) x) +
        2 * ∑ ab : iota × iota, ∑ i,
          ae1 (F i) (fR6 F g V W ab) x *
            ae1 (F i) (aps F h ab) x := by
  have hc (ab : iota × iota) : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fR6 F g V W ab) U :=
    ad1D (eFS g (F ab.1) (F ab.2)) V W hV hW
  have hq (ab : iota × iota) : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (aps F h ab) U :=
    (bC3 F h ab).contMDiffOn
  have lBx :
      (fun y => ∑ ab : iota × iota, fR6 F g V W ab y * aps F h ab y) =
        (fun y => h y (V y) (W y)) := by
    funext y
    have hid := congrArg (fun L => L (V y) (W y)) (ilp g F hF h y)
    rw [fjc] at hid
    convert hid using 1
    apply Finset.sum_congr rfl
    intro ab _
    change (g.inner y (F ab.1 y) (V y) * g.inner y (F ab.2 y) (W y)) *
      h y (F ab.1 y) (F ab.2 y) =
        h y (F ab.1 y) (F ab.2 y) * g.inner y (F ab.1 y) (V y) *
          g.inner y (F ab.2 y) (W y)
    ring
  have aro := ad1C F d Finset.univ hU
    (fR6 F g V W) (aps F h) (fun ab _ => hc ab) (fun ab _ => hq ab) hx
  rw [lBx] at aro
  calc
    _ = ∑ ab : iota × iota, fR6 F g V W ab x *
        a3c F d (aps F h ab) x := by
      change c1N g F x (eFY F d h x) (V x) (W x) = _
      rw [fjc]
      apply Finset.sum_congr rfl
      intro ab _
      change a3c F d (aps F h ab) x * g.inner x (F ab.1 x) (V x) *
        g.inner x (F ab.2 x) (W x) =
          (g.inner x (F ab.1 x) (V x) * g.inner x (F ab.2 x) (W x)) *
            a3c F d (aps F h ab) x
      ring
    _ = _ := aro
theorem fRG (g : RiemannianMetric n M) (ab cd : iota × iota) :
    Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => cus g F x ab cd) :=
  (cmL (cIX g) (F cd.1) (F ab.1)).mul
    (cmL (cIX g) (F cd.2) (F ab.2))
def d9O (g : RiemannianMetric n M) (x : M)
    (q : Coefficients iota) (dq : bZk iota) (ab : iota × iota) : ℝ :=
  (∑ cd : iota × iota, q cd * a3c F d
    (fun y => cus g F y ab cd) x) -
  2 * ∑ cd : iota × iota, ∑ i,
    ae1 (F i) (fun y => cus g F y ab cd) x * dq (i, cd)
theorem adX5 (g : RiemannianMetric n M)
    (hF : ∀ (x : M) (v : Qb (𝓡 n) x), (∑ i, g.inner x (F i x) v • F i x) = v)
    (h : alv (n := n) (M := M)) (ab : iota × iota) (x : M) :
    a3c F d (aps F h ab) x =
      probes F (bdV F d g h) x ab +
        d9O F d g x (probes F h x) (cSd F h x) ab := by
  have xO := o8k F d g hF h
    (F ab.1) (F ab.2) isOpen_univ (F ab.1).contMDiff.contMDiffOn
      (F ab.2).contMDiff.contMDiffOn (Set.mem_univ x)
  change probes F (bdV F d g h) x ab =
    a3c F d (aps F h ab) x -
      (∑ cd : iota × iota, (probes F h x) cd * a3c F d
        (fun y => cus g F y ab cd) x) +
      2 * ∑ cd : iota × iota, ∑ i,
        ae1 (F i) (fun y => cus g F y ab cd) x *
          (cSd F h x) (i, cd) at xO
  unfold d9O
  linarith only [xO]
local notation "ModelE" => EuclideanSpace ℝ (Fin n)
private theorem nzT (p : M)
    (V : akQ (n := n) (M := M)) {f : M → ℝ}
    (hf : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (chartAt ModelE p).source)
    {z : ModelE} (hz : z ∈ (chartAt ModelE p).target) :
    ae1 V f ((chartAt ModelE p).symm z) =
      fderiv ℝ (f ∘ (chartAt ModelE p).symm) z (af5 p V z) := by
  let e : Qv M ModelE := chartAt ModelE p
  have he : e.MDifferentiable (𝓡 n) 𝓘(ℝ, ModelE) := mdifferentiable_chart (I := 𝓡 n) p
  have hinv := he.symm_comp_deriv (e.map_target hz)
  rw [e.right_inv hz] at hinv
  have dlI : mfderiv 𝓘(ℝ, ModelE) (𝓡 n) e.symm z (af5 p V z) =
      V (e.symm z) := by
    exact congrArg (fun L : Qb (𝓡 n) (e.symm z) →L[ℝ]
      Qb (𝓡 n) (e.symm z) => L (V (e.symm z))) hinv
  have hfd := (hf.contMDiffAt (e.open_source.mem_nhds (e.map_target hz))).mdifferentiableAt
    (by simp)
  have hchain := mfderiv_comp_apply z hfd (he.mdifferentiableAt_symm hz) (af5 p V z)
  rw [mfderiv_eq_fderiv] at hchain
  exact (hchain.trans (congrArg (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (e.symm z)) dlI)).symm
private theorem ad1E (p : M)
    (V : akQ (n := n) (M := M)) {f : M → ℝ}
    (hf : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (chartAt ModelE p).source)
    {z : ModelE} (hz : z ∈ (chartAt ModelE p).target) :
    ae1 V (ae1 V f) ((chartAt ModelE p).symm z) =
      fderiv ℝ (fderiv ℝ (f ∘ (chartAt ModelE p).symm)) z
        (af5 p V z) (af5 p V z) +
      fderiv ℝ (f ∘ (chartAt ModelE p).symm) z
        (fderiv ℝ (af5 p V) z (af5 p V z)) := by
  let e : Qv M ModelE := chartAt ModelE p
  have mc3 : Qu ℝ ∞ (f ∘ e.symm) e.target :=
    (hf.comp (contMDiffOn_chart_symm (I := 𝓡 n) (x := p)) e.symm.mapsTo).contDiffOn
  have hH := ((mc3.fderiv_of_isOpen (m := ∞) e.open_target (by simp)).contDiffAt
    (e.open_target.mem_nhds hz)).differentiableAt (by simp)
  have hV := ((i9p p V).contDiffAt
    (e.open_target.mem_nhds hz)).differentiableAt (by simp)
  have heq : (ae1 V f ∘ e.symm) =ᶠ[𝓝 z]
      (fun y => fderiv ℝ (f ∘ e.symm) y (af5 p V y)) := by
    filter_upwards [e.open_target.mem_nhds hz] with y hy
    exact nzT p V hf hy
  rw [nzT p V
    (kBe e.open_source hf V) hz, heq.fderiv_eq,
    fderiv_clm_apply hH hV]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  exact add_comm _ _
theorem ad1F (g : RiemannianMetric n M)
    (hF : ∀ (x : M) (v : Qb (𝓡 n) x), (∑ i, g.inner x (F i x) v • F i x) = v)
    (p : M) {z : ModelE} (hz : z ∈ (chartAt ModelE p).target)
    (B : ModelE →L[ℝ] ModelE →L[ℝ] ℝ) :
    (∑ a, B (af5 p (F a) z) (af5 p (F a) z)) =
      ∑ i : Fin n, ∑ j : Fin n,
        (anS.bTv g p z)⁻¹ i j *
          B ((PiLp.basisFun 2 ℝ (Fin n)) i) ((PiLp.basisFun 2 ℝ (Fin n)) j) := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let e : Qv M ModelE := chartAt ModelE p
  let x : M := e.symm z
  have hx : x ∈ e.source := e.map_target hz
  let J := anS.doV p x hx
  let b := anS.boQ p x hx
  have hJ : (J : Qb (𝓡 n) x →L[ℝ] ModelE) =
      mfderiv (𝓡 n) 𝓘(ℝ, ModelE) e x :=
    (anS.gBG p x hx).trans
      (hasMFDerivAt_extChartAt (I := 𝓡 n) hx).mfderiv
  have hJF (a : iota) : J (F a x) = af5 p (F a) z :=
    congrArg (fun L : Qb (𝓡 n) x →L[ℝ] ModelE => L (F a x)) hJ
  have hJb (a : Fin n) : J (b a) = (PiLp.basisFun 2 ℝ (Fin n)) a := by
    change J (J.symm ((PiLp.basisFun 2 ℝ (Fin n)) a)) = _
    exact J.apply_symm_apply _
  have acN : Matrix.gram ℝ b = anS.bTv g p z := by
    have wL : (extChartAt (𝓡 n) p).symm z = x := rfl
    ext a c
    change g.inner x (b a) (b c) =
      g.inner ((extChartAt (𝓡 n) p).symm z)
        (anS.oX p a ((extChartAt (𝓡 n) p).symm z))
        (anS.oX p c ((extChartAt (𝓡 n) p).symm z))
    rw [wL, anS.bMh p x hx a,
      anS.bMh p x hx c]
  have htrace := fjv.adYB
    (fun a => F a x) (hF x) (g.orthonormalBasis x) b
    (B.bilinearComp (J : Qb (𝓡 n) x →L[ℝ] ModelE)
      (J : Qb (𝓡 n) x →L[ℝ] ModelE))
  change (∑ a, B (J (F a x)) (J (F a x))) =
    ∑ i, ∑ j, (Matrix.gram ℝ b)⁻¹ i j * B (J (b i)) (J (b j)) at htrace
  simpa only [hJF, hJb, acN] using htrace
def kAV (p : M) (f : M → ℝ) (z : ModelE) : ℝ :=
  ∑ a,
    (fderiv ℝ (f ∘ (chartAt ModelE p).symm) z
      (fderiv ℝ (af5 p (F a)) z (af5 p (F a) z)) +
    d.d9V (F a) ((chartAt ModelE p).symm z) *
      fderiv ℝ (f ∘ (chartAt ModelE p).symm) z (af5 p (F a) z))
theorem adX3 (g : RiemannianMetric n M)
    (hF : ∀ (x : M) (v : Qb (𝓡 n) x), (∑ i, g.inner x (F i x) v • F i x) = v)
    (p : M) {f : M → ℝ}
    (hf : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (chartAt ModelE p).source)
    {z : ModelE} (hz : z ∈ (chartAt ModelE p).target) :
    a3c F d f ((chartAt ModelE p).symm z) =
      -(∑ i : Fin n, ∑ j : Fin n,
        (anS.bTv g p z)⁻¹ i j *
          fderiv ℝ (fderiv ℝ (f ∘ (chartAt ModelE p).symm)) z
            ((PiLp.basisFun 2 ℝ (Fin n)) i) ((PiLp.basisFun 2 ℝ (Fin n)) j)) -
        kAV F d p f z := by
  classical
  rw [← ad1F F g hF p hz]
  unfold a3c kAV
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  unfold a6P.dcf
  rw [ad1E p (F a) hf hz,
    nzT p (F a) hf hz]
  ring
def lBy {g0 g : RiemannianMetric n M}
    (D : aO g) (B : aO g0)
    (h : alv (n := n) (M := M)) (x : M)
    (v w : Qb (𝓡 n) x) : ℝ :=
  bdV F d g0 h x v w - 2 * D.e4 x v w +
    anS.cun D (anS.btI D B) x v w
def fjw {g0 g : RiemannianMetric n M}
    (D : aO g) (B : aO g0)
    (h : alv (n := n) (M := M)) : alv (n := n) (M := M) :=
  bdV F d g0 h + anS.baQ D B
@[simp] theorem v1D {g0 g : RiemannianMetric n M}
    (D : aO g) (B : aO g0)
    (h : alv (n := n) (M := M)) (x : M)
    (v w : Qb (𝓡 n) x) :
    fjw F d D B h x v w = lBy F d D B h x v w := by
  change bdV F d g0 h x v w +
    anS.baQ D B x v w = _
  rw [anS.fRu]
  unfold lBy
  ring
theorem o9o {g0 g : RiemannianMetric n M}
    (D : aO g) (B : aO g0)
    (h : alv (n := n) (M := M))
    (hsymm : ∀ (x : M) (v w : Qb (𝓡 n) x), h x v w = h x w v)
    (x : M) (v w : Qb (𝓡 n) x) :
    fjw F d D B h x v w = fjw F d D B h x w v := by
  change bdV F d g0 h x v w + anS.baQ D B x v w =
    bdV F d g0 h x w v + anS.baQ D B x w v
  rw [doS F d g0 h hsymm x v w,
    anS.dC1 D B x v w]
end ad1y
end PoincareMT.aw8
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Filter
open scoped Topology
namespace PoincareMT.abq.Alexandrov
variable {E : Type*} [Qi E] [InnerProductSpace ℝ E]
theorem sAt
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (hB : Qr ℝ B x) (hinv : (B x).IsInvertible)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, B y a b = B y b a)
    (afr : ∀ᶠ y in 𝓝 x, ∀ w, B y y w = inner ℝ y w) :
    ajp B x x x = 0 ∧
      ∀ w, B x (ajp B x x w) x = 0 := by
  have hd (d w : E) : fderiv ℝ B x d x w + B x d w = inner ℝ d w := by
    have hl := (hB.hasFDerivAt.clm_apply (hasFDerivAt_id x)).clm_apply
      (hasFDerivAt_const w x)
    have hr := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_const w x)
    have heq : (fun y => B y y w) =ᶠ[𝓝 x] (fun y => inner ℝ y w) :=
      afr.mono fun y hy => hy w
    have h := congrArg (fun L : E →L[ℝ] ℝ => L d)
      (hl.fderiv.symm.trans (heq.fderiv_eq.trans hr.fderiv))
    simpa only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply,
      zero_apply, map_zero, zero_add, add_zero, id_eq, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, inner_zero_right, add_comm] using h
  have h1 (w : E) : fderiv ℝ B x x x w = 0 := by
    have h := hd x w
    rw [afr.self_of_nhds w] at h
    linarith
  have h2 (w : E) : fderiv ℝ B x w x x = 0 := by
    have h := hd w x
    rw [hsymm.self_of_nhds w x, afr.self_of_nhds w, real_inner_comm x w] at h
    linarith
  have hds (d v w : E) : fderiv ℝ B x d v w = fderiv ℝ B x d w v := by
    have happ (v w : E) : fderiv ℝ (fun y => B y v w) x d =
        fderiv ℝ B x d v w := by
      have h := ((hB.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).clm_apply
        (hasFDerivAt_const w x)).fderiv
      simpa only [ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply] using congrArg (fun L => L d) h
    rw [← happ v w, ← happ w v]
    have heq : (fun y => B y v w) =ᶠ[𝓝 x] (fun y => B y w v) :=
      hsymm.mono fun y hy => hy v w
    exact congrArg (fun L : E →L[ℝ] ℝ => L d) heq.fderiv_eq
  constructor
  · change (B x).inverse (asL (fderiv ℝ B x) x x) = 0
    have hk : asL (fderiv ℝ B x) x x = 0 := by
      ext w
      simp only [asL, smul_apply, add_apply, sub_apply,
        ContinuousLinearMap.flip_apply, smul_eq_mul, zero_apply]
      rw [hds x w x, h1, h2]
      ring
    rw [hk, map_zero]
  · intro w
    have hm := djO hB hinv hsymm x x w
    have hs := cqW hB hsymm w x
    simp only [cem] at hs
    rw [h2, hs, hsymm.self_of_nhds x (ajp B x x w)] at hm
    linarith
theorem sAu
    (B : E →L[ℝ] E →L[ℝ] ℝ) (G : E →L[ℝ] E) {x : E} {k : ℝ}
    (hx : x ≠ 0) (hB : ∀ v w, B v w = B w v)
    (afr : ∀ w, B x w = inner ℝ x w)
    (hGx : G x = 0) (sAv : ∀ w, B (G w) x = 0)
    (hbound : ∀ w, B (w + G w) w ≤ k * B w w) (w : E) :
    B (w + G w) w ≤ k * B w w +
      (1 - k) * (inner ℝ x w) ^ 2 / ‖x‖ ^ 2 := by
  let α : ℝ := inner ℝ x w / ‖x‖ ^ 2
  have hnorm : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hdiag : B x x = ‖x‖ ^ 2 := by rw [afr, real_inner_self_eq_norm_sq]
  have mD : B w x = inner ℝ x w := by rw [hB, afr]
  have hG : G (w - α • x) = G w := by simp [map_sub, hGx]
  have h := hbound (w - α • x)
  rw [hG] at h
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, map_add, add_apply,
    hdiag, mD, afr, sAv] at h
  have hα : α * ‖x‖ ^ 2 = inner ℝ x w := div_mul_cancel₀ _ hnorm
  have sAw : α * inner ℝ x w = (inner ℝ x w) ^ 2 / ‖x‖ ^ 2 := by
    dsimp [α]
    ring
  simp only [hα, sub_self, zero_add, mul_zero, sub_zero] at h
  rw [sAw, mul_sub] at h
  simp only [map_add, add_apply]
  rw [mul_div_assoc, sub_mul, one_mul]
  linarith only [h]
end PoincareMT.abq.Alexandrov
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.Conjugate
open aOe ah8 abq cen
open aRH Poincare.ODE.Jacobi
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option maxHeartbeats 1000000 in
theorem sAC
    (D : aO g) {q : ℝ → M} {I : Set ℝ}
    {J : (t : ℝ) → Qb (𝓡 n) (q t)} {a b C : ℝ}
    (ha : a < 0) (hb : 1 < b)
    (hI : IsOpen I) (ow : g.og q I) (hsub : Icc a b ⊆ I)
    (hJ : ∀ t ∈ I, Qo ℝ ∞ (af5 q (q t) J) t)
    (hjac : ∀ t ∈ Icc (0 : ℝ) 1,
      afs g q (afs g q J 1) 1 t =
        -D.curvature (q t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1))
    (hJ0 : J 0 = 0) (hC : 0 < C)
    (oM : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (q t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) = C)
    (hmin : g.edist (q 0) (q 1) = ENNReal.ofReal C)
    (hsec : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v : Qb (𝓡 n) (q t),
      -1 ≤ D.oH (q t) u v) :
    g.inner (q 1) (afs g q J 1 1) (J 1) ≤
      (C * Real.cosh C / Real.sinh C) * g.inner (q 1) (J 1) (J 1) := by
  classical
  have hab : a < b := ha.trans (zero_lt_one.trans hb)
  have h01 : Icc (0 : ℝ) 1 ⊆ Ioo a b :=
    fun t ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have avn : Icc (0 : ℝ) 1 ⊆ Icc a b := h01.trans Ioo_subset_Icc_self
  have hq : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I :=
    fun t ht => (Conjugate.Realization.aVh ow ht).contMDiffWithinAt
  have hqt := fun t ht => hq.contMDiffAt (hI.mem_nhds (show t ∈ I from ht))
  obtain ⟨P, hi, hP, hp⟩ := d2Y g hab hI hq hsub
  let A := coefficient g q P
  let R := fun t => if t ∈ Ioo a b then A t else 0
  let y := fun t => (P t).inverse (J t)
  let v := fun t => (P t).inverse (afs g q J 1 t)
  have hRt (t : ℝ) (ht : t ∈ Ioo a b) : R t = A t := if_pos ht
  have hAt (t : ℝ) (ht : t ∈ Icc a b) (u : Qa ℝ (Fin n)) :
      A t u = (P t).inverse (D.curvature (q t) (P t u)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) :=
    djQ D P (mem_extChartAt_source _) (hqt t (hsub ht)) u
  have hRc : Qh R (Icc 0 1) := by
    intro t ht
    have hs := cGb D hI hq (hsub (avn ht))
      (hi t (avn ht)) (fun u => (hP t (avn ht) u).1)
    have heq : R =ᶠ[𝓝 t] A := by
      filter_upwards [isOpen_Ioo.mem_nhds (h01 ht)] with s hs
      exact hRt s hs
    exact (hs.congr_of_eventuallyEq heq).continuousAt.continuousWithinAt
  have hRs : ∀ t, ∀ u w : Qa ℝ (Fin n),
      inner ℝ (R t u) w = inner ℝ u (R t w) := by
    intro t u w
    by_cases ht : t ∈ Ioo a b
    · have ht' := Ioo_subset_Icc_self ht
      rw [hRt t ht, ← hp t ht', ← hp t ht', hAt t ht', hAt t ht',
        (hi t ht').self_apply_inverse, (hi t ht').self_apply_inverse]
      exact g7t D _ _ _ _
    · simp only [R, if_neg ht, zero_apply, inner_zero_left, inner_zero_right]
  have hRn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : Qa ℝ (Fin n),
      -(C ^ 2) * inner ℝ u u ≤ inner ℝ (R t u) u := by
    intro t ht u
    rw [hRt t (h01 ht), ← hp t (avn ht), ← hp t (avn ht), hAt t (avn ht),
      (hi t (avn ht)).self_apply_inverse]
    let T := mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1
    have kq := D.nPs
      (q t) (show (0 : ℝ) ≤ 1 by norm_num) (hsec t ht) (P t u) T
    have hnonneg : 0 ≤ g.inner (q t) T T := by
      by_cases hT : T = 0
      · simp [hT]
      · exact (g.pos (q t) T hT).le
    have hsq := congrArg (fun s : ℝ => s ^ 2) (oM t ht)
    change g.cV (q t) T ^ 2 = C ^ 2 at hsq
    rw [RiemannianMetric.cV, Real.sq_sqrt hnonneg] at hsq
    rw [hsq] at kq
    nlinarith only [kq]
  have hyd (t : ℝ) (ht : t ∈ Icc a b) : Qn y (v t) t :=
    bZL g hab ht hi (hqt t (hsub ht))
      (hP t ht) ((hJ t (hsub ht)).differentiableAt (by simp))
  have hys : Qu ℝ ∞ y (Ioo a b) := by
    intro t ht
    exact (emX (hi t (Ioo_subset_Icc_self ht))
      (hqt t (hsub (Ioo_subset_Icc_self ht)))
      (fun u => (hP t (Ioo_subset_Icc_self ht) u).1)
      (hJ t (hsub (Ioo_subset_Icc_self ht)))).contDiffWithinAt
  have adR : aWV R 0 1 y v := by
    constructor
    · exact fun t ht => (hyd t (avn ht)).hasDerivWithinAt
    · intro t ht
      have hDJ := djR g hI hq hJ
        (hsub (avn ht)) (mem_extChartAt_source _)
      have hd := bZL g hab (avn ht) hi
        (hqt t (hsub (avn ht))) (hP t (avn ht))
        (hDJ.differentiableAt (by simp))
      rw [hjac t ht, map_neg] at hd
      have heq := hAt t (avn ht) ((P t).inverse (J t))
      rw [(hi t (avn ht)).self_apply_inverse] at heq
      rw [← heq, ← hRt t (h01 ht)] at hd
      exact hd.hasDerivWithinAt
  have hy0 : y 0 = 0 := by simp [y, hJ0]
  have dMj : Real.sinh C ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hC)
  let z : ℝ → Qa ℝ (Fin n) :=
    fun t => (Real.sinh (C * t) / Real.sinh C) • y 1
  let w : ℝ → Qa ℝ (Fin n) :=
    fun t => (C * Real.cosh (C * t) / Real.sinh C) • y 1
  have hzd (t : ℝ) : Qn z (w t) t := by
    simpa [z, w, mul_comm] using
      (((hasDerivAt_id t).const_mul C).sinh.div_const (Real.sinh C)).smul_const (y 1)
  have hzs : ContDiff ℝ ∞ z := by dsimp [z]; fun_prop
  have hwc : Continuous w := by dsimp [w]; fun_prop
  let W : ℝ → Qa ℝ (Fin n) := y - z
  let W' : ℝ → Qa ℝ (Fin n) := v - w
  let V : ℝ → Qa ℝ (Fin n) := fun t => P t (W t)
  have hWs : Qu ℝ ∞ W (Ioo a b) := hys.sub hzs.contDiffOn
  have hWd (t : ℝ) (ht : t ∈ Icc a b) : deriv W t = W' t :=
    ((hyd t ht).sub (hzd t)).deriv
  have hVs : ∀ t ∈ Ioo a b, Qo ℝ ∞ (af5 q (q t) V) t := by
    intro t ht
    exact d2Z (fun u => (hP t (Ioo_subset_Icc_self ht) u).1)
      (hWs.contDiffAt (isOpen_Ioo.mem_nhds ht))
  have hindex := Realization.fDa g D
    (a := 0) (c := 1 / 2) (b := 1) (by norm_num) (by norm_num)
    isOpen_Ioo h01 (fun t ht => ow t (hsub (Ioo_subset_Icc_self ht)))
    hVs hVs rfl (by simp [V, W, z, hy0]) (by simp [V, W, z, dMj]) hC oM
    (by simpa only [sub_zero, one_mul] using hmin)
  have heq (t : ℝ) (ht : t ∈ Icc 0 1) :
      a7s g D q V t = a0m R W W' W W' t := by
    rw [e9b D (h01 ht) hi (hqt t (hsub (avn ht)))
      (hP t (avn ht)) (hp t (avn ht))
      (hWs.contDiffAt (isOpen_Ioo.mem_nhds (h01 ht)))]
    simp only [a0m, hWd t (avn ht), hRt t (h01 ht), A]
  have hWc : Qh W (Icc 0 1) := hWs.continuousOn.mono h01
  have d20 : Qh W' (Icc 0 1) :=
    adR.continuousOn_snd.sub hwc.continuousOn
  have hIc : Qh (a7s g D q V) (Icc 0 1) :=
    (g7u hRc hWc d20 hWc d20).congr
      (fun t ht => heq t ht)
  have hIi : Qz (a7s g D q V) volume 0 1 :=
    hIc.intervalIntegrable_of_Icc zero_le_one
  have bRV : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have bHG : (1 / 2 : ℝ) ≤ 1 := by norm_num
  rw [intervalIntegral.integral_add_adjacent_intervals
    (hIi.mono_set (by
      simpa only [uIcc_of_le bRV, uIcc_of_le zero_le_one] using
        Icc_subset_Icc le_rfl bHG))
    (hIi.mono_set (by
      simpa only [uIcc_of_le bHG, uIcc_of_le zero_le_one] using
        Icc_subset_Icc bRV le_rfl))] at hindex
  have hidx : 0 ≤ aXM R 0 1 W W' W W' := by
    convert hindex using 1
    exact intervalIntegral.integral_congr fun t ht =>
      (heq t (by simpa only [uIcc_of_le zero_le_one] using ht)).symm
  have hbound := adR.sAG
    hC hRc hRs hRn hy0 hidx
  have ht1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hvP : P 1 (v 1) = afs g q J 1 1 := by
    simp only [v]
    exact (hi 1 (avn ht1)).self_apply_inverse _
  have hyP : P 1 (y 1) = J 1 := by
    simp only [y]
    exact (hi 1 (avn ht1)).self_apply_inverse _
  calc
    g.inner (q 1) (afs g q J 1 1) (J 1) =
        inner ℝ (v 1) (y 1) := by rw [← hvP, ← hyP, hp 1 (avn ht1)]
    _ ≤ (C * Real.cosh C / Real.sinh C) * inner ℝ (y 1) (y 1) := hbound
    _ = (C * Real.cosh C / Real.sinh C) * g.inner (q 1) (J 1) (J 1) := by
      rw [← hyP, hp 1 (avn ht1)]
end PoincareMT.Conjugate
end
end
section
noncomputable section
open Set Function TopologicalSpace Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle Topology BigOperators InnerProductSpace
namespace PoincareMT.RiemannianMetric
variable {m k : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin (m + k))) M]
  [Qe (𝓡 (m + k)) ∞ M]
local instance aeWK :
    Fact (Module.finrank ℝ (Qa ℝ (Fin (m + k))) = m + k) :=
  ⟨finrank_euclideanSpace_fin⟩
theorem sxx
    {f : M → Fin k → ℝ}
    (hf : ContMDiff (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) ∞ f) (U : Opens M)
    (hreg : ∀ y ∈ U, Surjective (mfderiv (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) f y))
    (c : Fin k → ℝ) {g : RiemannianMetric (m + k) M} (D : aO g)
    {φ : M → ℝ} (hφ : ContMDiff (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ φ)
    (x : afj f U c) :
    letI := ajb (m := m) hf U hreg c
    letI := akU (m := m) hf U hreg c
    let h := aoz hf U hreg c g
    let p := abe f U c x
    let dι := mfderiv (𝓡 m) (𝓡 (m + k)) (abe f U c) x
    ∃ a : Fin k → ℝ,
      (∀ i, g.inner p (g.gradient φ p) (g.gradient (fun y => f y i) p) =
        ∑ j, a j * g.inner p (g.gradient (fun y => f y j) p)
          (g.gradient (fun y => f y i) p)) ∧
      ∀ u v : TangentSpace (𝓡 m) x,
        h.abj.k8 (φ ∘ abe f U c) x u v =
          D.k8 φ p (dι u) (dι v) -
          ∑ i, a i * D.k8 (fun y => f y i) p (dι u) (dι v) := by
  let := ajb (m := m) hf U hreg c
  let := akU (m := m) hf U hreg c
  let h := aoz hf U hreg c g
  let p := abe f U c x
  let dι := mfderiv (𝓡 m) (𝓡 (m + k)) (abe f U c) x
  change ∃ a : Fin k → ℝ, _
  obtain ⟨a, ha, hH⟩ :=
    sxz hf U hreg c D hφ x
  refine ⟨a, ?_, hH⟩
  intro i
  have hz (v : TangentSpace (𝓡 m) x) :
      g.inner p (g.gradient (fun y => f y i) p) (dι v) = 0 := by
    rw [g.aha]
    have hcomp := mvfderiv_comp x
      ((contMDiff_pi_space.mp hf i p).mdifferentiableAt (by simp))
      ((aF1 (m := m) hf U hreg c x).mdifferentiableAt (by simp))
    have he : ((fun y => f y i) ∘ abe f U c) = fun _ => c i := by
      funext z
      exact congrFun z.2 i
    rw [he, mvfderiv_const] at hcomp
    exact (congrArg (fun A => A v) hcomp).symm
  change g.inner p (g.gradient φ p) (g.gradient (fun y => f y i) p) = _
  rw [ha]
  simp only [map_add, add_apply, map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
  have hz' : g.inner p (dι (h.gradient (φ ∘ abe f U c) x))
      (g.gradient (fun y => f y i) p) = 0 := by
    rw [g.symm]
    exact hz _
  rw [hz', zero_add]
theorem nNX
    {f : M → Fin k → ℝ}
    (hf : ContMDiff (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) ∞ f) (U : Opens M)
    (hreg : ∀ y ∈ U, Surjective (mfderiv (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) f y))
    (c : Fin k → ℝ) {g : RiemannianMetric (m + k) M} (D : aO g)
    {φ : M → ℝ} (hφ : ContMDiff (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ φ)
    (x : afj f U c)
    (w : Fin k → TangentSpace (𝓡 (m + k)) (abe f U c x))
    {δ ε β B : ℝ} (hδ : 0 ≤ δ) (aqE : δ < 1 / 2)
    (cQ : (k : ℝ) * δ < (1 - 2 * δ) ^ 2) (hε : 0 ≤ ε) (hβ : 0 ≤ β)
    (hw : ∀ i, g.cV (abe f U c x) (w i) ≤ 1)
    (atY : ∀ i, g.inner (abe f U c x)
      (g.gradient (fun y => f y i) (abe f U c x)) (w i) ≤ -1 + 2 * δ)
    (mD : ∀ i j, i ≠ j → |g.inner (abe f U c x)
      (g.gradient (fun y => f y i) (abe f U c x))
      (g.gradient (fun y => f y j) (abe f U c x))| ≤ δ)
    (aJw : ∀ i j, i ≠ j → g.inner (abe f U c x)
      (g.gradient (fun y => f y i) (abe f U c x))
      (g.gradient (fun y => f y j) (abe f U c x)) ≤ 0)
    (hpair : ∀ i, -ε ≤ g.inner (abe f U c x)
      (g.gradient φ (abe f U c x))
      (g.gradient (fun y => f y i) (abe f U c x)) ∧
      g.inner (abe f U c x) (g.gradient φ (abe f U c x))
        (g.gradient (fun y => f y i) (abe f U c x)) ≤ 0)
    (hH : ∀ i v, D.k8 (fun y => f y i) (abe f U c x) v v ≤
      β * g.inner (abe f U c x) v v)
    (hHφ : ∀ v, D.k8 φ (abe f U c x) v v ≤
      B * g.inner (abe f U c x) v v) :
    letI := ajb (m := m) hf U hreg c
    letI := akU (m := m) hf U hreg c
    let h := aoz hf U hreg c g
    ∀ u : TangentSpace (𝓡 m) x,
      h.abj.k8 (φ ∘ abe f U c) x u u ≤
        (B + β * (k : ℝ) * ε / ((1 - 2 * δ) ^ 2 - (k : ℝ) * δ)) * h.inner x u u := by
  let := ajb (m := m) hf U hreg c
  let := akU (m := m) hf U hreg c
  let h := aoz hf U hreg c g
  let p := abe f U c x
  let dι := mfderiv (𝓡 m) (𝓡 (m + k)) (abe f U c) x
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m + k)) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨a, ha, hres⟩ :=
    sxx hf U hreg c D hφ x
  let A (i j : Fin k) := g.inner p (g.gradient (fun y => f y j) p)
    (g.gradient (fun y => f y i) p)
  have hdiag (i : Fin k) : (1 - 2 * δ) ^ 2 ≤ A i i := by
    have hn := Poincare.apI.e8S
      (g.gradient (fun y => f y i) p) (w i) (hw i) (atY i)
    change (1 - 2 * δ) ^ 2 ≤ ⟪g.gradient (fun y => f y i) p,
      g.gradient (fun y => f y i) p⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
    exact (sq_le_sq₀ (by linarith : 0 ≤ 1 - 2 * δ) (norm_nonneg _)).mpr hn
  have nOy (i j : Fin k) (hij : i ≠ j) : |A i j| ≤ δ := mD j i hij.symm
  have nOz (i j : Fin k) (hij : i ≠ j) : A i j ≤ 0 := aJw j i hij.symm
  have hpos : 0 < (1 - 2 * δ) ^ 2 - (Fintype.card (Fin k) : ℝ) * δ := by
    simpa only [Fintype.card_fin] using sub_pos.mpr cQ
  have hAa (i : Fin k) : (∑ j, A i j * a j) =
      g.inner p (g.gradient φ p) (g.gradient (fun y => f y i) p) := by
    simpa only [A, mul_comm] using (ha i).symm
  have atw := Poincare.apI.kHg
    A a hδ hdiag nOy nOz hpos (fun i => by rw [hAa]; exact (hpair i).2)
  have habs := Poincare.apI.swh
    A a hδ hε hdiag nOy nOz hpos (fun i => by
      rw [hAa, abs_of_nonpos (hpair i).2]
      linarith [(hpair i).1])
  have hsum : (∑ i, |a i|) ≤ (k : ℝ) * ε / ((1 - 2 * δ) ^ 2 - (k : ℝ) * δ) := by
    simpa only [Fintype.card_fin] using habs
  change ∀ u : TangentSpace (𝓡 m) x, _
  intro u
  have hq : 0 ≤ g.inner p (dι u) (dι u) := by
    change 0 ≤ ⟪(dι u : TangentSpace (𝓡 (m + k)) p), dι u⟫_ℝ
    exact real_inner_self_nonneg
  have hterm (i : Fin k) :
      -(a i * D.k8 (fun y => f y i) p (dι u) (dι u)) ≤
        |a i| * (β * g.inner p (dι u) (dι u)) := by
    rw [neg_mul_eq_neg_mul, ← abs_of_nonpos (atw i)]
    exact mul_le_mul_of_nonneg_left (hH i (dι u)) (abs_nonneg _)
  rw [hres u u, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  calc
    _ ≤ B * g.inner p (dι u) (dι u) +
        ∑ i, |a i| * (β * g.inner p (dι u) (dι u)) :=
      add_le_add (hHφ (dι u)) (Finset.sum_le_sum fun i _ => hterm i)
    _ = (B + β * ∑ i, |a i|) * g.inner p (dι u) (dι u) := by
      rw [← Finset.sum_mul]
      ring
    _ ≤ (B + β * ((k : ℝ) * ε / ((1 - 2 * δ) ^ 2 - (k : ℝ) * δ))) *
        g.inner p (dι u) (dι u) :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hβ)) hq
    _ = _ := by
      rw [dMc]
      dsimp only [p, dι]
      ring
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology InnerProductSpace BigOperators
namespace PoincareMT.aO
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
universe u
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qd (Qa ℝ (Fin n)) M]
  [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
theorem av9₉₉
    (D : aO g) (D' : aO h)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ u v : Qb (𝓡 n) y,
      g.inner y u v = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    {x : M} (hx : x ∈ U) :
    D.aF x = D'.aF (f x) := by
  let e : Qb (𝓡 n) x ≃ₗ[ℝ] Qb (𝓡 n) (f x) :=
    LinearEquiv.ofBijective (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap
      (g.aXJ h x
        (fun a b => (d7 x hx a b).symm))
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let e' := e.isometryOfInner (fun a b => (d7 x hx a b).symm)
  let B : Qb (𝓡 n) (f x) →ₗ[ℝ]
      Qb (𝓡 n) (f x) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v => D'.e4 (f x) u v)
      (fun a b c => by
        unfold aO.e4
        simp_rw [D'.ceb]
        rw [Finset.sum_add_distrib])
      (fun c a b => by
        unfold aO.e4
        simp_rw [D'.bnX]
        rw [← Finset.mul_sum]
        rfl)
      (fun a b c => by
        unfold aO.e4
        simp_rw [D'.cx2]
        rw [Finset.sum_add_distrib])
      (fun c a b => by
        unfold aO.e4
        simp_rw [D'.bN8]
        rw [← Finset.mul_sum]
        rfl)
  have htrace := bRM B
    ((g.orthonormalBasis x).map e') (h.orthonormalBasis (f x))
  have asQ (u v : Qb (𝓡 n) x) :
      D.e4 x u v = D'.e4 (f x) (e u) (e v) := by
    simpa only [e, LinearEquiv.ofBijective_apply, ContinuousLinearMap.coe_coe] using
      (D.bgB D' hU hf d7 hx u v)
  change (∑ i, D.e4 x (g.orthonormalBasis x i) (g.orthonormalBasis x i)) =
    ∑ i, D'.e4 (f x) (h.orthonormalBasis (f x) i)
      (h.orthonormalBasis (f x) i)
  have htarget :
      (∑ i, D'.e4 (f x) (h.orthonormalBasis (f x) i)
        (h.orthonormalBasis (f x) i)) =
        ∑ i, D'.e4 (f x) (e (g.orthonormalBasis x i))
          (e (g.orthonormalBasis x i)) := by
    symm
    simpa only [B, LinearMap.mk₂_apply, OrthonormalBasis.map_apply, e',
      LinearEquiv.coe_isometryOfInner] using htrace
  rw [htarget]
  apply Finset.sum_congr rfl
  intro i hi
  exact asQ (g.orthonormalBasis x i) (g.orthonormalBasis x i)
theorem nMz
    (D : aO g) (D' : aO h)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    {x : M} (hx : x ∈ U)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v : Qb (𝓡 n) y,
      g.inner y u v = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v)) :
    D.aF x = D'.aF (f x) := by
  obtain ⟨V, asj, hVo, hxV⟩ := mem_nhds_iff.mp d7
  exact D.av9₉₉ D'
    (hU.inter hVo) (hf.mono inter_subset_left)
    (fun y hy => asj hy.2) ⟨hx, hxV⟩
noncomputable def jel {k : ℕ}
    (h : RiemannianMetric k (Qa ℝ (Fin k)))
    (x : Qa ℝ (Fin k))
    (A : Qa ℝ (Fin k) →ₗ[ℝ] Qa ℝ (Fin k)) : ℝ :=
  let b := h.orthonormalBasis x
  (∑ i, h.inner x (A (b i)) (b i)) ^ 2 -
    ∑ i, ∑ j, (h.inner x (A (b i)) (b j)) ^ 2
lemma sq6
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M]
    [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    {f : M → ℝ} {x : M}
    (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (hreg : 0 < g.inner x (D.gradient f x) (D.gradient f x))
    (v w : Qb (𝓡 n) x)
    (hw : g.inner x (D.gradient f x) w = 0) :
    g.inner x (D.connection
      (fun y => (Real.sqrt (g.inner y (D.gradient f y) (D.gradient f y)))⁻¹ •
        D.gradient f y) x v) w =
      D.k8 f x v w / Real.sqrt (g.inner x (D.gradient f x) (D.gradient f x)) := by
  let q := fun y => g.inner y (D.gradient f y) (D.gradient f y)
  let a := fun y => (Real.sqrt (q y))⁻¹
  letI : Bundle.RiemannianBundle
      (Qb (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hq : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ q x := by
    have hi := ((g.contMDiff x).clm_bundle_apply
      (D.aH7 hf)).clm_bundle_apply (D.aH7 hf)
    simpa [q] using (Bundle.contMDiffAt_totalSpace.mp hi).2
  have ha : Qx (𝓡 n) 𝓘(ℝ, ℝ) a x := by
    exact (((Real.contDiffAt_sqrt (show q x ≠ 0 by
      exact ne_of_gt hreg)).contMDiffAt.comp x hq).inv₀
        (Real.sqrt_pos.2 hreg).ne').mdifferentiableAt (by simp)
  have hg := (D.aH7 hf).mdifferentiableAt (by simp)
  change g.inner x (D.connection (a • D.gradient f) x v) w = _
  rw [D.connection.isCovariantDerivativeOn.leibniz hg ha]
  simp only [ContinuousLinearMap.smulRight_apply, map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul, hw, mul_zero, add_zero]
  rw [D.aHf hf]
  simp only [a, q, div_eq_mul_inv, mul_comm]
end PoincareMT.aO
namespace Poincare.Geometry.avP.aIX
open PoincareMT
open PoincareMT.aO
open scoped Manifold ContDiff Bundle _root_.Topology _root_.InnerProductSpace BigOperators
private abbrev d2x (k : ℕ) := Qa ℝ (Fin k)
variable {cqK : ℕ}
  {cj5 : RiemannianMetric (cqK + 2) (d2x (cqK + 2))}
  {bKJ : RiemannianMetric (cqK + 1) (d2x (cqK + 1))}
private theorem sq7
    {V W : Type*} [Qi V] [InnerProductSpace ℝ V]
    [Qi W] [InnerProductSpace ℝ W]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (L : V →ₗ[ℝ] W) (hL : ∀ u v, ⟪L u, L v⟫_ℝ = ⟪u, v⟫_ℝ)
    (N : W) (hN : ⟪N, N⟫_ℝ = 1) (hNT : ∀ u, ⟪N, L u⟫_ℝ = 0)
    (hdim : Module.finrank ℝ W = Fintype.card ι + 1) :
    ∃ B : OrthonormalBasis (Option ι) ℝ W,
      B none = N ∧ ∀ i, B (some i) = L (b i) := by
  classical
  let v : Option ι → W := fun i => i.elim N (fun j => L (b j))
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    cases i with
    | none =>
      cases j with
      | none => exact hN
      | some j => exact hNT (b j)
    | some i =>
      cases j with
      | none => exact (real_inner_comm _ _).trans (hNT (b i))
      | some j => simpa only [v, Option.elim_some, hL, Option.some.injEq]
          using b.inner_eq_ite i j
  have hcard : Fintype.card (Option ι) = Module.finrank ℝ W := by
    simpa using hdim.symm
  let a := basisOfOrthonormalOfCardEqFinrank hv hcard
  have ha : Orthonormal ℝ a := by simpa [a] using hv
  refine ⟨a.toOrthonormalBasis ha, ?_, ?_⟩ <;> simp [a, v]
private theorem sq8
    (D : aO cj5) (D' : aO bKJ)
    {F : d2x (cqK + 1) → d2x (cqK + 2)}
    {q : d2x (cqK + 2) → ℝ} {y : d2x (cqK + 1)}
    (hF : Qo ℝ ∞ F y)
    (hq : Qk (𝓡 (cqK + 2)) 𝓘(ℝ, ℝ) ∞ q (F y))
    (hreg : 0 < cj5.inner (F y) (D.gradient q (F y))
      (D.gradient q (F y)))
    (N : d2x (cqK + 2))
    (hN : N = D.aGW q (F y))
    (hNT : ∀ v, cj5.inner (F y) N (fderiv ℝ F y v) = 0)
    (kGr : ∀ᶠ z in 𝓝 y, ∀ w,
      cj5.inner (F z) (D.aGW q (F z)) (fderiv ℝ F z w) = 0)
    (u v : d2x (cqK + 1)) :
    bKJ.inner y (biu D D' F y N u) v =
      -D.k8 q (F y) (fderiv ℝ F y u) (fderiv ℝ F y v) /
        Real.sqrt (D.aiZ q (F y)) := by
  have kGs : Qr ℝ (D.aGW q) (F y) := by
    letI : Bundle.RiemannianBundle
        (Qb (𝓡 (cqK + 2)) : d2x (cqK + 2) → Type _) :=
      ⟨cj5.toRiemannianMetric⟩
    have hq' : Qk (𝓡 (cqK + 2)) 𝓘(ℝ, ℝ) ∞
        (D.aiZ q) (F y) := by
      have hi := ((cj5.contMDiff (F y)).clm_bundle_apply
        (D.aH7 hq)).clm_bundle_apply (D.aH7 hq)
      change ContMDiffAt (𝓡 (cqK + 2)) 𝓘(ℝ, ℝ) ∞
        (fun z => cj5.inner z (D.gradient q z) (D.gradient q z)) (F y)
      exact (Bundle.contMDiffAt_totalSpace.mp hi).2
    have hs : Qk (𝓡 (cqK + 2)) 𝓘(ℝ, ℝ) ∞
        (fun z => (Real.sqrt (D.aiZ q z))⁻¹) (F y) := by
      exact ((Real.contDiffAt_sqrt (show D.aiZ q (F y) ≠ 0 by
        exact ne_of_gt hreg)).contMDiffAt.comp (F y) hq').inv₀
        (Real.sqrt_pos.2 hreg).ne'
    have hg := D.aH7 hq
    have hg' : Qo ℝ ∞ (D.gradient q) (F y) := by
      exact contMDiffAt_iff_contDiffAt.mp (by simpa using
        (Bundle.contMDiffAt_totalSpace.mp      hg).2)
    have hs' : Qo ℝ ∞
        (fun z => (Real.sqrt (D.aiZ q z))⁻¹) (F y) :=
      contMDiffAt_iff_contDiffAt.mp hs
    have hn' : Qo ℝ ∞ (D.aGW q) (F y) := by
      unfold aGW
      exact hs'.smul hg'
    exact hn'.differentiableAt (by simp)
  let Nf : d2x (cqK + 1) → d2x (cqK + 2) :=
    fun z => D.aGW q (F z)
  have hNf : Qr ℝ Nf y :=
    kGs.comp y (hF.differentiableAt (by simp))
  have sq9 : Nf y = N := by simpa [Nf] using hN.symm
  have hshape := kGt
    D D' hF hNf (by simpa [Nf] using kGr) u v
  rw [sq9] at hshape
  have hcomp := congrArg (fun L => L u)
    (fderiv_comp y kGs (hF.differentiableAt (by simp)))
  change fderiv ℝ Nf y u = _ at hcomp
  have hderiv :
      awK D F Nf y u =
        D.connection (D.aGW q) (F y) (fderiv ℝ F y u) := by
    unfold awK
    rw [hcomp, D.buP kGs (fderiv ℝ F y u)]
    rfl
  have sra : bKJ.inner y (biu D D' F y (-N) u) v =
      -bKJ.inner y (biu D D' F y N u) v := by
    rw [dw1, dw1]
    simp only [map_neg, neg_apply]
  have srb : -bKJ.inner y (biu D D' F y N u) v =
      cj5.inner (F y) (D.connection (D.aGW q) (F y)
        (fderiv ℝ F y u)) (fderiv ℝ F y v) := by
    calc
      _ = bKJ.inner y (biu D D' F y (-N) u) v := by rw [sra]
      _ = cj5.inner (F y) (awK D F Nf y u)
          (fderiv ℝ F y v) := hshape
      _ = _ := by rw [hderiv]
  have hnormal := PoincareMT.aO.sq6 D hq
    hreg (show TangentSpace (𝓡 (cqK + 2)) (F y) from fderiv ℝ F y u)
      (show TangentSpace (𝓡 (cqK + 2)) (F y) from fderiv ℝ F y v) ?_
  · have dL1 :
        cj5.inner (F y) (D.connection (fun z =>
          (Real.sqrt (cj5.inner z (D.gradient q z) (D.gradient q z)))⁻¹ •
            D.gradient q z) (F y) (fderiv ℝ F y u)) (fderiv ℝ F y v) =
          D.k8 q (F y) (fderiv ℝ F y u) (fderiv ℝ F y v) /
            Real.sqrt (cj5.inner (F y) (D.gradient q (F y))
              (D.gradient q (F y))) := by
      change cj5.inner (F y)
          (D.connection (fun z =>
            (Real.sqrt (D.aiZ q z))⁻¹ • D.gradient q z) (F y)
            (fderiv ℝ F y u)) (fderiv ℝ F y v) = _ at hnormal
      simpa only [aiZ] using hnormal
    have nMA := srb
    change -bKJ.inner y (biu D D' F y N u) v =
      cj5.inner (F y) (D.connection (fun z =>
        (Real.sqrt (cj5.inner z (D.gradient q z) (D.gradient q z)))⁻¹ •
        D.gradient q z) (F y) (fderiv ℝ F y u)) (fderiv ℝ F y v) at nMA
    simp only [aiZ] at ⊢
    calc
      bKJ.inner y (biu D D' F y N u) v =
          -(-bKJ.inner y (biu D D' F y N u) v) := by ring
      _ = -cj5.inner (F y) (D.connection (fun z =>
          (Real.sqrt (cj5.inner z (D.gradient q z) (D.gradient q z)))⁻¹ •
            D.gradient q z) (F y) (fderiv ℝ F y u)) (fderiv ℝ F y v) := by
        rw [nMA]
      _ = -D.k8 q (F y) (fderiv ℝ F y u) (fderiv ℝ F y v) /
          Real.sqrt (cj5.inner (F y) (D.gradient q (F y))
            (D.gradient q (F y))) := by rw [dL1]; ring
  change cj5.inner (F y) (D.gradient q (F y)) (fderiv ℝ F y v) = 0
  rw [hN, aGW] at hNT
  simp only [map_smul, smul_apply, smul_eq_mul] at hNT
  exact (mul_eq_zero.mp (hNT v)).resolve_left
    (by exact inv_ne_zero (Real.sqrt_pos.2 hreg).ne')
end Poincare.Geometry.avP.aIX
namespace PoincareMT.aO
variable {m : ℕ} {P : Type*} [Qc P]
  [Qd (Qa ℝ (Fin (m + 2))) P]
  [Qe (𝓡 (m + 2)) ∞ P]
def jem
    {g : RiemannianMetric (m + 2) P} (D : aO g)
    {f : P → ℝ} (hf : ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ f)
    (U : TopologicalSpace.Opens P)
    (hreg : ∀ x ∈ U, mfderiv (𝓡 (m + 2)) 𝓘(ℝ, ℝ) f x ≠ 0)
    (c : ℝ) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf U hreg (m + 1) c
    letI := alx hf U hreg (m + 1) c
    (z : akZ f U c) →
      TangentSpace (𝓡 (m + 1)) z →ₗ[ℝ] TangentSpace (𝓡 (m + 1)) z := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2) :=
    ⟨finrank_euclideanSpace_fin⟩
  letI := ahu hf U hreg (m + 1) c
  letI := alx hf U hreg (m + 1) c
  intro z
  exact Poincare.Geometry.avP.aIX.kGu
    g (RiemannianMetric.arI hf U hreg c g)
    (aTb hf U hreg (m + 1) c) z
    (Filter.Eventually.of_forall (RiemannianMetric.d2y hf U hreg c g))
    (D.aGW f (aai f U c z))
private theorem nMB
    (g : RiemannianMetric (m + 2) P)
    (D : aO g)
    {f : P → ℝ} (hf : ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ f)
    (U : TopologicalSpace.Opens P)
    (hreg : ∀ x ∈ U,
      mfderiv (𝓡 (m + 2)) 𝓘(ℝ, ℝ) f x ≠ 0)
    (c : ℝ) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf U hreg (m + 1) c
    letI := alx hf U hreg (m + 1) c
    ∀ (D' : aO (RiemannianMetric.arI
      hf U hreg c g)) (z : akZ f U c),
      D'.aF z =
        D.aF (aai f U c z) -
          2 * D.e4 (aai f U c z)
            (D.aGW f (aai f U c z))
            (D.aGW f (aai f U c z)) +
          D.cFX f (aai f U c z) ∧
      ∀ u v : TangentSpace (𝓡 (m + 1)) z,
        (RiemannianMetric.arI hf U hreg c g).inner z
          (D.jem hf U hreg c z u) v =
        D.k8 f (aai f U c z)
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) (aai f U c) z u)
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) (aai f U c) z v) /
          Real.sqrt (D.aiZ f (aai f U c z)) := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2) :=
    ⟨finrank_euclideanSpace_fin⟩
  letI := ahu hf U hreg (m + 1) c
  letI := alx hf U hreg (m + 1) c
  letI : Bundle.RiemannianBundle
      (TangentSpace (𝓡 (m + 2)) : P → Type _) := ⟨g.toRiemannianMetric⟩
  intro D' z
  let x := aai f U c z
  have hdf : mfderiv (𝓡 (m + 2)) 𝓘(ℝ, ℝ) f x ≠ 0 := by
    exact hreg x (z.1 : U).property
  have oR : D.gradient f x ≠ 0 := by
    intro hz
    exact hdf ((g.dw2 f x).mp hz)
  have hQ : 0 < D.aiZ f x := by
    unfold aiZ
    exact real_inner_self_pos.mpr oR
  have hN : g.inner x (D.aGW f x) (D.aGW f x) = 1 := by
    let r := Real.sqrt (D.aiZ f x)
    have hr : 0 < r := Real.sqrt_pos.2 hQ
    have hrq : r ^ 2 = D.aiZ f x := Real.sq_sqrt hQ.le
    rw [aGW]
    simp only [map_smul, smul_apply, smul_eq_mul]
    change r⁻¹ * (r⁻¹ * D.aiZ f x) = 1
    rw [← hrq]
    field_simp
  have hnormal : ∀ w : TangentSpace (𝓡 (m + 1)) z,
      g.inner x (D.aGW f x)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) (aai f U c) z w) = 0 := by
    intro w
    have hrange := e8w hf U hreg (m + 1) c z
    have hw : mfderiv (𝓡 (m + 1)) (𝓡 (m + 2))
        (aai f U c) z w ∈
        (mfderiv (𝓡 (m + 2)) 𝓘(ℝ, ℝ) f x).ker := by
      rw [← hrange]
      exact ⟨w, rfl⟩
    have hw' := hw
    change mfderiv (𝓡 (m + 2)) 𝓘(ℝ, ℝ) f x
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) (aai f U c) z w) = 0 at hw'
    have hi : g.inner x (D.gradient f x)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) (aai f U c) z w) = 0 := by
      rw [D.aha]
      have hw'' := congrArg (fun q => NormedSpace.fromTangentSpace (f x) q) hw'
      convert hw'' using 1 <;>
        simp only [mvfderiv, ContinuousLinearMap.coe_comp', Function.comp_apply,
          map_zero] <;> rfl
    rw [aGW]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [hi, mul_zero]
  let hm : ∀ᶠ p in 𝓝 z, ∀ a b,
      (RiemannianMetric.arI hf U hreg c g).inner p a b =
        g.inner (aai f U c p)
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) (aai f U c) p a)
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) (aai f U c) p b) :=
    Filter.Eventually.of_forall (RiemannianMetric.d2y
      hf U hreg c g)
  let R := Poincare.Geometry.avP.aIX.bxi
    g (RiemannianMetric.arI hf U hreg c g)
    (aTb hf U hreg (m + 1) c) z hm
  let y := extChartAt (𝓡 (m + 1)) z z
  let F := Poincare.Geometry.avP.aIX.a6i
    (m := m + 1) (n := m + 2) (aai f U c) z
  let N := D.aGW f x
  let bnY := mfderiv (𝓡 (m + 2)) (𝓡 (m + 2))
    (extChartAt (𝓡 (m + 2)) x) x N
  have fCx : R.gE.inner (F y) bnY bnY = 1 := by
    simpa [R, F, y, N, bnY, x] using
      (Poincare.Geometry.avP.aIX.nMC
        g (RiemannianMetric.arI hf U hreg c g)
        (aTb hf U hreg (m + 1) c) z hm N hN)
  have fCy : ∀ a,
      R.gE.inner (F y) bnY (fderiv ℝ F y a) = 0 := by
    exact Poincare.Geometry.avP.aIX.nMD
      g (RiemannianMetric.arI hf U hreg c g)
      (aTb hf U hreg (m + 1) c) z hm N hnormal
  have hF := Poincare.Geometry.avP.aIX.gkA
    (aTb hf U hreg (m + 1) c) z
  have jU :=
    Poincare.Geometry.avP.aIX.srd
      R.D R.D' hF R.kGv bnY fCx fCy
  have hsource := R.D'.nMz D'
    (isOpen_extChartAt_target z) (contMDiffOn_extChartAt_symm z)
    (mem_extChartAt_target z) R.gkB
  have aEL := R.D.nMz D
    (isOpen_extChartAt_target x) (contMDiffOn_extChartAt_symm x)
    (mem_extChartAt_target x) R.a8A
  have asQ := R.D.sre D
    (isOpen_extChartAt_target x) (contMDiffOn_extChartAt_symm x)
    (mem_extChartAt_target x) R.a8A bnY bnY
  have hp : (extChartAt (𝓡 (m + 1)) z).symm y = z :=
    (extChartAt (𝓡 (m + 1)) z).left_inv (mem_extChartAt_source z)
  have hq : (extChartAt (𝓡 (m + 2)) x).symm
      (extChartAt (𝓡 (m + 2)) x x) = x :=
    (extChartAt (𝓡 (m + 2)) x).left_inv (mem_extChartAt_source x)
  have hFy : F y = extChartAt (𝓡 (m + 2)) x x := by
    change extChartAt (𝓡 (m + 2)) x
      (aai f U c ((extChartAt (𝓡 (m + 1)) z).symm y)) = _
    rw [hp]
  let d := extChartAt (𝓡 (m + 2)) x
  let c0 := extChartAt (𝓡 (m + 1)) z
  let bEu : EuclideanSpace ℝ (Fin (m + 2)) → ℝ := f ∘ d.symm
  have hfc : ∀ᶠ p in 𝓝 y,
      aai f U c (c0.symm p) ∈ d.source := by
    have hc0 : ContMDiffAt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ c0.symm y := by
      exact (contMDiffWithinAt_extChartAt_symm_target (n := ∞) z
        (mem_extChartAt_target z)).contMDiffAt
        (extChartAt_target_mem_nhds' (mem_extChartAt_target z))
    have hp0 : c0.symm y = z := by simpa [c0] using hp
    have hx : aai f U c (c0.symm y) = x := by
      rw [hp0]
    have hs := (isOpen_extChartAt_source (I := 𝓡 (m + 2)) x).mem_nhds
      (mem_extChartAt_source x)
    change (aai f U c ∘ c0.symm) ⁻¹' d.source ∈ 𝓝 y
    have hcont := (aTb hf U hreg (m + 1) c).continuous.continuousAt
      |>.comp hc0.continuousAt
    have hs' : d.source ∈ 𝓝 (aai f U c (c0.symm y)) := by
      simpa [d, hx] using hs
    simpa [Function.comp_def] using hcont.preimage_mem_nhds hs'
  have hcomm : (d.symm ∘ F) =ᶠ[𝓝 y]
      (aai f U c ∘ c0.symm) := by
    filter_upwards [hfc] with p hp
    unfold F Poincare.Geometry.avP.aIX.a6i d c0
    exact (extChartAt (𝓡 (m + 2)) x).left_inv hp
  have htarget : ∀ᶠ p in 𝓝 y, F p ∈ d.target := by
    filter_upwards [hfc] with p hp
    change extChartAt (𝓡 (m + 2)) x
      (aai f U c (c0.symm p)) ∈
      (extChartAt (𝓡 (m + 2)) x).target
    exact (extChartAt (𝓡 (m + 2)) x).map_source hp
  have biv : ContMDiffAt (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ bEu (F y) := by
    have hy : F y ∈ d.target := htarget.self_of_nhds
    simpa [bEu, d] using
      (kFj hf x hy).contMDiffAt
  have hqF : bEu ∘ F =ᶠ[𝓝 y] (fun _ => c) := by
    filter_upwards [hcomm] with p hp
    change f ((d.symm ∘ F) p) = c
    rw [hp]
    change f (aai f U c ((extChartAt (𝓡 (m + 1)) z).symm p)) = c
    exact ((extChartAt (𝓡 (m + 1)) z).symm p).property
  have kGr : ∀ᶠ p in 𝓝 y, ∀ w,
      R.gE.inner (F p) (R.D.aGW bEu (F p))
        (show TangentSpace (𝓡 (m + 2)) (F p) from fderiv ℝ F p w) = 0 := by
    have hboth := hqF.and (htarget.and hF)
    obtain ⟨V, asj, hVo, hyV⟩ := mem_nhds_iff.mp hboth
    filter_upwards [hVo.mem_nhds hyV] with p hp
    have gkC := asj hp
    intro w
    have heq : bEu ∘ F =ᶠ[𝓝 p] (fun _ => c) := by
      filter_upwards [hVo.mem_nhds hp] with s hs
      exact (asj hs).1
    have fCz : ContDiffAt ℝ ∞ bEu (F p) := by
      simpa [bEu, d] using kFj hf x gkC.2.1
    have cFY : MDifferentiableAt (𝓡 (m + 2)) 𝓘(ℝ, ℝ) bEu (F p) :=
      (contMDiffAt_iff_contDiffAt.mpr fCz).mdifferentiableAt (by simp)
    have g6i : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 2)) F p :=
      mdifferentiableAt_iff_differentiableAt.mpr
        (gkC.2.2.differentiableAt (by simp))
    have hzero : mvfderiv (𝓡 (m + 1)) (bEu ∘ F) p
        (show TangentSpace (𝓡 (m + 1)) p from w) = 0 := by
      rw [Poincare.aMc heq]
      rw [mvfderiv_const]
      rfl
    have hchain := mvfderiv_comp_apply p cFY g6i w
    rw [hzero] at hchain
    rw [aGW]
    simp only [map_smul, smul_apply, smul_eq_mul]
    change (Real.sqrt (R.D.aiZ bEu (F p)))⁻¹ *
      R.gE.inner (F p) (R.D.gradient bEu (F p))
        (show TangentSpace (𝓡 (m + 2)) (F p) from fderiv ℝ F p w) = 0
    rw [R.D.aha]
    change (Real.sqrt (R.D.aiZ bEu (F p)))⁻¹ *
      mvfderiv (𝓡 (m + 2)) bEu (F p)
        (show TangentSpace (𝓡 (m + 2)) (F p) from fderiv ℝ F p w) = 0
    have dw3 := hchain.symm
    rw [mfderiv_eq_fderiv] at dw3
    change mvfderiv (𝓡 (m + 2)) bEu (F p)
      (show TangentSpace (𝓡 (m + 2)) (F p) from fderiv ℝ F p w) = 0 at dw3
    rw [dw3, mul_zero]
  have hdx : d.symm (F y) = x := by
    rw [hFy]
    exact (extChartAt (𝓡 (m + 2)) x).left_inv (mem_extChartAt_source x)
  have a6j : ContMDiffAt (𝓡 (m + 2)) (𝓡 (m + 2)) ∞ d.symm (F y) := by
    have hyd : F y ∈ d.target := htarget.self_of_nhds
    exact (contMDiffWithinAt_extChartAt_symm_target (n := ∞) x hyd).contMDiffAt
      (extChartAt_target_mem_nhds' hyd)
  have hd : MDifferentiableAt (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm (F y) := by
    exact a6j.mdifferentiableAt (by simp)
  have bzI : (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm (F y)).IsInvertible := by
    exact Poincare.Manifold.VectorField.b4g
      (p := x) htarget.self_of_nhds
  have hfd : MDifferentiableAt (𝓡 (m + 2)) 𝓘(ℝ, ℝ) f (d.symm (F y)) := by
    rw [hdx]
    exact (hf x).mdifferentiableAt (by simp)
  have jen : ∀ a b,
      R.gE.inner (F y) a b =
        g.inner (d.symm (F y))
          (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm (F y) a)
          (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm (F y) b) := by
    rw [hFy]
    simpa [d, x, hq] using R.a8A.self_of_nhds
  have srf := R.D.cX1 D hd hfd bzI jen
  have nME :
      mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm (F y)
        (R.D.gradient bEu (F y)) = D.gradient f (d.symm (F y)) := by
    have srg : R.D.gradient bEu (F y) =
        _root_.VectorField.mpullback (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm
          (D.gradient f) (F y) := by
      simpa [bEu] using srf
    rw [srg]
    simp only [_root_.VectorField.mpullback_apply]
    exact bzI.self_apply_inverse (D.gradient f (d.symm (F y)))
  have e8B :
      mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm (F y)
        (R.D.gradient bEu (F y)) = D.gradient f x := by
    rw [hdx] at nME
    exact nME
  have bHB : R.D.aiZ bEu (F y) = D.aiZ f x := by
    change R.gE.inner (F y) (R.D.gradient bEu (F y))
      (R.D.gradient bEu (F y)) = _
    rw [jen, e8B, hdx]
    rfl
  have srh : 0 < R.gE.inner (F y) (R.D.gradient bEu (F y))
      (R.D.gradient bEu (F y)) := by
    change 0 < R.D.aiZ bEu (F y)
    rw [bHB]
    exact hQ
  have sri :
      mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm (F y) bnY = N := by
    rw [hFy]
    simpa [bnY, d] using
      (Poincare.Geometry.avP.aIX.g6j x N)
  have d2z :
      mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm (F y)
        (R.D.aGW bEu (F y)) =
        (Real.sqrt (D.aiZ f x))⁻¹ • D.gradient f x := by
    unfold aGW
    rw [map_smul, e8B, ← bHB]
  have nMF :
      bnY = R.D.aGW bEu (d x) := by
    have srj :
        (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm (d x)).IsInvertible := by
      exact Poincare.Manifold.VectorField.b4g
        (p := x) (mem_extChartAt_target x)
    apply srj.injective
    have wL :
        mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm (d x) bnY = N := by
      simpa [bnY, d] using
        (Poincare.Geometry.avP.aIX.g6j x N)
    have oW := d2z
    rw [hFy] at oW
    rw [wL, oW]
    simp [N, aGW]
  have srk :
      bnY = R.D.aGW bEu (F y) := by
    rw [← hFy] at nMF
    exact nMF
  have srl : ∀ᶠ p in 𝓝 (F y),
      (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm p).IsInvertible := by
    have ht : d.target ∈ 𝓝 (F y) :=
      extChartAt_target_mem_nhds' htarget.self_of_nhds
    filter_upwards [ht] with p hp
    exact Poincare.Manifold.VectorField.b4g
      (p := x) hp
  let z0 := c0.symm y
  have hp0 : z0 = z := by simpa [z0, c0] using hp
  have hLC (u : EuclideanSpace ℝ (Fin (m + 1))) :
      mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm (F y)
          (fderiv ℝ F y u) =
        mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) (aai f U c) z0
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) c0.symm y u) := by
    have he := hcomm.mfderiv_eq (I := 𝓡 (m + 1)) (I' := 𝓡 (m + 2))
    have srm : ContDiffAt ℝ ∞ F y := hF.self_of_nhds
    have g6i : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 2)) F y :=
      mdifferentiableAt_iff_differentiableAt.mpr
        (srm.differentiableAt (by simp))
    have hc0 : ContMDiffAt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ c0.symm y := by
      exact (contMDiffWithinAt_extChartAt_symm_target (n := ∞) z
        (mem_extChartAt_target z)).contMDiffAt
        (extChartAt_target_mem_nhds' (mem_extChartAt_target z))
    have srn := hc0.mdifferentiableAt (by simp)
    rw [mfderiv_comp y hd g6i, mfderiv_comp y
      ((aTb hf U hreg (m + 1) c z0).mdifferentiableAt
        (by simp)) srn] at he
    have he' := congrArg (fun A => A u) he
    change mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm (F y)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) F y u) =
      mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) (aai f U c)
        (c0.symm y) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) c0.symm y u) at he'
    rw [mfderiv_eq_fderiv] at he'
    exact he'
  have agQ (u v : EuclideanSpace ℝ (Fin (m + 1))) :
      R.D.k8 bEu (F y) (fderiv ℝ F y u) (fderiv ℝ F y v) =
        D.k8 f x
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) (aai f U c) z0
            (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) c0.symm y u))
          (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) (aai f U c) z0
            (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) c0.symm y v)) := by
    have dw4 : ContMDiffAt (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ f
        (d.symm (F y)) := by
      rw [hdx]
      exact hf x
    have sro : ∀ᶠ p in 𝓝 (F y), ∀ a b,
        R.gE.inner p a b = g.inner (d.symm p)
          (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm p a)
          (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm p b) := by
      rw [hFy]
      simpa [d] using R.a8A
    have hh := R.D.cx3 D a6j srl
      sro dw4 (fderiv ℝ F y u) (fderiv ℝ F y v)
    rw [hLC u, hLC v] at hh
    rw [hdx] at hh
    simpa [bEu] using hh
  have nMG (u v : EuclideanSpace ℝ (Fin (m + 1))) :
      R.hE.inner y (Poincare.Geometry.avP.aIX.biu
        R.D R.D' F y bnY u) v =
        -R.D.k8 bEu (F y) (fderiv ℝ F y u) (fderiv ℝ F y v) /
          Real.sqrt (R.D.aiZ bEu (F y)) := by
    exact Poincare.Geometry.avP.aIX.sq8
      R.D R.D' hF.self_of_nhds biv srh bnY srk fCy
      kGr u v
  letI : Bundle.RiemannianBundle
      (TangentSpace (𝓡 (m + 1)) : EuclideanSpace ℝ (Fin (m + 1)) → Type _) :=
    ⟨R.hE.toRiemannianMetric⟩
  letI : Bundle.RiemannianBundle
      (TangentSpace (𝓡 (m + 2)) : P → Type _) := ⟨g.toRiemannianMetric⟩
  let L : TangentSpace (𝓡 (m + 1)) y →ₗ[ℝ]
      TangentSpace (𝓡 (m + 2)) x :=
    (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm (F y)).toLinearMap.comp
      (fderiv ℝ F y).toLinearMap
  have hL (u v : TangentSpace (𝓡 (m + 1)) y) :
      ⟪L u, L v⟫_ℝ = ⟪u, v⟫_ℝ := by
    change g.inner x
      (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm (F y) (fderiv ℝ F y u))
      (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm (F y) (fderiv ℝ F y v)) =
      R.hE.inner y u v
    have hm := jen (fderiv ℝ F y u) (fderiv ℝ F y v)
    rw [hdx] at hm
    calc
      _ = R.gE.inner (F y) (fderiv ℝ F y u) (fderiv ℝ F y v) := hm.symm
      _ = R.hE.inner y u v := (R.kGv.self_of_nhds u v).symm
  have hLN (u : TangentSpace (𝓡 (m + 1)) y) :
      ⟪N, L u⟫_ℝ = 0 := by
    change g.inner x N
      (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm (F y) (fderiv ℝ F y u)) = 0
    let gkD : TangentSpace (𝓡 (m + 2)) (F y) := hFy.symm ▸ bnY
    have srp :
        mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm (F y) gkD = N := by
      simpa [gkD] using sri
    have hm := jen gkD (fderiv ℝ F y u)
    rw [hdx] at hm
    calc
      _ = g.inner x
          (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm (F y) gkD)
          (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d.symm (F y) (fderiv ℝ F y u)) := by
            rw [srp]
      _ = R.gE.inner (F y) gkD (fderiv ℝ F y u) := hm.symm
      _ = 0 := by
        simpa [gkD] using fCy u
  let b := R.hE.orthonormalBasis y
  let e := g.orthonormalBasis x
  have nMH : Module.finrank ℝ (TangentSpace (𝓡 (m + 2)) x) = m + 2 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2
    simp
  have dw5 : Module.finrank ℝ (TangentSpace (𝓡 (m + 1)) y) = m + 1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1
    simp
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 (m + 2)) x) =
      Fintype.card (Fin (Module.finrank ℝ (TangentSpace (𝓡 (m + 1)) y))) + 1 := by
    rw [nMH, dw5]
    simp
  obtain ⟨B, hB0, hBi⟩ :=
    Poincare.Geometry.avP.aIX.sq7
      b L hL N hN hLN hdim
  let A := D.connection (D.gradient f) x
  let As := (Real.sqrt (D.aiZ f x))⁻¹ • A
  have hA (u v : TangentSpace (𝓡 (m + 2)) x) :
      ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ := by
    change g.inner x (A u) v = g.inner x u (A v)
    rw [g.symm x u]
    exact (D.aHf (hf x) u v).symm.trans
      ((D.dL0 hf x u v).trans
        (D.aHf (hf x) v u))
  have hAs (u v : TangentSpace (𝓡 (m + 2)) x) :
      ⟪As u, v⟫_ℝ = ⟪u, As v⟫_ℝ := by
    change g.inner x ((Real.sqrt (D.aiZ f x))⁻¹ • A u) v =
      g.inner x u ((Real.sqrt (D.aiZ f x))⁻¹ • A v)
    simp only [map_smul, smul_apply, smul_eq_mul]
    have ha : g.inner x (A u) v = g.inner x u (A v) := by
      exact hA u v
    rw [ha]
  have srq (u v : TangentSpace (𝓡 (m + 2)) x) :
      ⟪As u, v⟫_ℝ = (Real.sqrt (D.aiZ f x))⁻¹ * g.inner x (A u) v := by
    change g.inner x ((Real.sqrt (D.aiZ f x))⁻¹ • A u) v = _
    simp only [As, A, map_smul, smul_apply, smul_eq_mul,
      real_inner_smul_left]
  have jeo := Poincare.LinearAlgebra.jek
    B As hAs N hN
  have srr := Poincare.LinearAlgebra.jek
    e As hAs N hN
  let traceForm : TangentSpace (𝓡 (m + 2)) x →ₗ[ℝ]
      TangentSpace (𝓡 (m + 2)) x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v => ⟪As u, v⟫_ℝ)
      (by intros; simp only [map_add, inner_add_left])
      (by intros; simp only [map_smul, real_inner_smul_left, smul_eq_mul])
      (by intros; exact inner_add_right ..)
      (by intros; exact real_inner_smul_right ..)
  let srs : TangentSpace (𝓡 (m + 2)) x →ₗ[ℝ]
      TangentSpace (𝓡 (m + 2)) x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v => ⟪As u, As v⟫_ℝ)
      (by intros; simp only [map_add, inner_add_left])
      (by intros; simp only [map_smul, real_inner_smul_left, smul_eq_mul])
      (by intros; simp only [map_add, inner_add_right])
      (by intros; simp only [map_smul, real_inner_smul_right, smul_eq_mul])
  have htrace : (∑ i, ⟪As (B i), B i⟫_ℝ) = ∑ i, ⟪As (e i), e i⟫_ℝ :=
    bRM traceForm B e
  have srt : (∑ i, ⟪As (B i), As (B i)⟫_ℝ) =
      ∑ i, ⟪As (e i), As (e i)⟫_ℝ :=
    bRM srs B e
  have sru : (∑ i, ∑ j, ⟪As (B i), B j⟫_ℝ ^ 2) =
      ∑ i, ⟪As (B i), As (B i)⟫_ℝ := by
    apply Finset.sum_congr rfl
    intro i _
    simpa only [real_inner_comm (B _), pow_two] using
      B.sum_inner_mul_inner (As (B i)) (As (B i))
  have srv : (∑ i, ∑ j, ⟪As (e i), e j⟫_ℝ ^ 2) =
      ∑ i, ⟪As (e i), As (e i)⟫_ℝ := by
    apply Finset.sum_congr rfl
    intro i _
    simpa only [real_inner_comm (e _), pow_two] using
      e.sum_inner_mul_inner (As (e i)) (As (e i))
  have srw :
      (∑ i, ⟪As (B i), B i⟫_ℝ) ^ 2 -
          ∑ i, ∑ j, ⟪As (B i), B j⟫_ℝ ^ 2 =
        (∑ i, ⟪As (e i), e i⟫_ℝ) ^ 2 -
          ∑ i, ∑ j, ⟪As (e i), e j⟫_ℝ ^ 2 := by
    calc
      _ = (∑ i, ⟪As (B i), B i⟫_ℝ) ^ 2 -
          ∑ i, ⟪As (B i), As (B i)⟫_ℝ := by rw [sru]
      _ = (∑ i, ⟪As (e i), e i⟫_ℝ) ^ 2 -
          ∑ i, ⟪As (e i), As (e i)⟫_ℝ := by rw [htrace, srt]
      _ = _ := by rw [← srv]
  have hpair (u v : TangentSpace (𝓡 (m + 1)) y) :
      R.hE.inner y (Poincare.Geometry.avP.aIX.biu
        R.D R.D' F y bnY u) v = -⟪As (L u), L v⟫_ℝ := by
    have hh := agQ u v
    rw [nMG u v]
    rw [hh]
    rw [← hLC u, ← hLC v]
    rw [bHB]
    change -D.k8 f x (L u) (L v) /
      Real.sqrt (D.aiZ f x) = -⟪As (L u), L v⟫_ℝ
    rw [D.aHf (hf x)]
    rw [srq]
    simp only [As, A, map_smul, smul_apply, smul_eq_mul, div_eq_mul_inv,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have srx : jel R.hE y
      (Poincare.Geometry.avP.aIX.biu
        R.D R.D' F y bnY) =
      (∑ i, ⟪As (L (b i)), L (b i)⟫_ℝ) ^ 2 -
        ∑ i, ∑ j, (⟪As (L (b i)), L (b j)⟫_ℝ) ^ 2 := by
    simp only [jel, b]
    simp_rw [hpair]
    rw [Finset.sum_neg_distrib]
    ring
  have sry :
      B none - (⟪N, B none⟫_ℝ) • N = 0 := by
    rw [hB0]
    have hNN : ⟪N, N⟫_ℝ = (1 : ℝ) := by
      change g.inner x N N = 1
      exact hN
    rw [hNN]
    simp
  have srz (i : Fin (Module.finrank ℝ (TangentSpace (𝓡 (m + 1)) y))) :
      B (some i) - (⟪N, B (some i)⟫_ℝ) • N = L (b i) := by
    rw [hBi]
    simp [hLN]
  have cFZ :
      (∑ i, ⟪As (B i - (⟪N, B i⟫_ℝ) • N),
          B i - (⟪N, B i⟫_ℝ) • N⟫_ℝ) ^ 2 -
        ∑ i, ∑ j, (⟪As (B i - (⟪N, B i⟫_ℝ) • N),
          B j - (⟪N, B j⟫_ℝ) • N⟫_ℝ) ^ 2 =
      (∑ i, ⟪As (L (b i)), L (b i)⟫_ℝ) ^ 2 -
        ∑ i, ∑ j, (⟪As (L (b i)), L (b j)⟫_ℝ) ^ 2 := by
    have r8 (i : Option (Fin (Module.finrank ℝ (TangentSpace (𝓡 (m + 1)) y)))) :
        B i - (⟪N, B i⟫_ℝ) • N = match i with
          | none => 0
          | some j => L (b j) := by
      cases i with
      | none => exact sry
      | some j => exact srz j
    simp only [r8, Fintype.sum_option]
    simp
  have oW : D.cFX f x =
      (∑ i, ⟪As (e i - (⟪N, e i⟫_ℝ) • N),
          e i - (⟪N, e i⟫_ℝ) • N⟫_ℝ) ^ 2 -
        ∑ i, ∑ j, (⟪As (e i - (⟪N, e i⟫_ℝ) • N),
          e j - (⟪N, e j⟫_ℝ) • N⟫_ℝ) ^ 2 := by
    change (∑ i, D.k8 f x
      (e i - (g.inner x N (e i)) • N)
      (e i - (g.inner x N (e i)) • N) / Real.sqrt (D.aiZ f x)) ^ 2 -
      ∑ i, ∑ j, (D.k8 f x
        (e i - (g.inner x N (e i)) • N)
        (e j - (g.inner x N (e j)) • N) / Real.sqrt (D.aiZ f x)) ^ 2 = _
    have hinner (u v : TangentSpace (𝓡 (m + 2)) x) :
        ⟪u, v⟫_ℝ = g.inner x u v := by
      rfl
    simp_rw [hinner]
    simp_rw [D.aHf (hf x)]
    simp only [As, A, map_smul, smul_apply, smul_eq_mul, div_eq_mul_inv,
      real_inner_smul_left, real_inner_smul_right]
    ring_nf
    ring
  have srA :
      (∑ i, ⟪As (B i), B i⟫_ℝ) ^ 2 -
          ∑ i, ∑ j, ⟪As (B i), B j⟫_ℝ ^ 2 -
          (2 * ∑ i, ⟪As (B i), B i⟫_ℝ) * ⟪As N, N⟫_ℝ +
          2 * ⟪As N, As N⟫_ℝ =
        (∑ i, ⟪As (e i), e i⟫_ℝ) ^ 2 -
          ∑ i, ∑ j, ⟪As (e i), e j⟫_ℝ ^ 2 -
          (2 * ∑ i, ⟪As (e i), e i⟫_ℝ) * ⟪As N, N⟫_ℝ +
          2 * ⟪As N, As N⟫_ℝ := by
    rw [htrace]
    have hb := srw
    rw [htrace] at hb
    linear_combination hb
  have srB : jel R.hE y
      (Poincare.Geometry.avP.aIX.biu
        R.D R.D' F y bnY) = D.cFX f x := by
    exact srx.trans
      (cFZ.symm.trans
        ((jeo.trans (srA.trans srr.symm)).trans oW.symm))
  have hNi : mfderiv (𝓡 (m + 2)) (𝓡 (m + 2))
      (extChartAt (𝓡 (m + 2)) x).symm
      (extChartAt (𝓡 (m + 2)) x x) bnY = N :=
    Poincare.Geometry.avP.aIX.g6j x N
  rw [hq] at aEL
  rw [hNi, hq] at asQ
  have gkE := jU
  change R.D'.aF y = D'.aF
    ((extChartAt (𝓡 (m + 1)) z).symm y) at hsource
  rw [hp] at hsource
  change R.D'.aF y = R.D.aF (F y) -
    2 * R.D.e4 (F y) bnY bnY +
    (∑ i, R.hE.inner y
      (Poincare.Geometry.avP.aIX.biu R.D R.D' F y bnY
        (R.hE.orthonormalBasis y i)) (R.hE.orthonormalBasis y i)) ^ 2 -
    ∑ i, ∑ j, (R.hE.inner y
      (Poincare.Geometry.avP.aIX.biu R.D R.D' F y bnY
        (R.hE.orthonormalBasis y i)) (R.hE.orthonormalBasis y j)) ^ 2 at gkE
  rw [hsource, hFy, aEL, asQ] at gkE
  rw [add_sub_assoc] at gkE
  change D'.aF z = D.aF x - 2 * D.e4 x N N +
    jel R.hE y
      (Poincare.Geometry.avP.aIX.biu R.D R.D' F y bnY) at gkE
  rw [srB] at gkE
  refine ⟨gkE, ?_⟩
  intro u v
  have nMI := mfderivWithin_range_extChartAt_symm (I := 𝓡 (m + 1)) (x := z)
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at nMI
  have g6k (w : EuclideanSpace ℝ (Fin (m + 1))) :
      mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) c0.symm y w = w :=
    congrArg (fun A => A w) nMI
  have kGw (a b : EuclideanSpace ℝ (Fin (m + 1))) :
      R.hE.inner y a b = (RiemannianMetric.arI hf U hreg c g).inner z a b := by
    have hi := R.gkB.self_of_nhds a b
    change R.hE.inner y a b =
      (RiemannianMetric.arI hf U hreg c g).inner (c0.symm y)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) c0.symm y a)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) c0.symm y b) at hi
    rw [g6k, g6k, hp] at hi
    exact hi
  have srC : D.jem hf U hreg c z u =
      Poincare.Geometry.avP.aIX.biu R.D R.D' F y (-bnY) u := by
    change mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) c0.symm y
      (Poincare.Geometry.avP.aIX.biu R.D R.D' F y
        (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) d x (-N))
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) c0 z u)) = _
    rw [g6k, map_neg]
    have hu := congrArg (fun A => A u)
      (mfderiv_extChartAt_self (I := 𝓡 (m + 1)) (x := z))
    rw [hu]
    rfl
  rw [srC, ← kGw]
  have hneg : R.hE.inner y
      (Poincare.Geometry.avP.aIX.biu R.D R.D' F y (-bnY) u) v =
      -R.hE.inner y
        (Poincare.Geometry.avP.aIX.biu R.D R.D' F y bnY u) v := by
    rw [Poincare.Geometry.avP.aIX.dw1,
      Poincare.Geometry.avP.aIX.dw1]
    simp only [map_neg, neg_apply]
  rw [hneg, nMG, agQ, bHB, g6k, g6k, hp0]
  ring
theorem jer
    (g : RiemannianMetric (m + 2) P) (D : aO g)
    {f : P → ℝ} (hf : ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ f)
    (U : TopologicalSpace.Opens P)
    (hreg : ∀ x ∈ U, mfderiv (𝓡 (m + 2)) 𝓘(ℝ, ℝ) f x ≠ 0)
    (c : ℝ) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf U hreg (m + 1) c
    letI := alx hf U hreg (m + 1) c
    ∀ (D' : aO (RiemannianMetric.arI hf U hreg c g))
      (z : akZ f U c),
      D'.aF z = D.aF (aai f U c z) -
        2 * D.e4 (aai f U c z)
          (D.aGW f (aai f U c z))
          (D.aGW f (aai f U c z)) +
        D.cFX f (aai f U c z) := by
  intro D' z
  exact (D.nMB g hf U hreg c D' z).1
theorem srD
    {g : RiemannianMetric (m + 2) P} (D : aO g)
    {f : P → ℝ} (hf : ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ f)
    (U : TopologicalSpace.Opens P)
    (hreg : ∀ x ∈ U, mfderiv (𝓡 (m + 2)) 𝓘(ℝ, ℝ) f x ≠ 0)
    (c : ℝ) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf U hreg (m + 1) c
    letI := alx hf U hreg (m + 1) c
    ∀ (D' : aO (RiemannianMetric.arI hf U hreg c g))
      (z : akZ f U c) (u v : TangentSpace (𝓡 (m + 1)) z),
      (RiemannianMetric.arI hf U hreg c g).inner z
        (D.jem hf U hreg c z u) v =
      D.k8 f (aai f U c z)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) (aai f U c) z u)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 2)) (aai f U c) z v) /
        Real.sqrt (D.aiZ f (aai f U c z)) := by
  intro D' z u v
  exact (D.nMB g hf U hreg c D' z).2 u v
end PoincareMT.aO
namespace Poincare.Geometry.avP.aIX
open PoincareMT
open PoincareMT.aO
open scoped Manifold ContDiff Bundle _root_.Topology BigOperators
end Poincare.Geometry.avP.aIX
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
theorem gtV
    {n : ℕ} {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {a b : ℝ} {F : bY n M (Set.Icc a b)}
    {circumference : ℝ} (P : oY.ac5 F circumference)
    (t : ℝ) (c0 c1 : ℝ → P.charts.Point)
    (A : agw (P.flow.metric t) c0 c1) :
    0 ≤ A.area ∧
      ∃ B : agw (F.metric t) (fun x => (c0 x).1) (fun x => (c1 x).1),
        B.map = (fun z => (A.map z).1) ∧
        B.area = fec P t A ∧
        0 ≤ B.area ∧ B.area ≤ A.area := by
  exact uc4 P t c0 c1 A
    (ucZ P t c0 c1 A)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem oDr
    (N : ajz) (p : d6)
    (P : d6 →L[ℝ] d6) (hi : P.IsInvertible)
    (hP : ∀ u v, N.metric.inner p (P u) (P v) = inner ℝ u v)
    (theta nu w : d6)
    (lX : inner ℝ theta theta = 1) (horth : inner ℝ theta nu = 0) :
    inner ℝ nu (P.inverse (N.metric.ckV p (P theta) (P w))) =
      N.connection.aF p / 2 * inner ℝ nu w := by
  calc
    _ = N.metric.inner p (P nu)
        (P (P.inverse (N.metric.ckV p (P theta) (P w)))) :=
      (hP nu _).symm
    _ = N.metric.inner p (N.connection.curvature p (P w) (P theta) (P theta))
        (P nu) := by
      rw [hi.self_apply_inverse, N.metric.eKL N.connection,
        N.metric.symm]
    _ = N.connection.jW p (P w) (P theta) (P nu) (P theta) := rfl
    _ = N.connection.aF p / 2 * inner ℝ nu w := by
      rw [N.connection.cYp]
      simp only [hP, lX, horth, mul_one, mul_zero, sub_zero]
      rw [real_inner_comm w nu]
theorem uIG
    (N : ajz) (p : d6)
    (P : d6 →L[ℝ] d6) (hi : P.IsInvertible)
    (hP : ∀ u v, N.metric.inner p (P u) (P v) = inner ℝ u v)
    (theta nu : d6)
    (lX : inner ℝ theta theta = 1) (horth : inner ℝ theta nu = 0)
    {A V : ℝ → d6 →L[ℝ] d6} {t : ℝ}
    (hV : Qn V
      (-((P.inverse.comp ((N.metric.ckV p (P theta)).comp P)).comp
        (A t))) t) :
    Qn (fun s => inner ℝ nu (V s nu))
      (-(N.connection.aF p / 2) * inner ℝ nu (A t nu)) t := by
  have hv := hV.clm_apply (hasDerivAt_const t nu)
  have h := (hasDerivAt_const t nu).inner ℝ hv
  simp only [map_zero, add_zero, inner_zero_left] at h
  change HasDerivAt (fun s => inner ℝ nu (V s nu))
    (inner ℝ nu (-(P.inverse
      (N.metric.ckV p (P theta) (P (A t nu)))))) t at h
  rw [inner_neg_right,
    oDr N p P hi hP theta nu _ lX horth,
    ← neg_mul] at h
  exact h
theorem oFQ
    (N : ajz)
    {e : d6 → d6} {U : Set d6}
    (hU : IsOpen U) (h0 : (0 : d6) ∈ U)
    (he : Qf (𝓡 2) (𝓡 2) ∞ e U)
    (ow : ∀ v ∈ U,
      N.metric.og (fun s : ℝ => e (s • v)) {s | s • v ∈ U})
    (d7 : ∀ u v : d6,
      N.metric.inner (e 0) (mfderiv (𝓡 2) (𝓡 2) e 0 u)
        (mfderiv (𝓡 2) (𝓡 2) e 0 v) = inner ℝ u v)
    (theta : d6) (lX : ‖theta‖ = 1)
    {b : ℝ} (hb : 0 < b) (hsub : ∀ s ∈ Icc 0 b, s • theta ∈ U) :
    ∃ j v : ℝ → ℝ,
      j 0 = 0 ∧
      (∀ t ∈ Icc 0 b, Qn j (v t) t) ∧
      (∀ t ∈ Icc 0 b, Qn v
        (-(N.connection.aF (e (t • theta)) / 2) * j t) t) ∧
      (∀ t ∈ Icc 0 b, Qo ℝ ∞ j t) ∧
      ∀ t ∈ Ioc 0 b, |j t| = t * N.metric.zR e (t • theta) := by
  obtain ⟨basis, hbasis⟩ :=
    RiemannianMetric.jnQ (m := 1) theta lX
  subst theta
  obtain ⟨P, _hP0, hPi, hpair, hrad, hA0, hA, hV⟩ :=
    N.metric.kUV N.connection hU h0 he ow d7
      (basis 0) hb hsub
  let A : ℝ → d6 →L[ℝ] d6 :=
    fun t => (P t).inverse.comp (t • mfderiv (𝓡 2) (𝓡 2) e (t • basis 0))
  let j : ℝ → ℝ := fun t => inner ℝ (basis 1) (A t (basis 1))
  let v : ℝ → ℝ := fun t => inner ℝ (basis 1) (deriv A t (basis 1))
  refine ⟨j, v, ?_, ?_, ?_, ?_, ?_⟩
  · change inner ℝ (basis 1) (A 0 (basis 1)) = 0
    change A 0 = 0 at hA0
    rw [hA0]
    simp only [zero_apply, inner_zero_right]
  · intro t ht
    have hd : Qn A (deriv A t) t :=
      ((hA t ht).differentiableAt (by simp)).hasDerivAt
    simpa only [j, v, map_zero, add_zero, inner_zero_left] using
      (hasDerivAt_const t (basis 1)).inner ℝ
        (hd.clm_apply (hasDerivAt_const t (basis 1)))
  · intro t ht
    exact uIG N (e (t • basis 0))
      (P t) (hPi t ht) (hpair t ht) (basis 0) (basis 1)
      (by simp)
      (by simp only [basis.inner_eq_ite, Fin.zero_ne_one, if_false]) (hV t ht)
  · intro t ht
    exact contDiffAt_const.inner ℝ ((hA t ht).clm_apply contDiffAt_const)
  · intro t ht
    have hd := N.metric.kUX
      e basis ht.1 (P t) (hPi t ⟨ht.1.le, ht.2⟩)
        (hpair t ⟨ht.1.le, ht.2⟩) (hrad t ⟨ht.1.le, ht.2⟩).symm
    simpa only [Matrix.det_fin_one, Matrix.submatrix_apply, LinearMap.toMatrix_apply,
      basis.coe_toBasis, basis.coe_toBasis_repr_apply, basis.repr_apply_apply,
      Fin.succ_zero_eq_one, pow_one, j, A] using! hd
theorem uIA
    (N : ajz)
    {e : d6 → d6} {U : Set d6}
    (hU : IsOpen U) (h0 : (0 : d6) ∈ U)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e U)
    (ow : ∀ v ∈ U,
      N.metric.og (fun s : ℝ => e (s • v)) {s | s • v ∈ U})
    (d7 : ∀ u v : d6,
      N.metric.inner (e 0) (mfderiv (𝓡 2) (𝓡 2) e 0 u)
        (mfderiv (𝓡 2) (𝓡 2) e 0 v) = inner ℝ u v)
    (theta : d6) (lX : ‖theta‖ = 1)
    {b t : ℝ} (hb : 0 < b) (hsub : ∀ s ∈ Icc 0 b, s • theta ∈ U)
    (ht : t ∈ Ioo 0 b)
    (hi : Function.Injective (mfderiv (𝓡 2) (𝓡 2) e (t • theta))) :
    let y : ℝ → ℝ := fun s => s * N.metric.zR e (s • theta)
    deriv (deriv y) t + N.connection.aF (e (t • theta)) / 2 * y t = 0 := by
  let y : ℝ → ℝ := fun s => s * N.metric.zR e (s • theta)
  change deriv (deriv y) t + N.connection.aF (e (t • theta)) / 2 * y t = 0
  obtain ⟨j, v, _hj0, hj, hv, hjc, hdensity⟩ :=
    oFQ N hU h0 he ow d7 theta lX hb hsub
  have ht' : t ∈ Icc 0 b := ⟨ht.1.le, ht.2.le⟩
  have hjv : deriv j =ᶠ[𝓝 t] v := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (hj s ⟨hs.1.le, hs.2.le⟩).deriv
  have hj2 : deriv (deriv j) t =
      -(N.connection.aF (e (t • theta)) / 2) * j t :=
    ((hv t ht').congr_of_eventuallyEq hjv).deriv
  have hyr : 0 < y t := by
    exact mul_pos ht.1 (N.metric.aFq
      (he.contMDiffAt (hU.mem_nhds (hsub t ht'))) hi).2
  have hne : j t ≠ 0 := by
    apply abs_pos.mp
    rw [hdensity t ⟨ht.1, ht.2.le⟩]
    exact hyr
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have heq : -j =ᶠ[𝓝 t] y := by
      filter_upwards [isOpen_Ioo.mem_nhds ht,
        (hjc t ht').continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hneg)] with s hs hjs
      change -j s = y s
      exact (abs_of_neg hjs).symm.trans (hdensity s ⟨hs.1, hs.2.le⟩)
    have hd := heq.deriv.deriv_eq
    have uIH : deriv (deriv (-j)) t = -deriv (deriv j) t := by
      rw [deriv.neg']
      exact deriv.neg
    rw [uIH, hj2] at hd
    have bx2 : -j t = y t := heq.self_of_nhds
    rw [← hd, ← bx2]
    ring
  · have heq : j =ᶠ[𝓝 t] y := by
      filter_upwards [isOpen_Ioo.mem_nhds ht,
        (hjc t ht').continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpos)] with s hs hjs
      exact (abs_of_pos hjs).symm.trans (hdensity s ⟨hs.1, hs.2.le⟩)
    have hd := heq.deriv.deriv_eq
    have bx2 := heq.self_of_nhds
    rw [← hd, hj2, ← bx2]
    ring
end PoincareMT
end
end
section
noncomputable section
open Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal NNReal Bundle
universe u
namespace PoincareMT.u9
theorem tCk
    {n : ℕ} {M : Type u} [Qc M] [T2Space M]
    [Qd (Qa ℝ (Fin n)) M]
    [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M)
    (hcompact : Qq (univ : Set M)) (p0 : M) :
    ∃ O : Set M, IsOpen O ∧ p0 ∈ O ∧
      ∃ H : ℝ × (M × M) → M,
        Qf
          ((𝓘(ℝ, ℝ)).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) ∞ H
          (Ioo (-1 : ℝ) 2 ×ˢ (O ×ˢ O)) ∧
        (∀ p ∈ O, ∀ q ∈ O,
          g.edist p q < ENNReal.ofReal 1 ∧
          H (0, p, q) = p ∧ H (1, p, q) = q ∧
          g.og (fun t => H (t, p, q)) (Ioo (-1 : ℝ) 2) ∧
          (∀ t ∈ Ioo (-1 : ℝ) 2,
            g.cV (H (t, p, q))
              (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s => H (s, p, q)) t 1) =
                (g.edist p q).toReal) ∧
          g.pathELength (fun t => H (t, p, q)) 0 1 = g.edist p q ∧
          (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            g.edist (H (s, p, q)) (H (t, p, q)) =
              ENNReal.ofReal |s - t| * g.edist p q)) ∧
        (∀ p ∈ O, ∀ t ∈ Ioo (-1 : ℝ) 2, H (t, p, p) = p) ∧
        (∀ p ∈ O, ∀ q ∈ O, ∀ gamma : ℝ → M,
          g.og gamma (Ioo (-1 : ℝ) 2) →
          gamma 0 = p → gamma 1 = q →
          g.pathELength gamma 0 1 = g.edist p q →
          EqOn gamma (fun t => H (t, p, q)) (Ioo (-1 : ℝ) 2)) := by
  classical
  let : Jd M := ChartedSpace.locallyCompactSpace
    (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qs (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Jb M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let E := Qa ℝ (Fin n)
  let c := extChartAt (𝓡 n) p0
  let x0 : E := c p0
  let B : E → E →L[ℝ] E →L[ℝ] ℝ := g.c7 c.symm
  have hc0 : p0 ∈ c.source := mem_extChartAt_source p0
  have hx0 : x0 ∈ c.target := c.map_source hc0
  have bHx : IsOpen c.source := isOpen_extChartAt_source p0
  have htopen : IsOpen c.target := isOpen_extChartAt_target p0
  have hB : Qu ℝ ∞ B c.target := g.apf p0
  obtain ⟨e, he0, kWA, _hsource, _htarget, _he, hei, c63,
      Gamma, ahj, hspec⟩ :=
    od8 htopen hB
      (fun y hy => g.aDh p0 hy)
      (fun y _ v w => g.symm _ _ _) hx0
  obtain ⟨eta, jh, kWB⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds he0)
  have agg {y v : E} (hy : y ∈ ball x0 eta) (hv : v ∈ ball 0 eta) :
      (y, v) ∈ e.source := by
    apply kWB
    simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using And.intro hy hv
  let curve : (E × E) → ℝ → M := fun z t => c.symm (Gamma (z, t)).1
  have aak (z : E × E) (hz : z ∈ e.source) :
      g.og (curve z) (Ioo (-2 : ℝ) 2) := by
    apply g.dx6 p0 isOpen_Ioo
      (q := fun t => (Gamma (z, t)).1) (w := fun t => (Gamma (z, t)).2)
    intro t ht
    have hd := (hspec z hz).2.2 t ht
    refine ⟨hd.1, ?_, ?_⟩
    · simpa [aMY] using hd.2.hasFDerivAt.fst.hasDerivAt
    · simpa +instances [B, c, aMY] using!
        hd.2.hasFDerivAt.snd.hasDerivAt
  have cq2 (z : E × E) (hz : z ∈ e.source) :
      curve z 0 = c.symm z.1 := by
    dsimp only [curve]
    rw [(hspec z hz).1]
  have joY (z : E × E) (hz : z ∈ e.source) :
      curve z 1 = c.symm (e z).2 := by
    dsimp only [curve]
    rw [(hspec z hz).2.1]
  have hO8 (z : E × E) (hz : z ∈ e.source) :
      Qn (fun t => c (curve z t)) z.2 0 := by
    have hd : Qn (fun t => (Gamma (z, t)).1) z.2 0 := by
      simpa [(hspec z hz).1, aMY] using
        ((hspec z hz).2.2 0 (by norm_num)).2.hasFDerivAt.fst.hasDerivAt
    have heq : (fun t => c (curve z t)) =ᶠ[𝓝 0] fun t => (Gamma (z, t)).1 := by
      filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-2) 2 by norm_num)]
        with t ht
      exact c.right_inv ((hspec z hz).2.2 t ht).1
    exact hd.congr_of_eventuallyEq heq
  have kWC : Qk (𝓡 n) (𝓡 n) ∞ c.symm x0 :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) p0).contMDiffAt
      (htopen.mem_nhds hx0)
  have bbZ : Function.Injective (mfderiv (𝓡 n) (𝓡 n) c.symm x0) := by
    simpa only [c, modelWithCornersSelf_coe, range_id, mfderivWithin_univ] using
      (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) (x := p0) hx0).injective
  obtain ⟨A, hA, _hdet⟩ := g.dlk bbZ
  have iJ := g.kVr kWC A hA
    (ε := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨V, asj, hVopen, hV0⟩ := _root_.mem_nhds_iff.mp iJ
  let C : ℝ := 2 * (‖A.symm.toContinuousLinearMap‖ + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hnorm (y : E) (hy : y ∈ V) (v : E) :
      ‖v‖ ≤ C * g.cV (c.symm y) (mfderiv (𝓡 n) (𝓡 n) c.symm y v) := by
    have hlo := (asj hy v).1
    have hN : 0 ≤ g.cV (c.symm y)
        (mfderiv (𝓡 n) (𝓡 n) c.symm y v) := Real.sqrt_nonneg _
    have kF : ‖A v‖ ≤ 2 * g.cV (c.symm y)
        (mfderiv (𝓡 n) (𝓡 n) c.symm y v) := by linarith
    calc
      ‖v‖ = ‖A.symm (A v)‖ := by rw [A.symm_apply_apply]
      _ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖A v‖ :=
        A.symm.toContinuousLinearMap.le_opNorm (A v)
      _ ≤ ‖A.symm.toContinuousLinearMap‖ *
          (2 * g.cV (c.symm y) (mfderiv (𝓡 n) (𝓡 n) c.symm y v)) :=
        mul_le_mul_of_nonneg_left kF (norm_nonneg _)
      _ ≤ C * g.cV (c.symm y) (mfderiv (𝓡 n) (𝓡 n) c.symm y v) := by
        dsimp only [C]
        nlinarith
  have bsL : ContinuousAt (fun p : M => c p) p0 :=
    continuousAt_extChartAt (I := 𝓡 n) p0
  have hcc : ContinuousAt (fun pq : M × M => (c pq.1, c pq.2)) (p0, p0) :=
    (bsL.comp continuousAt_fst).prodMk (bsL.comp continuousAt_snd)
  have het : (x0, x0) ∈ e.target := kWA ▸ e.map_source he0
  obtain ⟨U1, U2, hU1, kWD, hU2, kWE, hUV⟩ :=
    mem_nhds_prod_iff'.mp (hcc.preimage_mem_nhds (e.open_target.mem_nhds het))
  have cQ : {p : M | p ∈ c.source ∧ c p ∈ ball x0 eta ∧ c p ∈ V} ∈ 𝓝 p0 :=
    inter_mem (bHx.mem_nhds hc0)
      (bsL.preimage_mem_nhds
        (inter_mem (isOpen_ball.mem_nhds (mem_ball_self jh)) (hVopen.mem_nhds hV0)))
  obtain ⟨W, hWsub, amu, hpW⟩ := _root_.mem_nhds_iff.mp cQ
  let delta : ℝ := min 1 (eta / C) / 4
  have hdelta : 0 < delta := div_pos (lt_min zero_lt_one (div_pos jh hC)) (by norm_num)
  have hd1 : 2 * delta < 1 := by
    have hh := min_le_left (1 : ℝ) (eta / C)
    dsimp only [delta]
    linarith
  have bHO : C * (2 * delta) < eta := by
    have hh := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) (eta / C)) hC.le
    have hdiv : C * (eta / C) = eta := by field_simp [hC.ne']
    rw [hdiv] at hh
    dsimp only [delta]
    nlinarith
  let O : Set M := (U1 ∩ U2) ∩ (W ∩ g.ball p0 delta)
  have fHv : IsOpen (g.ball p0 delta) := by
    have heq : g.ball p0 delta = Metric.eball p0 (ENNReal.ofReal delta) := by
      ext p
      change (g.edist p0 p < ENNReal.ofReal delta) ↔
        (g.edist p p0 < ENNReal.ofReal delta)
      rw [show g.edist p0 p = g.edist p p0 from Manifold.riemannianEDist_comm]
    rw [heq]
    exact Metric.isOpen_eball
  have bvf : IsOpen O := (hU1.inter hU2).inter (amu.inter fHv)
  have hpO : p0 ∈ O := by
    refine ⟨⟨kWD, kWE⟩, hpW, ?_⟩
    change g.edist p0 p0 < ENNReal.ofReal delta
    simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_self] using
      ENNReal.ofReal_pos.mpr hdelta
  have bE5 {p : M} (hp : p ∈ O) : p ∈ c.source := (hWsub hp.2.1).1
  have kWF {p : M} (hp : p ∈ O) : c p ∈ ball x0 eta := (hWsub hp.2.1).2.1
  have hOV {p : M} (hp : p ∈ O) : c p ∈ V := (hWsub hp.2.1).2.2
  have hO9 {p q : M} (hp : p ∈ O) (hq : q ∈ O) :
      (c p, c q) ∈ e.target :=
    hUV (show (p, q) ∈ U1 ×ˢ U2 from ⟨hp.1.1, hq.1.2⟩)
  have gq0 {p q : M} (hp : p ∈ O) (hq : q ∈ O) :
      g.edist p q < ENNReal.ofReal 1 ∧ C * (g.edist p q).toReal < eta := by
    have hdist : g.edist p q < ENNReal.ofReal (2 * delta) := by
      calc
        g.edist p q ≤ g.edist p p0 + g.edist p0 q :=
          Manifold.riemannianEDist_triangle
        _ < ENNReal.ofReal delta + ENNReal.ofReal delta := ENNReal.add_lt_add
          (by
            rw [show g.edist p p0 = g.edist p0 p from Manifold.riemannianEDist_comm]
            exact hp.2.2) hq.2.2
        _ = ENNReal.ofReal (2 * delta) := by
          rw [← ENNReal.ofReal_add hdelta.le hdelta.le]
          congr 1
          ring
    refine ⟨hdist.trans ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hd1), ?_⟩
    exact (mul_lt_mul_of_pos_left (ENNReal.toReal_lt_of_lt_ofReal hdist) hC).trans bHO
  let Z : M × M → E × E := fun pq => e.symm (c pq.1, c pq.2)
  let H : ℝ × (M × M) → M := fun w => curve (Z w.2) w.1
  have hZ {p q : M} (hp : p ∈ O) (hq : q ∈ O) : Z (p, q) ∈ e.source :=
    e.map_target (hO9 hp hq)
  have tCl {p q : M} (hp : p ∈ O) (hq : q ∈ O) : (Z (p, q)).1 = c p := by
    exact (c63 _ (hZ hp hq)).symm.trans
      (congrArg Prod.fst (e.right_inv (hO9 hp hq)))
  have hH0 {p q : M} (hp : p ∈ O) (hq : q ∈ O) : H (0, p, q) = p := by
    change curve (Z (p, q)) 0 = p
    rw [cq2 _ (hZ hp hq), tCl hp hq]
    exact c.left_inv (bE5 hp)
  have hH1 {p q : M} (hp : p ∈ O) (hq : q ∈ O) : H (1, p, q) = q := by
    change curve (Z (p, q)) 1 = q
    rw [joY _ (hZ hp hq), e.right_inv (hO9 hp hq)]
    exact c.left_inv (bE5 hq)
  have kWG {p q : M} (hp : p ∈ O) (hq : q ∈ O) :
      g.og (fun t => H (t, p, q)) (Ioo (-1 : ℝ) 2) := by
    intro t ht
    exact aak _ (hZ hp hq) t ⟨by linarith [ht.1], ht.2⟩
  have czg : Qf
      ((𝓘(ℝ, ℝ)).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) ∞ H
      (Ioo (-1 : ℝ) 2 ×ˢ (O ×ˢ O)) := by
    have hc : Qf (𝓡 n) (𝓡 n) ∞ c c.source := by
      simpa only [c, extChartAt_source] using
        (contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := p0))
    have aae : Qf ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, E × E) ∞
        (fun pq : M × M => (c pq.1, c pq.2)) (O ×ˢ O) :=
      (hc.comp contMDiff_fst.contMDiffOn (fun _ hw => bE5 hw.1)).prodMk_space
        (hc.comp contMDiff_snd.contMDiffOn (fun _ hw => bE5 hw.2))
    have hZm : Qf ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, E × E) ∞ Z (O ×ˢ O) :=
      (contMDiffOn_iff_contDiffOn.mpr hei).comp aae
        (fun _ hw => hO9 hw.1 hw.2)
    have anc : Qf
        ((𝓘(ℝ, ℝ)).prod ((𝓡 n).prod (𝓡 n))) 𝓘(ℝ, (E × E) × ℝ) ∞
        (fun w : ℝ × (M × M) => (Z w.2, w.1))
        (Ioo (-1 : ℝ) 2 ×ˢ (O ×ˢ O)) :=
      (hZm.comp contMDiff_snd.contMDiffOn (fun _ hw => hw.2)).prodMk_space
        contMDiff_fst.contMDiffOn
    have hpos : Qf 𝓘(ℝ, (E × E) × ℝ) (𝓡 n) ∞
        (fun w => (Gamma w).1) (e.source ×ˢ Ioo (-2 : ℝ) 2) :=
      contMDiffOn_iff_contDiffOn.mpr ahj.fst
    exact (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) p0).comp
      (hpos.comp anc (fun _ hw =>
        ⟨hZ hw.2.1 hw.2.2, by constructor <;> linarith [hw.1.1, hw.1.2]⟩))
      (fun w hw => ((hspec _ (hZ hw.2.1 hw.2.2)).2.2 w.1
        ⟨by linarith [hw.1.1], hw.1.2⟩).1)
  have hclosed {eps : ℝ} (oQ : 0 < eps) :
      Icc (0 : ℝ) 1 ⊆ Ioo (-eps) (1 + eps) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have aev {eps : ℝ} (oQ : 0 < eps) {gamma : ℝ → M}
      (kN : g.og gamma (Ioo (-eps) (1 + eps)))
      {p : M} (hp : p ∈ O) (hstart : gamma 0 = p) :
      ‖deriv (fun t => c (gamma t)) 0‖ ≤
        C * g.cV (gamma 0)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma 0 1) := by
    have h0 : (0 : ℝ) ∈ Ioo (-eps) (1 + eps) := hclosed oQ (by norm_num)
    have hsrc : gamma 0 ∈ c.source := by simpa only [hstart] using bE5 hp
    have hd := (kN.aQV h0 p0 hsrc).1
    have heq : gamma =ᶠ[𝓝 0] fun t => c.symm (c (gamma t)) := by
      filter_upwards [(kN.contMDiffAt h0).continuousAt.preimage_mem_nhds
        (bHx.mem_nhds hsrc)] with t ht
      exact (c.left_inv ht).symm
    have d7 : g.cV (gamma 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma 0 1) =
        g.cV (c.symm (c p))
          (mfderiv (𝓡 n) (𝓡 n) c.symm (c p)
            (deriv (fun t => c (gamma t)) 0)) := by
      rw [← hstart]
      conv_lhs => rw [heq.mfderiv_eq, heq.self_of_nhds]
      have hh := g.gn8 p0 hd (c.map_source hsrc)
      simpa +instances only [c, RiemannianMetric.cV,
        RiemannianMetric.c7, ContinuousLinearMap.bilinearComp_apply] using! hh
    rw [d7]
    exact hnorm _ (hOV hp) _
  have od9 {eps : ℝ} (oQ : 0 < eps) {gamma : ℝ → M}
      (kN : g.og gamma (Ioo (-eps) (1 + eps)))
      {p q : M} (uj : g.pathELength gamma 0 1 = g.edist p q) :
      ∀ t ∈ Ioo (-eps) (1 + eps),
        g.cV (gamma t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma t 1) =
          (g.edist p q).toReal := by
    obtain ⟨Cs, hCs⟩ := kN.bxo (by linarith)
    have tCm : g.pathELength gamma 0 1 = ENNReal.ofReal (Cs : ℝ) := by
      simpa using g.cPA (a := 0) (b := 1)
        (fun t ht => hCs t (hclosed oQ ht))
    have kWH : (Cs : ℝ) = (g.edist p q).toReal := by
      have hh := congrArg ENNReal.toReal (tCm.symm.trans uj)
      exact (ENNReal.toReal_ofReal Cs.2).symm.trans hh
    exact fun t ht => (hCs t ht).trans kWH
  have hmatch {p q : M} (hp : p ∈ O) (hq : q ∈ O)
      {eps : ℝ} (oQ : 0 < eps) {gamma : ℝ → M}
      (kN : g.og gamma (Ioo (-eps) (1 + eps)))
      (hstart : gamma 0 = p) (ax8 : gamma 1 = q)
      (oM : g.cV (gamma 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma 0 1) = (g.edist p q).toReal) :
      ∀ t ∈ Icc (0 : ℝ) 1, gamma =ᶠ[𝓝 t] fun t => H (t, p, q) := by
    let v : E := deriv (fun t => c (gamma t)) 0
    have hv : v ∈ ball (0 : E) eta := by
      have hh := aev oQ kN hp hstart
      rw [oM] at hh
      simpa only [Metric.mem_ball, dist_zero_right] using hh.trans_lt (gq0 hp hq).2
    have hz : (c p, v) ∈ e.source := agg (kWF hp) hv
    have heq0 : gamma 0 = curve (c p, v) 0 := by
      rw [hstart, cq2 _ hz, c.left_inv (bE5 hp)]
    have epx : deriv (fun t => c (gamma t)) 0 =
        deriv (fun t => c (curve (c p, v) t)) 0 := (hO8 _ hz).deriv.symm
    have hgeq := (show g.og gamma (Icc (0 : ℝ) 1) from
      fun t ht => kN t (hclosed oQ ht)).b4f
        (show g.og (curve (c p, v)) (Icc (0 : ℝ) 1) from
          fun t ht => aak _ hz t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (convex_Icc (0 : ℝ) 1).isPreconnected (t₀ := 0) (by norm_num) p0
        (by simpa only [hstart] using bE5 hp) heq0 epx
    have j6 : curve (c p, v) 1 = q :=
      (hgeq 1 (by norm_num)).self_of_nhds.symm.trans ax8
    have hP3 : (e (c p, v)).2 = c q := by
      have hh := congrArg c j6
      rw [joY _ hz] at hh
      have ht : (e (c p, v)).2 ∈ c.target := by
        rw [← (hspec _ hz).2.1]
        exact ((hspec _ hz).2.2 1 (by norm_num)).1
      rwa [c.right_inv ht] at hh
    have ckZ : e (c p, v) = (c p, c q) :=
      Prod.ext (c63 _ hz) hP3
    have anc : Z (p, q) = (c p, v) := by
      change e.symm (c p, c q) = (c p, v)
      rw [← ckZ, e.left_inv hz]
    intro t ht
    simpa only [H, anc] using hgeq t ht
  have dOr (p : M) (hp : p ∈ O) (q : M) (hq : q ∈ O) :
      g.edist p q < ENNReal.ofReal 1 ∧
      H (0, p, q) = p ∧ H (1, p, q) = q ∧
      g.og (fun t => H (t, p, q)) (Ioo (-1 : ℝ) 2) ∧
      (∀ t ∈ Ioo (-1 : ℝ) 2,
        g.cV (H (t, p, q))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s => H (s, p, q)) t 1) =
            (g.edist p q).toReal) ∧
      g.pathELength (fun t => H (t, p, q)) 0 1 = g.edist p q ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        g.edist (H (s, p, q)) (H (t, p, q)) =
          ENNReal.ofReal |s - t| * g.edist p q) := by
    obtain ⟨eps, oQ, gamma, kN, hstart, ax8, hmin⟩ :=
      g.cro p q (by norm_num : (0 : ℝ) < 1)
        (hcompact.of_isClosed_subset isClosed_closure (subset_univ _)) (gq0 hp hq).1
    have uj := kN.hF4 oQ hstart hmin
    have oM := od9 oQ kN uj
    have hgeq := hmatch hp hq oQ kN hstart ax8
      (oM 0 (hclosed oQ (by norm_num)))
    have tCn : g.cV (H (0, p, q))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => H (t, p, q)) 0 1) =
          (g.edist p q).toReal := by
      have hh := oM 0 (hclosed oQ (by norm_num))
      rw [(hgeq 0 (by norm_num)).mfderiv_eq,
        (hgeq 0 (by norm_num)).self_of_nhds] at hh
      exact hh
    obtain ⟨Cs, hCs⟩ := (kWG hp hq).bxo (by norm_num)
    have kWH : (Cs : ℝ) = (g.edist p q).toReal :=
      (hCs 0 (by norm_num)).symm.trans tCn
    have oea : ∀ t ∈ Ioo (-1 : ℝ) 2,
        g.cV (H (t, p, q))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s => H (s, p, q)) t 1) =
            (g.edist p q).toReal := fun t ht => (hCs t ht).trans kWH
    have hfinite : g.edist p q ≠ ⊤ := ne_top_of_lt ((gq0 hp hq).1.trans_le le_top)
    refine ⟨(gq0 hp hq).1, hH0 hp hq, hH1 hp hq, kWG hp hq, oea, ?_, ?_⟩
    · have hh := g.cPA (a := 0) (b := 1)
        (fun t ht => oea t (by constructor <;> linarith [ht.1, ht.2]))
      simpa only [sub_zero, ENNReal.ofReal_one, mul_one,
        ENNReal.ofReal_toReal hfinite] using hh
    · intro s hs t ht
      have hgs : gamma s = H (s, p, q) := (hgeq s hs).self_of_nhds
      have hgt : gamma t = H (t, p, q) := (hgeq t ht).self_of_nhds
      rw [← hgs, ← hgt]
      exact hmin s hs t ht
  have hunique (p : M) (hp : p ∈ O) (q : M) (hq : q ∈ O) (gamma : ℝ → M)
      (kN : g.og gamma (Ioo (-1 : ℝ) 2))
      (hstart : gamma 0 = p) (ax8 : gamma 1 = q)
      (uj : g.pathELength gamma 0 1 = g.edist p q) :
      EqOn gamma (fun t => H (t, p, q)) (Ioo (-1 : ℝ) 2) := by
    have dk8 : g.og gamma (Ioo (-1 : ℝ) (1 + 1)) := by
      simpa only [one_add_one_eq_two] using kN
    have oM := od9 zero_lt_one dk8 uj
    exact kN.eok (kWG hp hq) (convex_Ioo (-1 : ℝ) 2).isPreconnected
      (t₀ := 0) (by norm_num)
      (hmatch hp hq zero_lt_one dk8 hstart ax8
        (oM 0 (by norm_num)) 0 (by norm_num))
  refine ⟨O, bvf, hpO, H, czg, dOr, ?_, hunique⟩
  intro p hp t ht
  have hconst : g.pathELength (fun _ : ℝ => p) 0 1 = g.edist p p := by
    have hz : ∀ s ∈ Icc (0 : ℝ) 1,
        g.cV p (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun _ : ℝ => p) s 1) = 0 := by
      intro s _
      simp [RiemannianMetric.cV]
    simpa only [ENNReal.ofReal_zero, zero_mul, RiemannianMetric.edist,
      Manifold.riemannianEDist_self] using g.cPA hz
  exact (hunique p hp p hp (fun _ => p) (g.e9r p _)
    rfl rfl hconst ht).symm
end PoincareMT.u9
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace PoincareMT.bY.aAD
open Poincare.Analysis.acI.aq7
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} (F : bY n M J)
  (e : Qv (Qa ℝ (Fin n)) M)
  (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
  (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
include he hei
theorem p4n :
    Qu ℝ ∞ (fun z : l9 n =>
      (F.connection (-z.2)).aF (e z.1)) (domain J e) := by
  have hρ := dlh F e he hei
  have hd : Qu ℝ ∞ (Canonical.ait (density F e)) (domain J e) :=
    (hρ.fderiv_of_isOpen (cyL e) (by simp)).clm_apply contDiffOn_const
  apply (hd.div hρ (fun z hz => (dpl F e he hei hz.1).ne')).congr
  intro z hz
  change (F.connection (-z.2)).aF (e z.1) =
    Canonical.ait (density F e) z / density F e z
  rw [lGE F e he hei hz, mul_div_cancel_right₀ _
    (dpl F e he hei hz.1).ne']
end PoincareMT.bY.aAD
namespace Poincare.Analysis.Elliptic
variable {E : Type*} [Qi E] [Qp ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [Qm E]
  [(volume : Measure E).IsAddHaarMeasure]
theorem p36
    {I : Set ℝ} {O : Set E} (hI : IsOpen I) (hO : IsOpen O)
    {u : ℝ × E → ℝ} {L : ℝ≥0} (hu : LipschitzOnWith L u (I ×ˢ O)) :
    ∀ᵐ z ∂(volume.restrict I).prod (volume.restrict O),
      deriv (fun t => u (t, z.2)) z.1 = fderiv ℝ u z (1, 0) := by
  let : (volume : Measure (ℝ × E)).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure E)).IsAddHaarMeasure
    infer_instance
  rw [Measure.prod_restrict]
  have h := crZ.fHg
    (volume : Measure (ℝ × E)) (hI.prod hO) hu
  filter_upwards [ae_restrict_of_ae h,
    ae_restrict_mem (hI.measurableSet.prod hO.measurableSet)] with z hz hzU
  exact ((hz hzU).hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv
end Poincare.Analysis.Elliptic
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Topology
open Poincare.Analysis.acI.aq7
namespace PoincareMT.bY.aAD
variable {n : ℕ}
theorem p4N
    {u : l9 n → ℝ} {z : l9 n}
    (hu : Qr ℝ u z) (hz : 0 < z.2) (v : l9 n) :
    fderiv ℝ (fun y : l9 n => y.2 ^ (-(n : ℝ) / 2) * Real.exp (-u y)) z v =
      z.2 ^ (-(n : ℝ) / 2) * Real.exp (-u z) *
        (-(n : ℝ) / (2 * z.2) * v.2 - fderiv ℝ u z v) := by
  have hp := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).rpow_const
    (p := -(n : ℝ) / 2) (Or.inl hz.ne')
  have hd := (hp.fun_mul hu.hasFDerivAt.neg.exp).fderiv
  simp only [Pi.neg_apply] at hd
  rw [hd]
  simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, ContinuousLinearMap.coe_snd']
  rw [Real.rpow_sub hz, Real.rpow_one]
  field_simp
  ring
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} (F : bY n M J)
  (e : Qv (Qa ℝ (Fin n)) M)
  (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
  (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
include he hei
theorem yCl
    {u : l9 n → ℝ} {z : l9 n}
    (hu : Qr ℝ u z) (hz : z ∈ domain J e) (hτ : 0 < z.2) :
    Canonical.ait (fun y : l9 n => density F e y *
      (y.2 ^ (-(n : ℝ) / 2) * Real.exp (-u y))) z =
    density F e z * (z.2 ^ (-(n : ℝ) / 2) * Real.exp (-u z)) *
      (-Canonical.ait u z + (F.connection (-z.2)).aF (e z.1) -
        (n : ℝ) / (2 * z.2)) := by
  have hρ := ((dlh F e he hei).contDiffAt
    ((cyL e).mem_nhds hz)).differentiableAt (by simp)
  have hv : Qr ℝ (fun y : l9 n =>
      y.2 ^ (-(n : ℝ) / 2) * Real.exp (-u y)) z :=
    ((differentiableAt_snd (𝕜 := ℝ) (p := z)).rpow_const
      (p := -(n : ℝ) / 2) (Or.inl hτ.ne')).fun_mul hu.neg.exp
  change fderiv ℝ _ z (0, 1) = _
  rw [fderiv_fun_mul hρ hv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [p4N hu hτ,
    show fderiv ℝ (density F e) z (0, 1) =
      (F.connection (-z.2)).aF (e z.1) * density F e z from
        lGE F e he hei hz]
  simp only [Canonical.ait, mul_one]
  ring
end PoincareMT.bY.aAD
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem mcE {J : Set ℝ}
    (F : bY n M J) (T : ℝ) (f : M × ℝ → ℝ) (τ : ℝ) (q : M) :
    aTL F T f τ q =
      ((F.metric (T - τ)).cV q
        ((F.connection (T - τ)).gradient (fun x => f (x, τ)) q)) ^ 2 := by
  let g := F.metric (T - τ)
  let D := F.connection (T - τ)
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis q
  have h := b.sum_sq_norm_inner_left (D.gradient (fun x => f (x, τ)) q)
  have hn : ‖D.gradient (fun x => f (x, τ)) q‖ =
      g.cV q (D.gradient (fun x => f (x, τ)) q) := rfl
  rw [hn] at h
  change (∑ i, (mvfderiv (𝓡 n) (fun x => f (x, τ)) q (b i)) ^ 2) = _
  simp only [Real.norm_eq_abs, sq_abs] at h
  simpa only [show ∀ v, inner ℝ (D.gradient (fun x => f (x, τ)) q) v =
      mvfderiv (𝓡 n) (fun x => f (x, τ)) q v from D.aha _ q]
    using h
variable [Qj M] [Qm M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Ql M]
namespace RiemannianMetric
omit [T2Space M] [SecondCountableTopology M] [Ql M] in
theorem yAe (g : RiemannianMetric n M)
    (e : Qv (Qa ℝ (Fin n)) M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {G : Set M} (hG : IsOpen G) (aag : g.e6 Gᶜ = 0) :
    ∀ᵐ x ∂volume, x ∈ e.source → e x ∈ G := by
  let s := e.source \ (e.source ∩ e ⁻¹' G)
  have hs : MeasurableSet s := e.open_source.measurableSet.diff
    (e.continuousOn.isOpen_inter_preimage e.open_source hG).measurableSet
  have hse : s ⊆ e.source := sdiff_subset
  have himage : g.e6 (e '' s) = 0 := by
    apply measure_mono_null _ aag
    rintro _ ⟨x, hx, rfl⟩
    exact fun hxG => hx.2 ⟨hx.1, hxG⟩
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hρ (x : Qa ℝ (Fin n)) (hx : x ∈ s) :=
    g.aFq
      (he.contMDiffAt (e.open_source.mem_nhds hx.1)) (hD.mfderiv_injective hx.1)
  have hρc : Qh (fun x => ENNReal.ofReal (g.zR e x)) s :=
    fun x hx => (ENNReal.continuous_ofReal.continuousAt.comp
      (hρ x hx).1.continuousAt).continuousWithinAt
  have hz : ∀ᵐ x ∂volume.restrict s, ENNReal.ofReal (g.zR e x) = 0 := by
    apply (lintegral_eq_zero_iff' (hρc.aemeasurable hs)).mp
    rw [← g.cYg e he hei hs hse]
    exact himage
  have hfalse : ∀ᵐ x ∂volume.restrict s, False := by
    filter_upwards [hz, ae_restrict_mem hs] with x hx hxs
    exact (ENNReal.ofReal_pos.mpr (hρ x hxs).2).ne' hx
  have fMU : volume s = 0 := by simpa using hfalse
  apply ae_iff.mpr
  convert fMU using 1
  congr 1
  ext x
  simp [s]
end RiemannianMetric
namespace agf
theorem iCf {K : oz n M}
    {R τ : ℝ} {p q : M} (r : aZQ K.flow 0 R p q τ) :
    (fun x => aat K.flow 0 p x τ) =ᶠ[𝓝 q]
      (fun x => r.representative (x, τ)) := by
  have hn := (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
    (r.a5x.mem_nhds r.aCc)
  filter_upwards [hn] with x hx
  exact (r.cbo (x, τ) hx).symm
theorem iCg {K : oz n M}
    {R τ : ℝ} {p q : M} (r : aZQ K.flow 0 R p q τ) :
    Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => aat K.flow 0 p x τ) q :=
  r.dSj.congr_of_eventuallyEq
    (iCf r)
theorem p3P {K : oz n M}
    (P : agf K) {R τ : ℝ} {p q : M}
    (r : aZQ K.flow 0 R p q τ) (v : Qb (𝓡 n) q) :
    |mvfderiv (𝓡 n) (fun x => aat K.flow 0 p x τ) q v| ≤
      Real.sqrt (3 * aat K.flow 0 p q τ / τ) *
        (K.flow.metric (0 - τ)).cV q v := by
  have h := P.mcF r
  have hR := ((Classical.choice P.structural).structural M K).ahx (0 - τ)
    (by linarith [r.ai5]) q
  have oR : ((K.flow.metric (0 - τ)).cV q
      ((K.flow.connection (0 - τ)).gradient (fun x => r.representative (x, τ)) q)) ^ 2 ≤
      3 * aat K.flow 0 p q τ / τ := by
    rw [← mcE]
    linarith
  have hnorm := (Real.sqrt_le_sqrt oR)
  rw [Real.sqrt_sq (show 0 ≤ (K.flow.metric (0 - τ)).cV q
    ((K.flow.connection (0 - τ)).gradient (fun x => r.representative (x, τ)) q)
      from Real.sqrt_nonneg _)] at hnorm
  have hd := (K.flow.connection (0 - τ)).b4x
    (fun x => r.representative (x, τ)) q v
  have heq := iCf r
  unfold mvfderiv
  rw [heq.mfderiv_eq]
  exact hd.trans (mul_le_mul_of_nonneg_right hnorm (Real.sqrt_nonneg _))
theorem yAf {K : oz n M}
    (P : agf K) {R τ : ℝ} {p q : M}
    (r : aZQ K.flow 0 R p q τ) (v : Qb (𝓡 n) q) :
    |mvfderiv (𝓡 n) (fun x => Real.sqrt (aat K.flow 0 p x τ)) q v| ≤
      (Real.sqrt (3 / τ) / 2) * (K.flow.metric (0 - τ)).cV q v := by
  let l := aat K.flow 0 p q τ
  have hτ := r.ai5
  have hl : 0 < l := P.cTU p q τ r.ai5
  have hs := iCg r
  have yT := Real.hasDerivAt_sqrt hl.ne'
  have hchain : mvfderiv (𝓡 n)
      (fun x => Real.sqrt (aat K.flow 0 p x τ)) q v =
      (1 / (2 * Real.sqrt l)) *
        mvfderiv (𝓡 n) (fun x => aat K.flow 0 p x τ) q v := by
    rw [show (fun x => Real.sqrt (aat K.flow 0 p x τ)) =
        Real.sqrt ∘ (fun x => aat K.flow 0 p x τ) from rfl,
      mvfderiv_comp q yT.differentiableAt.mdifferentiableAt
        (hs.mdifferentiableAt (by simp))]
    simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
    change (fderiv ℝ Real.sqrt l) _ = _
    rw [yT.hasFDerivAt.fderiv]
    change (_ : ℝ) * _ = _ * _
    simp only [LinearMap.id_apply, NormedSpace.fromTangentSpace]
    exact mul_comm _ _
  rw [hchain, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.sqrt l))]
  have h := mul_le_mul_of_nonneg_left (P.p3P r v)
    (by positivity : 0 ≤ 1 / (2 * Real.sqrt l))
  have heq : 1 / (2 * Real.sqrt l) * Real.sqrt (3 * l / τ) = Real.sqrt (3 / τ) / 2 := by
    rw [show 3 * l / τ = (3 / τ) * l by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 3 / τ)]
    field_simp
  calc
    _ ≤ 1 / (2 * Real.sqrt l) *
        (Real.sqrt (3 * l / τ) * (K.flow.metric (0 - τ)).cV q v) := h
    _ = _ := by rw [← mul_assoc, heq]
theorem yAg
    {K : oz n M} (P : agf K)
    {R τ : ℝ} {p : M} (D : fpl K.flow 0 R p)
    (hτ : 0 < τ) (hτR : τ < R)
    {e : Qa ℝ (Fin n) → M} {V : Set (Qa ℝ (Fin n))}
    (he : ∀ x ∈ V, ContinuousAt e x) {B : ℝ≥0}
    (zO : ∀ x ∈ V, ∀ y ∈ V,
      (K.flow.metric (0 - τ)).edist (e x) (e y) ≤ (B : ℝ≥0∞) * EDist.edist x y) :
    LocallyLipschitzOn V (fun x => Real.sqrt (aat K.flow 0 p (e x) τ)) := by
  let g := K.flow.metric 0
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qs (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Jb M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have mcG : LipschitzOnWith B e V := by
    intro x hx y hy
    exact (((Classical.choice P.structural).structural M K).fph
      (0 - τ) 0 (by linarith) le_rfl (e x) (e y)).trans (zO x hx y hy)
  have mcH : LipschitzOnWith B (fun x => (e x, τ)) V := by
    simpa using mcG.prodMk (LipschitzWith.const τ).lipschitzOnWith
  have iCh : LocallyLipschitzOn (univ ×ˢ Ioo 0 R)
      (fun z : M × ℝ => aat K.flow 0 p z.1 z.2) := D.jZS
  intro x hx
  obtain ⟨L, W, hW, hWL⟩ := iCh (x := (e x, τ)) ⟨mem_univ _, hτ, hτR⟩
  have hW' : W ∈ 𝓝 (e x, τ) := by
    rwa [nhdsWithin_eq_nhds.mpr ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      ⟨mem_univ _, hτ, hτR⟩)] at hW
  let f := fun y => aat K.flow 0 p (e y) τ
  have hfc : ContinuousAt f x := (P.cvt p τ hτ).continuousAt.comp (he x hx)
  obtain ⟨A, S, hS, hSL⟩ := (Real.contDiffAt_sqrt
    (P.cTU p (e x) τ hτ).ne' (n := 1)).exists_lipschitzOnWith
  let T := V ∩ (fun y => (e y, τ)) ⁻¹' W ∩ f ⁻¹' S
  refine ⟨A * (L * B), T, ?_, ?_⟩
  · exact inter_mem (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (((he x hx).prodMk continuousAt_const).preimage_mem_nhds hW')))
        (mem_nhdsWithin_of_mem_nhds (hfc.preimage_mem_nhds hS))
  · apply hSL.comp
      (hWL.comp (mcH.mono (fun _ ht => ht.1.1)) (fun _ ht => ht.1.2))
    exact fun _ ht => ht.2
theorem iCi {K : oz n M}
    {R τ : ℝ} {p : M} (D : fpl K.flow 0 R p)
    (hτ : 0 < τ) (hτR : τ < R)
    (e : Qv (Qa ℝ (Fin n)) M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target) :
    ∀ᵐ x ∂volume, x ∈ e.source → (e x, τ) ∈ D.ahS := by
  apply (K.flow.metric (0 - τ)).yAe e he hei
    (D.ahS_open.preimage (continuous_id.prodMk continuous_const))
  rw [← auP]
  exact D.iCj τ hτ hτR
theorem yAh
    {K : oz n M} (P : agf K)
    {R τ : ℝ} {p : M} {e : Qa ℝ (Fin n) → M}
    {x : Qa ℝ (Fin n)}
    (he : Qk (𝓡 n) (𝓡 n) ∞ e x)
    (r : aZQ K.flow 0 R p (e x) τ)
    {B : ℝ≥0} (hB : ∀ v : Qa ℝ (Fin n),
      (K.flow.metric (0 - τ)).cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) ≤ B * ‖v‖) :
    Qr ℝ (fun z => Real.sqrt (aat K.flow 0 p (e z) τ)) x ∧
      ‖fderiv ℝ (fun z => Real.sqrt (aat K.flow 0 p (e z) τ)) x‖ ≤
        (Real.sqrt (3 / τ) / 2) * B := by
  let f := fun q => Real.sqrt (aat K.flow 0 p q τ)
  have hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (e x) :=
    (Real.contDiffAt_sqrt (P.cTU p (e x) τ r.ai5).ne').comp_contMDiffAt
      (f := fun q => aat K.flow 0 p q τ) (iCg r)
  have hd := (hf.comp x he).mdifferentiableAt (by simp)
  refine ⟨hd.differentiableAt, ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hchain : fderiv ℝ (fun z => f (e z)) x v =
      mvfderiv (𝓡 n) f (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) := by
    have h := mvfderiv_comp x (hf.mdifferentiableAt (by simp))
      (he.mdifferentiableAt (by simp))
    have hh := congrArg (fun A => A v) h
    simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      Function.comp_def] at hh
    exact hh
  rw [Real.norm_eq_abs, hchain]
  exact (P.yAf r _).trans
    ((mul_le_mul_of_nonneg_left (hB v) (by positivity)).trans_eq (by ring))
end agf
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qj M] [Qm M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Ql M]
namespace agf
theorem yAj {K : oz n M}
    (P : agf K) {R τ : ℝ} {p q : M}
    (r : aZQ K.flow 0 R p q τ) :
    -2 * aat K.flow 0 p q τ / τ ≤
      deriv (fun s => aat K.flow 0 p q s) τ := by
  have heq : (fun s => aat K.flow 0 p q s) =ᶠ[𝓝 τ]
      (fun s => r.representative (q, s)) := by
    have hnb := (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (r.a5x.mem_nhds r.aCc)
    filter_upwards [hnb] with s hs
    exact (r.cbo (q, s) hs).symm
  obtain ⟨d, hd⟩ := r.fUl_derivative
  rw [(hd.congr_of_eventuallyEq heq).deriv, ← hd.deriv]
  exact P.p3Q r
theorem mcI {K : oz n M}
    {R : ℝ} {p : M} (D : fpl K.flow 0 R p)
    (q : M) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < R) :
    AbsolutelyContinuousOnInterval (fun τ => aat K.flow 0 p q τ) a b := by
  let g := K.flow.metric 0
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qs (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Jb M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have iCh : LocallyLipschitzOn (univ ×ˢ Ioo 0 R)
      (fun z : M × ℝ => aat K.flow 0 p z.1 z.2) := D.jZS
  have hloc : LocallyLipschitzOn (Icc a b)
      (fun τ => aat K.flow 0 p q τ) := by
    intro τ hτ
    have htime : τ ∈ Ioo 0 R := ⟨ha.trans_le hτ.1, hτ.2.trans_lt hb⟩
    obtain ⟨L, U, hU, hL⟩ := iCh (x := (q, τ)) ⟨mem_univ q, htime⟩
    have hU' : U ∈ 𝓝 (q, τ) := by
      rwa [nhdsWithin_eq_nhds.mpr ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        ⟨mem_univ q, htime⟩)] at hU
    refine ⟨L, (fun s => (q, s)) ⁻¹' U, ?_, ?_⟩
    · exact mem_nhdsWithin_of_mem_nhds
        ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hU')
    · simpa only [mul_one, Function.comp_def] using
        hL.comp (LipschitzWith.prodMk_left q).lipschitzOnWith (mapsTo_preimage _ _)
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact isCompact_Icc
  exact (show LipschitzOnWith L (fun τ => aat K.flow 0 p q τ) (uIcc a b) by
    simpa only [uIcc_of_le hab] using hL).absolutelyContinuousOnInterval
theorem mcD {K : oz n M}
    (P : agf K) (p q : M)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    aat K.flow 0 p q a * a ^ 2 ≤
      aat K.flow 0 p q b * b ^ 2 := by
  obtain ⟨V⟩ := P.cAZ (b + 1) (by linarith)
  obtain ⟨D⟩ := V.dVC p
  have hae : ∀ᵐ x ∂m7 (K.flow.metric 0),
      aat K.flow 0 p x a * a ^ 2 ≤
        aat K.flow 0 p x b * b ^ 2 := by
    filter_upwards [P.mcJ D] with x hx
    have hsub : Ioo a b ⊆ Ioo 0 (b + 1) :=
      fun τ hτ => ⟨ha.trans hτ.1, by linarith [hτ.2]⟩
    have hreg : ∀ᵐ τ ∂volume.restrict (Ioo a b), (x, τ) ∈ D.ahS :=
      hx.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    apply yAk ha hab
      (mcI D x ha hab (by linarith))
    filter_upwards [hreg] with τ hτ
    obtain ⟨r⟩ := D.dFY (x, τ) hτ
    exact P.yAj r
  have hclosed : IsClosed {x : M | aat K.flow 0 p x a * a ^ 2 ≤
      aat K.flow 0 p x b * b ^ 2} :=
    isClosed_le ((P.cvt p a ha).mul continuous_const)
      ((P.cvt p b (ha.trans_le hab)).mul continuous_const)
  exact hclosed.closure_subset_iff.mpr (fun _ h => h)
    ((m7 (K.flow.metric 0)).dense_of_ae hae q)
theorem p3R {K : oz n M}
    (P : agf K) (p q : M)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    aat K.flow 0 p q a ≤
      aat K.flow 0 p q b * b ^ 2 / a ^ 2 := by
  exact (le_div_iff₀ (pow_pos ha 2)).mpr
    (P.mcD p q ha hab)
end agf
namespace afq
theorem yz4 {K : oz n M}
    (S : afq K) (P : agf K)
    (k : ℕ) (σ : ℝ) (hσ : 0 < σ) (kHK : σ ≤ 1) :
    ((S.rescaling k).flow.connection (-σ)).aF (S.base k) ≤
      3 * (n : ℝ) / (2 * σ ^ 3) := by
  have hs := S.iO k
  have ha : 0 < S.scale k * σ := mul_pos hs hσ
  have hab : S.scale k * σ ≤ S.scale k := by nlinarith
  have hl := P.mcD S.reference (S.base k) ha hab
  have hbase := mul_le_mul_of_nonneg_right (S.f0y k)
    (sq_nonneg (S.scale k))
  have uj : aat K.flow 0 S.reference (S.base k) (S.scale k * σ) * σ ^ 2 ≤
      (n : ℝ) / 2 := by
    apply (mul_le_mul_iff_right₀ (pow_pos hs 2)).mp
    nlinarith [hl.trans hbase]
  have hscalar := P.iCk S.reference (S.base k) (S.scale k * σ) ha
  have afnF := mul_le_mul_of_nonneg_right ((le_div_iff₀ ha).mp hscalar)
    (sq_nonneg σ)
  rw [(S.rescaling k).dDt (-σ) (by linarith)]
  rw [show S.scale k * (-σ) = 0 - (S.scale k * σ) by ring]
  apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (pow_pos hσ 3))).mpr
  nlinarith
end afq
end PoincareMT
end
section
noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff Bundle
namespace PoincareMT.bcx
private theorem yIk
    {M : Type*} [Qc M] [Qd bjC M]
    [Qe (𝓡 3) ∞ M]
    {f : M → ℝ} (hf : Qg (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {O : Set M} (hO : IsOpen O)
    (hreg : ∀ x ∈ O, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) (a : ℝ) :
    LocallyConnectedSpace {x | x ∈ O ∧ f x = a} := by
  let U : TopologicalSpace.Opens M := ⟨O, hO⟩
  let S := {x | x ∈ O ∧ f x = a}
  let : Fact (Module.finrank ℝ bjC = 2 + 1) :=
    ⟨by simp [bjC]⟩
  let := Poincare.Geometry.Manifold.ahV.ahu hf U hreg 2 a
  let := ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 2))
    (Poincare.Geometry.Manifold.ahV.akZ f U a)
  let e : S ≃ₜ Poincare.Geometry.Manifold.ahV.akZ f U a :=
    { toFun := fun x => ⟨⟨x, x.property.1⟩, x.property.2⟩
      invFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact e.locallyConnectedSpace
theorem yIh
    {M : Type*} [MetricSpace M] [Qd bjC M]
    [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g)
    {K O : Set M} (hK : Qq K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ d : ℝ, 0 < d ∧ ∀ (f : M → ℝ), Qg (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      (∀ x ∈ O, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) →
      ∀ a : ℝ, Qq {x | x ∈ O ∧ f x = a} →
        {x | x ∈ O ∧ f x = a} ⊆ K →
      ∀ x ∈ {x | x ∈ O ∧ f x = a},
        ∃ y ∈ connectedComponentIn {x | x ∈ O ∧ f x = a} x,
        ∃ z ∈ connectedComponentIn {x | x ∈ O ∧ f x = a} x,
          d ≤ dist y z := by
  obtain ⟨d, hd, hbound⟩ := yH8 hK hO hKO
  refine ⟨d, hd, ?_⟩
  intro f hf hreg a hS hSK x hx
  let S := {y | y ∈ O ∧ f y = a}
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : LocallyConnectedSpace S := yIk hf hO hreg a
  let p : S := ⟨x, hx⟩
  let C := connectedComponent p
  have hC : IsOpen C := isOpen_connectedComponent
  let : CompactSpace C := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  let : Ql C := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  obtain ⟨s, hs, U, hU, _, e, he⟩ := D.yH5 hf hO hreg a hS
  let j : (C × Ioo (-s) s) → (S × Ioo (-s) s) := Prod.map Subtype.val id
  have hj : IsOpenEmbedding j := hC.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  let F : (C × Ioo (-s) s) → M := fun z => (e (j z) : M)
  have hF : IsOpenEmbedding F := hU.isOpenEmbedding_subtypeVal.comp (e.isOpenEmbedding.comp hj)
  let c := hF.isEmbedding.toHomeomorph
  have hcenter (y : C) : (c (y, ⟨0, neg_lt_zero.mpr hs, hs⟩) : M) = y.1.1 := by
    exact he y.1
  obtain ⟨y, z, hyz⟩ := hbound f (hf.mdifferentiable (by simp)).mdifferentiableOn hreg
    C (range F) hF.isOpen_range s hs c
    (fun y => by rw [hcenter]; exact hSK y.1.property) a
    (fun y => by rw [hcenter]; exact y.1.property.2)
  rw [hcenter, hcenter] at hyz
  rw [connectedComponentIn_eq_image hx]
  exact ⟨y.1.1, ⟨y.1, y.2, rfl⟩, z.1.1, ⟨z.1, z.2, rfl⟩, hyz⟩
end PoincareMT.bcx
end
end
section
open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
theorem nRL
    {n : ℕ} {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {a b : ℝ} (hab : a < b) (F : bY n M (Icc a b))
    (bb3 : ∀ t ∈ Icc a b, (F.connection t).adt)
    (D : ℝ) (hD : 0 ≤ D)
    (hnorm : ∀ t ∈ Icc a b, ∀ x : M, (F.connection t).z6 x ≤ D ^ 2)
    (f : aZ → M) (hf : Qg (𝓡 2) (𝓡 n) 1 f) :
    kJV F D f := by
  let A := fun s z => a3S (F.metric s) f z
  let V := fun s z => -bKW (F.connection s) f z
  have hd (z : aW) (t : ℝ) (ht : t ∈ Icc a b) :
      Jc (fun s => A s z) (V t z) (Icc a b) t :=
    yxg F f z ht
  have hv (z : aW) (t : ℝ) (ht : t ∈ Icc a b) :
      |V t z| ≤ 4 * D * A t z := by
    simpa only [V, abs_neg] using
      yxh (F.connection t) (bb3 t ht) hD (hnorm t ht) f z
  have hAi (s : ℝ) : Integrable (A s) volume :=
    fDS (F.metric s) f hf
  have hA0 (z : aW) : 0 ≤ A a z :=
    ckn (F.metric a) (f ∘ aeJ) z
  let K := Real.exp (4 * D * (b - a))
  have hA (z : aW) (t : ℝ) (ht : t ∈ Icc a b) : A t z ≤ K * A a z := by
    have h := q6.nUV (hd z) (hv z)
      (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩) ht
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a)
        (by positivity))) (hA0 z))
  let bound := fun z => 4 * D * K * A a z
  have hbound : Integrable bound volume := (hAi a).const_mul (4 * D * K)
  have hV (z : aW) (t : ℝ) (ht : t ∈ Icc a b) : ‖V t z‖ ≤ bound z := by
    rw [Real.norm_eq_abs]
    exact (hv z t ht).trans (by
      simpa only [bound, mul_assoc] using
        mul_le_mul_of_nonneg_left (hA z t ht) (by positivity : 0 ≤ 4 * D))
  have hlip (z : aW) {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
      ‖A s z - A t z‖ ≤ bound z * ‖s - t‖ :=
    (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => A s z) (f' := fun s => V s z) (hd z) (hV z) ht hs
  have bED (t : ℝ) (ht : t ∈ Icc a b) :
      Integrable (V t) volume ∧
        Jc (fun s => ∫ z, A s z ∂volume) (∫ z, V t z ∂volume) (Icc a b) t := by
    let : NeBot (𝓝[Icc a b \ {t}] t) :=
      accPt_principal_iff_nhdsWithin.mp ((uniqueDiffOn_Icc hab) t ht).accPt
    exact q6.sOW hAi hbound
      (Eventually.of_forall fun z s hs => hlip z ht hs)
      (Eventually.of_forall fun z => hd z t ht)
  have htrace (t : ℝ) (ht : t ∈ Icc a b) :
      Integrable (bKW (F.connection t) f) volume := by
    exact integrable_neg_iff.mp (bED t ht).1
  apply yxi F D f htrace
  · intro t ht
    simpa only [A, V, aGY, integral_neg] using (bED t ht).2
  · intro t ht
    rw [← integral_neg]
    change |∫ z, V t z ∂volume| ≤ 4 * D * aGY (F.metric t) f
    calc
      |∫ z, V t z ∂volume| ≤ ∫ z, ‖V t z‖ ∂volume := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (V t)
      _ ≤ ∫ z, 4 * D * A t z ∂volume :=
        integral_mono (bED t ht).1.norm ((hAi t).const_mul (4 * D))
          (fun z => by simpa only [Real.norm_eq_abs] using hv z t ht)
      _ = 4 * D * aGY (F.metric t) f := integral_const_mul _ _
end PoincareMT
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle
namespace PoincareMT
theorem mbW (z : aW) :
    auC.zR aeJ z =
      16 / (‖z‖ ^ 2 + 4) ^ 2 := by
  unfold RiemannianMetric.zR
  have acN : (Matrix.of (fun i j : Fin 2 =>
      auC.inner (aeJ z)
        (mfderiv (𝓡 2) (𝓡 2) aeJ z (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (mfderiv (𝓡 2) (𝓡 2) aeJ z (EuclideanSpace.basisFun (Fin 2) ℝ j)))) =
      Matrix.diagonal (fun _ : Fin 2 => 16 / (‖z‖ ^ 2 + 4) ^ 2) := by
    ext i j
    simp only [Matrix.of_apply, d3L, d3w,
      Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;>
      simp [EuclideanSpace.basisFun, EuclideanSpace.inner_single_left]
  rw [acN, Matrix.det_diagonal, Fin.prod_univ_two, Real.sqrt_mul_self (by positivity)]
theorem kMV (p : aZ) :
    auC.e6 {p} = 0 := by
  let g := auC
  let : Bundle.RiemannianBundle (Qb (𝓡 2) : aZ → Type) :=
    ⟨g.toRiemannianMetric⟩
  let : Qs aW
      (Qb (𝓡 2) : aZ → Type) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : Jb aZ := EMetricSpace.ofRiemannianMetric (𝓡 2) aZ
  let : NullSingletonClass (Measure.hausdorffMeasure (2 : ℝ) : Measure aZ) :=
    Measure.nullSingletonClass_hausdorff aZ (by norm_num)
  change (Measure.euclideanHausdorffMeasure 2 : Measure aZ) {p} = 0
  rw [Measure.euclideanHausdorffMeasure_def]
  simp
theorem g8I (φ : aZ → ℝ) (hφ : Qy φ) :
    (∫ p, φ p ∂auC.e6) =
      ∫ z : aW, φ (aeJ z) * (16 / (‖z‖ ^ 2 + 4) ^ 2) := by
  have ht : arU.target = univ := by simp [arU]
  have hs : arU.source = {aF6}ᶜ := by simp [arU]
  have aag : auC.e6 (arU.source)ᶜ = 0 := by
    rw [hs, compl_compl]
    exact kMV _
  have hi := auC.dki
    arU.symm
    (by rw [cOB]; exact contMDiffOn_chart_symm)
    (by rw [cOB]; exact contMDiffOn_chart)
    (hφ.continuousOn)
  change (∫ p in arU.source, φ p ∂auC.e6) =
    ∫ z in arU.target, φ (aeJ z) *
      auC.zR aeJ z at hi
  have hae : ∀ᵐ p ∂auC.e6, p ∈ arU.source := by
    rw [ae_iff]
    exact aag
  rw [← integral_eq_setIntegral hae φ, ht,
    setIntegral_univ] at hi
  simpa only [mbW] using hi
theorem jhj :
    auC.e6.real univ = 4 * Real.pi := by
  have h := g8I (fun _ => 1) continuous_const
  simpa only [integral_const, smul_eq_mul, mul_one, one_mul,
    yxX] using h
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
  d5.abd
theorem yND
    {S : aew.{u}} {T : ℝ} (hT : 0 < T)
    (G : ab9 S (Ioc (-T) 0))
    (hlocal : ∀ A : ℝ, 0 < A →
      ∀ U : TopologicalSpace.Opens G.limit.carrier.carrier,
        (U : Set G.limit.carrier.carrier) =
          (G.limit.flow.metric 0).ball G.limit.base A →
        ∃ delta : ℝ, 0 < delta ∧
          ∃ P : bY 3 U (Icc (-(T + delta)) 0),
            (∀ t ∈ Ioc (-T) 0, ∀ (x : U)
              (v w : Qb (𝓡 3) x),
              (P.metric t).inner x v w =
                (G.limit.flow.metric t).inner x.val
                  (mfderiv (𝓡 3) (𝓡 3)
                    (Subtype.val : U → G.limit.carrier.carrier) x v)
                  (mfderiv (𝓡 3) (𝓡 3)
                    (Subtype.val : U → G.limit.carrier.carrier) x w)) ∧
            ∀ t ∈ Icc (-(T + delta)) 0, ∀ x : U,
              (P.connection t).aaO x) :
    ∃ aTM : bY 3 G.limit.carrier.carrier (Icc (-T) 0),
      (∀ t ∈ Ioc (-T) 0, aTM.metric t = G.limit.flow.metric t) ∧
      (∀ t ∈ Icc (-T) 0,
        G.limit.carrier.aio (aTM.metric t)) ∧
      (∀ t ∈ Icc (-T) 0, ∀ x : G.limit.carrier.carrier,
        (aTM.connection t).aaO x) ∧
      (∀ (x : G.limit.carrier.carrier) (v : Qb (𝓡 3) x),
        (G.limit.flow.metric 0).inner x v v ≤
          (aTM.metric (-T)).inner x v v) ∧
      ∀ A : ℝ, 0 < A →
      ∀ U : TopologicalSpace.Opens G.limit.carrier.carrier,
        (U : Set G.limit.carrier.carrier) =
          (G.limit.flow.metric 0).ball G.limit.base A →
        ∃ delta : ℝ, 0 < delta ∧
          ∃ P : bY 3 U (Icc (-(T + delta)) 0),
            (∀ t ∈ Icc (-T) 0, ∀ (x : U)
              (v w : Qb (𝓡 3) x),
              (P.metric t).inner x v w =
                (aTM.metric t).inner x.val
                  (mfderiv (𝓡 3) (𝓡 3)
                    (Subtype.val : U → G.limit.carrier.carrier) x v)
                  (mfderiv (𝓡 3) (𝓡 3)
                    (Subtype.val : U → G.limit.carrier.carrier) x w)) ∧
            ∀ t ∈ Icc (-(T + delta)) 0, ∀ x : U,
              (P.connection t).aaO x := by
  classical
  let M := G.limit.carrier.carrier
  let g0 : RiemannianMetric 3 M := G.limit.flow.metric 0
  let p : M := G.limit.base
  have htime : -T < 0 := by linarith
  have mf5 (r : ℝ) : IsOpen (g0.ball p r) := by
    let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
      ⟨g0.toRiemannianMetric⟩
    let : Jb M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
    change IsOpen {x : M | edist p x < ENNReal.ofReal r}
    exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
  let U (j : ℕ) : TopologicalSpace.Opens M :=
    ⟨g0.ball p (j + 1), mf5 (j + 1)⟩
  let q (j : ℕ) : U j → M := Subtype.val
  have hq (j : ℕ) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (q j) := by
    exact Poincare.auM (𝓡 3) (U j)
  let : Ql M := G.limit.connectedSpace
  have hcover (x : M) : ∃ j z, q j z = x := by
    let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
      ⟨g0.toRiemannianMetric⟩
    let : Jb M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
    have hfin : edist p x ≠ (⊤ : ℝ≥0∞) :=
      @Poincare.cOd M _ _ p x
    obtain ⟨j, hj⟩ := exists_nat_gt (ENNReal.toReal (edist p x))
    refine ⟨j, ⟨x, ?_⟩, rfl⟩
    change edist p x < ENNReal.ofReal (j + 1)
    rw [ENNReal.lt_ofReal_iff_toReal_lt hfin]
    linarith
  choose delta hdelta P eW0 mf6 using fun j : ℕ =>
    hlocal (j + 1) (by positivity : (0 : ℝ) < j + 1) (U j) (by rfl)
  have hsub (j : ℕ) : Icc (-T) 0 ⊆ Icc (-(T + delta j)) 0 := by
    intro t ht
    constructor
    · calc
        -(T + delta j) ≤ -T := by linarith [hdelta j]
        _ ≤ t := ht.1
    · exact ht.2
  let aGh (j : ℕ) : bY 3 (U j) (Icc (-T) 0) :=
    Poincare.Geometry.bY.ad8.asr (P j) (hsub j)
      ordConnected_Icc ⟨-T, ⟨le_rfl, by linarith⟩, 0, ⟨by linarith, le_rfl⟩, by linarith⟩
  let Fint : bY 3 M (Ioo (-T) 0) :=
    Poincare.Geometry.bY.ad8.asr G.limit.flow
      Ioo_subset_Ioc_self ordConnected_Ioo
      ⟨-T / 2, ⟨by linarith, by linarith⟩, -T / 3, ⟨by linarith, by linarith⟩,
        by linarith⟩
  have hinterior (t : ℝ) (ht : t ∈ Ioo (-T) 0) (j : ℕ) (x : U j)
      (v w : Qb (𝓡 3) x) :
      ((aGh j).metric t).inner x v w = (Fint.metric t).inner (q j x)
        (mfderiv (𝓡 3) (𝓡 3) (q j) x v)
        (mfderiv (𝓡 3) (𝓡 3) (q j) x w) := by
    simpa only [aGh, Fint, q, Poincare.Geometry.bY.ad8.asr]
      using eW0 j t (Ioo_subset_Ioc_self ht) x v w
  obtain ⟨aTM, d5s, cbN⟩ :=
    p7T (n := 3) (ι := ℕ)
      (U := fun j => U j) (M := M) (show -T < 0 by linarith)
      Fint aGh q hq hcover hinterior
  have iDc (g₁ g₂ : RiemannianMetric 3 M)
      (hinner : g₁.inner = g₂.inner) : g₁ = g₂ := by
    cases g₁
    cases g₂
    cases hinner
    rfl
  have aya (t : ℝ) (ht : t ∈ Ioc (-T) 0) :
      aTM.metric t = G.limit.flow.metric t := by
    apply iDc
    funext x
    ext v w
    have heq : EqOn (fun s => (aTM.metric s).inner x v w)
        (fun s => (G.limit.flow.metric s).inner x v w) (Ioo (-T) 0) := by
      intro s hs
      change (aTM.metric s).inner x v w = (G.limit.flow.metric s).inner x v w
      rw [d5s s hs]
      rfl
    have hleft : Qh (fun s => (aTM.metric s).inner x v w)
        (Ioc (-T) 0) := by
      intro s hs
      exact ((aTM.equation s ⟨le_of_lt hs.1, hs.2⟩ x v w).continuousWithinAt).mono
        (fun z hz => ⟨le_of_lt hz.1, hz.2⟩)
    have hright : Qh (fun s => (G.limit.flow.metric s).inner x v w)
        (Ioc (-T) 0) := by
      intro s hs
      exact (G.limit.flow.equation s hs x v w).continuousWithinAt
    exact heq.of_subset_closure hleft hright
      (fun s hs => ⟨hs.1, hs.2.le⟩)
      (by rw [closure_Ioo htime.ne]; exact fun s hs => ⟨le_of_lt hs.1, hs.2⟩) ht
  have hzero : aTM.metric 0 = g0 := by
    rw [aya 0 ⟨by linarith, le_rfl⟩]
  have yZ (t : ℝ) (ht : t ∈ Icc (-T) 0) (x : M) :
      (aTM.connection t).aaO x := by
    obtain ⟨j, z, rfl⟩ := hcover x
    exact (((aGh j).connection t).bOd
      (aTM.connection t) isOpen_univ (hq j).contMDiff.contMDiffOn
      (fun y _ v w => cbN t ht j y v w) (mem_univ z)).mp
      (mf6 j t (hsub j ht) z)
  have hdom (x : M) (v : Qb (𝓡 3) x) :
      g0.inner x v v ≤ (aTM.metric (-T)).inner x v v := by
    have awc : ∀ t ∈ Icc (-T) 0, ∀ z : M,
        ∀ w : Qb (𝓡 3) z, 0 ≤ (aTM.connection t).e4 z w w := by
      intro t ht z w
      exact ((aTM.connection t).aH9
        ((aTM.connection t).dBG) z
        (yZ t ht z) w).1
    have h := PoincareMT.bY.p8p aTM
      (convex_Icc (-T) 0) awc ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
      (by linarith) x v
    simpa only [hzero] using h
  have yNE : G.limit.carrier.aio (aTM.metric (-T)) := by
    let d₀ := (G.limit.carrier.bck g0).toPseudoEMetricSpace
    let d₁ := (G.limit.carrier.bck (aTM.metric (-T))).toPseudoEMetricSpace
    change @CompleteSpace M d₁.toUniformSpace
    apply Poincare.ibk d₀ d₁ p
      (G.limit.complete 0 G.limit.zero_mem)
    · change @Continuous M M G.limit.carrier.topologicalSpace
        G.limit.carrier.topologicalSpace id
      exact continuous_id
    · exact fun x => @Poincare.cOd M d₁
        (G.limit.carrier.gwi (aTM.metric (-T))) x p
    · intro R
      let r : ℝ := R + 1
      have hr : 0 < r := by dsimp [r]; positivity
      have hR : (R : ℝ≥0∞) < ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by dsimp [r]; linarith)
      have hmem (z : M) (hz : d₁.edist z p ≤ R) :
          z ∈ (aTM.metric (-T)).ball p r := by
        change d₁.edist p z < ENNReal.ofReal r
        rw [d₁.edist_comm]
        exact hz.trans_lt hR
      refine ⟨Real.toNNReal 1, fun x y hx hy => ?_⟩
      change g0.edist x y ≤ ENNReal.ofReal (1 : ℝ) *
        (aTM.metric (-T)).edist x y
      simpa only [ENNReal.ofReal_one, one_mul] using
        (RiemannianMetric.fDc
          (aTM.metric (-T)) g0 p r 1 hr one_pos
          (fun z _ w => by
            have yT := Real.sqrt_le_sqrt (hdom z w)
            simpa only [RiemannianMetric.cV, one_mul] using yT)
          (hmem x hx) (hmem y hy))
  have hcomplete (t : ℝ) (ht : t ∈ Icc (-T) 0) :
      G.limit.carrier.aio (aTM.metric t) := by
    by_cases hleft : t = -T
    · simpa only [hleft] using yNE
    · have ht' : t ∈ Ioc (-T) 0 := ⟨lt_of_le_of_ne ht.1 (Ne.symm hleft), ht.2⟩
      rw [aya t ht']
      exact G.limit.complete t ht'
  refine ⟨aTM, ?_, ?_, ?_, hdom, ?_⟩
  · intro t ht
    exact aya t ht
  · intro t ht
    exact hcomplete t ht
  · exact yZ
  · intro A hA V hV
    obtain ⟨delta, hdelta, P, eW0, mf6⟩ := hlocal A hA V hV
    refine ⟨delta, hdelta, P, ?_, mf6⟩
    intro t ht x v w
    have fXW : Icc (-T) 0 ⊆ Icc (-(T + delta)) 0 := by
      intro s hs
      exact ⟨(by
        calc
          -(T + delta) ≤ -T := by linarith [hdelta]
          _ ≤ s := hs.1), hs.2⟩
    have heq : EqOn (fun s => (P.metric s).inner x v w)
        (fun s => (aTM.metric s).inner x.val
          (mfderiv (𝓡 3) (𝓡 3)
            (Subtype.val : V → G.limit.carrier.carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3)
            (Subtype.val : V → G.limit.carrier.carrier) x w)) (Ioo (-T) 0) := by
      intro s hs
      change (P.metric s).inner x v w = (aTM.metric s).inner x.val
        (mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : V → G.limit.carrier.carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : V → G.limit.carrier.carrier) x w)
      rw [eW0 s (Ioo_subset_Ioc_self hs), ← aya s ⟨hs.1, hs.2.le⟩]
    have hleft : Qh (fun s => (P.metric s).inner x v w)
        (Icc (-T) 0) := by
      intro s hs
      exact ((P.equation s (fXW hs) x v w).continuousWithinAt).mono fXW
    have hright : Qh (fun s => (aTM.metric s).inner x.val
        (mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : V → G.limit.carrier.carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : V → G.limit.carrier.carrier) x w)) (Icc (-T) 0) := by
      intro s hs
      exact ((aTM.equation s hs x.val
        (mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : V → G.limit.carrier.carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : V → G.limit.carrier.carrier) x w)).continuousWithinAt)
    exact heq.of_subset_closure hleft hright Ioo_subset_Icc_self
      (by rw [closure_Ioo (ne_of_lt htime)]) ht
end PoincareMT.M30
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.M30
noncomputable def eXa {n : ℕ} (C : d5.{0} n) :
    d5.{u} n := by
  letI : Qc C.carrier := C.topologicalSpace
  letI : Qj C.carrier := C.measurableSpace
  letI : Qm C.carrier := C.borelSpace
  letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
  letI : T2Space C.carrier := C.t2Space
  letI : T3Space C.carrier := C.t3Space
  letI : SecondCountableTopology C.carrier := C.abd
  letI : Ql C.carrier := connectedSpace_iff_univ.mpr C.connected
  letI : Qd (Qa ℝ (Fin n)) (ULift.{u} C.carrier) :=
    Poincare.Manifold.aMS _ C.carrier
  letI : Qe (𝓡 n) ∞ (ULift.{u} C.carrier) :=
    Poincare.Manifold.aTa (𝓡 n) C.carrier
  letI : Ql (ULift.{u} C.carrier) :=
    Homeomorph.ulift.connectedSpace_iff.mpr inferInstance
  exact {
    carrier := ULift.{u} C.carrier
    topologicalSpace := inferInstance
    measurableSpace := inferInstance
    borelSpace := inferInstance
    chartedSpace := inferInstance
    isManifold := inferInstance
    t2Space := inferInstance
    t3Space := inferInstance
    abd := Homeomorph.ulift.secondCountableTopology
    connected := isConnected_univ }
noncomputable def ber {J : Set ℝ}
    (L : akC.{0} J) : akC.{u} J := by
  let C := L.carrier
  letI : Qc C.carrier := C.topologicalSpace
  letI : Qj C.carrier := C.measurableSpace
  letI : Qm C.carrier := C.borelSpace
  letI : Qd (Qa ℝ (Fin 3)) C.carrier := C.chartedSpace
  letI : Qe (𝓡 3) ∞ C.carrier := C.isManifold
  letI : T2Space C.carrier := C.t2Space
  letI : T3Space C.carrier := C.t3Space
  letI : SecondCountableTopology C.carrier := C.abd
  letI : Ql C.carrier := L.connectedSpace
  letI : Qd (Qa ℝ (Fin 3)) (ULift.{u} C.carrier) :=
    Poincare.Manifold.aMS _ C.carrier
  letI : Qe (𝓡 3) ∞ (ULift.{u} C.carrier) :=
    Poincare.Manifold.aTa (𝓡 3) C.carrier
  exact {
    carrier := eXa C
    connectedSpace := by
      change ConnectedSpace (ULift.{u} C.carrier)
      exact Homeomorph.ulift.connectedSpace_iff.mpr inferInstance
    base := ULift.up L.base
    flow := L.flow.ulift
    zero_mem := L.zero_mem
    bC9 := by
      rw [bY.bWR]
      exact L.bC9
    complete := by
      intro t ht
      exact (L.flow.daL t).mpr (L.complete t ht)
    au2 := by
      intro t ht x
      exact (L.flow.cAl t x).mpr
        (L.au2 t ht x.down)
    c2X := by
      intro I hI hIJ
      obtain ⟨B, hB, hbound⟩ := L.c2X I hI hIJ
      refine ⟨B, hB, ?_⟩
      intro t ht x
      rw [L.flow.b0V t x]
      exact hbound t ht x.down }
end PoincareMT.M30
end
section
noncomputable section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
private theorem wcF {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    (c⁻¹ * R) ^ (-1 / 2 : ℝ) = Real.sqrt c * R ^ (-1 / 2 : ℝ) := by
  rw [Real.mul_rpow (inv_nonneg.mpr hc.le) hR.le, Real.inv_rpow hc.le,
    neg_div, Real.rpow_neg hc.le, inv_inv, Real.sqrt_eq_rpow]
private theorem wcG {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    (c⁻¹ * R) ^ (-3 / 2 : ℝ) = Real.sqrt c ^ 3 * R ^ (-3 / 2 : ℝ) := by
  rw [Real.mul_rpow (inv_nonneg.mpr hc.le) hR.le, Real.inv_rpow hc.le,
    neg_div, Real.rpow_neg hc.le, inv_inv, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
  norm_num
private theorem wcH {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    (c⁻¹ * R) ^ (3 / 2 : ℝ) =
      (c⁻¹ * (Real.sqrt c)⁻¹) * R ^ (3 / 2 : ℝ) := by
  rw [Real.mul_rpow (inv_nonneg.mpr hc.le) hR.le, Real.inv_rpow hc.le,
    show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add hc, Real.rpow_one, mul_inv,
    Real.sqrt_eq_rpow]
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qj M] [Qm M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
def nJ.rescale (A : nJ g) (c : ℝ) (hc : 0 < c) :
    nJ (ac3 g c hc) := by
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hne : ENNReal.ofReal (Real.sqrt c) ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have hball (y : M) :
      (ac3 g c hc).ball y (Real.sqrt c * A.ajj y) =
        g.ball y (A.ajj y) := by
    rw [d2v, mul_div_cancel_left₀ _ hs.ne']
  refine { A with
    connection := asA g A.connection c hc
    j9 := A.j9.rescale c hc
    baK := by
      change asA g A.j9.connection c hc = _
      rw [A.baK]
    tZ := A.tZ.rescale c hc
    bq1 := by
      change asA g A.tZ.connection c hc = _
      rw [A.bq1]
    ahx := ?_
    aPT := ?_
    aKj := ?_
    aUB := ?_
    ajj := fun y => Real.sqrt c * A.ajj y
    aOC := fun y hy => mul_pos hs (A.aOC y hy)
    a28 := ?_
    aZP := by simpa only [hball] using A.aZP
    boL := by simpa only [hball] using A.boL
    bkV := ?_
    aND := ?_
    aUC := ?_
  }
  · intro x hx
    rw [bnW]
    exact mul_pos (inv_pos.mpr hc) (A.ahx x hx)
  · rw [wcI, lEO,
      wcF hc A.c1T,
      show A.aan * (Real.sqrt c * aem g A.connection A.carrier ^
        (-1 / 2 : ℝ)) = Real.sqrt c * (A.aan *
          aem g A.connection A.carrier ^ (-1 / 2 : ℝ)) by ring,
      ENNReal.ofReal_mul hs.le]
    simpa only [mul_comm] using
      ENNReal.mul_lt_mul_left hne ENNReal.ofReal_ne_top A.aPT
  · obtain ⟨b, hb, hbound⟩ := A.aKj
    refine ⟨b, hb, fun x hx y hy => ?_⟩
    simp only [bnW]
    calc
      _ ≤ c⁻¹ * (b * A.connection.aF x) :=
        mul_le_mul_of_nonneg_left (hbound x hx y hy) (inv_nonneg.mpr hc.le)
      _ = _ := by ring
  · rw [pdI, lEO,
      wcG hc A.c1T,
      ENNReal.ofReal_mul (pow_nonneg hs.le _), ENNReal.ofReal_pow hs.le]
    have h := ENNReal.mul_lt_mul_left (pow_ne_zero 3 hne)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) A.aUB
    simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  · intro y hy
    rw [hball, lEO, A.a28 y hy, mul_inv, mul_pow]
    simp only [inv_pow, Real.sq_sqrt hc.le]
  · obtain ⟨b, hb, hbound⟩ := A.bkV
    refine ⟨b, hb, fun y hy => ?_⟩
    rw [hball, pdI,
      mul_pow, show b * (Real.sqrt c ^ 3 * A.ajj y ^ 3) =
        Real.sqrt c ^ 3 * (b * A.ajj y ^ 3) by ring,
      ENNReal.ofReal_mul (pow_nonneg hs.le _), ENNReal.ofReal_pow hs.le]
    exact mul_le_mul_right (hbound y hy) _
  · obtain ⟨b, hb, hbound⟩ := A.aND
    refine ⟨b, hb, fun x hx => ?_⟩
    rw [wcJ, bnW,
      wcH hc (A.ahx x hx)]
    calc
      _ ≤ (c⁻¹ * (Real.sqrt c)⁻¹) *
          (b * A.connection.aF x ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hbound x hx) (by positivity)
      _ = _ := by ring
  · obtain ⟨b, hb, hbound⟩ := A.aUC
    refine ⟨b, hb, fun x hx => ?_⟩
    rw [wcK, abs_mul, abs_of_nonneg (sq_nonneg _),
      bnW, mul_pow]
    calc
      _ ≤ c⁻¹ ^ 2 * (b * A.connection.aF x ^ 2) :=
        mul_le_mul_of_nonneg_left (hbound x hx) (sq_nonneg _)
      _ = _ := by ring
section wcL
omit [T2Space M]
def nJ.evd {h : RiemannianMetric 3 M} (e : g = h)
    (A : nJ g) : nJ h := e ▸ A
@[simp] theorem nJ.wcM {h : RiemannianMetric 3 M}
    (e : g = h) (A : nJ g) : (A.evd e).epsilon = A.epsilon := by
  subst h
  rfl
@[simp] theorem nJ.wcN {h : RiemannianMetric 3 M}
    (e : g = h) (A : nJ g) : (A.evd e).aan = A.aan := by
  subst h
  rfl
@[simp] theorem nJ.wcO {h : RiemannianMetric 3 M}
    (e : g = h) (A : nJ g) : (A.evd e).carrier = A.carrier := by
  subst h
  rfl
@[simp] theorem nJ.wcP {h : RiemannianMetric 3 M}
    (e : g = h) (A : nJ g) : (A.evd e).core = A.core := by
  subst h
  rfl
@[simp] theorem nJ.wcQ {h : RiemannianMetric 3 M}
    (e : g = h) (A : nJ g) : (A.evd e).vQ = A.vQ := by
  subst h
  rfl
@[simp] theorem nJ.wcR {h : RiemannianMetric 3 M}
    (e : g = h) (A : nJ g) : (A.evd e).aqJ = A.aqJ := by
  subst h
  rfl
@[simp] theorem nJ.wcS {h : RiemannianMetric 3 M}
    (e : g = h) (A : nJ g) : (A.evd e).puncture = A.puncture := by
  subst h
  rfl
@[simp] theorem nJ.wcT {h : RiemannianMetric 3 M}
    (e : g = h) (A : nJ g) :
    (A.evd e).aa4 = A.aa4 := by
  subst h
  rfl
@[simp] theorem nJ.wcU {h : RiemannianMetric 3 M}
    (e : g = h) (A : nJ g) : (A.evd e).ajj = A.ajj := by
  subst h
  rfl
end wcL
end PoincareMT
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe v u
namespace PoincareMT
attribute [local instance] bY.aMS bY.aTa
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qj M] [Qm M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Ql M]
omit [T2Space M] [SecondCountableTopology M] [Ql M] in
theorem wc2 (F : bY n M (Iic 0))
    {kappa : ℝ} (aaS : aBl F kappa) :
    aBl (F.ulift : bY n (ULift.{v} M) (Iic 0)) kappa := by
  intro r₀ hr₀ t ht p r hr cru hbound
  rw [auP, F.gwh,
    ← auP]
  apply aaS r₀ hr₀ t ht p.down r hr cru
  intro s hs q hq
  have hmem : ULift.up.{v} q ∈ (F.ulift.metric t).ball p r := by
    simpa only [RiemannianMetric.ball, mem_ofPred_eq, F.cHT] using hq
  simpa only [F.b0V] using hbound s hs (ULift.up.{v} q) hmem
namespace oz
local instance cbE : SecondCountableTopology (ULift.{v} M) :=
  (Homeomorph.ulift : ULift.{v} M ≃ₜ M).isEmbedding.secondCountableTopology
local instance dDq : Ql (ULift.{v} M) :=
  (Homeomorph.ulift : ULift.{v} M ≃ₜ M).connectedSpace_iff.mpr inferInstance
noncomputable def ulift (K : oz n M) :
    oz n (ULift.{v} M) where
  flow := K.flow.ulift
  kappa := K.kappa
  aqS := K.aqS
  complete := fun t ht => (K.flow.daL t).2 (K.complete t ht)
  au2 := fun t ht x =>
    (K.flow.cAl t x).2
      (K.au2 t ht x.down)
  a72 := by
    intro t ht
    obtain ⟨C, hC, hbound⟩ := K.a72 t ht
    refine ⟨C, hC, fun x => ?_⟩
    simpa only [K.flow.b0V] using hbound x.down
  a6N := by
    intro t ht
    obtain ⟨x, hx⟩ := K.a6N t ht
    exact ⟨ULift.up x, by simpa only [K.flow.b0V] using hx⟩
  asd := wc2 K.flow K.asd
@[simp] theorem pdo (K : oz n M) :
    (K.ulift : oz n (ULift.{v} M)).flow = K.flow.ulift := rfl
@[simp] theorem ae5M (K : oz n M) :
    (K.ulift : oz n (ULift.{v} M)).kappa = K.kappa := rfl
@[simp] theorem bWR (K : oz n M)
    (t : ℝ) (x : ULift.{v} M) :
    (K.ulift.flow.connection t).aF x =
      (K.flow.connection t).aF x.down :=
  K.flow.bWR t x
@[simp] theorem b0V (K : oz n M)
    (t : ℝ) (x : ULift.{v} M) :
    (K.ulift.flow.connection t).iQ x =
      (K.flow.connection t).iQ x.down :=
  K.flow.b0V t x
@[simp] theorem lhl (K : oz n M)
    (t : ℝ) (j : ℕ) (x : ULift.{v} M) :
    (K.ulift.flow.connection t).aah j x =
      (K.flow.connection t).aah j x.down :=
  K.flow.lhl t j x
@[simp] theorem cHT (K : oz n M)
    (t : ℝ) (x y : ULift.{v} M) :
    (K.ulift.flow.metric t).edist x y = (K.flow.metric t).edist x.down y.down :=
  K.flow.cHT t x y
@[simp] theorem ae5N (K : oz n M)
    (t : ℝ) (x : ULift.{v} M) (r : ℝ) :
    m7 (K.ulift.flow.metric t) ((K.ulift.flow.metric t).ball x r) =
      m7 (K.flow.metric t) ((K.flow.metric t).ball x.down r) := by
  rw [auP, auP]
  exact K.flow.gwh t x r
end oz
end PoincareMT
end
end
section
open Set Filter
open scoped ContDiff Topology BigOperators
open Poincare.Analysis.Calculus
namespace PoincareMT
namespace bmS
private theorem lDb
    {E : Type*} [Qi E] [Qp ℝ E]
    {f : E → ℝ} {x : E} (hf : Qo ℝ ∞ f x) (v : E) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => fderiv ℝ f y v) x‖ ≤
      ‖ContinuousLinearMap.apply ℝ ℝ v‖ * ‖iteratedFDeriv ℝ (m + 1) f x‖ := by
  simpa only [norm_iteratedFDeriv_fderiv, Function.comp_def, ContinuousLinearMap.apply_apply] using
    (ContinuousLinearMap.apply ℝ ℝ v).norm_iteratedFDeriv_comp_left
      (hf.fderiv_right (m := ∞) (by simp)) (by exact_mod_cast le_top)
private theorem im9
    {E : Type*} [Qi E] [Qp ℝ E]
    {f g : E → ℝ} {x : E} (hf : Qo ℝ ∞ f x) (hg : Qo ℝ ∞ g x)
    (m : ℕ) {A B : ℝ} (hA : 0 ≤ A)
    (aO6 : ∀ j, j ≤ m → ‖iteratedFDeriv ℝ j f x‖ ≤ A)
    (bq4 : ∀ j, j ≤ m → ‖iteratedFDeriv ℝ j g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ m (fun y => f y * g y) x‖ ≤ (2 : ℝ) ^ m * A * B := by
  have h := dDl hf hg m
  simp only [smul_eq_mul] at h
  refine h.trans ?_
  calc
    ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j f x‖ * ‖iteratedFDeriv ℝ (m - j) g x‖ ≤
        ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * A * B := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (aO6 j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
          (by positivity))
        (bq4 (m - j) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ m * A * B := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose m
private theorem lDc
    {E : Type*} [Qi E] [Qp ℝ E]
    {f g : E → ℝ} {x : E} (hf : Qo ℝ ∞ f x) (hg : Qo ℝ ∞ g x)
    (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => f y - g y) x‖ ≤
      ‖iteratedFDeriv ℝ m f x‖ + ‖iteratedFDeriv ℝ m g x‖ := by
  change ‖iteratedFDeriv ℝ m (f - g) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply
    (hf.of_le (by exact_mod_cast le_top)) (hg.of_le (by exact_mod_cast le_top))]
  exact norm_sub_le _ _
private theorem fjY
    {E : Type*} [Qi E] [Qp ℝ E]
    {ι : Type*} [Fintype ι] {f : ι → E → ℝ} {x : E}
    (hf : ∀ i, Qo ℝ ∞ (f i) x) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => ∑ i, f i y) x‖ ≤
      ∑ i, ‖iteratedFDeriv ℝ m (f i) x‖ := by
  have heq := iteratedFDeriv_sum_apply
    (u := Finset.univ) (n := m)
    (fun i _ => (hf i).of_le (by exact_mod_cast le_top))
  have hfun : (fun y => ∑ i, f i y) = ∑ i, f i := by
    funext y
    simp only [Finset.sum_apply]
  rw [hfun, heq]
  exact norm_sum_le _ _
theorem lDd
    (u : ℝ) (hu : u < 1) (q : aZ) {B : abl} {x : n6}
    (hB : ∀ a b : Fin 3, Qo ℝ ∞ (fun y =>
      vh B (chartAt (Qa ℝ (Fin 2)) q) y a b -
        ab6 u (chartAt (Qa ℝ (Fin 2)) q) y a b) x)
    (k : ℕ) (a : Fin (2 + k) → Fin 3) :
    Qo ℝ ∞ (fun y => abt u
      (chartAt (Qa ℝ (Fin 2)) q) B k y a) x := by
  induction k with
  | zero => exact hB (a 0) (a 1)
  | succ k ih =>
    exact (((ih (fun i => a i.succ)).fderiv_right (by simp)).clm_apply contDiffAt_const).sub
      (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        (bqS hu q j (a 0) (a i.succ)).contDiffAt.mul
          (ih (Function.update (fun l => a l.succ) i j)))
private theorem lDe
    (q₀ : aZ) {K : Set n6} (hK : Qq K)
    (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (-1 : ℝ) 0, ∀ (q : aZ) (B : abl)
      (x : n6), x ∈ K → ∀ A : ℝ, 0 ≤ A →
      (∀ a b : Fin 3, Qo ℝ ∞ (fun y =>
        vh B (chartAt (Qa ℝ (Fin 2)) q) y a b -
          ab6 u (chartAt (Qa ℝ (Fin 2)) q) y a b) x) →
      (∀ j, j ≤ k + m → ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh B (chartAt (Qa ℝ (Fin 2)) q) y a b -
            ab6 u (chartAt (Qa ℝ (Fin 2)) q) y a b) x‖ ≤ A) →
      ∀ j, j ≤ m → ∀ a : Fin (2 + k) → Fin 3,
        ‖iteratedFDeriv ℝ j (fun y => abt u
          (chartAt (Qa ℝ (Fin 2)) q) B k y a) x‖ ≤ C * A := by
  classical
  induction k generalizing m with
  | zero =>
    refine ⟨1, zero_le_one, ?_⟩
    intro u hu q B x hx A hA hs hb j hj a
    simpa only [abt, one_mul] using hb j (by simpa using hj) (a 0) (a 1)
  | succ k ih =>
    obtain ⟨C, hC, hCb⟩ := ih (m + 1)
    obtain ⟨D, hD, hDb⟩ := v8R q₀ hK m
    let V : ℝ := ∑ i : Fin 3,
      ‖ContinuousLinearMap.apply ℝ ℝ (oK i)‖
    have hV : 0 ≤ V := Finset.sum_nonneg fun i _ =>
      norm_nonneg (ContinuousLinearMap.apply ℝ ℝ (oK i))
    refine ⟨(V + (2 + k : ℕ) * 3 * (2 : ℝ) ^ m * D) * C, by positivity, ?_⟩
    intro u hu q B x hx A hA hs hb j hj a
    have hu' : u < 1 := by linarith [hu.2]
    let T := fun (b : Fin (2 + k) → Fin 3) y =>
      abt u (chartAt (Qa ℝ (Fin 2)) q) B k y b
    have hTs (b : Fin (2 + k) → Fin 3) : Qo ℝ ∞ (T b) x :=
      lDd u hu' q hs k b
    have hTb (l : ℕ) (hl : l ≤ m + 1) (b : Fin (2 + k) → Fin 3) :
        ‖iteratedFDeriv ℝ l (T b) x‖ ≤ C * A :=
      hCb u hu q B x hx A hA hs (fun r hr => hb r (by omega)) l hl b
    let F := fun (i : Fin (2 + k)) (d : Fin 3) y =>
      akc u (chartAt (Qa ℝ (Fin 2)) q) y d (a 0) (a i.succ) *
        T (Function.update (fun l => a l.succ) i d) y
    have hFs (i : Fin (2 + k)) (d : Fin 3) : Qo ℝ ∞ (F i d) x :=
      (bqS hu' q d (a 0) (a i.succ)).contDiffAt.mul (hTs _)
    have hFb (i : Fin (2 + k)) (d : Fin 3) :
        ‖iteratedFDeriv ℝ j (F i d) x‖ ≤ ((2 : ℝ) ^ m * D * C) * A := by
      have hg (l : ℕ) (hl : l ≤ j) :
          ‖iteratedFDeriv ℝ l (fun y =>
            akc u (chartAt (Qa ℝ (Fin 2)) q)
              y d (a 0) (a i.succ)) x‖ ≤ D := by
        rw [fgO u q₀ q]
        exact hDb u hu l (hl.trans hj) d (a 0) (a i.succ) x hx
      have hmul := im9
        (bqS hu' q d (a 0) (a i.succ)).contDiffAt
        (hTs (Function.update (fun l => a l.succ) i d)) j hD hg
        (fun l hl => hTb l (by omega) _)
      calc
        ‖iteratedFDeriv ℝ j (F i d) x‖ ≤ (2 : ℝ) ^ j * D * (C * A) := hmul
        _ ≤ (2 : ℝ) ^ m * D * (C * A) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) hj) hD)
            (mul_nonneg hC hA)
        _ = ((2 : ℝ) ^ m * D * C) * A := by ring
    have hsum :
        ‖iteratedFDeriv ℝ j (fun y => ∑ i, ∑ d, F i d y) x‖ ≤
          (2 + k : ℕ) * 3 * (((2 : ℝ) ^ m * D * C) * A) := by
      calc
        _ ≤ ∑ i, ‖iteratedFDeriv ℝ j (fun y => ∑ d, F i d y) x‖ :=
          fjY (fun i => ContDiffAt.sum fun d _ => hFs i d) j
        _ ≤ ∑ i, ∑ d, ‖iteratedFDeriv ℝ j (F i d) x‖ :=
          Finset.sum_le_sum fun i _ => fjY (hFs i) j
        _ ≤ ∑ _i : Fin (2 + k), ∑ _d : Fin 3, (((2 : ℝ) ^ m * D * C) * A) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun d _ => hFb i d
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hd :
        ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ (T (fun i => a i.succ)) y
          (oK (a 0))) x‖ ≤ V * (C * A) := by
      apply (lDb (hTs _) _ j).trans
      apply mul_le_mul
      · exact Finset.single_le_sum (fun i _ =>
          norm_nonneg (ContinuousLinearMap.apply ℝ ℝ (oK i)))
          (Finset.mem_univ (a 0))
      · exact hTb (j + 1) (by omega) _
      · exact norm_nonneg _
      · exact hV
    have hsub := lDc
      (f := fun y => fderiv ℝ (T (fun i => a i.succ)) y (oK (a 0)))
      (g := fun y => ∑ i, ∑ d, F i d y)
      (((hTs (fun i => a i.succ)).fderiv_right (by simp)).clm_apply contDiffAt_const)
      (ContDiffAt.sum fun i _ => ContDiffAt.sum fun d _ => hFs i d) j
    exact hsub.trans ((add_le_add hd hsum).trans_eq (by ring))
private theorem lDf
    {r : ℕ} (H : Matrix (Fin 3) (Fin 3) ℝ) (T : (Fin r → Fin 3) → ℝ)
    {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hH : ∀ a b, ‖H a b‖ ≤ D) (hT : ∀ a, ‖T a‖ ≤ E) :
    (∑ a, ∑ b, (∏ i : Fin r, H (a i) (b i)) * T a * T b) ≤
      (∑ _a : Fin r → Fin 3, ∑ _b : Fin r → Fin 3, D ^ r) * E ^ 2 := by
  classical
  calc
    _ ≤ ∑ _a : Fin r → Fin 3, ∑ _b : Fin r → Fin 3, D ^ r * E ^ 2 := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      have hp : ‖∏ i : Fin r, H (a i) (b i)‖ ≤ D ^ r := by
        rw [norm_prod]
        calc
          _ ≤ ∏ _i : Fin r, D :=
            Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hH _ _)
          _ = _ := by simp
      calc
        _ ≤ ‖(∏ i : Fin r, H (a i) (b i)) * T a * T b‖ := le_abs_self _
        _ = ‖∏ i : Fin r, H (a i) (b i)‖ * ‖T a‖ * ‖T b‖ := by rw [norm_mul, norm_mul]
        _ ≤ D ^ r * E * E := mul_le_mul
          (mul_le_mul hp (hT a) (norm_nonneg _) (pow_nonneg hD _))
          (hT b) (norm_nonneg _) (mul_nonneg (pow_nonneg hD _) hE)
        _ = _ := by ring
    _ = _ := by simp only [Finset.sum_mul]
theorem v8S
    {K : Set n6} (hK : Qq K) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (-1 : ℝ) 0,
      ∀ (q : aZ) (B : abl)
      (x : n6), x ∈ K → ∀ A : ℝ, 0 ≤ A →
      (∀ a b : Fin 3, Qo ℝ ∞ (fun y =>
        vh B (chartAt (Qa ℝ (Fin 2)) q) y a b -
          ab6 u (chartAt (Qa ℝ (Fin 2)) q) y a b) x) →
      (∀ j, j ≤ m → ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh B (chartAt (Qa ℝ (Fin 2)) q) y a b -
            ab6 u (chartAt (Qa ℝ (Fin 2)) q) y a b) x‖ ≤ A) →
      (∑ k ∈ Finset.range (m + 1),
        akP u (chartAt (Qa ℝ (Fin 2)) q) x
          (abt u (chartAt (Qa ℝ (Fin 2)) q) B k x))
        ≤ C * A ^ 2 := by
  classical
  rcases isEmpty_or_nonempty aZ with he | hn
  · let := he
    exact ⟨0, le_refl _, fun _ _ q => isEmptyElim q⟩
  let q₀ : aZ := hn.some
  obtain ⟨D, hD, hDb⟩ := v8T q₀ hK
  choose C hC hCb using fun k : ℕ => lDe q₀ hK k 0
  let W : ℕ → ℝ := fun r => ∑ _a : Fin r → Fin 3, ∑ _b : Fin r → Fin 3, D ^ r
  have hW (r : ℕ) : 0 ≤ W r :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg hD _
  refine ⟨∑ k ∈ Finset.range (m + 1), W (2 + k) * (C k) ^ 2,
    Finset.sum_nonneg (fun k _ => mul_nonneg (hW _) (sq_nonneg _)), ?_⟩
  intro u hu q B x hx A hA hs hb
  have hG (a b : Fin 3) :
      ‖(ab6 u (chartAt (Qa ℝ (Fin 2)) q) x)⁻¹ a b‖ ≤ D := by
    rw [lDg u q₀ q]
    exact hDb u hu a b x hx
  calc
    _ ≤ ∑ k ∈ Finset.range (m + 1), W (2 + k) * (C k * A) ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      apply lDf _ _ hD (mul_nonneg (hC _) hA) hG
      intro a
      have ht := hCb k u hu q B x hx A hA hs
        (fun j hj => hb j (by have := Finset.mem_range.mp hk; omega)) 0 (le_refl _) a
      simpa only [norm_iteratedFDeriv_zero] using ht
    _ = (∑ k ∈ Finset.range (m + 1), W (2 + k) * (C k) ^ 2) * A ^ 2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      ring
theorem gCU
    {J : Set ℝ} (hJ : Qq J) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (-1 : ℝ) 0, ∀ (B : abl) (z : e8),
      z.2 ∈ J → ∀ A : ℝ, 0 ≤ A →
      (∀ a b : Fin 3, Qo ℝ ∞ (fun y =>
        vh B (chartAt (Qa ℝ (Fin 2)) z.1) y a b -
          ab6 u (chartAt (Qa ℝ (Fin 2)) z.1) y a b) (0, z.2)) →
      (∀ j, j ≤ m → ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh B (chartAt (Qa ℝ (Fin 2)) z.1) y a b -
            ab6 u (chartAt (Qa ℝ (Fin 2)) z.1) y a b) (0, z.2)‖ ≤ A) →
      ah1 u B m z ≤ C * A ^ 2 := by
  obtain ⟨C, hC, hb⟩ := v8S
    ((isCompact_singleton (x := (0 : Qa ℝ (Fin 2)))).prod hJ) m
  refine ⟨C, hC, ?_⟩
  intro u hu B z hz A hA hs nQ
  have h := hb u hu z.1 B (0, z.2) ⟨rfl, hz⟩ A hA hs nQ
  simpa only [ah1,
    Poincare.Geometry.Riemannian.akh.aLa] using h
end bmS
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.cBs
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9 bY.bsl bY.bZx
  bY.bZy
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qj M] [Qm M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Ql M]
local instance ae5w : SecondCountableTopology (Shrink.{0} M) :=
  (Poincare.Topology.SecondCountable.bBI M).symm.isEmbedding.secondCountableTopology
local instance wcv : Ql (Shrink.{0} M) :=
  (Poincare.Topology.SecondCountable.bBI M).connectedSpace_iff.mp inferInstance
omit [T2Space M] [Ql M] in
theorem wcw (F : bY n M (Iic 0))
    {κ : ℝ} (hκ : aBl F κ) :
    aBl F.shrink κ := by
  intro r₀ hr₀ t ht p r hr cru hbound
  rw [auP, F.eOf,
    ← auP]
  apply hκ r₀ hr₀ t ht ((equivShrink M).symm p) r hr cru
  intro s hs q hq
  have hmem : equivShrink M q ∈ (F.shrink.metric t).ball p r := by
    simpa only [RiemannianMetric.ball, mem_ofPred_eq, F.cj6,
      Equiv.symm_apply_apply] using hq
  simpa only [F.cQ5, Equiv.symm_apply_apply] using
    hbound s hs (equivShrink M q) hmem
noncomputable def wcx (K : oz n M)
    (κ : ℝ) (hκ : 0 < κ) (hnc : aBl K.flow κ) :
    oz n (Shrink.{0} M) where
  flow := K.flow.shrink
  kappa := κ
  aqS := hκ
  complete := fun t ht => (K.flow.e8C t).2 (K.complete t ht)
  au2 := fun t ht x =>
    (K.flow.fMl t x).2
      (K.au2 t ht _)
  a72 := by
    intro t ht
    obtain ⟨C, hC, hbound⟩ := K.a72 t ht
    refine ⟨C, hC, fun x => ?_⟩
    simpa only [K.flow.cQ5] using hbound ((equivShrink M).symm x)
  a6N := by
    intro t ht
    obtain ⟨x, hx⟩ := K.a6N t ht
    exact ⟨equivShrink M x, by simpa using hx⟩
  asd := wcw K.flow hnc
noncomputable abbrev wcy : d5.{0} n where
  carrier := Shrink.{0} M
  topologicalSpace := inferInstance
  measurableSpace := inferInstance
  borelSpace := inferInstance
  chartedSpace := inferInstance
  isManifold := inferInstance
  t2Space := inferInstance
  t3Space := inferInstance
  abd := inferInstance
  connected := isConnected_univ
variable {N : Type u} [Qc N]
  [Qd (Qa ℝ (Fin 3)) N] [Qe (𝓡 3) ∞ N]
  [Qj N] [Qm N] [T2Space N] [T3Space N]
  [SecondCountableTopology N] [Ql N]
noncomputable abbrev eu9 (K : oz 3 N)
    (x : N) (κ : ℝ) (hκ : 0 < κ) (hnc : aBl K.flow κ)
    (hR : (K.flow.connection 0).aF x = 1) : awl κ where
  carrier := wcy (M := N)
  connectedSpace := wcv
  flow := wcx K κ hκ hnc
  base := equivShrink N x
  dct := rfl
  bC9 := by
    change (K.flow.shrink.connection 0).aF (equivShrink N x) = 1
    rw [K.flow.dw6, Equiv.symm_apply_apply]
    exact hR
@[simp] theorem ae5x (K : oz 3 N)
    (x : N) (κ : ℝ) (hκ : 0 < κ) (hnc : aBl K.flow κ)
    (hR : (K.flow.connection 0).aF x = 1) (t : ℝ) (y : Shrink.{0} N) :
    ((eu9 K x κ hκ hnc hR).flow.flow.connection t).aF y =
      (K.flow.connection t).aF ((equivShrink N).symm y) :=
  K.flow.dw6 t y
@[simp] theorem ae5y (K : oz 3 N)
    (x : N) (κ : ℝ) (hκ : 0 < κ) (hnc : aBl K.flow κ)
    (hR : (K.flow.connection 0).aF x = 1) (t : ℝ) (y : Shrink.{0} N) :
    ((eu9 K x κ hκ hnc hR).flow.flow.connection t).iQ y =
      (K.flow.connection t).iQ ((equivShrink N).symm y) :=
  K.flow.cQ5 t y
@[simp] theorem ae5z
    (K : oz 3 N) (x : N) (κ : ℝ) (hκ : 0 < κ)
    (hnc : aBl K.flow κ)
    (hR : (K.flow.connection 0).aF x = 1)
    (t : ℝ) (k : ℕ) (y : Shrink.{0} N) :
    ((eu9 K x κ hκ hnc hR).flow.flow.connection t).aah
        k y = (K.flow.connection t).aah k ((equivShrink N).symm y) :=
  K.flow.oI3 _ t k y
@[simp] theorem ae5A (K : oz 3 N)
    (x : N) (κ : ℝ) (hκ : 0 < κ) (hnc : aBl K.flow κ)
    (hR : (K.flow.connection 0).aF x = 1)
    (t : ℝ) (y z : Shrink.{0} N) :
    ((eu9 K x κ hκ hnc hR).flow.flow.metric t).edist y z =
      (K.flow.metric t).edist ((equivShrink N).symm y) ((equivShrink N).symm z) :=
  K.flow.cj6 t y z
theorem lDC (K : oz 3 N)
    (x : N) (κ : ℝ) (hκ : 0 < κ) (hnc : aBl K.flow κ)
    (hR : (K.flow.connection 0).aF x = 1) (t r : ℝ) (y : N) :
    equivShrink N y ∈
        ((eu9 K x κ hκ hnc hR).flow.flow.metric t).ball
          (eu9 K x κ hκ hnc hR).base r ↔
      y ∈ (K.flow.metric t).ball x r := by
  change (K.flow.shrink.metric t).edist (equivShrink N x) (equivShrink N y) < _ ↔ _
  rw [K.flow.cj6, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl
end PoincareMT.cBs
end
section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
open Poincare.Geometry.Riemannian.akh
namespace PoincareMT
theorem jCK (i : Fin 3) :
    ‖oK i‖ = 1 := by
  fin_cases i <;> simp [oK, Prod.norm_def]
private noncomputable def fTo (a b : Fin 3) :
    (n6 →L[ℝ] n6 →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (oK b)).comp
    (ContinuousLinearMap.apply ℝ (n6 →L[ℝ] ℝ)
      (oK a))
private theorem wjU (a b : Fin 3) :
    ‖fTo a b‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro B
  simpa only [fTo, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, jCK, mul_one, one_mul]
    using B.le_opNorm₂ (oK a) (oK b)
private theorem pgn
    {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) {f : e8 → M}
    {U : Set e8} (hU : IsOpen U)
    (hf : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f U)
    (s : ℝ) (q : aZ) {x : n6}
    (hx : ((chartAt (Qa ℝ (Fin 2)) q).symm x.1, x.2) ∈ U)
    (a b : Fin 3) :
    (fun y => vh
      (fun z v w => s * oP g f z v w)
      (chartAt (Qa ℝ (Fin 2)) q) y a b -
        ab6 0 (chartAt (Qa ℝ (Fin 2)) q) y a b) =ᶠ[𝓝 x]
    (fTo a b) ∘
      (fun y => s • g.aiY
        (fun p => f ((chartAt (Qa ℝ (Fin 2)) q).symm p.1, p.2)) y -
          bFQ y) := by
  have iJ := (byl q).continuous.continuousAt.preimage_mem_nhds
    (hU.mem_nhds hx)
  filter_upwards [iJ] with y hy
  have heq := dRk g q f y
    ((hf.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)) a b
  change s * vh (oP g f)
      (chartAt (Qa ℝ (Fin 2)) q) y a b - _ = _
  rw [heq, bS4]
  simp only [fTo, Function.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    sub_apply, smul_apply, smul_eq_mul, RiemannianMetric.cGz,
    ctI]
  ring
theorem wjR
    {J : Set ℝ} (hJ : Qq J) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {M : Type*} [Qc M]
        [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        (g : RiemannianMetric 3 M) {f : e8 → M}
        {U : Set e8}, IsOpen U →
        Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f U →
        ∀ (s : ℝ) (z : e8), z ∈ U → z.2 ∈ J →
        ∀ A : ℝ, 0 ≤ A →
        (∀ j, j ≤ m →
          ‖iteratedFDeriv ℝ j (fun y =>
            s • g.aiY
              (fun p => f ((chartAt (Qa ℝ (Fin 2)) z.1).symm p.1, p.2)) y -
                bFQ y) (0, z.2)‖ ≤ A) →
        ah1 0
          (fun y v w => s * oP g f y v w) m z ≤ C * A ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := pgl hJ m
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ g f U hU hf s z hz hzJ A hA nQ
  let x : n6 := (0, z.2)
  have hx : ((chartAt (Qa ℝ (Fin 2)) z.1).symm x.1, x.2) ∈ U := by
    simpa only [x, a9O] using hz
  let D : n6 → n6 →L[ℝ]
      n6 →L[ℝ] ℝ := fun y =>
    s • g.aiY
      (fun p => f ((chartAt (Qa ℝ (Fin 2)) z.1).symm p.1, p.2)) y -
        bFQ y
  have hmap := (hf.contMDiffAt (hU.mem_nhds hx)).comp x
    (byl z.1 x)
  have hD : Qo ℝ ∞ D x :=
    ((g.b4O hmap).const_smul s).sub
      fOg.contDiffAt
  apply hbound _ z hzJ A hA
  · intro a b
    exact ((fTo a b).contDiff.contDiffAt.comp x hD).congr_of_eventuallyEq
      (pgn g hU hf s z.1 hx a b)
  · intro j hj a b
    have heq := ((pgn g hU hf s z.1 hx a b).iteratedFDeriv ℝ j).self_of_nhds
    rw [heq]
    have h := (fTo a b).norm_iteratedFDeriv_comp_left
      hD (by exact_mod_cast le_top : (j : ℕ∞ω) ≤ ∞)
    exact h.trans ((mul_le_mul_of_nonneg_right (wjU a b)
      (norm_nonneg _)).trans (by simpa only [one_mul] using nQ j hj))
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d9
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [T3Space M] [Qj M] [Qm M]
  {g : RiemannianMetric 3 M} (N : d9 g)
private theorem jLx {x : M} (hx : x ∈ N.carrier)
    (v : Qb (𝓡 3) x) :
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (N.dD x)
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x v) = v := by
  have hh := mfderiv_comp x
    ((N.acz.contMDiffAt
      (N.aJf.mem_nhds (N.aa3 x hx))).mdifferentiableAt
      (by simp))
    ((N.afX.contMDiffAt
      (N.rO.mem_nhds hx)).mdifferentiableAt (by simp))
  have heq : N.cO ∘ N.dD =ᶠ[𝓝 x] id := by
    filter_upwards [N.rO.mem_nhds hx] with y hy
    exact N.aif hy
  rw [heq.mfderiv_eq, mfderiv_id] at hh
  exact (congrArg (fun L => L v) hh).symm
private theorem wiV {x : M} (hx : x ∈ N.carrier)
    (v : Qb (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y => (N.dD y).2) x v =
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x v).2 := by
  have hi := (N.afX.contMDiffAt
    (N.rO.mem_nhds hx)).mdifferentiableAt (by simp)
  change mvfderiv (𝓡 3) (Prod.snd ∘ N.dD) x v = _
  rw [mvfderiv, mfderiv_comp x
    ((contMDiff_snd (n := ∞)).mdifferentiableAt (by simp)) hi, mfderiv_snd]
  rfl
theorem es4 {x : M} (hx : x ∈ N.carrier)
    (v : Qb (𝓡 3) x) :
    N.scale * Real.sqrt (1 - N.epsilon) *
        |mvfderiv (𝓡 3) (fun y => (N.dD y).2) x v| ≤
      g.cV x v := by
  let w := mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x v
  have h := (N.bAA (N.aa3 x hx).2 w).1
  unfold oP at h
  rw [N.jLx hx v,
    N.aif hx] at h
  have hw : w.2 ^ 2 ≤ ada 0 (N.dD x) w w := by
    dsimp only [ada]
    nlinarith [real_inner_self_nonneg (x := mfderiv (𝓡 2) (𝓡 3)
      (fun q : aZ => q.1) (N.dD x).1 w.1)]
  have hε : 0 < 1 - N.epsilon := by linarith [N.aiJ]
  have hs : 0 ≤ (1 - N.epsilon) * N.scale ^ 2 := by positivity
  have hsq := (mul_le_mul_of_nonneg_left hw hs).trans h
  rw [N.wiV hx v]
  change N.scale * Real.sqrt (1 - N.epsilon) * |w.2| ≤ Real.sqrt (g.inner x v v)
  have hlo : 0 ≤ N.scale * Real.sqrt (1 - N.epsilon) * |w.2| :=
    mul_nonneg (mul_nonneg N.iO.le (Real.sqrt_nonneg _)) (abs_nonneg _)
  have heq : (N.scale * Real.sqrt (1 - N.epsilon) * |w.2|) ^ 2 =
      (1 - N.epsilon) * N.scale ^ 2 * w.2 ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hε.le, sq_abs]
    ring
  calc
    N.scale * Real.sqrt (1 - N.epsilon) * |w.2| =
        Real.sqrt ((N.scale * Real.sqrt (1 - N.epsilon) * |w.2|) ^ 2) :=
      (Real.sqrt_sq hlo).symm
    _ ≤ Real.sqrt (g.inner x v v) := Real.sqrt_le_sqrt (heq.trans_le hsq)
theorem wiW (D : aO g) {x : M} (hx : x ∈ N.carrier) :
    g.cV x (D.gradient (fun y => (N.dD y).2) x) ≤
      (N.scale * Real.sqrt (1 - N.epsilon))⁻¹ := by
  have hpos : 0 < N.scale * Real.sqrt (1 - N.epsilon) :=
    mul_pos N.iO (Real.sqrt_pos.mpr (by linarith [N.aiJ]))
  apply (D.cq9 _ x (inv_pos.mpr hpos).le).mpr
  intro v
  exact (le_inv_mul_iff₀ hpos).mpr (N.es4 hx v)
end PoincareMT.d9
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators InnerProductSpace
open Poincare.Geometry.Riemannian.akh
namespace PoincareMT
theorem esW (q : aZ) (s : ℝ)
    (a b : Fin 3) :
    fderiv ℝ (fun p => ab6 0
      (chartAt (Qa ℝ (Fin 2)) q) p a b) (0, s) = 0 := by
  have hnorm : HasFDerivAt (fun p : n6 => ‖p.1‖ ^ 2)
      (0 : n6 →L[ℝ] ℝ) (0, s) := by
    simpa using (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt.norm_sq
      (x := (0, s))
  have xg : HasFDerivAt
      (fun p : n6 => 2 * (1 - (0 : ℝ)) *
        (16 / (‖p.1‖ ^ 2 + 4) ^ 2))
      (0 : n6 →L[ℝ] ℝ) (0, s) := by
    have hd : Qr ℝ
        (fun t : ℝ => 2 * (1 - (0 : ℝ)) * (16 / (t + 4) ^ 2))
        (‖(0 : Qa ℝ (Fin 2))‖ ^ 2) := by
      fun_prop (disch := norm_num)
    simpa +instances only [Function.comp_def, ContinuousLinearMap.comp_zero] using
      hd.hasFDerivAt.comp (0, s) hnorm
  have h := (xg.mul_const
    ⟪(oK a).1, (oK b).1⟫_ℝ).add_const
      ((oK a).2 * (oK b).2)
  simpa only [bS4, smul_zero] using h.fderiv
theorem dBL (q : aZ) (s : ℝ)
    (a b d : Fin 3) :
    akc 0 (chartAt (Qa ℝ (Fin 2)) q)
      (0, s) a b d = 0 := by
  simp [akc, esW]
namespace d9
local instance : Bundle.RiemannianBundle
    (aiK : e8 → Type _) :=
  ⟨a6J.toRiemannianMetric⟩
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qj M] [Qm M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem pgw (N : d9 g)
    (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (a : Fin 3 → Fin 3) :
    abt 0 (chartAt (Qa ℝ (Fin 2)) q)
      N.azh 1 (0, s) a =
    fderiv ℝ (fun p => vh N.azh
      (chartAt (Qa ℝ (Fin 2)) q) p (a 1) (a 2)) (0, s)
      (oK (a 0)) := by
  have hB : Qr ℝ (fun p => vh
      N.azh (chartAt (Qa ℝ (Fin 2)) q) p (a 1) (a 2))
      (0, s) := by
    apply ((N.esV.1 q (a 1) (a 2)).contDiffAt ?_).differentiableAt
      (by simp)
    rw [bfL]
    exact (isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show (0, s) ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ
        Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ from ⟨mem_univ _, hs⟩)
  simp only [abt, awk,
    dBL, zero_mul, Finset.sum_const_zero, sub_zero]
  change (fderiv ℝ ((fun p => vh N.azh
      (chartAt (Qa ℝ (Fin 2)) q) p (a 1) (a 2)) -
    (fun p => ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p
      (a 1) (a 2))) (0, s)) (oK (a 0)) = _
  rw [fderiv_sub hB ((a22 0 q (a 1) (a 2)).differentiable
    (by simp) (0, s)), esW]
  simp
theorem jBO
    (q : aZ) (s : ℝ) (i : Fin 3) :
    ‖ctJ q
      (chartAt (Qa ℝ (Fin 2)) q q, s) i‖ ≤ 2 := by
  have hsq : ‖ctJ q
      (chartAt (Qa ℝ (Fin 2)) q q, s) i‖ ^ 2 ≤ 2 := by
    rw [← real_inner_self_eq_norm_sq, cgj]
    change a6J.inner _ _ _ ≤ _
    rw [dRn, bS4,
      aLa]
    fin_cases i <;> norm_num [oK]
  nlinarith [sq_nonneg (‖ctJ q
    (chartAt (Qa ℝ (Fin 2)) q q, s) i‖ - 2)]
theorem jBF
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (i j k : Fin 3) :
    |fderiv ℝ (fun p => vh N.azh
      (chartAt (Qa ℝ (Fin 2)) q) p j k) (0, s)
      (oK i)| ≤ 8 * N.epsilon := by
  let a : Fin 3 → Fin 3 := ![i, j, k]
  have h := N.wkp q hs
    (fun r => ctJ q
      (chartAt (Qa ℝ (Fin 2)) q q, s) (a r))
  simp +instances only [dRo, aLa] at h
  rw [N.pgw q hs] at h
  change |fderiv ℝ (fun p => vh N.azh
      (chartAt (Qa ℝ (Fin 2)) q) p j k) (0, s)
      (oK i)| ≤ _ at h
  have hprod : (∏ r : Fin 3, ‖ctJ q
      (chartAt (Qa ℝ (Fin 2)) q q, s) (a r)‖) ≤ 8 := by
    calc
      _ ≤ ∏ _r : Fin 3, (2 : ℝ) := Finset.prod_le_prod
        (fun r _ => norm_nonneg _) (fun r _ => jBO q s (a r))
      _ = 8 := by norm_num
  calc
    _ ≤ N.epsilon * ∏ r : Fin 3, ‖ctJ q
      (chartAt (Qa ℝ (Fin 2)) q q, s) (a r)‖ := h
    _ ≤ N.epsilon * 8 := mul_le_mul_of_nonneg_left hprod N.epsilon_pos.le
    _ = 8 * N.epsilon := mul_comm _ _
end d9
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qj M] [Qm M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M} (N : d9 g)
private theorem jLu :
    0 < N.scale * Real.sqrt (1 - N.epsilon) ∧
      0 < N.scale * Real.sqrt (1 + N.epsilon) := by
  constructor
  · exact mul_pos N.iO (Real.sqrt_pos.mpr (by linarith [N.aiJ]))
  · exact mul_pos N.iO (Real.sqrt_pos.mpr (by linarith [N.epsilon_pos]))
private theorem pfP :
    ∀ z ∈ N.acG, ∀ v : aiK z,
      (N.scale * Real.sqrt (1 - N.epsilon)) ^ 2 * ada 0 z v v ≤
          oP g N.cO z v v ∧
        oP g N.cO z v v ≤
          (N.scale * Real.sqrt (1 + N.epsilon)) ^ 2 * ada 0 z v v := by
  intro z hz v
  have hlo : (N.scale * Real.sqrt (1 - N.epsilon)) ^ 2 =
      (1 - N.epsilon) * N.scale ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith [N.aiJ])]
    ring
  have hhi : (N.scale * Real.sqrt (1 + N.epsilon)) ^ 2 =
      (1 + N.epsilon) * N.scale ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith [N.epsilon_pos])]
    ring
  simpa only [hlo, hhi] using N.bAA hz.2 v
theorem wik {z w : e8}
    (hz : z ∈ N.acG) (hw : w ∈ N.acG) :
    ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon)) *
        N.fTk z w ≤
      adk g N.carrier (N.cO z) (N.cO w) ∧
    adk g N.carrier (N.cO z) (N.cO w) ≤
      ENNReal.ofReal (N.scale * Real.sqrt (1 + N.epsilon)) *
        N.fTk z w := by
  exact N.wii (N.jLu).1
    (N.jLu).2 N.pfP hz hw
theorem ion {A : Set e8}
    (hA : MeasurableSet A) (hAN : A ⊆ N.acG) :
    ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon)) ^ 3 *
        cBw A ≤ g.e6 (N.cO '' A) ∧
      g.e6 (N.cO '' A) ≤
        ENNReal.ofReal (N.scale * Real.sqrt (1 + N.epsilon)) ^ 3 *
          cBw A := by
  exact N.wij (N.jLu).1
    (N.jLu).2 N.pfP hA hAN
end PoincareMT.d9
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d9
private theorem whA {s t X Y G R : ℝ}
    (hs : 0 < s) (ht : 0 < t) (jg : t ≤ 2 * s) (hY : 0 ≤ Y)
    (hlo : s ^ 2 / 2 * X ≤ G) (hhi : G ≤ (3 / 2 : ℝ) * t ^ 2 * Y)
    (b59 : (49 / 100 : ℝ) * Y ≤ R) (b1x : R ≤ (1 / 100 : ℝ) * X) : Y = 0 := by
  have hts : t ^ 2 ≤ 4 * s ^ 2 := by nlinarith
  have hcomp : s ^ 2 / 2 * X ≤ 6 * s ^ 2 * Y := by
    nlinarith [mul_le_mul_of_nonneg_right hts hY]
  have hXY : X ≤ 12 * Y := by
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
    nlinarith
  linarith
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem c1h {x : M} (hx : x ∈ N.carrier)
    (v : Qb (𝓡 3) x) :
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (N.dD x)
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x v) = v := by
  have hh := mfderiv_comp x
    ((N.acz.contMDiffAt
      (N.aJf.mem_nhds (N.aa3 x hx))).mdifferentiableAt
      (by simp))
    ((N.afX.contMDiffAt
      (N.rO.mem_nhds hx)).mdifferentiableAt (by simp))
  have heq : N.cO ∘ N.dD =ᶠ[𝓝 x] id := by
    filter_upwards [N.rO.mem_nhds hx] with y hy
    exact N.aif hy
  rw [heq.mfderiv_eq, mfderiv_id] at hh
  exact (congrArg (fun L => L v) hh).symm
theorem dRR {a : ℝ} (ha : a ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Qg (𝓡 2) (𝓡 3) ∞ (fun p : aZ => N.cO (p, a)) := by
  intro p
  exact (N.acz.contMDiffAt
    (N.aJf.mem_nhds ⟨mem_univ _, ha⟩)).comp p
      (contMDiffAt_id.prodMk contMDiffAt_const)
theorem lFG {a : ℝ} (ha : a ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (q : aZ) (v : Qb (𝓡 2) q) :
    mfderiv (𝓡 2) (𝓡 3) (fun p : aZ => N.cO (p, a)) q v =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (q, a) (v, 0) := by
  have hz : (q, a) ∈ N.acG := ⟨mem_univ _, ha⟩
  have hc := (N.acz.contMDiffAt
    (N.aJf.mem_nhds hz)).mdifferentiableAt (by simp)
  have hs : Qx (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun p : aZ => (p, a)) q :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  change mfderiv (𝓡 2) (𝓡 3)
    (N.cO ∘ (fun p : aZ => (p, a))) q v = _
  have hd := ((hasMFDerivAt_id (I := 𝓡 2) q).prodMk
    (hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) a q)).mfderiv
  rw [mfderiv_comp q hc hs]
  simp only [id_eq] at hd
  rw [hd]
  rfl
theorem whB (q : aZ) (v : Qb (𝓡 2) q) :
    mfderiv (𝓡 2) (𝓡 3) (fun p : aZ => N.cO (p, 0)) q v =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (q, 0) (v, 0) :=
  N.lFG
    (by constructor <;> linarith [inv_pos.mpr N.epsilon_pos]) q v
theorem pfz (N' : d9 g) {a : ℝ}
    (ha : a ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹) (q : aZ)
    (hx : N'.cO (q, a) ∈ N.carrier) (v : Qb (𝓡 2) q) :
    mfderiv (𝓡 2) (𝓡 2)
      (fun p : aZ => (N.dD (N'.cO (p, a))).1) q v =
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD
        (N'.cO (q, a))
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N'.cO (q, a) (v, 0))).1 := by
  have hi := (N.afX.contMDiffAt
    (N.rO.mem_nhds hx)).mdifferentiableAt (by simp)
  have hs := (N'.dRR ha).mdifferentiableAt (by simp) (x := q)
  change mfderiv (𝓡 2) (𝓡 2)
    (Prod.fst ∘ (N.dD ∘ (fun p : aZ => N'.cO (p, a)))) q v = _
  rw [mfderiv_comp q mdifferentiableAt_fst (hi.comp q hs),
    mfderiv_comp q hi hs, mfderiv_fst]
  change (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD _
    (mfderiv (𝓡 2) (𝓡 3) (fun p : aZ => N'.cO (p, a)) q v)).1 = _
  rw [N'.lFG ha]
variable [Qj M] [Qm M] [T2Space M] [T3Space M]
theorem igP
    (D : aO g) (N' : d9 g) {a : ℝ}
    (ha : a ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹) (q : aZ)
    (hx : N'.cO (q, a) ∈ N.carrier) (jg : N'.scale ≤ 2 * N.scale)
    (hN : ∀ z ∈ N.acG, ∀ v : aiK z,
      |D.e4 (N.cO z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v) -
        (1 / 2 : ℝ) * (ada 0 z v v - v.2 ^ 2)| ≤
          (1 / 100 : ℝ) * ada 0 z v v)
    (hN' : ∀ z ∈ N'.acG, ∀ v : aiK z,
      |D.e4 (N'.cO z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N'.cO z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N'.cO z v) -
        (1 / 2 : ℝ) * (ada 0 z v v - v.2 ^ 2)| ≤
          (1 / 100 : ℝ) * ada 0 z v v) :
    Function.Bijective (mfderiv (𝓡 2) (𝓡 2)
      (fun p : aZ => (N.dD (N'.cO (p, a))).1) q) := by
  let A := mfderiv (𝓡 2) (𝓡 2)
    (fun p : aZ => (N.dD (N'.cO (p, a))).1) q
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro v hv
    let x := N'.cO (q, a)
    let z := N.dD x
    let w : Qb (𝓡 3) x :=
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N'.cO (q, a) (v, 0)
    let u : aiK z :=
      mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x w
    let X := ada 0 z u u
    let Y := ada 0 (q, a) (v, 0) (v, 0)
    have hz : z ∈ N.acG := N.aa3 x hx
    have hq : (q, a) ∈ N'.acG := ⟨mem_univ _, ha⟩
    have hu : u.1 = 0 := by
      have h := N.pfz N' ha q hx v
      change A v = u.1 at h
      exact h.symm.trans hv
    have hmap : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z u = w :=
      N.c1h hx w
    have cIF : N.cO z = x := N.aif hx
    have hX : 0 ≤ X := by
      change 0 ≤ ada 0 z u u
      rw [← b6z z u u]
      by_cases hu' : u = 0
      · simp [hu']
      · exact (a6J.pos z u hu').le
    have hY : 0 ≤ Y := by
      change 0 ≤ ada 0 (q, a) (v, 0) (v, 0)
      rw [← b6z (q, a) (v, 0) (v, 0)]
      by_cases hv' : (v, (0 : ℝ)) = (0 : aiK (q, a))
      · simp [hv']
      · exact (a6J.pos (q, a) (v, 0) hv').le
    have fCZ := (N.bAA hz.2 u).1
    change (1 - N.epsilon) * N.scale ^ 2 * X ≤
      g.inner (N.cO z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z u)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z u) at fCZ
    rw [hmap, cIF] at fCZ
    have lFH := (N'.bAA hq.2 (v, 0)).2
    change g.inner x w w ≤ (1 + N'.epsilon) * N'.scale ^ 2 * Y at lFH
    have hlo : N.scale ^ 2 / 2 * X ≤ g.inner x w w := by
      nlinarith [mul_nonneg (sq_nonneg N.scale) hX,
        mul_nonneg (sub_nonneg.mpr N.aiJ.le)
          (mul_nonneg (sq_nonneg N.scale) hX)]
    have hhi : g.inner x w w ≤ (3 / 2 : ℝ) * N'.scale ^ 2 * Y := by
      nlinarith [mul_nonneg (sub_nonneg.mpr N'.aiJ.le)
        (mul_nonneg (sq_nonneg N'.scale) hY)]
    have cIy := hN z hz u
    rw [hmap, cIF] at cIy
    have aIm : X = u.2 ^ 2 := by
      simp [X, ada, hu, pow_two]
    have b1x : D.e4 x w w ≤ (1 / 100 : ℝ) * X := by
      change |D.e4 x w w - (1 / 2 : ℝ) * (X - u.2 ^ 2)| ≤
        (1 / 100 : ℝ) * X at cIy
      have oq : X - u.2 ^ 2 = 0 := sub_eq_zero.mpr aIm
      rw [oq, mul_zero, sub_zero] at cIy
      exact (le_abs_self _).trans cIy
    have d8L := hN' (q, a) hq (v, 0)
    change |D.e4 x w w - (1 / 2 : ℝ) * (Y - (0 : ℝ) ^ 2)| ≤
      (1 / 100 : ℝ) * Y at d8L
    have b59 : (49 / 100 : ℝ) * Y ≤ D.e4 x w w := by
      have h := (abs_le.mp d8L).1
      norm_num at h
      linarith
    have d6g : Y = 0 := whA N.iO N'.iO
      jg hY hlo hhi b59 b1x
    by_contra aZy
    have ioh : (v, (0 : ℝ)) ≠ (0 : aiK (q, a)) := by
      intro hh
      exact aZy (congrArg Prod.fst hh)
    have hp := a6J.pos (q, a) (v, 0) ioh
    exact hp.ne' ((b6z (q, a) (v, 0) (v, 0)).trans d6g)
  let : FiniteDimensional ℝ (Qb (𝓡 2) q) := by
    unfold TangentSpace
    infer_instance
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hinj⟩
theorem pfA
    (D : aO g) (N' : d9 g) (q : aZ)
    (hx : N'.cO (q, 0) ∈ N.carrier) (jg : N'.scale ≤ 2 * N.scale)
    (hN : ∀ z ∈ N.acG, ∀ v : aiK z,
      |D.e4 (N.cO z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v) -
        (1 / 2 : ℝ) * (ada 0 z v v - v.2 ^ 2)| ≤
          (1 / 100 : ℝ) * ada 0 z v v)
    (hN' : ∀ z ∈ N'.acG, ∀ v : aiK z,
      |D.e4 (N'.cO z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N'.cO z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N'.cO z v) -
        (1 / 2 : ℝ) * (ada 0 z v v - v.2 ^ 2)| ≤
          (1 / 100 : ℝ) * ada 0 z v v) :
    Function.Bijective (mfderiv (𝓡 2) (𝓡 2)
      (fun p : aZ => (N.dD (N'.cO (p, 0))).1) q) :=
  N.igP D N'
    (by constructor <;> linarith [inv_pos.mpr N'.epsilon_pos]) q hx jg hN hN'
end PoincareMT.d9
end
section
set_option maxHeartbeats 1000000
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.aaI.Bootstrap
variable {E V : Type*} [Qi E] [Qp ℝ E]
  [Qi V] [Qp ℝ V]
theorem gFG {n : ℕ} {Q : Jet E V n → V}
    {Ω : Set (Jet E V n)} (hΩ : IsOpen Ω) (hQ : Qu ℝ ∞ Q Ω)
    {f : ℝ × E → V} {J : Set ℝ} {U : Set E}
    (hf : Qu ℝ ∞ f (J ×ˢ U)) (hJ : IsOpen J) (hU : IsOpen U)
    (hrange : ∀ z ∈ J ×ˢ U, ah6 n f z ∈ Ω)
    (aoC : ∀ z ∈ J ×ˢ U, deriv (fun t => f (t, z.2)) z.1 = Q (ah6 n f z))
    (j : ℕ) {z : ℝ × E} (hz : z ∈ J ×ˢ U) :
    deriv (fun t => iteratedFDeriv ℝ j (fun x => f (t, x)) z.2) z.1 =
      operator n Q j (ah6 (n + j) f z) := by
  have hk (x : E) (hx : x ∈ U) :
      Qn (fun t => f (t, x)) (Q (ah6 n f (z.1, x))) z.1 := by
    have kL : Qo ℝ ∞ f (z.1, x) :=
      hf.contDiffAt ((hJ.prod hU).mem_nhds ⟨hz.1, hx⟩)
    have hd : Qr ℝ (fun t => f (t, x)) z.1 :=
      (kL.comp z.1
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    simpa only [aoC (z.1, x) ⟨hz.1, hx⟩] using hd.hasDerivAt
  exact (aaI.jNY hf hJ hU hz.1 hk j hz.2).deriv.trans
    (jNX hΩ hQ hf hJ hU hrange hz.1 hz.2 j).symm
theorem zmQ {α : Type*} (l : Filter α)
    {n : ℕ} {Q : Jet E V n → V} {Ω : Set (Jet E V n)}
    (hΩ : IsOpen Ω) (hQ : Qu ℝ ∞ Q Ω)
    (f : α → ℝ × E → V) (J : α → Set ℝ) (U : α → Set E) (S : α → Set (ℝ × E))
    (hf : ∀ a, Qu ℝ ∞ (f a) (J a ×ˢ U a))
    (hJ : ∀ a, IsOpen (J a)) (hU : ∀ a, IsOpen (U a))
    (hS : ∀ a, S a ⊆ J a ×ˢ U a)
    (hrange : ∀ a z, z ∈ J a ×ˢ U a → ah6 n (f a) z ∈ Ω)
    (aoC : ∀ a z, z ∈ J a ×ˢ U a →
      deriv (fun t => f a (t, z.2)) z.1 = Q (ah6 n (f a) z))
    (ag1 : ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ a in l, ∀ z ∈ S a,
      ‖iteratedFDeriv ℝ j (fun x => f a (z.1, x)) z.2‖ ≤ B)
    (hcompact : ∀ j, ∃ K : Set (Jet E V (n + j)), Qq K ∧
      K ⊆ (aR2 n j) ⁻¹' Ω ∧
      ∀ᶠ a in l, MapsTo (ah6 (n + j) (f a)) (S a) K) :
    ∀ m j, clv l S
      (fun a z => iteratedFDeriv ℝ j (fun x => f a (z.1, x)) z.2) m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro j
    cases m with
    | zero =>
      simpa only [clv, norm_iteratedFDeriv_zero] using ag1 j
    | succ m =>
      have hsmooth (a : α) := aaI.cl0 (hf a) (hJ a) (hU a) j
      apply clv.zmO hsmooth hJ hU hS
      · obtain ⟨K, hK, hKΩ, hKrange⟩ := hcompact j
        have hcomp : clv l S
            (fun a => operator n Q j ∘ ah6 (n + j) (f a)) m := by
          apply clv.comp
            (hΩ.preimage (aR2 n j).continuous) (eTB hΩ hQ j)
            hK hKΩ
            (fun a z hz => (cl0 (hf a) (hJ a) (hU a) (n + j)).contDiffAt
              (((hJ a).prod (hU a)).mem_nhds (hS a hz))) hKrange
          intro i hi
          apply clv.pi
            (fun a z hz => (cl0 (hf a) (hJ a) (hU a) (n + j)).contDiffAt
              (((hJ a).prod (hU a)).mem_nhds (hS a hz)))
          intro k
          exact ih i (by omega) k
        obtain ⟨B, hB, hb⟩ := hcomp
        refine ⟨B, hB, ?_⟩
        filter_upwards [hb] with a ha z hz
        have heq : (fun w : ℝ × E => deriv (fun t =>
            iteratedFDeriv ℝ j (fun x => f a (t, x)) w.2) w.1) =ᶠ[𝓝 z]
            operator n Q j ∘ ah6 (n + j) (f a) := by
          filter_upwards [((hJ a).prod (hU a)).mem_nhds (hS a hz)] with w hw
          exact gFG hΩ hQ (hf a) (hJ a) (hU a)
            (hrange a) (aoC a) j hw
        rw [(heq.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds]
        exact ha z hz
      · obtain ⟨B, hB, hb⟩ := ih m (by omega) (j + 1)
        refine ⟨B, hB, ?_⟩
        filter_upwards [hb] with a ha z hz
        have heq : (fun w : ℝ × E =>
            fderiv ℝ (fun x => iteratedFDeriv ℝ j (fun y => f a (w.1, y)) x) w.2) =
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) V) ∘
              (fun w : ℝ × E => iteratedFDeriv ℝ (j + 1) (fun x => f a (w.1, x)) w.2) := rfl
        rw [heq, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]
        exact ha z hz
theorem eqP {α : Type*} (l : Filter α)
    {n : ℕ} {Q : Jet E V n → V} {Ω : Set (Jet E V n)}
    (hΩ : IsOpen Ω) (hQ : Qu ℝ ∞ Q Ω)
    (f : α → ℝ × E → V) (J : α → Set ℝ) (U : α → Set E) (S : α → Set (ℝ × E))
    (hf : ∀ a, Qu ℝ ∞ (f a) (J a ×ˢ U a))
    (hJ : ∀ a, IsOpen (J a)) (hU : ∀ a, IsOpen (U a))
    (hS : ∀ a, S a ⊆ J a ×ˢ U a)
    (hrange : ∀ a z, z ∈ J a ×ˢ U a → ah6 n (f a) z ∈ Ω)
    (aoC : ∀ a z, z ∈ J a ×ˢ U a →
      deriv (fun t => f a (t, z.2)) z.1 = Q (ah6 n (f a) z))
    (ag1 : ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ a in l, ∀ z ∈ S a,
      ‖iteratedFDeriv ℝ j (fun x => f a (z.1, x)) z.2‖ ≤ B)
    (hcompact : ∀ j, ∃ K : Set (Jet E V (n + j)), Qq K ∧
      K ⊆ (aR2 n j) ⁻¹' Ω ∧
      ∀ᶠ a in l, MapsTo (ah6 (n + j) (f a)) (S a) K) :
    ∀ m, clv l S f m := by
  intro m
  obtain ⟨B, hB, hb⟩ := zmQ l hΩ hQ f J U S
    hf hJ hU hS hrange aoC ag1 hcompact m 0
  refine ⟨B, hB, ?_⟩
  filter_upwards [hb] with a ha z hz
  have heq : (fun w : ℝ × E => iteratedFDeriv ℝ 0 (fun x => f a (w.1, x)) w.2) =
      (continuousMultilinearCurryFin0 ℝ E V).symm ∘ f a := rfl
  have hbz := ha z hz
  rw [heq, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left] at hbz
  exact hbz
end PoincareMT.aaI.Bootstrap
end
section
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.aaI
open ah8 abq aO
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
def bTU (D : aO g) (m : ℕ)
    (v : Fin (4 + m) → Qa ℝ (Fin n))
    (x : Qa ℝ (Fin n)) : ℝ :=
  D.aaC D.wX m x v
theorem j4o (D : aO g) (m : ℕ)
    (v : Fin (4 + m) → Qa ℝ (Fin n)) :
    ContDiff ℝ ∞ (bTU D m v) := by
  let hC := D.bdw
    D.cYF m
  have hS : ContDiff ℝ ∞ (aO.c75 hC
      (0 : Qa ℝ (Fin n))) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, id_eq] using
      aO.dx8 hC
        (0 : EuclideanSpace ℝ (Fin n)) (z := x) (by simp)
  have he := (aei.eJm
    (E := Qa ℝ (Fin n)) (k := 4 + m)).analyticOnNhd_uncurry_of_multilinear
    (s := Set.univ) |>.contDiff (n := ∞)
  change ContDiff ℝ ∞ (fun x => D.aaC
    D.wX m x v)
  simpa only [Function.comp_def, aei.fE9,
    aO.cYG,
    aO.dNm, bTU] using
    he.comp (hS.prodMk (contDiff_const (c := v)))
theorem zmz (D : aO g) (m : ℕ)
    (v : Fin (4 + m) → Qa ℝ (Fin n))
    (x d : Qa ℝ (Fin n)) :
    fderiv ℝ (bTU D m v) x d =
      bTU D (m + 1) (Fin.cons d v) x +
        ∑ i, bTU D m
          (Function.update v i (aaZ g.jd x d (v i))) x := by
  unfold bTU
  have h := D.dNo
    (D.bdw D.cYF m)
    (q := id) (V := fun i _ => v i) (p := x) differentiableAt_id
    (fun _ => differentiableAt_const _) d
  simpa [bTU, aO.aaC,
    c76, bp4] using h
private theorem qkj (D : aO g)
    (b : OrthonormalBasis (Fin n) ℝ (Qa ℝ (Fin n)))
    (m : ℕ) (v : Fin (4 + m) → Qa ℝ (Fin n))
    (x : Qa ℝ (Fin n)) (i : Fin (4 + m)) (w : Qa ℝ (Fin n)) :
    bTU D m (Function.update v i w) x =
      ∑ a, b.repr w a * bTU D m (Function.update v i (b a)) x := by
  classical
  obtain ⟨A, hA⟩ := (D.bdw
    D.cYF m).1 x
  have h := congrArg (fun z => A (Function.update v i z)) (b.sum_repr w).symm
  simpa only [bTU, hA, MultilinearMap.map_update_sum,
    MultilinearMap.map_update_smul, smul_eq_mul] using h
theorem ptW (D : aO g)
    (b : OrthonormalBasis (Fin n) ℝ (Qa ℝ (Fin n)))
    (m : ℕ) (J : Fin (4 + m) → Fin n) (x d : Qa ℝ (Fin n)) :
    fderiv ℝ (bTU D m (fun j => b (J j))) x d =
      (∑ a, b.repr d a *
        bTU D (m + 1)
          (fun j => b ((Fin.cons a J : Fin ((4 + m) + 1) → Fin n) j)) x) +
      ∑ i, ∑ a, b.repr (aaZ g.jd x d (b (J i))) a *
        bTU D m (fun j => b (Function.update J i a j)) x := by
  classical
  rw [zmz]
  congr 1
  · have h := qkj D b (m + 1)
      (Fin.cons d (fun j => b (J j))) x 0 d
    simp only [Fin.update_cons_zero] at h
    refine h.trans (Finset.sum_congr rfl fun a _ => ?_)
    congr 2
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  · apply Finset.sum_congr rfl
    intro i _
    rw [qkj D b]
    apply Finset.sum_congr rfl
    intro a _
    congr 2
    funext j
    by_cases hj : j = i <;> simp [hj]
end PoincareMT.aaI
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle BigOperators
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem uS3
    (F : bY n M J) (m : ℕ) {t : ℝ} (ht : t ∈ interior J) (x : M) :
    derivWithin
      (fun s ↦ ((F.connection s).aah m x) ^ 2) J t ≤
      (F.connection t).laplacian
        (fun y ↦ ((F.connection t).aah m y) ^ 2) x -
      2 * ((F.connection t).aah (m + 1) x) ^ 2 +
      2 * (Module.finrank ℝ (Qb (𝓡 n) x) : ℝ) *
        (cHU m : ℝ) *
        (F.connection t).aah m x *
          (∑ i ∈ Finset.range (m + 1),
            (F.connection t).aah i x *
            (F.connection t).aah (m - i) x) +
      2 * ((m + 4 : ℕ) : ℝ) * (n : ℝ) ^ (m + 6) *
        (F.connection t).aah 0 x *
        ((F.connection t).aah m x) ^ 2 := by
  apply uS4
    F m ht x
  simpa only [mul_assoc] using
    (uSi (g := F.metric t)
      (F.connection t) m x)
end PoincareMT.aaH
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
theorem kD.local_derivative_estimates_small
    (hC : ai0.{u}) : bvE.{0} := by
  intro n k K α r hK hα hr
  obtain ⟨C, hCpos, hbound⟩ := hC.bfE n k K α r hK hα hr
  refine ⟨C, hCpos, ?_⟩
  intro M _ _ _ _ _ T hT hTK F p hcompact kq t ht x hx
  let : Qd (Qa ℝ (Fin n)) (ULift.{u} M) :=
    Poincare.Manifold.aMS _ M
  let : Qe (𝓡 n) ∞ (ULift.{u} M) :=
    Poincare.Manifold.aTa (𝓡 n) M
  let e : ULift.{u} M ≃ₜ M := Homeomorph.ulift
  let : SecondCountableTopology (ULift.{u} M) := e.isEmbedding.secondCountableTopology
  let G : bY n (ULift.{u} M) (Icc 0 T) := F.ulift
  have hball (ρ : ℝ) :
      (G.metric 0).ball (e.symm p) ρ = e ⁻¹' (F.metric 0).ball p ρ := by
    ext y
    simp only [G, RiemannianMetric.ball, mem_preimage, mem_ofPred_eq,
      F.cHT]
    rfl
  have bBP : Qq (closure ((G.metric 0).ball (e.symm p) r)) := by
    rw [hball]
    rw [← e.preimage_closure]
    exact e.isCompact_preimage.mpr hcompact
  have hb := hbound (ULift.{u} M) T hT hTK G (e.symm p) bBP
    (fun s hs y hy => by
      dsimp only [G]
      rw [F.b0V]
      exact kq s hs (e y) (by simpa only [hball, mem_preimage] using hy))
    t ht (e.symm x) (by simpa only [hball, mem_preimage, e.apply_symm_apply] using hx)
  have uVj : (e.symm x).down = x := rfl
  simpa only [G, F.lhl, uVj] using hb
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.bY
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
private theorem uTh
    {f : ℝ × M → ℝ} {df : M → ℝ} {t : ℝ} {x : M}
    (hf : Qk (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ f (t, x))
    (hdf : ∀ᶠ y in 𝓝 x, Qn (fun s => f (s, y)) (df y) t)
    (v : Qb (𝓡 n) x) :
    Qn (fun s => mvfderiv (𝓡 n) (fun y => f (s, y)) x v)
      (mvfderiv (𝓡 n) df x v) t := by
  classical
  let U := {y | Qn (fun s => f (s, y)) (df y) t}
  let f' : ℝ × M → ℝ := fun p => if p.2 ∈ U then f p else 0
  let df' : M → ℝ := fun y => if y ∈ U then df y else 0
  have hU : U ∈ 𝓝 x := hdf
  have hf' : Qk (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ f' (t, x) := by
    apply hf.congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.tendsto.eventually hU] with p hp
    exact if_pos hp
  have hdf' (y : M) : Qn (fun s => f' (s, y)) (df' y) t := by
    by_cases hy : y ∈ U
    · simpa only [f', df', if_pos hy] using
        (show HasDerivAt (fun s => f (s, y)) (df y) t from hy)
    · simpa only [f', df', if_neg hy] using hasDerivAt_const t (0 : ℝ)
  have h := Poincare.Manifold.c64 hf' hdf' v
  have hs (s : ℝ) : (fun y => f' (s, y)) =ᶠ[𝓝 x] fun y => f (s, y) := by
    filter_upwards [hU] with y hy
    exact if_pos hy
  have hd : df' =ᶠ[𝓝 x] df := by
    filter_upwards [hU] with y hy
    exact if_pos hy
  have hs' (s : ℝ) : mvfderiv (𝓡 n) (fun y => f' (s, y)) x v =
      mvfderiv (𝓡 n) (fun y => f (s, y)) x v := by
    exact DFunLike.congr_fun ((hs s).mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ))) v
  have hd' : mvfderiv (𝓡 n) df' x v = mvfderiv (𝓡 n) df x v := by
    exact DFunLike.congr_fun (hd.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ))) v
  simpa only [hs', hd'] using h
private theorem uTi
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J) {x : M}
    {Y : (y : M) → TangentSpace (𝓡 n) y}
    (hY : ContMDiffAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Y) x) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    deriv (fun s => (F.connection s).connection Y x) t =
      deriv (fun s => (F.connection s).connection
        (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (Y x)) x) t := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let Z := FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (Y x)
  have hZ := FiberBundle.contMDiffAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) (k := ∞) (Y x)
  have heq (s : ℝ) :
      (F.connection s).connection Y x - (F.connection t).connection Y x =
        (F.connection s).connection Z x - (F.connection t).connection Z x := by
    have h1 := (F.connection s).connection.isCovariantDerivativeOnUniv.difference_apply
      (F.connection t).connection.isCovariantDerivativeOnUniv (by simp)
      (hY.mdifferentiableAt (by simp))
    have h2 := (F.connection s).connection.isCovariantDerivativeOnUniv.difference_apply
      (F.connection t).connection.isCovariantDerivativeOnUniv (by simp)
      (hZ.mdifferentiableAt (by simp))
    simp only [FiberBundle.extend_apply_self] at h2
    exact h1.symm.trans h2
  have h1 := ((F.dA6 ht hY).differentiableAt (by simp)).hasDerivAt.sub_const
    ((F.connection t).connection Y x)
  have h2 := ((F.dA6 ht hZ).differentiableAt (by simp)).hasDerivAt.sub_const
    ((F.connection t).connection Z x)
  exact h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall heq))
private theorem uTj
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J) {x : M}
    {Y : (y : M) → Qb (𝓡 n) y}
    (hY : Qk (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Y) x)
    (u w : Qb (𝓡 n) x) :
    Qn (fun s => (F.metric s).inner x ((F.connection s).connection Y x u) w)
      (-2 * (F.connection t).e4 x ((F.connection t).connection Y x u) w +
        (F.connection t).bLT x ![u, Y x, w]) t := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let : Qi (Qb (𝓡 n) x) := inferInstance
  let : Qp ℝ (Qb (𝓡 n) x) := inferInstance
  let : Qi (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : Qp ℝ (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  have ha := (F.contDiffAt_inner ht x).differentiableAt (by simp) |>.hasDerivAt
  have hb := (F.dA6 ht hY).differentiableAt (by simp) |>.hasDerivAt
  have hbu := hb.clm_apply (hasDerivAt_const t u)
  have h := (ha.clm_apply hbu).clm_apply (hasDerivAt_const t w)
  have hc := (ha.clm_apply (hasDerivAt_const t ((F.connection t).connection Y x u))).clm_apply
    (hasDerivAt_const t w)
  have heq := hc.unique ((F.equation t (interior_subset ht) x
    ((F.connection t).connection Y x u) w).hasDerivAt (mem_interior_iff_mem_nhds.mp ht))
  simp only [map_zero, add_zero, add_apply] at h heq
  apply h.congr_deriv
  rw [heq, uTi F ht hY,
    F.gwm ht]
  rfl
private theorem uTk {g : RiemannianMetric n M}
    (D : aO g) {k : ℕ} {T : r6 n M k}
    (hT : vX T)
    (Y : Fin k → (y : M) → Qb (𝓡 n) y) (x : M)
    (hY : ∀ i, Qx (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% (Y i)) x)
    (u : Qb (𝓡 n) x) (hz : ∀ i, D.connection (Y i) x u = 0) :
    mvfderiv (𝓡 n) (fun y => T y (fun i => Y i y)) x u =
      D.j7 T x (Fin.cons u (fun i => Y i x)) := by
  rw [D.ceT hT Y x hY]
  obtain ⟨A, hA⟩ := hT.1 x
  simp only [hz, hA, A.map_update_zero, Finset.sum_const_zero, sub_zero]
private theorem uTl {g : RiemannianMetric n M}
    (D : aO g) {x : M} {V W : (y : M) → Qb (𝓡 n) y}
    (hV : Qk (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) x)
    (hW : Qk (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% W) x)
    (hzero : V x = 0) (u : Qb (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y => D.e4 y (V y) (W y)) x u =
      D.e4 x (D.connection V x u) (W x) := by
  have hR := D.c7i
  have hDR := D.a3P hR
  have h := D.ceT hR ![V, W] x
    (by intro i; fin_cases i; exact hV.mdifferentiableAt (by simp); exact hW.mdifferentiableAt (by simp)) u
  have hvec (y : M) : (fun i : Fin 2 => ![V, W] i y) = ![V y, W y] := by
    ext i; fin_cases i <;> rfl
  simp_rw [hvec] at h
  simp only [Matrix.Fin.cons_vecCons] at h
  obtain ⟨A, hA⟩ := hR.1 x
  obtain ⟨B, hB⟩ := hDR.1 x
  have hz1 (w : Qb (𝓡 n) x) : D.e4 x (V x) w = 0 := by
    change D.v9 x ![V x, w] = 0
    rw [hA]
    exact A.map_coord_zero 0 hzero
  have hz2 : D.j7 D.v9 x ![u, V x, W x] = 0 := by
    rw [hB]
    exact B.map_coord_zero 1 hzero
  rw [hz2] at h
  simp only [Fin.sum_univ_two] at h
  simp only [aO.v9, Matrix.cons_val_zero, Matrix.cons_val_one,
    Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h
  rw [hz1] at h
  linarith
private theorem oJE
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {Y Z W : (y : M) → TangentSpace (𝓡 n) y}
    (hY : ContMDiffOn (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Y) U)
    (hZ : ContMDiffOn (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Z) U)
    (hW : ContMDiffOn (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% W) U)
    (hYn : ∀ a, (F.connection t).connection Y x a = 0)
    (hZn : ∀ a, (F.connection t).connection Z x a = 0)
    (hWn : ∀ a, (F.connection t).connection W x a = 0)
    (u : TangentSpace (𝓡 n) x) :
    let D := F.connection t
    HasDerivAt (fun s => mvfderiv (𝓡 n)
      (fun y => (F.metric s).inner y ((F.connection s).connection Z y (Y y)) (W y)) x u)
      (-2 * D.e4 x (D.connection (D.aiR Y Z) x u) (W x) +
        D.j7 D.bLT x ![u, Y x, Z x, W x]) t := by
  let D := F.connection t
  have hYx := hY.contMDiffAt (hU.mem_nhds hx)
  have hZx := hZ.contMDiffAt (hU.mem_nhds hx)
  have hWx := hW.contMDiffAt (hU.mem_nhds hx)
  let V := D.aiR Y Z
  have hV := D.aPr hYx hZx
  have hR := D.c7i.ceh
    (X := ![V, W]) (by intro i; fin_cases i; exact hV; exact hWx)
  change ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => D.e4 y (V y) (W y)) x at hR
  have hS := D.ibv.ceh
    (X := ![Y, Z, W]) (by intro i; fin_cases i; exact hYx; exact hZx; exact hWx)
  have hvec (y : M) : (fun i : Fin 3 => ![Y, Z, W] i y) = ![Y y, Z y, W y] := by
    ext i; fin_cases i <;> rfl
  simp_rw [hvec] at hS
  have h := uTh
    (F.fMn ht hYx hZx hWx)
    (df := fun y => -2 * D.e4 y (V y) (W y) +
      D.bLT y ![Y y, Z y, W y]) ?_ u
  · apply h.congr_deriv
    have hdR := uTl D hV hWx (hZn (Y x)) u
    have hdS := uTk D D.ibv
      ![Y, Z, W] x
      (by intro i; fin_cases i; exact hYx.mdifferentiableAt (by simp)
          exact hZx.mdifferentiableAt (by simp); exact hWx.mdifferentiableAt (by simp)) u
      (by intro i; fin_cases i; exact hYn u; exact hZn u; exact hWn u)
    have hadd := mvfderiv_fun_add
      ((mdifferentiableAt_const (c := (-2 : ℝ))).mul (hR.mdifferentiableAt (by simp)))
      (hS.mdifferentiableAt (by simp))
    simp only [Pi.mul_apply] at hadd
    rw [hadd, mvfderiv_mul (mdifferentiableAt_const (c := (-2 : ℝ)))
      (hR.mdifferentiableAt (by simp))]
    simp only [mvfderiv_const, smul_zero, add_zero, add_apply, smul_apply, smul_eq_mul]
    change -2 * mvfderiv (𝓡 n) (fun y => D.e4 y (V y) (W y)) x u +
      mvfderiv (𝓡 n) (fun y => D.bLT y ![Y y, Z y, W y]) x u = _
    rw [hdR]
    have lhJ : mvfderiv (𝓡 n)
        (fun y => D.bLT y ![Y y, Z y, W y]) x u =
        D.j7 D.bLT x ![u, Y x, Z x, W x] := by
      simpa only [hvec, Matrix.Fin.cons_vecCons] using hdS
    rw [lhJ]
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact uTj F ht (hZ.contMDiffAt (hU.mem_nhds hy)) (Y y) (W y)
private theorem uTm {g : RiemannianMetric n M}
    (D : aO g) {x : M} {X Y Z W : (y : M) → Qb (𝓡 n) y}
    (hX : Qk (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% X) x)
    (hY : Qk (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Y) x)
    (hZ : Qk (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Z) x)
    (hW : Qk (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% W) x) :
    g.inner x (D.abO X Y Z x) (W x) =
      mvfderiv (𝓡 n) (fun y => g.inner y (D.connection Z y (Y y)) (W y)) x (X x) -
        mvfderiv (𝓡 n) (fun y => g.inner y (D.connection Z y (X y)) (W y)) x (Y x) -
        g.inner x (D.connection Z x (Y x)) (D.connection W x (X x)) +
        g.inner x (D.connection Z x (X x)) (D.connection W x (Y x)) -
        g.inner x (D.connection Z x (VectorField.mlieBracket (𝓡 n) X Y x)) (W x) := by
  have h1 := D.mvfderiv_inner X
    ((D.aPr hY hZ).mdifferentiableAt (by simp))
    (hW.mdifferentiableAt (by simp))
  have h2 := D.mvfderiv_inner Y
    ((D.aPr hX hZ).mdifferentiableAt (by simp))
    (hW.mdifferentiableAt (by simp))
  dsimp only [aO.aiR] at h1 h2
  rw [h1, h2]
  simp only [aO.abO, map_sub, sub_apply]
  unfold aO.aiR
  ring
private theorem oJF
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J) {x : M}
    {Y Z : (y : M) → Qb (𝓡 n) y}
    (hY : Qk (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Y) x)
    (hZ : Qk (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Z) x)
    (u v : Qb (𝓡 n) x)
    (hYu : (F.connection t).connection Y x u = 0)
    (hZv : (F.connection t).connection Z x v = 0) :
    Qn (fun s => (F.metric s).inner x
      ((F.connection s).connection Y x u) ((F.connection s).connection Z x v)) 0 t := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let : Qi (Qb (𝓡 n) x) := inferInstance
  let : Qp ℝ (Qb (𝓡 n) x) := inferInstance
  let : Qi (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : Qp ℝ (Qb (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  have hM := (F.contDiffAt_inner ht x).differentiableAt (by simp) |>.hasDerivAt
  have hA := ((F.dA6 ht hY).differentiableAt (by simp)).hasDerivAt.clm_apply
    (hasDerivAt_const t u)
  have hB := ((F.dA6 ht hZ).differentiableAt (by simp)).hasDerivAt.clm_apply
    (hasDerivAt_const t v)
  have h := (hM.clm_apply hA).clm_apply hB
  simpa only [hYu, hZv, map_zero, zero_apply, add_zero] using h
private theorem uTo
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {X Y Z W : (y : M) → TangentSpace (𝓡 n) y}
    (hX : ContMDiffOn (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% X) U)
    (hY : ContMDiffOn (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Y) U)
    (hZ : ContMDiffOn (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Z) U)
    (hW : ContMDiffOn (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% W) U)
    (hXn : ∀ a, (F.connection t).connection X x a = 0)
    (hYn : ∀ a, (F.connection t).connection Y x a = 0)
    (hZn : ∀ a, (F.connection t).connection Z x a = 0)
    (hWn : ∀ a, (F.connection t).connection W x a = 0) :
    let D := F.connection t
    HasDerivAt (fun s => (F.metric s).inner x
      ((F.connection s).abO X Y Z x) (W x))
      (-2 * D.e4 x (D.curvature x (X x) (Y x) (Z x)) (W x) +
        D.j7 D.bLT x ![X x, Y x, Z x, W x] -
        D.j7 D.bLT x ![Y x, X x, Z x, W x]) t := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let D := F.connection t
  have hXx := hX.contMDiffAt (hU.mem_nhds hx)
  have hYx := hY.contMDiffAt (hU.mem_nhds hx)
  have hZx := hZ.contMDiffAt (hU.mem_nhds hx)
  have hWx := hW.contMDiffAt (hU.mem_nhds hx)
  have hbr : VectorField.mlieBracket (𝓡 n) X Y x = 0 := by
    rw [← D.cqV
      (hXx.mdifferentiableAt (by simp)) (hYx.mdifferentiableAt (by simp))]
    simp only [aO.aiR, hXn, hYn, sub_self, D]
  have hd1 := oJE F ht hU hx
    hY hZ hW hYn hZn hWn (X x)
  have hd2 := oJE F ht hU hx
    hX hZ hW hXn hZn hWn (Y x)
  have hz1 := oJF F ht hZx hWx (Y x) (X x)
    (hZn (Y x)) (hWn (X x))
  have hz2 := oJF F ht hZx hWx (X x) (Y x)
    (hZn (X x)) (hWn (Y x))
  have h := ((hd1.sub hd2).sub hz1).add hz2
  have heq (s : ℝ) := uTm (F.connection s) hXx hYx hZx hWx
  simp only [hbr, map_zero, zero_apply, sub_zero] at heq
  have h' := h.congr_of_eventuallyEq (Eventually.of_forall heq)
  apply h'.congr_deriv
  have hc : D.curvature x (X x) (Y x) (Z x) =
      D.connection (D.aiR Y Z) x (X x) -
        D.connection (D.aiR X Z) x (Y x) := by
    rw [← D.jjP hXx hYx hZx]
    simp only [aO.abO, hbr, map_zero, sub_zero]
    rfl
  obtain ⟨A, hA⟩ := D.c7i.1 x
  let B := c8T A
  have hB (a b : TangentSpace (𝓡 n) x) : D.e4 x a b = B a b := hA ![a, b]
  change _ = -2 * D.e4 x (D.curvature x (X x) (Y x) (Z x)) (W x) + _ - _
  rw [hc]
  dsimp only [D] at hB ⊢
  simp only [hB, map_sub, LinearMap.sub_apply]
  ring
private theorem jyQ {g : RiemannianMetric n M}
    (D : aO g) (x : M) (v : Qb (𝓡 n) x) :
    ∃ Y : (y : M) → Qb (𝓡 n) y, Y x = v ∧
      Qf (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Y) (extChartAt (𝓡 n) x).source ∧
      ∀ a, D.connection Y x a = 0 := by
  obtain ⟨r, Y, _, _, hY, hYx, _, hn, _⟩ := D.kV2 x v
  refine ⟨aO.aVB x Y, hYx, ?_, hn⟩
  intro y hy
  exact (aO.dlC x hY.contDiffAt hy).contMDiffWithinAt
theorem uRv
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (x : M) (u v w z : TangentSpace (𝓡 n) x) :
    let D := F.connection t
    HasDerivAt (fun s => (F.connection s).jW x u v w z)
      (-2 * D.e4 x (D.curvature x u v z) w +
        D.j7 D.bLT x ![u, v, z, w] -
        D.j7 D.bLT x ![v, u, z, w]) t := by
  obtain ⟨X, hXu, hX, hXn⟩ := jyQ (F.connection t) x u
  obtain ⟨Y, hYv, hY, hYn⟩ := jyQ (F.connection t) x v
  obtain ⟨Z, hZz, hZ, hZn⟩ := jyQ (F.connection t) x z
  obtain ⟨W, hWw, hW, hWn⟩ := jyQ (F.connection t) x w
  have hx := mem_extChartAt_source (I := 𝓡 n) x
  have hU := isOpen_extChartAt_source (I := 𝓡 n) x
  have h := uTo F ht hU hx hX hY hZ hW hXn hYn hZn hWn
  have heq (s : ℝ) := (F.connection s).jjP
    (hX.contMDiffAt (hU.mem_nhds hx)) (hY.contMDiffAt (hU.mem_nhds hx))
    (hZ.contMDiffAt (hU.mem_nhds hx))
  simp only [heq, hXu, hYv, hZz, hWw] at h
  exact h
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Generalized.asS
set_option maxHeartbeats 800000 in
theorem gxv
    {n : ℕ} {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [CompactSpace M] (hn : 0 < n) {T : ℝ} (hT : 0 < T)
    (F : bY n M (Icc 0 T))
    (oC : ∀ q : M, (F.connection 0).iQ q ≤ 1) :
    ∀ t ∈ Icc 0 (min T (1 / (32 * (n : ℝ)^6))), ∀ q : M,
      (F.connection t).iQ q ≤ 2 := by
  let N : M → ℝ → ℝ := fun q t => (F.connection t).iQ q
  let C : ℝ := 16 * (n : ℝ)^6
  let b : ℝ := min T (1 / (32 * (n : ℝ)^6))
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hC : 0 < C := mul_pos (by norm_num) (pow_pos hnR _)
  have hb : 0 ≤ b := le_min hT.le (by positivity)
  have hsub : Icc 0 b ⊆ Icc 0 T := fun _ ht => ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have hbC : b ≤ 1 / (2 * C) := by
    calc
      b ≤ 1 / (32 * (n : ℝ)^6) := min_le_right _ _
      _ = 1 / (2 * C) := by dsimp only [C]; ring
  have hnonneg (q : M) (t : ℝ) : 0 ≤ N q t := Real.sqrt_nonneg _
  have hE : Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => N p.2 p.1 ^ 2) (Icc 0 T ×ˢ univ) := by
    simpa only [N, aO.aXU] using
      aaH.contMDiffOn_flow_curvatureDerivativeEnergy F 0
  have hN : Qh (Function.uncurry N) (univ ×ˢ Icc 0 b) := by
    have hswap := hE.continuousOn.comp continuous_swap.continuousOn
      (show MapsTo Prod.swap (univ ×ˢ Icc 0 b) (Icc 0 T ×ˢ univ) from
        fun _ hp => ⟨hsub hp.2, mem_univ _⟩)
    apply hswap.sqrt.congr
    intro p hp
    exact (Real.sqrt_sq (hnonneg p.1 p.2)).symm
  have htime (q : M) : Qu ℝ ∞ (fun t => N q t ^ 2) (Icc 0 T) := by
    have sO : Qg 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun t : ℝ => (t, q)) := contMDiff_id.prodMk contMDiff_const
    exact (hE.comp sO.contMDiffOn (fun _ ht => ⟨ht, mem_univ q⟩)).contDiffOn
  have oD (t : ℝ) :
      Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun q => N q t ^ 2) := by
    have hnorm : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun q => ((F.connection t).aah 0 q)^2) :=
      aaH.contMDiff_tensorNorm_sq (F.metric t)
        (aaH.isSmoothCovariantTensor_riemannEvaluation (F.connection t))
    simpa only [aO.aXU] using hnorm
  have hbound := Poincare.acI.u5R
    (N := N) (D := fun q t => derivWithin (fun s => N q s ^ 2) (Icc 0 T) t)
    hC hb hbC hN (fun q t _ => hnonneg q t)
    (fun q t ht =>
      (((htime q).differentiableOn (by simp)) t (hsub ⟨ht.1.le, ht.2⟩)).hasDerivWithinAt.mono hsub)
    (fun q t ht hmax => by
      have htT := hsub ⟨ht.1.le, ht.2⟩
      have lk9 : IsLocalMax (fun z => N z t ^ 2) q :=
        Filter.Eventually.of_forall (fun z =>
          pow_le_pow_left₀ (hnonneg z t) (hmax z) 2)
      have ab7 := aaH.laplacian_nonpos_of_isLocalMax (F.connection t)
        (oD t).contMDiffAt lk9
      have alz := aaH.idq F htT q
      change derivWithin (fun s => N q s ^ 2) (Icc 0 T) t ≤
        (F.connection t).laplacian (fun z => N z t ^ 2) q -
          2 * ((F.connection t).aah 1 q)^2 + C * N q t ^ 3 at alz
      nlinarith [sq_nonneg ((F.connection t).aah 1 q)]) oC
  intro t ht q
  exact hbound q t ht
end PoincareMT.Generalized.asS
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.RiemannianMetric
theorem u53
    {n : ℕ} {M : Type u} [Qc M] [T2Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (p q : M) {R : ℝ} (hR : 0 < R)
    (hcompact : Qq (closure (g.ball p R))) (hq : q ∈ g.ball p R) :
    ∃ γ : ℝ → M, Qg 𝓘(ℝ) (𝓡 n) ∞ γ ∧
      γ 0 = p ∧ γ 1 = q ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        g.cV (γ t) (jV γ t) ≤ R := by
  obtain ⟨ε, hε, η, hη, hη0, hη1, hmin⟩ :=
    g.cro p q hR hcompact hq
  have bxM : Qf 𝓘(ℝ) (𝓡 n) ∞ η (Ioo (-ε) (1 + ε)) :=
    fun t ht => (Conjugate.Realization.aVh hη ht).contMDiffWithinAt
  obtain ⟨C, hC⟩ := hη.bxo (by linarith)
  have u55 : ENNReal.ofReal (C : ℝ) = g.edist p q := by
    have uj := g.cPA (C := (C : ℝ))
      (fun t (ht : t ∈ Icc (0 : ℝ) 1) =>
        hC t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have eOV := hη.hF4 hε hη0 hmin
    simpa only [sub_zero, ENNReal.ofReal_one, mul_one] using uj.symm.trans eOV
  have hCR : (C : ℝ) < R := by
    have hd : ENNReal.ofReal (C : ℝ) < ENNReal.ofReal R := by
      rw [u55]
      exact hq
    simpa only [ENNReal.toReal_ofReal C.coe_nonneg] using
      ENNReal.toReal_lt_of_lt_ofReal hd
  have hsub : Icc (-ε / 2) (1 + ε / 2) ⊆ Ioo (-ε) (1 + ε) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨γ, hγ, heq⟩ := bxM.lkR
    (by linarith : -ε / 2 ≤ 1 + ε / 2) isOpen_Ioo hsub
  refine ⟨γ, hγ, (heq (by constructor <;> linarith)).trans hη0,
    (heq (by constructor <;> linarith)).trans hη1, ?_⟩
  intro t ht
  have iJ : γ =ᶠ[𝓝 t] η :=
    Filter.eventually_of_mem (Ioo_mem_nhds (by linarith [ht.1] : -ε / 2 < t)
      (by linarith [ht.2] : t < 1 + ε / 2))
        (fun _ hu => heq (Ioo_subset_Icc_self hu))
  change g.cV (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) ≤ R
  rw [iJ.mfderiv_eq, iJ.self_of_nhds,
    hC t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  exact hCR.le
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.Generalized.asS
theorem u5m
    (jo : kD.{u}) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (M : Type u) [Qc M]
        [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
        [T2Space M] [SecondCountableTopology M]
        (F : bY n M (Set.Icc 0 1)) (c : M),
        Qq (closure ((F.metric 0).ball c (Real.exp (-(n : ℝ)) / 8))) →
        (∀ s ∈ Set.Icc 0 1, ∀ z : M, (F.connection s).iQ z ≤ 1) →
        ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ v : Qb (𝓡 n) c,
          |mvfderiv (𝓡 n) (F.connection s).aF c v| ≤
            A * (F.metric s).cV c v := by
  have hρ : 0 < Real.exp (-(n : ℝ)) / 8 := by positivity
  obtain ⟨A, hA, axL⟩ := jo.bfE n 1 1 1
    (Real.exp (-(n : ℝ)) / 8) zero_lt_one zero_lt_one hρ
  refine ⟨1 + 2 * (n : ℝ) ^ 2 * A, by positivity, ?_⟩
  intro M _ _ _ _ _ F c hcompact hRm s hs v
  have hc : c ∈ (F.metric 0).ball c ((Real.exp (-(n : ℝ)) / 8) / 2) := by
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    change Manifold.riemannianEDist (𝓡 n) c c < _
    rw [Manifold.riemannianEDist_self, ENNReal.ofReal_pos]
    positivity
  have hs0 : 0 < s := by linarith [hs.1]
  have hder := axL M 1 zero_lt_one (by norm_num) F c hcompact
    (fun t ht z _ => hRm t ht z) s ⟨hs0, hs.2⟩ c hc
  simp only [Nat.cast_one, ← Real.sqrt_eq_rpow] at hder
  have yT : 1 / 2 ≤ Real.sqrt s := by
    nlinarith [Real.sq_sqrt hs0.le, Real.sqrt_nonneg s, hs.1]
  have dAi : (F.connection s).aah 1 c ≤ 2 * A := by
    apply hder.trans
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hs0)).mpr
    nlinarith
  have hN : 0 ≤ (F.metric s).cV c v := Real.sqrt_nonneg _
  calc
    _ ≤ (n : ℝ) ^ 2 * (F.connection s).aah 1 c *
        (F.metric s).cV c v :=
      u5l (F.connection s) c v
    _ ≤ (n : ℝ) ^ 2 * (2 * A) * (F.metric s).cV c v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dAi (sq_nonneg _)) hN
    _ ≤ (1 + 2 * (n : ℝ) ^ 2 * A) * (F.metric s).cV c v := by
      nlinarith
theorem u5n
    (jo : kD.{u}) (n : ℕ)
    (j5 : aaM.{u} n)
    (acC : avd.{u} n) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (X : Type u) [Qc X] (time : X → ℝ)
        (I : mO) (G : wN n X time I)
        (T : ℝ) (x : (G.slices T).Point) (r : ℝ) (K : mO)
        (C : Type u) [Qc C]
        [Qd (Qa ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
        [T2Space C] [SecondCountableTopology C]
        (B : byh G T x r K C),
        Qq (closure ((G.slices T).abN.ball x r)) →
        ∀ t : (G.oZ.interval K).Point, T - r ^ 2 / 2 ≤ t.val →
        ∀ c : C, B.aSP c ∈ (G.slices T).abN.ball x (r / 2) →
        ∀ w : G.Horizontal (B.embedding.tol9 (t, c)),
          |aKR G (B.embedding.tol9 (t, c)) w.val| ≤
            (A / r ^ 3) * Real.sqrt
              (G.e9.q8.inner (B.embedding.tol9 (t, c)) w w) := by
  obtain ⟨A, hA, hunit⟩ := u5m jo n
  refine ⟨A, hA, ?_⟩
  intro X _ time I G T x r K C _ _ _ _ _ B hcompact t ht c hc w
  have hr : 0 < r := B.radius_pos
  let : Jd C :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) C
  let : RegularSpace C :=
    .of_hasBasis compact_basis_nhds fun _ _ h => h.2.isClosed
  let : T3Space C := ⟨⟩
  let : Qj C := borel C
  let : Qm C := ⟨rfl⟩
  obtain ⟨F, d7, hRm, hscalar⟩ := idg j5 B
  let Q : ℝ := r⁻¹ ^ 2
  have hQ : 0 < Q := pow_pos (inv_pos.mpr hr) 2
  let a : ℝ := T - r ^ 2
  obtain ⟨R⟩ := acC.a4h C K F Q hQ a
  have hdom : (alD Q hQ a K).domain = Set.Icc 0 1 :=
    oOi B hQ
  let F₁ : bY n C (Set.Icc 0 1) :=
    { metric := R.flow.metric
      connection := R.flow.connection
      interval := by rw [← hdom]; exact R.flow.interval
      nontrivial := by rw [← hdom]; exact R.flow.nontrivial
      smooth := by rw [← hdom]; exact R.flow.smooth
      equation := by
        intro s hs z u v
        have hsR : s ∈ (alD Q hQ a K).domain := by rwa [hdom]
        simpa only [hdom] using R.flow.equation s hsR z u v }
  have hK : Qq (closure ((F₁.metric 0).ball c (Real.exp (-(n : ℝ)) / 8))) :=
    u5o j5 B F d7 hRm hQ R hcompact hc
  have oOj : ∀ s ∈ Set.Icc 0 1, ∀ z : C, (F₁.connection s).iQ z ≤ 1 :=
    fun _ hs z => u5p B F hRm hQ R hs z
  let s : ℝ := afw Q a t.val
  have htK : t.val ∈ Set.Icc (T - r ^ 2) T := by
    rw [← B.dQ7]
    exact t.property
  have cPx : Q * r ^ 2 = 1 := by
    dsimp only [Q]
    field_simp [hr.ne']
  have nW : r ^ 2 / 2 ≤ t.val - a := by dsimp only [a]; linarith
  have apz : t.val - a ≤ r ^ 2 := by dsimp only [a]; linarith [htK.2]
  have hs : s ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    dsimp only [s, afw, Set.mem_Icc]
    constructor <;> nlinarith only [cPx,
      mul_le_mul_of_nonneg_left nW hQ.le, mul_le_mul_of_nonneg_left apz hQ.le]
  have hsR : s ∈ (alD Q hQ a K).domain := by
    rw [hdom]
    exact ⟨by linarith [hs.1], hs.2⟩
  have htime : am6 Q a s = t.val :=
    caW Q hQ a t.val
  obtain ⟨v, rfl⟩ := (B.metric.abS t c).surjective w
  have oR := hunit C F₁ c hK oOj s hs v
  change |mvfderiv (𝓡 n) (R.flow.connection s).aF c v| ≤
    A * (R.flow.metric s).cV c v at oR
  have hD := u5q jo F Q hQ a R s hsR c v
  rw [htime] at hD
  have bSY : (R.flow.metric s).cV c v =
      r⁻¹ * (F.metric t.val).cV c v := by
    have h := (R.ctA s).n16 c v
    simp only [Diffeomorph.coe_refl, id_eq, mfderiv_id] at h
    change (R.flow.metric s).cV c v =
      Real.sqrt Q * (F.metric (am6 Q a s)).cV c v at h
    simpa only [Q, Real.sqrt_sq (inv_nonneg.mpr hr.le), htime] using h
  have hN : (F.metric t.val).cV c v =
      Real.sqrt (G.e9.q8.inner (B.embedding.tol9 (t, c))
        (B.metric.abS t c v) (B.metric.abS t c v)) := by
    rw [d7]
    exact congrArg Real.sqrt (B.metric.ahN t c v v)
  rw [← u5r j5 B F hscalar t c v,
    hD, abs_mul, abs_of_pos hQ]
  apply (mul_le_mul_of_nonneg_left oR hQ.le).trans_eq
  rw [bSY, ← mul_assoc, ← mul_assoc]
  have hcoeff : Q * A * r⁻¹ = A / r ^ 3 := by
    dsimp only [Q]
    field_simp [hr.ne']
  rw [hcoeff, hN]
end PoincareMT.Generalized.asS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vCa (q : G.Point) {t : ℝ}
    (ht : G.e9.rW q = t) (U V W : G.Horizontal q) :
    cA0 G q U V W =
      (G.wC.at1 t).j7
        (G.wC.at1 t).v9 ⟨q, ht⟩
        ![((G.slices t).aoE ⟨q, ht⟩).symm U,
          ((G.slices t).aoE ⟨q, ht⟩).symm V,
          ((G.slices t).aoE ⟨q, ht⟩).symm W] := by
  subst t
  rfl
theorem vCb (q : G.Point) {t : ℝ}
    (ht : G.e9.rW q = t) (U V : G.Horizontal q) :
    dRY G q U V =
      (G.wC.at1 t).k8
        (G.wC.at1 t).aF ⟨q, ht⟩
        (((G.slices t).aoE ⟨q, ht⟩).symm U)
        (((G.slices t).aoE ⟨q, ht⟩).symm V) := by
  subst t
  rfl
variable {K : mO} {T : ayA K}
  {C : Type v} [Qc C]
  [Qd (Qa ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
  {e : aFv G.e9 T C}
  {g : aX3 e} {c : a82 g.metric}
  (H : c0J G.wC g c)
include H
private theorem iiW (t : T.Point) (x : C)
    (U : Qb (𝓡 n) x) :
    ((G.slices t.val).aoE (aFR e G.slices t x)).symm
        (g.abS t x U) =
      mfderiv (𝓡 n) (𝓡 n) (aFR e G.slices t) x U := by
  rw [← H.gxh t x U]
  exact ContinuousLinearEquiv.symm_apply_apply _ _
private theorem oZB (t : T.Point) (x : C) :
    (mfderiv (𝓡 n) (𝓡 n) (aFR e G.slices t) x).IsInvertible := by
  rw [← (H.cH7 t).mfderivToContinuousLinearEquiv_coe (by simp) x]
  exact ContinuousLinearMap.isInvertible_equiv
theorem oZC (t : T.Point) (x : C)
    (U V W : Qb (𝓡 n) x) :
    aOD (c t.val) x U V W =
      cA0 G (e.tol9 (t, x))
        (g.abS t x U) (g.abS t x V)
        (g.abS t x W) := by
  let f := aFR e G.slices t
  let D := G.wC.at1 t.val
  have d7 (y : C) (a b : Qb (𝓡 n) y) :
      (g.metric t.val).inner y a b = (G.slices t.val).abN.inner (f y)
        (mfderiv (𝓡 n) (𝓡 n) f y a) (mfderiv (𝓡 n) (𝓡 n) f y b) :=
    (H.dnl t y a b).symm
  have asQ (y : C) (v : Fin 2 → Qb (𝓡 n) y) :
      (c t.val).v9 y v =
        D.v9 (f y) (fun i => mfderiv (𝓡 n) (𝓡 n) f y (v i)) :=
    (c t.val).bgB D isOpen_univ
      (H.cH7 t).contMDiff.contMDiffOn
      (fun y _ => d7 y) (mem_univ y) (v 0) (v 1)
  have hd := (c t.val).nY8 D
    ((H.cH7 t).contMDiff x)
    (Eventually.of_forall (oZB H t))
    (Eventually.of_forall d7)
    (c t.val).dBG.2.1
    D.dBG.2.1
    (Eventually.of_forall asQ) ![U, V, W]
  rw [vCa _ (e.asE (t, x))]
  change aOD (c t.val) x U V W =
    D.j7 D.v9 (f x)
      ![((G.slices t.val).aoE (f x)).symm (g.abS t x U),
        ((G.slices t.val).aoE (f x)).symm (g.abS t x V),
        ((G.slices t.val).aoE (f x)).symm (g.abS t x W)]
  rw [iiW H t x U, iiW H t x V,
    iiW H t x W]
  unfold aOD
  convert hd using 1
  congr 1
  funext i
  fin_cases i <;> rfl
theorem oZl
    (hscalar : Qg (gI n) (𝓘(ℝ, ℝ)) ∞
      (afA G.wC)) (t : T.Point) (x : C)
    (U V : Qb (𝓡 n) x) :
    (c t.val).k8 (c t.val).aF x U V =
      dRY G (e.tol9 (t, x))
        (g.abS t x U) (g.abS t x V) := by
  let : Qd (Qa ℝ (Fin n)) (G.slices t.val).Point :=
    (G.slices t.val).chartedSpace
  let f := aFR e G.slices t
  let D := G.wC.at1 t.val
  have luu : Qg (𝓡 n) (𝓘(ℝ, ℝ)) ∞ D.aF := by
    have hi : Qg (𝓡 n) (gI n) ∞
        (Subtype.val : (G.slices t.val).Point → G.Point) :=
      (G.slices t.val).aBh
    have hs := hscalar.comp hi
    have heq : afA G.wC ∘
        (Subtype.val : (G.slices t.val).Point → G.Point) = D.aF := by
      funext q
      exact ic4 G.wC q.val q.property
    rwa [heq] at hs
  have heq : (c t.val).aF = D.aF ∘ f := by
    funext y
    exact (H.scalar_eq t y).trans
      (ic4 G.wC _ (e.asE (t, y)))
  have hh := (c t.val).cx3 D
    ((H.cH7 t).contMDiff x)
    (Eventually.of_forall (oZB H t))
    (Eventually.of_forall (fun y a b => (H.dnl t y a b).symm))
    (luu (f x)) U V
  rw [vCb _ (e.asE (t, x))]
  change (c t.val).k8 (c t.val).aF x U V =
    D.k8 D.aF (f x)
      (((G.slices t.val).aoE (f x)).symm (g.abS t x U))
      (((G.slices t.val).aoE (f x)).symm (g.abS t x V))
  rw [iiW H t x U, iiW H t x V, heq]
  exact hh
theorem oZm (t : T.Point) (x : C)
    (U V W : Qb (𝓡 n) x) :
    cuc (c t.val) x U V W =
      dRX G (e.tol9 (t, x))
        (g.abS t x U) (g.abS t x V)
        (g.abS t x W) := by
  simp only [cuc, dRX,
    oZC H]
end PoincareMT.k6
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal Bundle
namespace Poincare.air.alU
theorem wrF
    {F : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hconn : IsPreconnected J)
    {C : ℝ} (hlocal : ∀ t ∈ J, ∃ a b : ℝ,
      F =ᶠ[𝓝 t] fun u => a + b * u + C * u ^ 2 / 2)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    ∀ t ∈ J, F t = F t₀ + deriv F t₀ * (t - t₀) + C * (t - t₀) ^ 2 / 2 := by
  have hd (t : ℝ) (ht : t ∈ J) :
      Qr ℝ F t ∧ Qn (deriv F) C t := by
    obtain ⟨a, b, heq⟩ := hlocal t ht
    have am5 (u : ℝ) : Qn (fun v : ℝ => a + b * v + C * v ^ 2 / 2)
        (b + C * u) u := by
      convert! (((hasDerivAt_const u a).add
        ((hasDerivAt_id u).const_mul b)).add
        (((hasDerivAt_id u).pow 2).const_mul C |>.div_const 2)) using 1
      simp only [id_eq]
      ring
    have hder : deriv F =ᶠ[𝓝 t] fun u => b + C * u := by
      filter_upwards [heq.eventuallyEq_nhds] with u hu
      exact hu.deriv_eq.trans (am5 u).deriv
    refine ⟨((am5 t).congr_of_eventuallyEq heq).differentiableAt, ?_⟩
    simpa only [mul_one] using
      (((hasDerivAt_id t).const_mul C).const_add b).congr_of_eventuallyEq hder
  let b := deriv F t₀ - C * t₀
  have hder (t : ℝ) (ht : t ∈ J) : deriv F t = b + C * t := by
    apply hJ.eqOn_of_deriv_eq hconn
      (fun u hu => (hd u hu).2.differentiableAt.differentiableWithinAt)
      (fun u _ => (((hasDerivAt_id u).const_mul C).const_add b).differentiableAt.differentiableWithinAt)
      (fun u hu => (hd u hu).2.deriv.trans (by
        simpa only [mul_one] using
          (((hasDerivAt_id u).const_mul C).const_add b).deriv.symm))
      ht₀ (by dsimp [b]; ring) ht
  have am5 (u : ℝ) : Qn
      (fun t => F t₀ + deriv F t₀ * (t - t₀) + C * (t - t₀) ^ 2 / 2)
      (b + C * u) u := by
    convert! (((hasDerivAt_const u (F t₀)).add
      (((hasDerivAt_id u).sub_const t₀).const_mul (deriv F t₀))).add
      ((((hasDerivAt_id u).sub_const t₀).pow 2).const_mul C |>.div_const 2)) using 1
    dsimp [b]
    ring
  exact hJ.eqOn_of_deriv_eq hconn
    (fun u hu => (hd u hu).1.differentiableWithinAt)
    (fun u _ => (am5 u).differentiableAt.differentiableWithinAt)
    (fun u hu => (hder u hu).trans (am5 u).deriv.symm)
    ht₀ (by simp)
theorem oPX
    {F : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hconn : IsPreconnected J)
    (hI : Icc (0 : ℝ) 1 ⊆ J) {C : ℝ}
    (hlocal : ∀ t ∈ J, ∃ a b : ℝ,
      F =ᶠ[𝓝 t] fun u => a + b * u + C * u ^ 2 / 2) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      F t = (1 - t) * F 0 + t * F 1 - t * (1 - t) * C / 2 := by
  have h := wrF hJ hconn hlocal (t₀ := 0) (hI (by simp))
  have h1 := h 1 (hI (by simp))
  intro t ht
  have ht' := h t (hI ht)
  simp only [sub_zero, one_pow, mul_one] at h1 ht'
  rw [ht', h1]
  ring
end Poincare.air.alU
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
private theorem wrG
    {E : Type*} [Qi E] [Qp ℝ E] [FiniteDimensional ℝ E]
    {U : Set (E × E)} (hU : IsOpen U) {x : E} (hx : (x, 0) ∈ U)
    {e : E × E → E} (he : Qu ℝ ∞ e U)
    (hed : HasFDerivAt (fun v => e (x, v)) (ContinuousLinearMap.id ℝ E) 0) :
    ∃ V ∈ 𝓝 (x, (0 : E)), V ⊆ U ∧ InjOn (fun z => (z.1, e z)) V := by
  let A := fderiv ℝ e (x, 0)
  have hea := he.contDiffAt (hU.mem_nhds hx)
  have hA := (hea.differentiableAt (by simp)).hasFDerivAt
  have hright (v : E) : A (0, v) = v := by
    have hd := hA.comp 0 ((hasFDerivAt_const x (0 : E)).prodMk (hasFDerivAt_id (0 : E)))
    exact congrArg (fun L : E →L[ℝ] E => L v) (hd.unique hed)
  have hsplit (u v : E) : A (u, v) = A (u, 0) + v := by
    rw [show (u, v) = (u, 0) + (0, v) by ext <;> simp, map_add, hright]
  let L : (E × E) →L[ℝ] (E × E) := (ContinuousLinearMap.fst ℝ E E).prod A
  have hLi : Function.Injective L := by
    intro a b hab
    change (a.1, A a) = (b.1, A b) at hab
    have fO := congrArg Prod.fst hab
    change a.1 = b.1 at fO
    have kJ : A a = A b := congrArg Prod.snd hab
    have hh : A (a.1, 0) + a.2 = A (b.1, 0) + b.2 := by
      simpa only [← hsplit] using kJ
    rw [fO] at hh
    exact Prod.ext fO (add_left_cancel hh)
  let L' : (E × E) ≃L[ℝ] (E × E) := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hLi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hLi))
  let H : E × E → E × E := fun z => (z.1, e z)
  have hH := (contDiffOn_fst.prodMk he).contDiffAt (hU.mem_nhds hx)
  have hdH : HasFDerivAt H (L' : (E × E) →L[ℝ] (E × E)) (x, 0) :=
    hasFDerivAt_fst.prodMk hA
  let G := hH.toOpenPartialHomeomorph H hdH (by simp)
  have hxG : (x, 0) ∈ G.source :=
    hH.mem_toOpenPartialHomeomorph_source hdH (by simp)
  exact ⟨G.source ∩ U, inter_mem (G.open_source.mem_nhds hxG) (hU.mem_nhds hx),
    inter_subset_right, G.injOn.mono inter_subset_left⟩
private theorem wrH
    (g : RiemannianMetric n M) (p : M) :
    let E := EuclideanSpace ℝ (Fin n)
    let c := extChartAt (𝓡 n) p
    let B := g.c7 c.symm
    ∃ (V : Set (E × E)) (Ψ : (E × E) × ℝ → E × E),
      V ∈ 𝓝 (c p, (0 : E)) ∧
      (∀ z ∈ V, Ψ (z, 0) = z) ∧
      (∀ z ∈ V, ∀ t ∈ Ioo (-2 : ℝ) 2,
        (Ψ (z, t)).1 ∈ c.target ∧
        HasDerivAt (fun s => Ψ (z, s)) (aMY B (Ψ (z, t))) t) ∧
      InjOn (fun z => (z.1, (Ψ (z, 1)).1)) V := by
  let E := EuclideanSpace ℝ (Fin n)
  let c := extChartAt (𝓡 n) p
  let B := g.c7 c.symm
  obtain ⟨W₀, δ, Φ, hW₀, hbase, _, hδ, hΦ, hΦ0, fkH⟩ :=
    g.gn7 p (0 : E)
  let a := δ / 2
  have ha : 0 < a := half_pos hδ
  let S := abq.b9k (E := E) a⁻¹
  let W := S ⁻¹' W₀
  let Ψ : (E × E) × ℝ → E × E := fun z =>
    abq.b9k a (Φ (S z.1, a * z.2))
  have hW : IsOpen W := hW₀.preimage S.continuous
  have hxW : (c p, (0 : E)) ∈ W := by
    have hz : S (c p, 0) = (c p, 0) := by ext <;> simp [S]
    change S (c p, 0) ∈ W₀
    rw [hz]
    exact hbase
  have htime {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) : a * t ∈ Ioo (-δ) δ := by
    have hl := mul_lt_mul_of_pos_left ht.1 ha
    have hu := mul_lt_mul_of_pos_left ht.2 ha
    dsimp [a] at *
    constructor <;> nlinarith
  have hΨ : ContDiffOn ℝ ∞ Ψ (W ×ˢ Ioo (-2 : ℝ) 2) := by
    apply (abq.b9k (E := E) a).contDiff.comp_contDiffOn
    exact hΦ.comp
      ((S.contDiff.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)).contDiffOn
      (fun z hz => ⟨hz.1, htime hz.2⟩)
  have hΨ0 (z : E × E) (hz : z ∈ W) : Ψ (z, 0) = z := by
    dsimp [Ψ]
    rw [mul_zero, hΦ0 (S z) hz]
    ext <;> simp [S, smul_smul, ha.ne']
  have bXC (z : E × E) (hz : z ∈ W) (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) 2) :
      (Ψ (z, t)).1 ∈ c.target ∧ HasDerivAt (fun s => Ψ (z, s))
        (aMY B (Ψ (z, t))) t := by
    exact ⟨(fkH (S z) hz (a * t) (htime ht)).1,
      abq.goa
        (fkH (S z) hz (a * t) (htime ht)).2.1⟩
  let Γ : E → ℝ → M := fun v t => c.symm (Ψ ((c p, v), t)).1
  have iJ : ∀ᶠ v : E in 𝓝 0, (c p, v) ∈ W :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hW.mem_nhds hxW)
  have ow : ∀ᶠ v in 𝓝 0, g.og (Γ v) (Icc (0 : ℝ) 1) := by
    filter_upwards [iJ] with v hv
    have hh : g.og (Γ v) (Ioo (-2 : ℝ) 2) :=
      g.dx6 p isOpen_Ioo
        (q := fun t => (Ψ ((c p, v), t)).1)
        (w := fun t => (Ψ ((c p, v), t)).2)
        (fun t ht => ⟨(bXC _ hv t ht).1,
          (bXC _ hv t ht).2.fst, (bXC _ hv t ht).2.snd⟩)
    intro t ht
    exact hh t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have oC : ∀ᶠ v in 𝓝 0, Γ v 0 = p := by
    filter_upwards [iJ] with v hv
    dsimp [Γ]
    rw [hΨ0 _ hv]
    exact c.left_inv (mem_extChartAt_source p)
  have abx : ∀ᶠ v in 𝓝 0,
      HasDerivAt (fun t => c (Γ v t)) v 0 := by
    filter_upwards [iJ] with v hv
    have hd : HasDerivAt (fun t => (Ψ ((c p, v), t)).1) v 0 := by
      have hh : HasDerivAt (fun t => (Ψ ((c p, v), t)).1)
          (Ψ ((c p, v), 0)).2 0 := (bXC _ hv 0 (by norm_num)).2.fst
      simpa only [hΨ0 _ hv] using hh
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (by norm_num : (-2 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 2)] with t ht
    exact c.right_inv (bXC _ hv t ht).1
  obtain ⟨_, io6⟩ := g.jjz p Γ ow oC abx
  let e : E × E → E := fun z => (Ψ (z, 1)).1
  have he : ContDiffOn ℝ ∞ e W := hΨ.fst.comp
    (contDiffOn_id.prodMk contDiffOn_const) (fun z hz => ⟨hz, by norm_num⟩)
  have heq : (fun v => e (c p, v)) =ᶠ[𝓝 0] fun v => c (Γ v 1) := by
    filter_upwards [iJ] with v hv
    exact (c.right_inv (bXC _ hv 1 (by norm_num)).1).symm
  obtain ⟨V, hV, hVW, hinj⟩ := wrG hW hxW he
    (io6.congr_of_eventuallyEq heq)
  exact ⟨V, Ψ, hV, fun z hz => hΨ0 z (hVW hz),
    fun z hz t ht => bXC z (hVW hz) t ht, hinj⟩
private theorem wrI (g : RiemannianMetric n M) (p : M) :
    ∃ R : ℝ, 0 < R ∧ Qq (closure (g.ball p R)) := by
  let : Jd M := ChartedSpace.locallyCompactSpace
    (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qs (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Jb M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  obtain ⟨K, hK, hpK⟩ := exists_compact_mem_nhds p
  obtain ⟨ε, hε, hsub⟩ := EMetric.mem_nhds_iff.mp hpK
  let δ : ℝ≥0∞ := min ε 1
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have jMe : δ ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) (min_le_right ε 1)
  refine ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' jMe, ?_⟩
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro x hx
  apply hsub
  change EDist.edist x p < ε
  rw [edist_comm]
  exact hx.trans_le (by rw [ENNReal.ofReal_toReal jMe]; exact min_le_left ε 1)
omit [T2Space M] in
private theorem wrJ
    (g : RiemannianMetric n M) (p : M) {γ : ℝ → M} {J : Set ℝ}
    (hγ : g.og γ J) {t : ℝ} (ht : t ∈ J)
    (hs : γ t ∈ (extChartAt (𝓡 n) p).source) {C : ℝ}
    (hC : ∀ w : Qb (𝓡 n) (γ t),
      ‖mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (γ t) w‖ ≤
        C * g.cV (γ t) w) :
    ‖deriv (fun u => extChartAt (𝓡 n) p (γ u)) t‖ ≤
      C * g.cV (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1) := by
  have hc := (contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞)
    (by simpa only [extChartAt_source] using hs)).mdifferentiableAt
    (by simp)
  have heq := congrArg (fun L => L 1)
    (mfderiv_comp t hc ((hγ.contMDiffAt ht).mdifferentiableAt one_ne_zero))
  rw [mfderiv_eq_fderiv] at heq
  change deriv (fun u => extChartAt (𝓡 n) p (γ u)) t = _ at heq
  rw [heq]
  exact hC _
private theorem wrK
    {g : RiemannianMetric n M} {γ : ℝ → M} {ε : ℝ}
    (hε : 0 < ε) (hγ : g.og γ (Ioo (-ε) (1 + ε)))
    (hmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist (γ 0) (γ 1)) :
    g.cV (γ 0) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ 0 1) =
      (g.edist (γ 0) (γ 1)).toReal := by
  have h0 : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
  have hv := (hγ.aQV h0 (γ 0) (mem_extChartAt_source _)).1
  have hh := hγ.bxn hε rfl hv hmin
  have oM := hγ.bVJ h0 rfl hv
  have hh' := congrArg ENNReal.toReal hh
  rw [ENNReal.toReal_ofReal (show 0 ≤ g.cV (γ 0)
    (deriv (fun u => extChartAt (𝓡 n) (γ 0) (γ u)) 0) from Real.sqrt_nonneg _)] at hh'
  simp only [bHH] at oM
  exact oM.trans hh'
theorem wrL
    (g : RiemannianMetric n M) (p : M) :
    ∃ U ∈ 𝓝 p, ∃ r : ℝ, 0 < r ∧
      ∀ γ : ℝ → M, g.og γ (Icc (0 : ℝ) 1) →
        γ 0 ∈ U → γ 1 ∈ U →
        ‖deriv (fun t => extChartAt (𝓡 n) p (γ t)) 0‖ < r →
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist (γ 0) (γ 1) := by
  let E := Qa ℝ (Fin n)
  let c := extChartAt (𝓡 n) p
  let : Jd M := ChartedSpace.locallyCompactSpace E M
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qs (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Jb M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  obtain ⟨V, Ψ, hV, hΨ0, hΨ, hinj⟩ := g.wrH p
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨r₀, C, hr₀, hC, _, _, hbound⟩ := g.kKk p
  obtain ⟨R, hR, hcompact⟩ := g.wrI p
  let d := min (R / 8) (r / (8 * C))
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hdR : d ≤ R / 8 := min_le_left _ _
  have hCd : C * (2 * d) < r := by
    have cQ := min_le_right (R / 8) (r / (8 * C))
    have hmul := (le_div_iff₀ (by positivity : 0 < 8 * C)).mp cQ
    change d * (8 * C) ≤ r at hmul
    nlinarith
  let U := g.ball p d ∩ c.source ∩ c ⁻¹' Metric.ball (c p) (min r₀ r)
  have hUnhds : U ∈ 𝓝 p := by
    have hball : g.ball p d ∈ 𝓝 p := by
      have hh := Metric.eball_mem_nhds p (ENNReal.ofReal_pos.mpr hd)
      change {y | EDist.edist p y < ENNReal.ofReal d} ∈ 𝓝 p
      simpa only [Metric.eball, edist_comm] using hh
    exact inter_mem (inter_mem hball ((isOpen_extChartAt_source (I := 𝓡 n) p).mem_nhds
      (mem_extChartAt_source p)))
      ((continuousAt_extChartAt (I := 𝓡 n) p).preimage_mem_nhds
        (Metric.ball_mem_nhds _ (lt_min hr₀ hr)))
  have yA (γ : ℝ → M) (hγ : g.og γ (Icc (0 : ℝ) 1))
      (hsrc : γ 0 ∈ c.source) (v : E)
      (hv : Qn (fun t => c (γ t)) v 0) (hz : (c (γ 0), v) ∈ V) :
      c (γ 1) = (Ψ ((c (γ 0), v), 1)).1 := by
    let η : ℝ → M := fun t => c.symm (Ψ ((c (γ 0), v), t)).1
    have hη : g.og η (Ioo (-2 : ℝ) 2) :=
      g.dx6 p isOpen_Ioo
        (q := fun t => (Ψ ((c (γ 0), v), t)).1)
        (w := fun t => (Ψ ((c (γ 0), v), t)).2)
        (fun t ht => ⟨(hΨ _ hz t ht).1,
          (hΨ _ hz t ht).2.fst, (hΨ _ hz t ht).2.snd⟩)
    have hηI : g.og η (Icc (0 : ℝ) 1) := fun t ht =>
      hη t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hη0 : η 0 = γ 0 := by
      dsimp [η]
      rw [hΨ0 _ hz]
      exact c.left_inv hsrc
    have hηv : Qn (fun t => c (η t)) v 0 := by
      have hh : Qn (fun t => (Ψ ((c (γ 0), v), t)).1) v 0 := by
        have hh₀ : Qn (fun t => (Ψ ((c (γ 0), v), t)).1)
            (Ψ ((c (γ 0), v), 0)).2 0 := (hΨ _ hz 0 (by norm_num)).2.fst
        simpa only [hΨ0 _ hz] using hh₀
      apply hh.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds (by norm_num : (-2 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 2)] with t ht
      exact c.right_inv (hΨ _ hz t ht).1
    have heq := hγ.dNj hηI (by simp : (0 : ℝ) ∈ Icc 0 1)
      p hsrc hη0.symm (hv.deriv.trans hηv.deriv.symm)
    have j6 := hγ.eok hηI (convex_Icc (0 : ℝ) 1).isPreconnected
      (by simp) heq (by simp : (1 : ℝ) ∈ Icc 0 1)
    rw [j6]
    exact c.right_inv (hΨ _ hz 1 (by norm_num)).1
  refine ⟨U, hUnhds, r, hr, ?_⟩
  intro γ hγ hx hy cbM
  have apn : g.edist p (γ 0) < ENNReal.ofReal d := hx.1.1
  have azk : g.edist p (γ 1) < ENNReal.ofReal d := hy.1.1
  have hxy : g.edist (γ 0) (γ 1) < ENNReal.ofReal (2 * d) := by
    have htri := edist_triangle (γ 0) p (γ 1)
    change g.edist (γ 0) (γ 1) ≤ g.edist (γ 0) p + g.edist p (γ 1) at htri
    have hx' : g.edist (γ 0) p < ENNReal.ofReal d := by
      simpa only [edist, Manifold.riemannianEDist_comm] using apn
    apply htri.trans_lt
    calc
      g.edist (γ 0) p + g.edist p (γ 1) < ENNReal.ofReal d + ENNReal.ofReal d :=
        ENNReal.add_lt_add hx' azk
      _ = ENNReal.ofReal (2 * d) := by rw [← ENNReal.ofReal_add hd.le hd.le]; congr 1; ring
  have wrM : Qq (closure (g.ball (γ 0) (R / 2))) := by
    apply hcompact.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro z hz
    have htri := edist_triangle p (γ 0) z
    change g.edist p z ≤ g.edist p (γ 0) + g.edist (γ 0) z at htri
    apply htri.trans_lt
    have hadd := ENNReal.add_lt_add apn hz
    apply hadd.trans_le
    rw [← ENNReal.ofReal_add hd.le (by positivity : 0 ≤ R / 2)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hyR : γ 1 ∈ g.ball (γ 0) (R / 2) :=
    hxy.trans_le (ENNReal.ofReal_le_ofReal (by linarith : 2 * d ≤ R / 2))
  obtain ⟨ε, hε, η, hη, hη0, hη1, bRU⟩ :=
    g.cro (γ 0) (γ 1)
      (half_pos hR) wrM hyR
  have wrN : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (η s) (η t) = ENNReal.ofReal |s - t| * g.edist (η 0) (η 1) := by
    simpa only [hη0, hη1] using bRU
  have gqu := wrK hε hη wrN
  have h0 : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
  have lH4 : η 0 ∈ c.source := hη0 ▸ hx.1.2
  have beQ : c (γ 0) ∈ Metric.closedBall (c p) r₀ :=
    (hx.2.trans_le (min_le_left r₀ r)).le
  have wrO : ∀ w : Qb (𝓡 n) (η 0),
      ‖mfderiv (𝓡 n) (𝓡 n) c (η 0) w‖ ≤ C * g.cV (η 0) w := by
    have hh := (hbound (c (γ 0)) beQ).2
    rw [c.left_inv hx.1.2] at hh
    rw [hη0]
    exact hh
  have wrP : ‖deriv (fun t => c (η t)) 0‖ < r := by
    have hh := g.wrJ p hη h0 lH4 wrO
    rw [gqu, hη0, hη1] at hh
    exact (hh.trans_lt (mul_lt_mul_of_pos_left (ENNReal.toReal_lt_of_lt_ofReal hxy) hC)).trans hCd
  have hγv := (hγ.aQV (by simp : (0 : ℝ) ∈ Icc 0 1) p hx.1.2).1
  have hηv := (hη.aQV h0 p lH4).1
  have hzγ : (c (γ 0), deriv (fun t => c (γ t)) 0) ∈ V := by
    apply hrV
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, max_lt_iff]
    exact ⟨hx.2.trans_le (min_le_right r₀ r), cbM⟩
  have hzη : (c (η 0), deriv (fun t => c (η t)) 0) ∈ V := by
    apply hrV
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, max_lt_iff, hη0]
    exact ⟨hx.2.trans_le (min_le_right r₀ r), wrP⟩
  have hηI : g.og η (Icc (0 : ℝ) 1) := fun t ht =>
    hη t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have rP : (c (γ 0), (Ψ ((c (γ 0), deriv (fun t => c (γ t)) 0), 1)).1) =
      (c (η 0), (Ψ ((c (η 0), deriv (fun t => c (η t)) 0), 1)).1) := by
    rw [← yA γ hγ hx.1.2 _ hγv hzγ, ← yA η hηI lH4 _ hηv hzη, hη0, hη1]
  have abx := congrArg Prod.snd (hinj hzγ hzη rP)
  have heq := hγ.dNj hηI (by simp : (0 : ℝ) ∈ Icc 0 1)
    p hx.1.2 hη0.symm abx
  have io7 := hγ.eok hηI (convex_Icc (0 : ℝ) 1).isPreconnected
    (by simp) heq
  intro s hs t ht
  rw [io7 hs, io7 ht]
  exact bRU s hs t ht
theorem og.iaW
    {g : RiemannianMetric n M} {γ : ℝ → M} {J : Set ℝ}
    (hγ : g.og γ J) (hJ : IsOpen J) {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    ∃ δ : ℝ, 0 < δ ∧ Ioo (t₀ - 3 * δ) (t₀ + 3 * δ) ⊆ J ∧
      let η := fun u => γ (2 * δ * u + (t₀ - δ))
      g.og η (Ioo (-1 : ℝ) 2) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        g.edist (η s) (η t) = ENNReal.ofReal |s - t| * g.edist (η 0) (η 1) := by
  let p := γ t₀
  let c := extChartAt (𝓡 n) p
  let q := fun t => c (γ t)
  obtain ⟨U, hU, r, hr, hmin⟩ := g.wrL p
  obtain ⟨a, ha, haJ⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds ht₀)
  have hc := (hγ.contMDiffAt ht₀).continuousAt
  have hv := (hγ.aQV ht₀ p (mem_extChartAt_source p)).2.continuousAt
  have cQ : ∀ᶠ δ : ℝ in 𝓝 0,
      γ (t₀ - δ) ∈ U ∧ γ (t₀ + δ) ∈ U ∧
      ‖(2 * δ) • deriv q (t₀ - δ)‖ < r ∧ δ < a / 3 ∧ γ (t₀ - δ) ∈ c.source := by
    have fTJ : ContinuousAt (fun δ : ℝ => γ (t₀ - δ)) 0 := by
      exact hc.comp_of_eq (by fun_prop) (by simp)
    have gDP : ContinuousAt (fun δ : ℝ => γ (t₀ + δ)) 0 := by
      exact hc.comp_of_eq (by fun_prop) (by simp)
    have fCC : ContinuousAt (fun δ : ℝ => deriv q (t₀ - δ)) 0 := by
      exact hv.comp_of_eq (by fun_prop) (by simp)
    have hvs : ContinuousAt (fun δ : ℝ => ‖(2 * δ) • deriv q (t₀ - δ)‖) 0 :=
      ((show ContinuousAt (fun δ : ℝ => 2 * δ) 0 by fun_prop).smul fCC).norm
    have hsource : ∀ᶠ δ : ℝ in 𝓝 0, γ (t₀ - δ) ∈ c.source :=
      fTJ.preimage_mem_nhds (by simpa only [sub_zero] using
        (isOpen_extChartAt_source (I := 𝓡 n) p).mem_nhds (mem_extChartAt_source p))
    have hUm : ∀ᶠ δ : ℝ in 𝓝 0, γ (t₀ - δ) ∈ U :=
      fTJ.preimage_mem_nhds (by simpa using hU)
    have hUp : ∀ᶠ δ : ℝ in 𝓝 0, γ (t₀ + δ) ∈ U :=
      gDP.preimage_mem_nhds (by simpa using hU)
    exact hUm.and (hUp.and
        ((hvs.eventually (gt_mem_nhds (by simpa using hr))).and
          ((gt_mem_nhds (by positivity : (0 : ℝ) < a / 3)).and hsource)))
  obtain ⟨b, hb, cY6⟩ := Metric.mem_nhds_iff.mp cQ
  let δ := b / 2
  have hδ : 0 < δ := half_pos hb
  have aqC := cY6 (show δ ∈ Metric.ball (0 : ℝ) b by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hδ]
    dsimp [δ]
    linarith)
  have hsub : Ioo (t₀ - 3 * δ) (t₀ + 3 * δ) ⊆ J := by
    intro t ht
    apply haJ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, aqC.2.2.2.1]
  let η := fun u => γ (2 * δ * u + (t₀ - δ))
  have hη : g.og η (Ioo (-1 : ℝ) 2) := by
    intro u hu
    apply hγ.bip (2 * δ) (t₀ - δ) u
    apply hsub
    constructor <;> nlinarith [hu.1, hu.2]
  have hηI : g.og η (Icc (0 : ℝ) 1) := fun u hu =>
    hη u ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hstart : t₀ - δ ∈ J := hsub ⟨by linarith, by linarith⟩
  have hsrc : γ (t₀ - δ) ∈ c.source := aqC.2.2.2.2
  have hηv : deriv (fun u => c (η u)) 0 = (2 * δ) • deriv q (t₀ - δ) := by
    have hq := (hγ.aQV hstart p hsrc).1
    have hq' : HasDerivAt q (deriv q (t₀ - δ)) (2 * δ * 0 + (t₀ - δ)) := by
      simpa only [mul_zero, zero_add] using hq
    simpa only [Function.comp_def, id_eq, mul_one] using!
      (hq'.scomp 0 (((hasDerivAt_id (0 : ℝ)).const_mul (2 * δ)).add_const
        (t₀ - δ))).deriv
  refine ⟨δ, hδ, hsub, hη, hmin η hηI ?_ ?_ ?_⟩
  · simpa only [η, mul_zero, zero_add] using aqC.1
  · simpa only [η, mul_one, show 2 * δ + (t₀ - δ) = t₀ + δ by ring] using aqC.2.1
  · rw [hηv]
    exact aqC.2.2.1
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M] [T3Space M] [Ja M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem woP
    (F : bY n M J) {a b : ℝ}
    (hJ : Icc (-b) (-a) ⊆ interior J)
    (hcomplete : mC (F.metric (-a)))
    (m5 : ∀ t ∈ Icc (-b) (-a), ∀ x : M, ∀ v : Qb (𝓡 n) x,
      0 ≤ (F.connection t).e4 x v v)
    {γ η : ℝ → M} (hγ : Qh γ (Icc a b)) (hη : Qh η (Icc a b)) :
    Qh (fun t => ((F.metric (-t)).edist (γ t) (η t)).toReal) (Icc a b) := by
  intro t ht
  have nT := F.pic hJ hcomplete m5 (γ t)
  have hbase : Qh (fun s => ((F.metric (-s)).edist (γ t) (η s)).toReal)
      (Icc a b) :=
    nT.comp (continuous_neg.continuousOn.prodMk hη)
      (fun s hs => ⟨⟨neg_le_neg hs.2, neg_le_neg hs.1⟩, mem_univ _⟩)
  have zL : Qh (fun s => ((F.metric (-s)).edist (γ t) (γ s)).toReal)
      (Icc a b) :=
    nT.comp (continuous_neg.continuousOn.prodMk hγ)
      (fun s hs => ⟨⟨neg_le_neg hs.2, neg_le_neg hs.1⟩, mem_univ _⟩)
  have hzero : ((F.metric (-t)).edist (γ t) (γ t)).toReal = 0 := by
    let := (F.metric (-t)).toMetricSpace
    exact dist_self (γ t)
  have jG := (hbase t ht).sub (zL t ht)
  have j4 := (hbase t ht).add (zL t ht)
  simp only [ContinuousWithinAt, Pi.sub_apply, hzero, sub_zero] at jG
  simp only [ContinuousWithinAt, Pi.add_apply, hzero, add_zero] at j4
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' jG j4
  · exact Eventually.of_forall (fun s => by
      let := (F.metric (-s)).toMetricSpace
      change dist (γ t) (η s) - dist (γ t) (γ s) ≤ dist (γ s) (η s)
      linarith [dist_triangle (γ t) (γ s) (η s)])
  · exact Eventually.of_forall (fun s => by
      let := (F.metric (-s)).toMetricSpace
      change dist (γ s) (η s) ≤ dist (γ t) (η s) + dist (γ t) (γ s)
      have h := dist_triangle (γ s) (γ t) (η s)
      rw [dist_comm (γ s) (γ t)] at h
      linarith)
end PoincareMT.bY
end
section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff Bundle BigOperators
noncomputable section
universe u
namespace PoincareMT.aO
open Conjugate.Realization cen aOe aRH
open Poincare.ioF
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private lemma woi {I : Set ℝ} {L : ℝ}
    (hI : IsOpen I) (hL : 0 ≤ L) (hsub : Icc 0 L ⊆ I) :
    ∃ a b : ℝ, a < 0 ∧ L < b ∧ Icc a b ⊆ I := by
  obtain ⟨a, c, hac, hleft⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hI.mem_nhds (hsub ⟨le_rfl, hL⟩))
  obtain ⟨d, b, hdb, hright⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hI.mem_nhds (hsub ⟨hL, le_rfl⟩))
  refine ⟨a / 2, (L + b) / 2, by linarith [hac.1], by linarith [hdb.2], ?_⟩
  intro s hs
  by_cases hs0 : s < 0
  · exact hleft ⟨by linarith [hs.1, hac.1], hs0.trans hac.2⟩
  by_cases hsL : L < s
  · exact hright ⟨hdb.1.trans hsL, by linarith [hs.2, hdb.2]⟩
  exact hsub ⟨le_of_not_gt hs0, le_of_not_gt hsL⟩
theorem ph8
    {n : ℕ} {M : Type u} [Qc M] [T2Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    {γ : ℝ → M} {I : Set ℝ} {L scale c : ℝ} {Λ : ℝ → ℝ}
    (hI : IsOpen I) (hsub : Icc 0 L ⊆ I)
    (ow : g.og γ I) (hL : 0 ≤ L) (hc : 0 < c)
    (oM : ∀ s ∈ Icc 0 L, g.cV (γ s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) = c)
    (hmin : g.edist (γ 0) (γ L) = ENNReal.ofReal (L * c))
    (hΛ : Qh Λ (Icc 0 L)) (jg : 0 < scale)
    (m5 : ∀ s ∈ Icc 0 L, D.e4 (γ s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) ≤ Λ s) :
    (∫ s in (0 : ℝ)..L, D.e4 (γ s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)) ≤
      2 * (n : ℝ) * scale +
        ∫ s in (0 : ℝ)..L, (1 - cutoff L scale s ^ 2) * Λ s := by
  classical
  rcases hL.eq_or_lt with hzero | hL
  · subst L
    simp only [intervalIntegral.integral_same]
    positivity
  obtain ⟨a, b, ha, hb, abo⟩ := woi hI hL.le hsub
  have hab : a < b := ha.trans (hL.trans hb)
  have hq : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I :=
    fun s hs => (aVh ow hs).contMDiffWithinAt
  have hqt (s : ℝ) (hs : s ∈ I) : Qk 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ s :=
    aVh ow hs
  obtain ⟨P, hi, hP, hp⟩ := d2Y g hab hI hq abo
  have cQ : Icc (0 : ℝ) L ⊆ Ioo a b :=
    fun s hs => ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  have aEn : Icc (0 : ℝ) L ⊆ Icc a b := cQ.trans Ioo_subset_Icc_self
  let R := coefficient g γ P
  let basis := EuclideanSpace.basisFun (Fin n) ℝ
  let φ := cutoff L scale
  let r : ℝ → ℝ := fun s => D.e4 (γ s)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
  have hR : Qh R (Icc 0 L) := by
    intro s hs
    exact (cGb D hI hq (hsub hs) (hi s (aEn hs))
      (fun u => (hP s (aEn hs) u).1)).continuousAt.continuousWithinAt
  have htrace : ∀ s ∈ Icc 0 L, ∑ i, inner ℝ (R s (basis i)) (basis i) = r s := by
    intro s hs
    obtain ⟨Q, hQ⟩ := hi s (aEn hs)
    have heq : R s = D.hI5 (γ s) Q
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) := by
      apply ContinuousLinearMap.ext
      intro u
      dsimp only [R, coefficient]
      rw [djQ D P (mem_extChartAt_source _) (hqt s (hsub hs))]
      simp only [← hQ, kUp,
        ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe]
      rfl
    rw [heq]
    change _ = D.e4 (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
    rw [← D.oan (γ s) Q
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)]
    rw [LinearMap.trace_eq_sum_inner _ basis]
    exact Finset.sum_congr rfl (fun i _ => real_inner_comm _ _)
  have hdiag (i : Fin n) : Qh (fun s => inner ℝ (R s (basis i)) (basis i))
      (Icc 0 L) := (hR.clm_apply continuousOn_const).inner continuousOn_const
  have hr : Qh r (Icc 0 L) :=
    (continuousOn_finsetSum Finset.univ (fun i _ => hdiag i)).congr
      (fun s hs => (htrace s hs).symm)
  have hφ : ContDiff ℝ ∞ φ := jLS L scale
  have hφ' : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have zQ : Qz (fun s => deriv φ s ^ 2) volume 0 L :=
    (hφ'.pow 2).intervalIntegrable 0 L
  have aiL (i : Fin n) : Qz
      (fun s => φ s ^ 2 * inner ℝ (R s (basis i)) (basis i)) volume 0 L :=
    ((hφ.continuous.pow 2).continuousOn.mul (hdiag i)).intervalIntegrable_of_Icc hL.le
  have hindex (i : Fin n) :
      (∫ s in (0 : ℝ)..L, φ s ^ 2 * inner ℝ (R s (basis i)) (basis i)) ≤
        ∫ s in (0 : ℝ)..L, deriv φ s ^ 2 := by
    let W : ℝ → Qa ℝ (Fin n) := fun s => φ s • basis i
    let V : ℝ → Qa ℝ (Fin n) := fun s => P s (W s)
    have hW : ContDiff ℝ ∞ W := hφ.smul contDiff_const
    have hdW : deriv W = fun s => deriv φ s • basis i := by
      funext s
      exact ((hφ.differentiable (by simp) s).hasDerivAt.smul_const (basis i)).deriv
    have hV : ∀ s ∈ Ioo a b, Qo ℝ ∞ (af5 γ (γ s) V) s := by
      intro s hs
      exact d2Z (fun u => (hP s (Ioo_subset_Icc_self hs) u).1)
        hW.contDiffAt
    have hn := fDa g D
      (a := 0) (c := L / 2) (b := L) (by linarith) (by linarith)
      isOpen_Ioo cQ (fun s hs => ow s (abo (Ioo_subset_Icc_self hs)))
      hV hV rfl (by simp [V, W, φ]) (by simp [V, W, φ]) hc oM
      (by simpa only [sub_zero] using hmin)
    have hbasis : inner ℝ (basis i) (basis i) = 1 := by
      rw [real_inner_self_eq_norm_sq, basis.orthonormal.1 i]
      norm_num
    have heq (s : ℝ) (hs : s ∈ Icc 0 L) :
        a7s g D γ V s =
          deriv φ s ^ 2 - φ s ^ 2 * inner ℝ (R s (basis i)) (basis i) := by
      rw [e9b D (cQ hs) hi (hqt s (hsub hs))
        (hP s (aEn hs)) (hp s (aEn hs)) hW.contDiffAt]
      simp only [Poincare.ODE.Jacobi.a0m, W, hdW, map_smul,
        real_inner_smul_left, real_inner_smul_right, hbasis]
      ring
    have hIc : Qh (a7s g D γ V) (Icc 0 L) :=
      ((hφ'.pow 2).continuousOn.sub
        ((hφ.continuous.pow 2).continuousOn.mul (hdiag i))).congr
          (fun s hs => heq s hs)
    have hIi : Qz (a7s g D γ V) volume 0 L :=
      hIc.intervalIntegrable_of_Icc hL.le
    have bRV : 0 ≤ L / 2 := by linarith
    have ph9 : L / 2 ≤ L := by linarith
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hIi.mono_set (by
        simpa only [uIcc_of_le bRV, uIcc_of_le hL.le] using
          Icc_subset_Icc le_rfl ph9))
      (hIi.mono_set (by
        simpa only [uIcc_of_le ph9, uIcc_of_le hL.le] using
          Icc_subset_Icc bRV le_rfl))] at hn
    have lx1 : (∫ s in (0 : ℝ)..L, a7s g D γ V s) =
        (∫ s in (0 : ℝ)..L, deriv φ s ^ 2) -
          ∫ s in (0 : ℝ)..L, φ s ^ 2 * inner ℝ (R s (basis i)) (basis i) := by
      calc
        _ = ∫ s in (0 : ℝ)..L,
            deriv φ s ^ 2 - φ s ^ 2 * inner ℝ (R s (basis i)) (basis i) :=
          intervalIntegral.integral_congr fun s hs => heq s
            (by simpa only [uIcc_of_le hL.le] using hs)
        _ = _ := intervalIntegral.integral_sub zQ (aiL i)
    rw [lx1] at hn
    linarith
  have aqO : (∫ s in (0 : ℝ)..L, φ s ^ 2 * r s) ≤
      (n : ℝ) * ∫ s in (0 : ℝ)..L, deriv φ s ^ 2 := by
    calc
      _ = ∫ s in (0 : ℝ)..L, ∑ i, φ s ^ 2 * inner ℝ (R s (basis i)) (basis i) := by
        apply intervalIntegral.integral_congr
        intro s hs
        dsimp only
        rw [← htrace s (by simpa only [uIcc_of_le hL.le] using hs), Finset.mul_sum]
      _ = ∑ i, ∫ s in (0 : ℝ)..L, φ s ^ 2 * inner ℝ (R s (basis i)) (basis i) :=
        intervalIntegral.integral_finsetSum (fun i _ => aiL i)
      _ ≤ ∑ _i : Fin n, ∫ s in (0 : ℝ)..L, deriv φ s ^ 2 :=
        Finset.sum_le_sum (fun i _ => hindex i)
      _ = _ := by simp
  have aDz : (∫ s in (0 : ℝ)..L, (1 - φ s ^ 2) * r s) ≤
      ∫ s in (0 : ℝ)..L, (1 - φ s ^ 2) * Λ s := by
    have hc : Qy (fun s => 1 - φ s ^ 2) :=
      continuous_const.sub (hφ.continuous.pow 2)
    apply intervalIntegral.integral_mono_on hL.le
      ((hc.continuousOn.mul hr).intervalIntegrable_of_Icc hL.le)
      ((hc.continuousOn.mul hΛ).intervalIntegrable_of_Icc hL.le)
    intro s hs
    have jw := ph4 jg.le hs
    have hnonneg : 0 ≤ 1 - φ s ^ 2 := by dsimp [φ]; nlinarith [jw.1, jw.2]
    exact mul_le_mul_of_nonneg_left (m5 s hs) hnonneg
  have hsplit : (∫ s in (0 : ℝ)..L, r s) =
      (∫ s in (0 : ℝ)..L, φ s ^ 2 * r s) +
        ∫ s in (0 : ℝ)..L, (1 - φ s ^ 2) * r s := by
    have hi₁ : Qz (fun s => φ s ^ 2 * r s) volume 0 L :=
      ((hφ.continuous.pow 2).continuousOn.mul hr).intervalIntegrable_of_Icc hL.le
    have hi₂ : Qz (fun s => (1 - φ s ^ 2) * r s) volume 0 L :=
      ((continuous_const.sub (hφ.continuous.pow 2)).continuousOn.mul hr).intervalIntegrable_of_Icc
        hL.le
    rw [← intervalIntegral.integral_add hi₁ hi₂]
    exact intervalIntegral.integral_congr (fun s _ => by ring)
  change (∫ s in (0 : ℝ)..L, r s) ≤ _
  rw [hsplit]
  calc
    _ ≤ (n : ℝ) * (2 * scale) +
        ∫ s in (0 : ℝ)..L, (1 - φ s ^ 2) * Λ s :=
      add_le_add (aqO.trans (mul_le_mul_of_nonneg_left
        (woh hL.le jg) (Nat.cast_nonneg _))) aDz
    _ = _ := by ring
private lemma pia
    {n : ℕ} {M : Type u} [Qc M] [T2Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    {γ : ℝ → M} {I : Set ℝ} {L Λ scale c : ℝ}
    (hI : IsOpen I) (hsub : Icc 0 L ⊆ I)
    (ow : g.og γ I) (hL : 0 ≤ L) (hc : 0 < c)
    (oM : ∀ s ∈ Icc 0 L, g.cV (γ s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) = c)
    (hmin : g.edist (γ 0) (γ L) = ENNReal.ofReal (L * c))
    (hΛ : 0 ≤ Λ) (jg : 0 < scale)
    (m5 : ∀ s ∈ Icc 0 L, D.e4 (γ s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) ≤ Λ) :
    (∫ s in (0 : ℝ)..L, D.e4 (γ s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)) ≤
      2 * (n : ℝ) * scale + 4 * Λ / scale := by
  apply (D.ph8 hI hsub ow hL hc
    oM hmin (Λ := fun _ => Λ) continuousOn_const jg m5).trans
  rw [intervalIntegral.integral_mul_const]
  have h := mul_le_mul_of_nonneg_right (wof hL jg) hΛ
  gcongr
  convert h using 1
  ring
theorem woj
    {n : ℕ} {M : Type u} [Qc M] [T2Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    {γ : ℝ → M} {I : Set ℝ} {L Λ scale : ℝ}
    (hI : IsOpen I) (hsub : Icc 0 L ⊆ I)
    (ow : g.og γ I) (hL : 0 ≤ L)
    (oM : ∀ s ∈ Icc 0 L, g.cV (γ s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) = 1)
    (hmin : g.edist (γ 0) (γ L) = ENNReal.ofReal L)
    (hΛ : 0 ≤ Λ) (jg : 0 < scale)
    (m5 : ∀ s ∈ Icc 0 L, D.e4 (γ s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) ≤ Λ) :
    (∫ s in (0 : ℝ)..L, D.e4 (γ s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)) ≤
      2 * (n : ℝ) * scale + 4 * Λ / scale :=
  pia D hI hsub ow hL zero_lt_one oM
    (by simpa only [mul_one] using hmin) hΛ jg m5
theorem pib
    {n : ℕ} {M : Type u} [Qc M] [T2Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    {γ : ℝ → M} {I : Set ℝ} {L Λ scale c : ℝ}
    (hI : IsOpen I) (hsub : Icc 0 L ⊆ I)
    (ow : g.og γ I) (hL : 0 ≤ L) (hc : 0 < c)
    (oM : ∀ s ∈ Icc 0 L, g.cV (γ s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) = c)
    (hmin : g.edist (γ 0) (γ L) = ENNReal.ofReal (L * c))
    (hΛ : 0 ≤ Λ) (jg : 0 < scale)
    (m5 : ∀ s ∈ Icc 0 L, D.e4 (γ s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) ≤ Λ * c ^ 2) :
    (∫ s in (0 : ℝ)..L, D.e4 (γ s)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) / c) ≤
      2 * (n : ℝ) * scale + 4 * Λ / scale := by
  have h := pia D hI hsub ow hL hc oM hmin
    (mul_nonneg hΛ (sq_nonneg c)) (mul_pos jg hc) m5
  rw [intervalIntegral.integral_div]
  apply (div_le_iff₀ hc).mpr
  apply h.trans_eq
  field_simp
end PoincareMT.aO
end
end
section
set_option maxHeartbeats 1400000
noncomputable section
open MeasureTheory Set
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.gBX
open aw8 lz5
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {iota : Type*} [Fintype iota]
variable [CompactSpace M] [Qj M] [Qm M]
  (μ : Measure M) [IsFiniteMeasure μ]
namespace v2l
end v2l
namespace v2m
end v2m
private theorem v2n {aXm : Type*} (s : Finset aXm)
    (V : akQ (n := n) (M := M)) (f : aXm → M → ℝ) (x : M)
    (hf : ∀ j ∈ s, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f j) x) :
    ae1 V (fun y => ∑ j ∈ s, f j y) x =
      ∑ j ∈ s, ae1 V (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, ae1, mfderiv_const,
      ContinuousLinearMap.zero_apply, Pi.zero_apply]
    rfl
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    have hs : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => ∑ k ∈ s, f k y) x :=
      ContMDiffAt.sum (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    have hsum := congrArg (fun L : Qb (𝓡 n) x →L[ℝ] ℝ => L (V x))
      (mfderiv_add ((hf j (Finset.mem_insert_self j s)).mdifferentiableAt (by simp))
        (hs.mdifferentiableAt (by simp)))
    change ae1 V (fun y => f j y + ∑ k ∈ s, f k y) x =
      ae1 V (f j) x + ae1 V (fun y => ∑ k ∈ s, f k y) x at hsum
    rw [hsum, ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))]
theorem v1z
    {alpha : Type*} (F : iota → akQ (n := n) (M := M))
    (V : alpha → (x : M) → Qb (𝓡 n) x) (c : alpha → iota → M → ℝ)
    {U : Set M} (hU : IsOpen U)
    (hc : ∀ a i, Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (c a i) U)
    (hV : ∀ a x, x ∈ U → V a x = ∑ i, c a i x • F i x)
    {f : M → ℝ} (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (a b : alpha) {x : M} (hx : x ∈ U) :
    (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f y (V b y))) x (V a x)) =
      (∑ i, ∑ j, c a i x * c b j x * aiC F [i, j] f x) +
        ∑ i, ∑ j, c a i x * ae1 (F i) (c b j) x *
          ae1 (F j) f x := by
  classical
  let q : M → ℝ := fun y => mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f y (V b y)
  have hexpand (s : M → ℝ) (d : alpha) (y : M) (hy : y ∈ U) :
      (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) s y (V d y)) =
        ∑ i, c d i y * ae1 (F i) s y := by
    rw [hV d y hy, map_sum]
    simp only [map_smul, smul_eq_mul, ae1]
  have hlocal : q =ᶠ[𝓝 x] fun y => ∑ j, c b j y * ae1 (F j) f y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hexpand f b y hy
  have bsL (j : iota) : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (c b j) x :=
    (hc b j).contMDiffAt (hU.mem_nhds hx)
  have hdf (j : iota) : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (ae1 (F j) f) := by
    simpa only [doR, fRL] using
      cbt F [j] hf
  have hinner (i : iota) : ae1 (F i) q x =
      ∑ j, (c b j x * aiC F [i, j] f x +
        ae1 (F i) (c b j) x * ae1 (F j) f x) := by
    have heq := congrArg (fun L : Qb (𝓡 n) x →L[ℝ] ℝ => L (F i x))
      (hlocal.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)))
    change ae1 (F i) q x =
      ae1 (F i) (fun y => ∑ j, c b j y * ae1 (F j) f y) x at heq
    rw [heq, v2n Finset.univ (F i)
      (fun j y => c b j y * ae1 (F j) f y) x
      (fun j _ => (bsL j).mul (hdf j x))]
    apply Finset.sum_congr rfl
    intro j _
    rw [d9U (F i) ((bsL j).mdifferentiableAt (by simp))
      ((hdf j x).mdifferentiableAt (by simp))]
    simp only [doR, fRL]
    ring
  change (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) q x (V a x)) = _
  rw [hexpand q a x hx]
  simp_rw [hinner, Finset.mul_sum, mul_add]
  simp only [Finset.sum_add_distrib, mul_assoc]
def fRP : List iota → List (List iota × List iota)
  | [] => []
  | i :: w =>
      (dSU w).map (fun p => (i :: p.1, p.2)) ++
        (fRP w).map (fun p => (p.1, i :: p.2))
theorem o8C (w : List iota) :
    dSU w = fRP w ++ [([], w)] := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [dSU, fRP, ih,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]
theorem o68 (w : List iota)
    (p : List iota × List iota) (hp : p ∈ fRP w) :
    0 < p.1.length ∧ p.1.length + p.2.length = w.length := by
  have hpos : 0 < p.1.length := by
    induction w generalizing p with
    | nil => simp only [fRP, List.not_mem_nil] at hp
    | cons i w ih =>
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        simp only [List.length_cons]
        omega
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact ih q hq
  have hmem : p ∈ dSU w := by
    rw [o8C]
    exact List.mem_append_left _ hp
  exact ⟨hpos, v2o w p hmem⟩
theorem vYM
    (F : iota → akQ (n := n) (M := M)) (w : List iota) {a u : M → ℝ}
    (ha : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ a)
    (hu : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    aiC F w (fun y => a y * u y) x =
      a x * aiC F w u x +
        ((fRP w).map (fun p =>
          aiC F p.1 a x * aiC F p.2 u x)).sum := by
  rw [v2p F w ha hu x,
    o8C]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, fRL]
  exact add_comm _ _
end PoincareMT.gBX
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1400000
noncomputable section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.fjn
universe u v
inductive Atom (iota : Type u) (n : ℕ) where
  | metric (background : Bool) (word : List iota) (i j : Fin n)
  | inverse (background : Bool) (i j : Fin n)
  deriving DecidableEq
def Atom.weight {iota : Type u} {n : ℕ} : Atom iota n → ℕ
  | .metric _ w _ _ => w.length
  | .inverse _ _ _ => 0
inductive Expr (iota : Type u) (n : ℕ) where
  | constant (c : ℝ)
  | atom (a : Atom iota n)
  | add (p q : Expr iota n)
  | mul (p q : Expr iota n)
  | neg (p : Expr iota n)
namespace Expr
variable {iota : Type u} {n : ℕ}
def eval (values : Atom iota n → ℝ) : Expr iota n → ℝ
  | .constant c => c
  | .atom a => values a
  | .add p q => eval values p + eval values q
  | .mul p q => eval values p * eval values q
  | .neg p => -eval values p
def degree : Expr iota n → ℕ
  | .constant _ => 0
  | .atom a => a.weight
  | .add p q => max p.degree q.degree
  | .mul p q => p.degree + q.degree
  | .neg p => p.degree
def aA3 (b : Bool) : Expr iota n → ℕ
  | .constant _ => 0
  | .atom (.metric c w _ _) => if c = b then w.length else 0
  | .atom (.inverse _ _ _) => 0
  | .add p q => max (p.aA3 b) (q.aA3 b)
  | .mul p q => max (p.aA3 b) (q.aA3 b)
  | .neg p => p.aA3 b
def sumList {α : Type*} (l : List α) (f : α → Expr iota n) : Expr iota n :=
  l.foldr (fun a p => .add (f a) p) (.constant 0)
theorem o7a {α : Type*} (l : List α) (f : α → Expr iota n)
    (values : Atom iota n → ℝ) :
    (sumList l f).eval values = (l.map (fun a => (f a).eval values)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa only [sumList, List.foldr_cons, eval,
      List.map_cons, List.sum_cons] using congrArg ((f a).eval values + ·) ih
theorem o67 {α : Type*} (l : List α) (f : α → Expr iota n)
    (k : ℕ) (hf : ∀ a ∈ l, (f a).degree ≤ k) :
    (sumList l f).degree ≤ k := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    exact max_le (hf a List.mem_cons_self)
      (ih (fun b hb => hf b (List.mem_cons_of_mem a hb)))
def sumFin (f : Fin n → Expr iota n) : Expr iota n :=
  sumList (List.finRange n) f
theorem dC6 (f : Fin n → Expr iota n) (values : Atom iota n → ℝ) :
    (sumFin f).eval values = ∑ i, (f i).eval values := by
  rw [sumFin, o7a]
  rw [← List.ofFn_eq_map, List.sum_ofFn]
theorem cSf (f : Fin n → Expr iota n) (k : ℕ)
    (hf : ∀ a, (f a).degree ≤ k) : (sumFin f).degree ≤ k :=
  o67 _ _ k (fun a _ => hf a)
theorem o69 {α : Type*} (l : List α) (f : α → Expr iota n)
    (b : Bool) (k : ℕ) (hf : ∀ a ∈ l, (f a).aA3 b ≤ k) :
    (sumList l f).aA3 b ≤ k := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    exact max_le (hf a List.mem_cons_self)
      (ih (fun c hc => hf c (List.mem_cons_of_mem a hc)))
theorem dSN (f : Fin n → Expr iota n) (b : Bool) (k : ℕ)
    (hf : ∀ a, (f a).aA3 b ≤ k) : (sumFin f).aA3 b ≤ k :=
  o69 _ _ b k (fun a _ => hf a)
def fRW (a : iota) : Atom iota n → Expr iota n
  | .metric b w i j => .atom (.metric b (a :: w) i j)
  | .inverse b i j => .neg (sumFin (fun k => sumFin (fun l =>
      .mul (.mul (.atom (.inverse b i k)) (.atom (.metric b [a] k l)))
        (.atom (.inverse b l j)))))
def derivative (a : iota) : Expr iota n → Expr iota n
  | .constant _ => .constant 0
  | .atom v => fRW a v
  | .add p q => .add (derivative a p) (derivative a q)
  | .mul p q => .add (.mul (derivative a p) q) (.mul p (derivative a q))
  | .neg p => .neg (derivative a p)
def bmP : List iota → Expr iota n → Expr iota n
  | [], p => p
  | a :: w, p => derivative a (bmP w p)
theorem vZ2 (a : iota) (v : Atom iota n) :
    (fRW a v).degree ≤ v.weight + 1 := by
  cases v with
  | metric b w i j => simp [fRW, degree, Atom.weight]
  | inverse b i j =>
    apply cSf
    intro k
    apply cSf
    intro l
    simp [degree, Atom.weight]
theorem degree_derivative_le (a : iota) (p : Expr iota n) :
    (p.derivative a).degree ≤ p.degree + 1 := by
  induction p with
  | constant c => exact Nat.zero_le _
  | atom v => exact vZ2 a v
  | add p q hp hq =>
    change max _ _ ≤ max p.degree q.degree + 1
    exact max_le (hp.trans (Nat.add_le_add_right (le_max_left _ _) 1))
      (hq.trans (Nat.add_le_add_right (le_max_right _ _) 1))
  | mul p q hp hq =>
    change max ((derivative a p).degree + q.degree)
      (p.degree + (derivative a q).degree) ≤ p.degree + q.degree + 1
    omega
  | neg p hp => exact hp
theorem lAW (w : List iota) (p : Expr iota n) :
    (p.bmP w).degree ≤ p.degree + w.length := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    have h := degree_derivative_le a (p.bmP w)
    simp only [bmP, List.length_cons]
    omega
theorem vZ3 (a : iota) (v : Atom iota n) (b : Bool) :
    (fRW a v).aA3 b ≤ (Expr.atom v).aA3 b + 1 := by
  cases v with
  | metric c w i j =>
    by_cases h : c = b <;> simp [fRW, aA3, h]
  | inverse c i j =>
    apply dSN
    intro k
    apply dSN
    intro l
    by_cases h : c = b <;> simp [aA3, h]
theorem vZ4 (a : iota) (p : Expr iota n) (b : Bool) :
    (p.derivative a).aA3 b ≤ p.aA3 b + 1 := by
  induction p with
  | constant c => exact Nat.zero_le _
  | atom v => exact vZ3 a v b
  | add p q hp hq =>
    change max _ _ ≤ max (p.aA3 b) (q.aA3 b) + 1
    exact max_le (hp.trans (Nat.add_le_add_right (le_max_left _ _) 1))
      (hq.trans (Nat.add_le_add_right (le_max_right _ _) 1))
  | mul p q hp hq =>
    change max (max _ _) (max _ _) ≤ max (p.aA3 b) (q.aA3 b) + 1
    omega
  | neg p hp => exact hp
theorem lAX (w : List iota) (p : Expr iota n) (b : Bool) :
    (p.bmP w).aA3 b ≤ p.aA3 b + w.length := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    have h := vZ4 a (p.bmP w) b
    simp only [bmP, List.length_cons]
    omega
def atoms : Expr iota n → Finset (Atom iota n) := by
  classical
  exact fun p => match p with
    | .constant _ => ∅
    | .atom a => {a}
    | .add p q => p.atoms ∪ q.atoms
    | .mul p q => p.atoms ∪ q.atoms
    | .neg p => p.atoms
theorem vZu (p : Expr iota n) (values values' : Atom iota n → ℝ)
    (h : ∀ a ∈ p.atoms, values a = values' a) : p.eval values = p.eval values' := by
  classical
  induction p with
  | constant c => rfl
  | atom a => exact h a (Finset.mem_singleton_self a)
  | add p q hp hq =>
    exact congrArg₂ (· + ·)
      (hp (fun a ha => h a (Finset.mem_union_left _ ha)))
      (hq (fun a ha => h a (Finset.mem_union_right _ ha)))
  | mul p q hp hq =>
    exact congrArg₂ (· * ·)
      (hp (fun a ha => h a (Finset.mem_union_left _ ha)))
      (hq (fun a ha => h a (Finset.mem_union_right _ ha)))
  | neg p hp => exact congrArg Neg.neg (hp h)
theorem dC7 (p : Expr iota n) (b : Bool)
    (w : List iota) (i j : Fin n) (ha : Atom.metric b w i j ∈ p.atoms) :
    w.length ≤ p.aA3 b := by
  classical
  induction p with
  | constant c => exact False.elim (Finset.notMem_empty _ ha)
  | atom a =>
    have h : Atom.metric b w i j = a := Finset.mem_singleton.mp ha
    subst a
    simp [aA3]
  | add p q hp hq =>
    rcases Finset.mem_union.mp ha with ha | ha
    · exact (hp ha).trans (le_max_left _ _)
    · exact (hq ha).trans (le_max_right _ _)
  | mul p q hp hq =>
    rcases Finset.mem_union.mp ha with ha | ha
    · exact (hp ha).trans (le_max_left _ _)
    · exact (hq ha).trans (le_max_right _ _)
  | neg p hp => exact hp ha
end Expr
open aw8 dCZ
variable {iota : Type u} {n : ℕ} {M : Type v}
  [Qc M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Fintype iota]
def aJK (F : iota → akQ (n := n) (M := M))
    (G : Bool → M → Matrix (Fin n) (Fin n) ℝ) (x : M) : Atom iota n → ℝ
  | .metric b w i j => aiC F w (fun y => G b y i j) x
  | .inverse b i j => (G b x)⁻¹ i j
theorem vZ5 (F : iota → akQ (n := n) (M := M))
    (G : Bool → M → Matrix (Fin n) (Fin n) ℝ)
    (hG : ∀ b, Qg (𝓡 n) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞
      (fun x i j => G b x i j))
    (hdet : ∀ b x, (G b x).det ≠ 0) (v : Atom iota n) :
    Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => aJK F G x v) := by
  cases v with
  | metric b w i j =>
    exact cbt F w (fun x =>
      contMDiffAt_pi_space.mp (contMDiffAt_pi_space.mp (hG b x) i) j)
  | inverse b i j => exact lz6 (G b) (hG b) (hdet b) i j
theorem Expr.fjq (p : Expr iota n)
    (F : iota → akQ (n := n) (M := M))
    (G : Bool → M → Matrix (Fin n) (Fin n) ℝ)
    (hG : ∀ b, Qg (𝓡 n) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞
      (fun x i j => G b x i j))
    (hdet : ∀ b x, (G b x).det ≠ 0) :
    Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => p.eval (aJK F G x)) := by
  induction p with
  | constant c => exact contMDiff_const
  | atom v => exact vZ5 F G hG hdet v
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact hp.mul hq
  | neg p hp => exact hp.neg
theorem vZ6 (F : iota → akQ (n := n) (M := M))
    (G : Bool → M → Matrix (Fin n) (Fin n) ℝ)
    (hG : ∀ b, Qg (𝓡 n) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞
      (fun x i j => G b x i j))
    (hdet : ∀ b x, (G b x).det ≠ 0) (a : iota) (v : Atom iota n) (x : M) :
    (Expr.fRW a v).eval (aJK F G x) =
      ae1 (F a) (fun y => aJK F G y v) x := by
  cases v with
  | metric b w i j => rfl
  | inverse b i j =>
    simp only [Expr.fRW, Expr.eval, Expr.dC6, aJK]
    exact (anS.lBa (G b)
      ((hG b x).of_le (by simp)) (hdet b x) (F a x) i j).symm
theorem Expr.vZ7 (p : Expr iota n)
    (F : iota → akQ (n := n) (M := M))
    (G : Bool → M → Matrix (Fin n) (Fin n) ℝ)
    (hG : ∀ b, Qg (𝓡 n) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞
      (fun x i j => G b x i j))
    (hdet : ∀ b x, (G b x).det ≠ 0) (a : iota) (x : M) :
    (p.derivative a).eval (aJK F G x) =
      ae1 (F a) (fun y => p.eval (aJK F G y)) x := by
  induction p with
  | constant c =>
    change 0 = mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun _ : M => c) x (F a x)
    simp only [mfderiv_const, ContinuousLinearMap.zero_apply]
  | atom v => exact vZ6 F G hG hdet a v x
  | add p q hp hq =>
    have hd := congrArg (fun L : Qb (𝓡 n) x →L[ℝ] ℝ => L (F a x))
      (mfderiv_add ((p.fjq F G hG hdet).mdifferentiable (by simp) x)
        ((q.fjq F G hG hdet).mdifferentiable (by simp) x))
    simp only [Expr.derivative, Expr.eval, hp, hq]
    exact hd.symm
  | mul p q hp hq =>
    have hd := d9U (F a)
      ((p.fjq F G hG hdet).mdifferentiable (by simp) x)
      ((q.fjq F G hG hdet).mdifferentiable (by simp) x)
    simp only [Expr.derivative, Expr.eval, hp, hq]
    rw [hd]
    ring
  | neg p hp =>
    simp only [Expr.derivative, Expr.eval, hp]
    exact (vZ8 (F a)
      (fun y => p.eval (aJK F G y)) x).symm
theorem Expr.ilM (p : Expr iota n)
    (F : iota → akQ (n := n) (M := M))
    (G : Bool → M → Matrix (Fin n) (Fin n) ℝ)
    (hG : ∀ b, Qg (𝓡 n) 𝓘(ℝ, Fin n → Fin n → ℝ) ∞
      (fun x i j => G b x i j))
    (hdet : ∀ b x, (G b x).det ≠ 0) (w : List iota) (x : M) :
    (p.bmP w).eval (aJK F G x) =
      aiC F w (fun y => p.eval (aJK F G y)) x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [Expr.bmP, Expr.vZ7 _ F G hG hdet]
    exact congrArg (fun f : M → ℝ => ae1 (F a) f x) (funext ih)
end PoincareMT.fjn
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter Manifold
open scoped Topology ContDiff Bundle
noncomputable section
namespace PoincareMT.gr4
section vRu
variable {E N : Type*} [Qi E] [Qp ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [Qc N] [Qd E N] [Qe 𝓘(ℝ, E) ∞ N] [T2Space N]
theorem k0l {k : ℕ∞} (hk : k ≠ 0)
    (V : (x : N) → Qb 𝓘(ℝ, E) x)
    (hV : Qg 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) k
      (fun x => (⟨x, V x⟩ : Qw 𝓘(ℝ, E) N)))
    {K : Set N} (hK : Qq K) :
    ∃ U : Set N, IsOpen U ∧ K ⊆ U ∧ ∃ ε > 0, ∃ α : N × ℝ → N,
      (∀ x ∈ U, α (x, 0) = x) ∧
      (∀ x ∈ U, Qt (fun t => α (x, t)) V (Ioo (-ε) ε)) ∧
      Qf (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) k α
        (U ×ˢ Ioo (-ε) ε) := by
  classical
  choose A hAo hA τ hτ f hf0 hf lzs using
    o4B.vRv hk V hV
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover A hAo
    (fun x _ => mem_iUnion.mpr ⟨x, hA x⟩)
  obtain ⟨ε, hε, hbound⟩ := ikR s τ (fun i _ => hτ i)
  let U : Set N := ⋃ i ∈ s, A i
  have hUo : IsOpen U := isOpen_iUnion (fun i => isOpen_iUnion (fun _ => hAo i))
  have hrep (x : N) (hx : x ∈ U) : ∃ i, i ∈ s ∧ x ∈ A i := by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact ⟨i, hi, hxi⟩
  let α : N × ℝ → N := fun q =>
    if hx : q.1 ∈ U then f (hrep q.1 hx).choose q else q.1
  have ko (i : N) (hi : i ∈ s) : Ioo (-ε) ε ⊆ Ioo (-τ i) (τ i) :=
    Ioo_subset_Ioo (neg_le_neg (hbound i hi)) (hbound i hi)
  have hV1 : Qg 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 1
      (fun x => (⟨x, V x⟩ : Qw 𝓘(ℝ, E) N)) :=
    hV.of_le (by exact_mod_cast (Order.one_le_iff_ne_zero.mpr hk : (1 : ℕ∞) ≤ k))
  have hagree (i : N) (hi : i ∈ s) (x : N) (hx : x ∈ A i) :
      EqOn (fun t => α (x, t)) (fun t => f i (x, t)) (Ioo (-ε) ε) := by
    have hxU : x ∈ U := mem_iUnion₂.mpr ⟨i, hi, hx⟩
    let j := (hrep x hxU).choose
    have hj := (hrep x hxU).choose_spec
    have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
      (t₀ := (0 : ℝ)) ⟨neg_lt_zero.mpr hε, hε⟩ hV1
      ((hf j x hj.2).mono (ko j hj.1)) ((hf i x hx).mono (ko i hi))
      ((hf0 j x hj.2).trans (hf0 i x hx).symm)
    intro t ht
    simpa only [α, dif_pos hxU, j] using heq ht
  refine ⟨U, hUo, hs, ε, hε, α, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := hrep x hx
    exact (hagree i hi x hxi ⟨neg_lt_zero.mpr hε, hε⟩).trans (hf0 i x hxi)
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := hrep x hx
    intro t ht
    have heq : (fun u => α (x, u)) =ᶠ[𝓝 t] (fun u => f i (x, u)) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) (hagree i hi x hxi)
    have hd := ((hf i x hxi) t (ko i hi ht)).hasMFDerivAt
      (Ioo_mem_nhds (ko i hi ht).1 (ko i hi ht).2)
    rw [← hagree i hi x hxi ht] at hd
    exact (hd.congr_of_eventuallyEq heq).hasMFDerivWithinAt
  · intro q hq
    obtain ⟨i, hi, hqi⟩ := hrep q.1 hq.1
    have hlocal : Qf (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) k (f i)
        (A i ×ˢ Ioo (-ε) ε) :=
      (lzs i).mono (prod_mono (Subset.refl _) (ko i hi))
    have hnhds : A i ×ˢ Ioo (-ε) ε ∈ 𝓝 q :=
      ((hAo i).prod isOpen_Ioo).mem_nhds ⟨hqi, hq.2⟩
    have heq : α =ᶠ[𝓝 q] f i := by
      filter_upwards [hnhds] with z hz
      exact hagree i hi z.1 hz.1 hz.2
    exact ((hlocal q ⟨hqi, hq.2⟩).contMDiffAt hnhds
      |>.congr_of_eventuallyEq heq).contMDiffWithinAt
theorem vRw
    (V : (x : N) → Qb 𝓘(ℝ, E) x)
    (hV : Qg 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, V x⟩ : Qw 𝓘(ℝ, E) N)))
    {K : Set N} (hK : Qq K) :
    ∃ U : Set N, IsOpen U ∧ K ⊆ U ∧ ∃ ε > 0, ∃ α : N × ℝ → N,
      (∀ x ∈ U, α (x, 0) = x) ∧
      (∀ x ∈ U, Qt (fun t => α (x, t)) V (Ioo (-ε) ε)) ∧
      Qf (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ α
        (U ×ˢ Ioo (-ε) ε) :=
  k0l (by simp) V hV hK
end vRu
section Inverse
variable {E H N : Type*} [Qi E] [Qp ℝ E]
  [Qc H] {I : ModelWithCorners ℝ E H}
  [Qc N] [Qd H N] [Qe I ∞ N]
  [BoundarylessManifold I N] [T2Space N]
def cmJ (β γ : ℝ → N) : ℝ → N := fun t => if t < 0 then β t else γ t
theorem o4C
    {V : (x : N) → Qb I x} {β γ : ℝ → N} {ε T : ℝ}
    (hε : 0 < ε) (hT : 0 < T)
    (hβ : Qt β V (Ioo (-ε) ε))
    (hγ : Qt γ V (Ico 0 T)) (hzero : β 0 = γ 0) :
    Qt (cmJ β γ) V (Ioo (-ε) T) := by
  intro t ht
  by_cases aOw : t < 0
  · have hbt : t ∈ Ioo (-ε) ε := ⟨ht.1, aOw.trans hε⟩
    have hd := (hβ t hbt).hasMFDerivAt (Ioo_mem_nhds hbt.1 hbt.2)
    have heq : cmJ β γ =ᶠ[𝓝 t] β :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds aOw)
        (fun s hs => by simp only [cmJ, if_pos (mem_Iio.mp hs)])
    have hvalue : cmJ β γ t = β t := by simp only [cmJ, if_pos aOw]
    rw [← hvalue] at hd
    exact (hd.congr_of_eventuallyEq heq).hasMFDerivWithinAt
  · by_cases htpos : 0 < t
    · have hd := (hγ t ⟨htpos.le, ht.2⟩).hasMFDerivAt
        (mem_of_superset (Ioo_mem_nhds htpos ht.2) Ioo_subset_Ico_self)
      have heq : cmJ β γ =ᶠ[𝓝 t] γ :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds htpos)
          (fun s hs => by simp only [cmJ, if_neg (not_lt.mpr (mem_Ioi.mp hs).le)])
      have hvalue : cmJ β γ t = γ t := by simp only [cmJ, if_neg aOw]
      rw [← hvalue] at hd
      exact (hd.congr_of_eventuallyEq heq).hasMFDerivWithinAt
    · have ht0 : t = 0 := le_antisymm (not_lt.mp htpos) (not_lt.mp aOw)
      subst t
      have hvalue : cmJ β γ 0 = γ 0 := by simp only [cmJ, lt_self_iff_false, if_false]
      have hright : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (cmJ β γ) (Ici 0) 0
          ((1 : ℝ →L[ℝ] ℝ).smulRight (V (cmJ β γ 0))) := by
        rw [hvalue]
        apply ((hγ 0 ⟨le_rfl, hT⟩).mono_of_mem_nhdsWithin
          (Ico_mem_nhdsGE hT)).congr_mono
        · intro s hs
          simp only [cmJ, if_neg (not_lt.mpr (mem_Ici.mp hs))]
        · exact hvalue
        · exact Subset.refl _
      have hleft : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (cmJ β γ) (Iic 0) 0
          ((1 : ℝ →L[ℝ] ℝ).smulRight (V (cmJ β γ 0))) := by
        rw [hvalue, ← hzero]
        have hd := (hβ 0 ⟨neg_lt_zero.mpr hε, hε⟩).hasMFDerivAt
          (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε)
        apply hd.hasMFDerivWithinAt.congr_mono
        · intro s hs
          by_cases bLj : s < 0
          · simp only [cmJ, if_pos bLj]
          · have hs0 : s = 0 := le_antisymm hs (not_lt.mp bLj)
            subst s
            exact hvalue.trans hzero.symm
        · exact hvalue.trans hzero.symm
        · exact Subset.refl _
      have hd : HasMFDerivAt 𝓘(ℝ, ℝ) I (cmJ β γ) 0
          ((1 : ℝ →L[ℝ] ℝ).smulRight (V (cmJ β γ 0))) := by
        apply hasMFDerivWithinAt_univ.mp
        simpa only [Iic_union_Ici] using hleft.union hright
      exact hd.hasMFDerivWithinAt
theorem k0d [CompleteSpace E]
    {V : (x : N) → Qb I x}
    (hV : Qg I (I.prod 𝓘(ℝ, E)) 1
      (fun x => (⟨x, V x⟩ : Qw I N)))
    {γ γ' : ℝ → N} {T : ℝ} (hT : 0 < T)
    (hγ : Qt γ V (Ico 0 T))
    (hγ' : Qt γ' V (Ico 0 T)) (hzero : γ 0 = γ' 0) :
    EqOn γ γ' (Ico 0 T) := by
  obtain ⟨β, hβ0, hβ⟩ :=
    exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (0 : ℝ) (hV (γ 0))
  obtain ⟨ε, hε, vRx⟩ := isMIntegralCurveAt_iff'.mp hβ
  have o4D : Qt β V (Ioo (-ε) ε) := by
    simpa only [Real.ball_eq_Ioo, zero_sub, zero_add] using vRx
  have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    (t₀ := (0 : ℝ)) ⟨neg_lt_zero.mpr hε, hT⟩ hV
    (o4C hε hT o4D hγ hβ0)
    (o4C hε hT o4D hγ' (hβ0.trans hzero))
    (by simpa only [cmJ, lt_self_iff_false, if_false] using hzero)
  intro t ht
  simpa only [cmJ, if_neg (not_lt.mpr ht.1)] using
    heq ⟨(neg_lt_zero.mpr hε).trans_le ht.1, ht.2⟩
theorem jHH
    {V : (x : N) → Qb I x}
    (hV : Qg I (I.prod 𝓘(ℝ, E)) 1
      (fun x => (⟨x, V x⟩ : Qw I N)))
    {U : Set N} {ε : ℝ} (hε : 0 < ε) {α : N × ℝ → N}
    (hzero : ∀ x ∈ U, α (x, 0) = x)
    (aak : ∀ x ∈ U,
      Qt (fun t => α (x, t)) V (Ioo (-ε) ε))
    {x : N} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Ioo (-(ε / 2)) (ε / 2))
    (aqe : α (x, t) ∈ U) : α (α (x, t), -t) = x := by
  have cQ : Ioo (-(ε / 2)) (ε / 2) ⊆ Ioo (-ε) ε :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hshift : Ioo (-(ε / 2)) (ε / 2) ⊆ {s : ℝ | s + t ∈ Ioo (-ε) ε} := by
    intro s hs
    exact ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    (t₀ := (0 : ℝ)) (show 0 ∈ Ioo (-(ε / 2)) (ε / 2) by
      constructor <;> linarith) hV
    (((aak x hx).comp_add t).mono hshift)
    ((aak _ aqe).mono cQ)
    (by simp only [Function.comp_apply, zero_add, hzero _ aqe])
  have hm : -t ∈ Ioo (-(ε / 2)) (ε / 2) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa only [Function.comp_apply, neg_add_cancel, hzero x hx] using (heq hm).symm
end Inverse
section vRy
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [T2Space M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "I" => 𝓡 n
local notation "J" => ModelWithCorners.prod (𝓡 n) 𝓘(ℝ, ℝ)
open lzl.jHC
end vRy
end PoincareMT.gr4
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1600000
noncomputable section
open scoped ContDiff Topology
namespace PoincareMT.fiT
section Euclidean
variable {E F : Type*} [Qi E] [Qp ℝ E]
  [Qi F] [Qp ℝ F]
def fRd (G : F → F →L[ℝ] F →L[ℝ] ℝ) (V : F → F)
    (z u v : F) : ℝ :=
  fderiv ℝ G z (V z) u v + G z (fderiv ℝ V z u) v +
    G z u (fderiv ℝ V z v)
theorem vQ6
    (G : F → F →L[ℝ] F →L[ℝ] ℝ) (W : F → F) (z u v : F) :
    fRd G (fun y => -W y) z u v =
      -fRd G W z u v := by
  have hneg : fderiv ℝ (fun y => -W y) z = -fderiv ℝ W z := fderiv_neg
  simp only [fRd, hneg, neg_apply, map_neg]
  ring
end Euclidean
end PoincareMT.fiT
end
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.bY
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qj M] [Qm M] [SecondCountableTopology M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem yx0
    (F : bY n M J) (h : RiemannianMetric n M) (t : ℝ) (f : M → ℝ) :
    (∫ x, f x ∂(F.metric t).e6) =
      ∫ x, (F.metric t).cGX h x * f x ∂h.e6 := by
  rw [F.yx1 h t]
  have hd : AEMeasurable
      (fun x => ENNReal.ofReal ((F.metric t).cGX h x)) h.e6 :=
    (ENNReal.continuous_ofReal.comp
      ((F.metric t).ocv h)).measurable.aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hd (by simp)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal ((F.metric t).tyh h x).le,
      smul_eq_mul]
theorem yx2
    (F : bY n M J) {s : Set ℝ} {A : Set M} {f : ℝ × M → ℝ}
    (hs : s ⊆ interior J) (hA : Qq A)
    (hf : Qh f (s ×ˢ univ))
    (hfs : ∀ t ∈ s, ∀ x ∉ A, f (t, x) = 0) :
    Qh (fun t => ∫ x, f (t, x) ∂(F.metric t).e6) s := by
  have hρ := ((F.yx3 (F.metric 0)).continuousOn).mono
    (prod_mono hs (Subset.rfl : (univ : Set M) ⊆ univ))
  have hc : Qh (fun t => ∫ x,
      (F.metric t).cGX (F.metric 0) x * f (t, x)
        ∂(F.metric 0).e6) s := by
    apply continuousOn_integral_of_compact_support hA (hρ.mul hf)
    intro t x ht hx
    rw [hfs t ht x hx, mul_zero]
  apply hc.congr
  intro t _
  exact F.yx0 (F.metric 0) t (fun x => f (t, x))
theorem pgX
    (F : bY n M J) {α β : ℝ} {A : Set M} {f : M × ℝ → ℝ}
    (ht : ∀ τ ∈ Icc α β, -τ ∈ interior J) (hA : Qq A)
    (hf : Qh f (univ ×ˢ Icc α β))
    (hfs : ∀ τ ∈ Icc α β, ∀ x ∉ A, f (x, τ) = 0) :
    Qh (fun τ => ∫ x, f (x, τ) ∂(F.metric (-τ)).e6) (Icc α β) := by
  have hneg (t : ℝ) (ht : t ∈ Icc (-β) (-α)) : -t ∈ Icc α β := by
    constructor <;> linarith [ht.1, ht.2]
  have hs : Icc (-β) (-α) ⊆ interior J := by
    intro t ht'
    simpa only [neg_neg] using ht (-t) (hneg t ht')
  have hg : Qh (fun z : ℝ × M => f (z.2, -z.1))
      (Icc (-β) (-α) ×ˢ univ) :=
    hf.comp ((continuous_snd.prodMk continuous_fst.neg).continuousOn)
      (fun z hz => ⟨mem_univ _, hneg z.1 hz.1⟩)
  have hc := F.yx2 hs hA hg
    (fun t ht' x hx => hfs (-t) (hneg t ht') x hx)
  have hcomp := hc.comp continuous_neg.continuousOn
    (show MapsTo (fun τ : ℝ => -τ) (Icc α β) (Icc (-β) (-α)) from
      fun τ hτ => ⟨neg_le_neg hτ.2, neg_le_neg hτ.1⟩)
  simpa only [Function.comp_def, neg_neg] using hcomp
theorem wlA
    (F : bY n M J) {α β : ℝ} {A : Set M} {f : M × ℝ → ℝ}
    (ht : ∀ τ ∈ Icc α β, -τ ∈ interior J) (hA : Qq A)
    (hf : Qh f (univ ×ˢ Icc α β))
    (hfs : ∀ τ ∈ Icc α β, ∀ x ∉ A, f (x, τ) = 0) :
    IntegrableOn (fun τ => ∫ x, f (x, τ) ∂(F.metric (-τ)).e6) (Icc α β) :=
  (F.pgX ht hA hf hfs).integrableOn_Icc
end PoincareMT.bY
end
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local instance afqB : Qi (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afqC : Qp ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance jacobiUniqueBilinGroup :
    Qi (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afqD :
    Qp ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
def f1H (x : M) (α : ℝ → M)
    (z : ℝ → Qa ℝ (Fin n) × Qa ℝ (Fin n)) (s : ℝ) :
    Qa ℝ (Fin n) × Qa ℝ (Fin n) :=
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  ((e (Bundle.TotalSpace.mk' (E := Qb (𝓡 n))
    (Qa ℝ (Fin n)) (α s) (z s).1)).2,
    (e (Bundle.TotalSpace.mk' (E := Qb (𝓡 n))
      (Qa ℝ (Fin n)) (α s) (z s).2)).2)
theorem eXt {x y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (v : Qb (𝓡 n) y) :
    oX x
      ((trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
        (Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) y v)).2) y = v := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  change e.symmL ℝ y ((e (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y v)).2) = v
  rw [e.symmL_apply (R := ℝ) hy]
  exact e.symm_apply_apply_mk hy v
theorem yYV {x y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source) :
    Function.Injective (fun v : Qa ℝ (Fin n) ↦ oX x v y) := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  intro v w hvw
  have h := congrArg (e.continuousLinearMapAt ℝ y) hvw
  change e.continuousLinearMapAt ℝ y (e.symmL ℝ y v) =
    e.continuousLinearMapAt ℝ y (e.symmL ℝ y w) at h
  simpa only [e.continuousLinearMapAt_symmL hy] using h
theorem bQn.yYW {J S : Set ℝ} {F : bY n M J}
    {T a b : ℝ} {α : ℝ → M}
    {z : ℝ → Qa ℝ (Fin n) × Qa ℝ (Fin n)}
    (h : bQn F T α S a b z) (x : M)
    (hsrc : MapsTo α (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source) :
    Qu ℝ ∞ (f1H x α z) (Icc a b) := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  have fO := e.contMDiffOn.comp h.bWC (fun s hs ↦ e.mem_source.mpr (hsrc hs))
  have kJ := e.contMDiffOn.comp h.caB (fun s hs ↦ e.mem_source.mpr (hsrc hs))
  exact (ContMDiffOn.contDiffOn (fun s hs ↦ (fO s hs).snd)).prodMk
    (ContMDiffOn.contDiffOn (fun s hs ↦ (kJ s hs).snd))
set_option maxHeartbeats 2500000 in
theorem bQn.qcC {J U : Set ℝ} {F : bY n M J}
    (jo : kD.{u}) {T A B a b : ℝ} {α : ℝ → M}
    {z : ℝ → Qa ℝ (Fin n) × Qa ℝ (Fin n)}
    (h : bQn F T α (Icc A B) a b z) (hAB : A < B)
    (htime : ∀ s ∈ Icc A B, T - s ^ 2 ∈ J)
    (x : M) (hU : IsOpen U) (hCU : Icc a b ⊆ U)
    (hα : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (hsrc : MapsTo α (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source) :
    ∀ s ∈ Icc a b, Jc (f1H x α z)
      (yYU F T x (Icc A B) α s (f1H x α z s)) (Icc a b) s := by
  let v := f1H x α z
  have hv : Qu ℝ ∞ v (Icc a b) := h.yYW x hsrc
  have j2j : ∀ s ∈ Icc a b, oX x (v s).1 (α s) = (z s).1 :=
    fun s hs ↦ eXt (hsrc hs) (z s).1
  have mjA : ∀ s ∈ Icc a b, oX x (v s).2 (α s) = (z s).2 :=
    fun s hs ↦ eXt (hsrc hs) (z s).2
  obtain ⟨EY, EP, hY, hP⟩ := h.equations
  intro s hs
  have hαs := ((hα s (hCU hs)).contMDiffAt (hU.mem_nhds (hCU hs))).mdifferentiableAt (by simp)
  let dy := derivWithin (fun r ↦ (v r).1) (Icc a b) s
  let dp := derivWithin (fun r ↦ (v r).2) (Icc a b) s
  have hdy : Jc (fun r ↦ (v r).1) dy (Icc a b) s :=
    ((hv.fst.differentiableOn (by simp)) s hs).hasDerivWithinAt
  have hdp : Jc (fun r ↦ (v r).2) dp (Icc a b) s :=
    ((hv.snd.differentiableOn (by simp)) s hs).hasDerivWithinAt
  have hDY := j2k F T h.ordered h.adn
    htime x α (fun r ↦ (v r).1) hv.fst hsrc (fun r ↦ (z r).1) j2j EY hs dy hdy hαs
  have hDP := j2k F T h.ordered h.adn
    htime x α (fun r ↦ (v r).2) hv.snd hsrc (fun r ↦ (z r).2) mjA EP hs dp hdp hαs
  have hq : extChartAt (𝓡 n) x (α s) ∈ (extChartAt (𝓡 n) x).target :=
    (extChartAt (𝓡 n) x).map_source (by simpa only [extChartAt_source] using hsrc hs)
  have fO : dy = (v s).2 - eXs F T x (Icc A B) α s (v s).1 := by
    apply eq_sub_iff_add_eq.mpr
    apply yYV (hsrc hs)
    exact hDY.symm.trans ((hY s hs).trans (mjA s hs).symm)
  have kJ (w : Qa ℝ (Fin n)) :
      ac9 F T x (s, extChartAt (𝓡 n) x (α s))
          (dp + eXs F T x (Icc A B) α s (v s).2) w =
        dVU F T x (Icc A B) α s (v s).1 w -
          eeg F T x (Icc A B) α s (v s).2 w := by
    have hr := hP s hs (oX x w (α s))
    rw [hDP, ← j2j s hs, ← mjA s hs] at hr
    rw [gMq F jo T hAB htime x α (h.adn hs)
      (hsrc hs) hαs] at hr
    change ac9 F T x (s, extChartAt (𝓡 n) x (α s))
        (dp + eXs F T x (Icc A B) α s (v s).2) w -
      dVU F T x (Icc A B) α s (v s).1 w +
        eeg F T x (Icc A B) α s (v s).2 w = 0 at hr
    linarith
  have heq := lvP (gMp F T x α s)
    (ac9 F T x (s, extChartAt (𝓡 n) x (α s)))
    (fQh F T x hq)
    (eXs F T x (Icc A B) α s)
    (dVU F T x (Icc A B) α s)
    (eeg F T x (Icc A B) α s)
    (v s).1 (v s).2 dy dp fO kJ
  change HasDerivWithinAt v (dSe (gMp F T x α s)
    (eXs F T x (Icc A B) α s)
    (dVU F T x (Icc A B) α s)
    (eeg F T x (Icc A B) α s) ((v s).1, (v s).2)) (Icc a b) s
  rw [← heq]
  simpa only [Prod.eta] using hdy.prodMk hdp
theorem qcD {J U : Set ℝ} {F : bY n M J}
    (jo : kD.{u}) {T A B a b t₀ : ℝ} {α : ℝ → M}
    {f g : ℝ → Qa ℝ (Fin n) × Qa ℝ (Fin n)}
    (hf : bQn F T α (Icc A B) a b f)
    (hg : bQn F T α (Icc A B) a b g) (hAB : A < B)
    (htime : ∀ s ∈ Icc A B, T - s ^ 2 ∈ J)
    (x : M) (hU : IsOpen U) (hCU : Icc a b ⊆ U)
    (hα : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (hsrc : MapsTo α (Icc a b) (chartAt (Qa ℝ (Fin n)) x).source)
    (ht₀ : t₀ ∈ Icc a b) (oC : f t₀ = g t₀) : EqOn f g (Icc a b) := by
  obtain ⟨hB, hC, hV, hH⟩ := mjz F jo T x α
    (uniqueDiffOn_Icc hAB) htime hf.adn hU hCU hα hsrc
  have yYX : f1H x α f t₀ = f1H x α g t₀ := by
    unfold f1H
    rw [oC]
  have heq := yYY (gMp F T x α)
    (eXs F T x (Icc A B) α) (dVU F T x (Icc A B) α)
    (eeg F T x (Icc A B) α) hB hC hV hH ht₀
    (hf.qcC jo hAB htime x hU hCU hα hsrc)
    (hg.qcC jo hAB htime x hU hCU hα hsrc) yYX
  intro s hs
  apply Prod.ext
  · have h₁ := congrArg (fun v : Qa ℝ (Fin n) × Qa ℝ (Fin n) ↦
        oX x v.1 (α s)) (heq hs)
    exact (eXt (hsrc hs) (f s).1).symm.trans
      (h₁.trans (eXt (hsrc hs) (g s).1))
  · have h₂ := congrArg (fun v : Qa ℝ (Fin n) × Qa ℝ (Fin n) ↦
        oX x v.2 (α s)) (heq hs)
    exact (eXt (hsrc hs) (f s).2).symm.trans
      (h₂.trans (eXt (hsrc hs) (g s).2))
end PoincareMT.acL
end
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
theorem gL4 (D : aO g) (x : M)
    (u v w : Qb (𝓡 2) x) :
    aOD D x u v w =
      mvfderiv (𝓡 2) D.aF x u / 2 * g.inner x v w := by
  have m5 : D.v9 =
      fun y z => ((1 / 2 : ℝ) * D.aF y) * g.inner y (z 0) (z 1) := by
    funext y z
    simp only [v9, D.dcv]
    ring
  rw [aOD, m5,
    D.j1F
      (a := fun y => (1 / 2 : ℝ) * D.aF y)
      (contMDiff_const.mul D.atH)]
  simp only [PoincareMT.bsq]
  ring
theorem yVv (D : aO g)
    (x : M) (v : TangentSpace (𝓡 2) x)
    (e : letI : Bundle.RiemannianBundle (TangentSpace (𝓡 2) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
      OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) x)) :
    (∑ i, aOD D x (e i) v (e i)) =
      mvfderiv (𝓡 2) D.aF x v / 2 := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 2) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have h := congrArg (mvfderiv (𝓡 2) D.aF x) (e.sum_repr' v)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  simp_rw [D.gL4]
  calc
    _ = (∑ i, inner ℝ (e i) v * mvfderiv (𝓡 2) D.aF x (e i)) / 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      change _ * inner ℝ v (e i) = _
      rw [real_inner_comm v (e i)]
      ring
    _ = _ := by rw [h]
theorem yVw (D : aO g)
    (x : M) (v : TangentSpace (𝓡 2) x)
    (e : letI : Bundle.RiemannianBundle (TangentSpace (𝓡 2) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
      OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) x)) :
    (∑ i, aOD D x v (e i) (e i)) =
      mvfderiv (𝓡 2) D.aF x v := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 2) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have he (i : Fin 2) : g.inner x (e i) (e i) = 1 := e.inner_eq_one i
  simp_rw [D.gL4, he, mul_one]
  simp
  ring
theorem yVx (D : aO g)
    (x : M) (v : TangentSpace (𝓡 2) x) (s f : ℝ)
    (e : letI : Bundle.RiemannianBundle (TangentSpace (𝓡 2) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
      OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) x)) :
    (∑ i, (-4 * s * aOD D x (f • e i) v (f • e i) +
      2 * s * aOD D x v (f • e i) (f • e i))) = 0 := by
  have fO (i : Fin 2) :
      aOD D x (f • e i) v (f • e i) =
        f ^ 2 * aOD D x (e i) v (e i) := by
    simp only [D.gL4, map_smul, smul_eq_mul]
    ring
  have hlast (i : Fin 2) :
      aOD D x v (f • e i) (f • e i) =
        f ^ 2 * aOD D x v (e i) (e i) := by
    simp only [D.gL4, map_smul, smul_apply, smul_eq_mul]
    ring
  simp_rw [fO, hlast]
  simp only [Finset.sum_add_distrib, ← mul_assoc, ← Finset.mul_sum]
  rw [D.yVv,
    D.yVw]
  ring
theorem yVy (D : aO g)
    (x : M) (A : TangentSpace (𝓡 2) x) (s f fp : ℝ)
    (e : letI : Bundle.RiemannianBundle (TangentSpace (𝓡 2) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
      OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) x)) :
    (∑ i, (g.inner x ((fp - s * f * D.aF x) • e i)
        ((fp - s * f * D.aF x) • e i) +
      D.jW x (f • e i) A A (f • e i) +
      2 * s ^ 2 * D.k8 D.aF x (f • e i) (f • e i) -
      4 * s * aOD D x (f • e i) A (f • e i) +
      2 * s * aOD D x A (f • e i) (f • e i))) =
      2 * fp ^ 2 - 4 * s * f * fp * D.aF x +
        f ^ 2 * (2 * s ^ 2 * (D.laplacian D.aF x +
          D.aF x ^ 2) - D.e4 x A A) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 2) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have he (i : Fin 2) : g.inner x (e i) (e i) = 1 := e.inner_eq_one i
  have hnorm (i : Fin 2) :
      g.inner x ((fp - s * f * D.aF x) • e i)
        ((fp - s * f * D.aF x) • e i) =
      (fp - s * f * D.aF x) ^ 2 := by
    simp only [map_smul, smul_apply, smul_eq_mul, he]
    ring
  have kq (i : Fin 2) :
      D.jW x (f • e i) A A (f • e i) =
        f ^ 2 * D.jW x (e i) A A (e i) := by
    rw [D.bnX, D.bst]
    ring
  have yVz : (∑ i, D.jW x (e i) A A (e i)) =
      -D.e4 x A A := by
    calc
      _ = -(∑ i, D.jW x (e i) A (e i) A) := by
        simp_rw [D.ayW x _ A A _]
        rw [Finset.sum_neg_distrib]
      _ = -(∑ i, D.jW x (g.orthonormalBasis x i) A
          (g.orthonormalBasis x i) A) := by
        exact congrArg Neg.neg (bRM
          (D.a3N x A A) e (g.orthonormalBasis x))
      _ = _ := by
        congr 1
        unfold e4
        apply Finset.sum_congr rfl
        intro i _
        rw [D.awa x _ A _ A,
          D.ayW x A _ _ A, neg_neg]
  obtain ⟨H, hH⟩ := (D.dMK D.atH).1 x
  let B := c8T H
  have hB (v w : TangentSpace (𝓡 2) x) :
      D.k8 D.aF x v w = B v w := hH ![v, w]
  have agQ (i : Fin 2) :
      D.k8 D.aF x (f • e i) (f • e i) =
        f ^ 2 * D.k8 D.aF x (e i) (e i) := by
    rw [hB, hB]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have yVA : (∑ i, D.k8 D.aF x (e i) (e i)) =
      D.laplacian D.aF x := by
    simpa only [laplacian, hB] using
      bRM B e (g.orthonormalBasis x)
  have hcancel := D.yVx x A s f e
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hcancel
  simp_rw [hnorm, kq, agQ]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← mul_assoc, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [yVz, yVA]
  linear_combination hcancel
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace PoincareMT.bY
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem zjD (F : bY n M J)
    {f : M × ℝ → ℝ} {t : ℝ} (ht : t ∈ interior J)
    (hf : ContMDiffOn ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f (univ ×ˢ J))
    (aXY : ∀ y, F.eSG f t y = 0) (x : M) :
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    let φ := fun y ↦ f (y, t)
    deriv (fun s ↦ (F.connection s).laplacian (fun y ↦ f (y, s)) x) t +
        D.bQp φ (D.laplacian φ) x =
      2 * (∑ i, ∑ j, (D.k8 φ x (b i) (b j)) ^ 2) +
        2 * D.e4 x (D.gradient φ x) (D.gradient φ x) +
        2 * (∑ i, ∑ j, D.e4 x (b i) (b j) * D.k8 φ x (b i) (b j)) -
        D.laplacian D.aF x := by
  let D := F.connection t
  let φ := fun y ↦ f (y, t)
  let N := fun y ↦ (F.metric t).inner y (D.gradient φ y) (D.gradient φ y)
  have hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ :=
    contMDiffOn_univ.mp (hf.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun y _ ↦ ⟨mem_univ y, interior_subset ht⟩))
  have hN := D.bBL hφ hφ
  have hL := D.bBM hφ
  have hR := D.atH
  have heq : (fun y ↦ deriv (fun s ↦ f (y, s)) t) =
      (fun y ↦ (N y - D.aF y) - D.laplacian φ y + n / (2 * -t)) := by
    funext y
    have h := aXY y
    dsimp only [eSG] at h
    dsimp only [N, D, φ]
    linarith
  have htime := (F.qjH ht hf x).deriv
  dsimp only at htime ⊢
  rw [heq, D.laplacian_add ((hN.sub hR).sub hL) contMDiff_const,
    D.laplacian_sub (hN.sub hR) hL, D.laplacian_sub hN hR] at htime
  have hc : D.laplacian (fun _ : M ↦ (n : ℝ) / (2 * -t)) x = 0 := by
    simp [aO.laplacian, aO.k8,
      aO.axg, mvfderiv_const]
  rw [hc] at htime
  have hb := D.d2w hφ x
  dsimp only [aO.bQp, D, φ, N] at htime hb ⊢
  linarith
theorem zjE (F : bY n M J)
    {f : M × ℝ → ℝ} {t : ℝ} (ht : t ∈ interior J)
    (hf : ContMDiffOn ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f (univ ×ˢ J))
    (aXY : ∀ y, F.eSG f t y = 0) (x : M) :
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    let φ := fun y ↦ f (y, t)
    let N := fun y ↦ (F.metric t).inner y (D.gradient φ y) (D.gradient φ y)
    deriv (fun s ↦ (F.metric s).inner x
        ((F.connection s).gradient (fun y ↦ f (y, s)) x)
        ((F.connection s).gradient (fun y ↦ f (y, s)) x)) t +
      D.bQp φ N x =
        2 * (∑ i, ∑ j, (D.k8 φ x (b i) (b j)) ^ 2) +
        4 * D.e4 x (D.gradient φ x) (D.gradient φ x) -
        2 * mvfderiv (𝓡 n) D.aF x (D.gradient φ x) := by
  let D := F.connection t
  let φ := fun y ↦ f (y, t)
  let N := fun y ↦ (F.metric t).inner y (D.gradient φ y) (D.gradient φ y)
  have hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ :=
    contMDiffOn_univ.mp (hf.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun y _ ↦ ⟨mem_univ y, interior_subset ht⟩))
  have hN := D.bBL hφ hφ
  have hL := D.bBM hφ
  have hR := D.atH
  have heq : (fun y ↦ deriv (fun s ↦ f (y, s)) t) =
      (fun y ↦ (N y - D.aF y) - D.laplacian φ y + n / (2 * -t)) := by
    funext y
    have h := aXY y
    dsimp only [eSG] at h
    dsimp only [N, D, φ]
    linarith
  have htime := (F.mmY ht hf x).deriv
  rw [(F.metric t).symm x _ ((F.connection t).gradient
      (fun y ↦ deriv (fun s ↦ f (y, s)) t) x), D.aha, heq,
    mvfderiv_fun_add ((((hN.sub hR).sub hL) x).mdifferentiableAt (by simp))
      mdifferentiableAt_const,
    mvfderiv_fun_sub (((hN.sub hR) x).mdifferentiableAt (by simp))
      ((hL x).mdifferentiableAt (by simp)),
    mvfderiv_fun_sub ((hN x).mdifferentiableAt (by simp))
      ((hR x).mdifferentiableAt (by simp))] at htime
  simp only [sub_apply, mvfderiv_const, add_zero] at htime
  have hb := D.d2w hφ x
  dsimp only [aO.bQp, D, φ, N] at htime hb ⊢
  linarith
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qj M] [Qm M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Ql M]
theorem zdE
    {S : akq 3 M} {G : apL S}
    (q : a3l G) :
    Nonempty (j3C q) := by
  let := q.a4E
  let := q.a61
  let := q.a62
  let := q.product.aFT
  let := q.product.a0Z
  let := q.product.a4F
  rcases q.p29 with h | ⟨c, h⟩
  · obtain ⟨e, he⟩ := q.lDT cSk
      (fun _ _ => Iff.rfl) h
    exact ⟨.fjG ⟨h, e, he⟩⟩
  · obtain ⟨e, cover, he⟩ := q.lDU c h
    exact ⟨.zdi ⟨c, h, cBu, e, cover, he⟩⟩
theorem zdb
    {S : akq 3 M} {G : apL S}
    (q : a3l G) (transport : mmm q) :
    ∃ c : gMV G,
      qhE (.edL q) c := by
  obtain ⟨normal⟩ := zdE q
  exact ⟨.edL q transport normal, rfl⟩
end PoincareMT
end
section
noncomputable section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bMS
variable {P : Type u} [Qc P]
  [Qd (Qa ℝ (Fin 3)) P] [Qe (𝓡 3) ∞ P]
  (B : bMS (P := P))
local instance : Qc B.surface := B.aFT
local instance : Qd (Qa ℝ (Fin 2)) B.surface := B.a0Z
local instance : Qe (𝓡 2) ∞ B.surface := B.a4F
local instance : Qd (Qa ℝ (Fin 3)) (B.surface × ℝ) :=
  B.aUV
local instance : Qe (𝓡 3) ∞ (B.surface × ℝ) := B.aZ7
def eyA :
    (aZ × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ (B.surface × ℝ) := by
  let a : (B.surface × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ (B.surface × ℝ) :=
    { toEquiv := Equiv.refl _
      contMDiff_toFun := B.eXP
      contMDiff_invFun := B.dVy }
  exact (B.aEC.symm.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)).trans a
@[simp] theorem aftq (z : aZ × ℝ) :
    B.eyA z = (B.aEC.symm z.1, z.2) := rfl
theorem jZH (t : ℝ) (ht : t < 0)
    (z : aZ × ℝ)
    (v w : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) :
    (B.bMR t).inner (B.eyA z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) B.eyA z v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) B.eyA z w) =
        (-2 * t) * inner ℝ
          (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) z.1 v.1)
          (mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) z.1 w.1) +
        v.2 * w.2 := by
  let e := B.eyA
  have hfst : Qg (𝓡 3) (𝓡 2) ∞ (Prod.fst : B.surface × ℝ → B.surface) :=
    B.dVy.fst
  have hsnd : Qg (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Prod.snd : B.surface × ℝ → ℝ) :=
    B.dVy.snd
  have qhT (a : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) :
      B.cKu (e z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z a) =
      mfderiv (𝓡 2) (𝓡 2) B.aEC.symm z.1 a.1 := by
    rw [B.f0A]
    have h := mfderiv_comp z (hfst.mdifferentiable (by simp) _)
      (e.contMDiff.mdifferentiable (by simp) z)
    have hcomp : (Prod.fst : B.surface × ℝ → B.surface) ∘ e =
        B.aEC.symm ∘ Prod.fst := rfl
    rw [hcomp, mfderiv_comp z
      (B.aEC.symm.contMDiff.mdifferentiable (by simp) z.1)
      mdifferentiableAt_fst, mfderiv_fst] at h
    exact congrArg (fun L => L a) h.symm
  have qhU (a : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) :
      B.cTT (e z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z a) = a.2 := by
    rw [B.gMW]
    have h := mfderiv_comp z (hsnd.mdifferentiable (by simp) _)
      (e.contMDiff.mdifferentiable (by simp) z)
    change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) Prod.snd z = _ at h
    rw [mfderiv_snd] at h
    exact congrArg (fun L => L a) h.symm
  rw [B.kNY_formula t ht, qhT, qhT, qhU, qhU]
  change (B.cC3 t).inner (B.aEC.symm z.1) _ _ + _ = _
  rw [B.gKS t ht]
  have hder (a : Qb (𝓡 2) z.1) :
      mfderiv (𝓡 2) (𝓡 3) (fun x : B.surface => (B.aEC x).1)
        (B.aEC.symm z.1)
        (mfderiv (𝓡 2) (𝓡 2) B.aEC.symm z.1 a) =
      mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.1) z.1 a := by
    have hs : Qg (𝓡 2) (𝓡 3) ∞ (fun x : B.surface => (B.aEC x).1) :=
      contMDiff_coe_sphere.comp B.aEC.contMDiff
    have h := mfderiv_comp z.1 (hs.mdifferentiable (by simp) _)
      (B.aEC.symm.contMDiff.mdifferentiable (by simp) z.1)
    have heq : (fun x : B.surface => (B.aEC x).1) ∘ B.aEC.symm =
        (fun x : aZ => x.1) := by
      funext x
      simp only [Function.comp_apply, B.aEC.apply_symm_apply]
    rw [heq] at h
    exact congrArg (fun L => L a) h.symm
  rw [hder, hder]
end PoincareMT.bMS
end
end
section
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.aO
variable {M : Type*} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
omit [T2Space M] in
theorem p3o
    (D : aO g) (hD : D.adt)
    (eWD : ∀ x, ∀ v w : Qb (𝓡 3) x,
      D.e4 x v w = (D.aF x / 3) * g.inner x v w)
    (x : M) (v : Qb (𝓡 3) x) :
    mvfderiv (𝓡 3) D.aF x v = 0 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have heq : D.v9 =
      (fun y w => ((1 / 3 : ℝ) * D.aF y) * g.inner y (w 0) (w 1)) := by
    funext y w
    simp only [v9, eWD]
    ring
  have ha : Qg (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun y => (1 / 3 : ℝ) * D.aF y) :=
    contMDiff_const.mul D.atH
  have hd (i) : mvfderiv (𝓡 3) D.aF x (b i) = 0 := by
    have h := D.g7P hD x i
    change (∑ p, D.j7 D.v9 x ![b p, b i, b p]) =
      mvfderiv (𝓡 3) D.aF x (b i) / 2 at h
    simp_rw [heq, D.j1F ha,
      PoincareMT.bsq] at h
    change (∑ p, (1 / 3 : ℝ) * mvfderiv (𝓡 3) D.aF x (b p) *
      inner ℝ (b i) (b p)) = _ at h
    simp only [OrthonormalBasis.inner_eq_ite] at h
    simp at h
    linarith
  have hv := b.toBasis.sum_repr v
  rw [← hv, map_sum]
  simp only [map_smul, smul_eq_mul]
  exact Finset.sum_eq_zero fun i _ => by
    change _ * mvfderiv (𝓡 3) D.aF x (b i) = 0
    rw [hd, mul_zero]
theorem p3p
    [Ja M] [Nonempty M]
    (D : aO g) (hD : D.adt)
    (eWD : ∀ x, ∀ v w : Qb (𝓡 3) x,
      D.e4 x v w = (D.aF x / 3) * g.inner x v w)
    (hR : ∀ x, 0 < D.aF x) :
    aC7 g D := by
  obtain ⟨R, hconst⟩ := Poincare.Manifold.gky
    (fun x => (D.atH x).mdifferentiableAt (by simp))
    (D.p3o hD eWD)
  have hpos : 0 < R := (hconst (Classical.arbitrary M)) ▸ hR (Classical.arbitrary M)
  refine ⟨R / 6, div_pos hpos (by norm_num), fun x v w hv hw hvw => ?_⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 3) x) := by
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
  have h := D.fW1 hD x b 0 0
  rw [D.cJR] at h
  change (D.aF x / 2) * inner ℝ (b 0) (b 0) -
    D.e4 x (b 0) (b 0) = _ at h
  rw [eWD] at h
  change (D.aF x / 2) * inner ℝ (b 0) (b 0) -
    (D.aF x / 3) * inner ℝ (b 0) (b 0) = _ at h
  simp only [b.inner_eq_ite, if_true] at h
  change D.aF x / 2 * 1 - D.aF x / 3 * 1 =
    D.jW x (b 1) (b 2) (b 1) (b 2) at h
  rw [hb1, hb2, hconst] at h
  simp only [oH, hv, hw, hvw]
  norm_num
  linarith
end PoincareMT.aO
end
section
noncomputable section
open Set Filter
open Poincare.Geometry.Riemannian.Convexity
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
private theorem kGn (D : aO g)
    (x : M) (c : ℝ) (v : Qb (𝓡 3) x) :
    D.e4 x (c • v) (c • v) = c ^ 2 * D.e4 x v v := by
  unfold e4
  simp_rw [← D.bEt]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring
theorem zfn
    (D : aO g) (x : M)
    (hsec : ∀ v w : Qb (𝓡 3) x, 0 ≤ D.oH x v w)
    (v : Qb (𝓡 3) x) :
    D.e4 x v v ≤ D.aF x / 2 * g.inner x v v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  by_cases hv : v = 0
  · simp [hv, e4, ← D.bEt]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hunit : g.inner x (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = 1 := by
    change inner ℝ (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = 1
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have h := D.nNP x 0 (by norm_num)
    (by simpa using hsec) (‖v‖⁻¹ • v) hunit
  rw [kGn] at h
  simp only [mul_zero, add_zero] at h
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg ‖v‖)
  have hcancel : ‖v‖ ^ 2 * (2 * (‖v‖⁻¹ ^ 2 * D.e4 x v v)) =
      2 * D.e4 x v v := by field_simp
  rw [hcancel] at hh
  change D.e4 x v v ≤ D.aF x / 2 * inner ℝ v v
  rw [real_inner_self_eq_norm_sq]
  nlinarith
end PoincareMT.aO
namespace PoincareMT.akq
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qj M] [Qm M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Ql M]
theorem zfo
    (S : akq 3 M)
    (x : M) (v : Qb (𝓡 3) x) :
    ((1 - S.connection.aF x) / 2) * S.metric.inner x v v ≤
      S.connection.k8 S.potential x v v := by
  have awc := S.connection.zfn x
    (fun v w ↦ S.connection.kHZ
      x (S.cUe x) v w) v
  have heq := S.bMT x v v
  nlinarith
theorem zfp
    (S : akq 3 M)
    (x : M)
    (hR : S.connection.aF x ≤ 1) (v : Qb (𝓡 3) x) :
    0 ≤ S.connection.k8 S.potential x v v := by
  have hinner : 0 ≤ S.metric.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (S.metric.pos x v hv).le
  exact (mul_nonneg (div_nonneg (sub_nonneg.mpr hR) (by norm_num)) hinner).trans
    (S.zfo x v)
end PoincareMT.akq
end
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Bundle
noncomputable section
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem qh5
    (D : aO g) (hD : D.adt)
    {f : M → ℝ} {lambda : ℝ} (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qb (𝓡 n) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    (x : M) (v : Qb (𝓡 n) x) :
    mvfderiv (𝓡 n) D.aF x v = 2 * D.e4 x (D.gradient f x) v := by
  have hfs := D.j3G hf adR
  have hH : ∀ a b c : Qb (𝓡 n) x,
      D.j7 (fun y w => D.k8 f y (w 0) (w 1)) x ![a, b, c] =
        -D.j7 D.v9 x ![a, b, c] := by
    intro a b c
    have heq : (fun y (w : Fin 2 → Qb (𝓡 n) y) =>
        D.v9 y w + D.k8 f y (w 0) (w 1)) =
          (fun y w => lambda * g.inner y (w 0) (w 1)) := by
      funext y w
      exact adR y (w 0) (w 1)
    have hd := congrArg (fun T => D.j7 T x ![a, b, c]) heq
    rw [D.crw D.c7i
      (D.dMK hfs),
      D.j1F (a := fun _ : M => lambda)
        contMDiff_const] at hd
    simp only [mvfderiv_const, zero_apply, zero_mul] at hd
    rw [add_comm] at hd
    exact eq_neg_of_add_eq_zero_left hd
  let b := g.orthonormalBasis x
  have hpair (a c : Qb (𝓡 n) x) : D.e4 x a c = D.e4 x c a :=
    (hD.2.2.2.1 x a c c a).2.2.2
  have hb (i : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      mvfderiv (𝓡 n) D.aF x (b i) =
        2 * D.e4 x (D.gradient f x) (b i) := by
    have hterm (j : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :=
      D.gmd hfs x (b j) (b i) (b j)
    have kq (j : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
        -mvfderiv (𝓡 n) f x (D.curvature x (b j) (b i) (b j)) =
          D.jW x (b i) (b j) (D.gradient f x) (b j) := by
      rw [← D.aha, g.symm]
      change -D.jW x (b j) (b i) (D.gradient f x) (b j) = _
      rw [D.awa, neg_neg]
    simp_rw [hH, kq] at hterm
    have hsum := congrArg (fun F : Fin (Module.finrank ℝ (Qb (𝓡 n) x)) → ℝ =>
      ∑ j, F j) (funext hterm)
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hsum
    change -(∑ j, D.dxk x j i j) -
        -(∑ j, D.dxk x i j j) = D.e4 x (b i) (D.gradient f x) at hsum
    rw [D.g7P hD, D.jf3 hD,
      hpair] at hsum
    change -(mvfderiv (𝓡 n) D.aF x (b i) / 2) -
      -mvfderiv (𝓡 n) D.aF x (b i) = _ at hsum
    linarith only [hsum]
  let B := ∑ i, D.a3N x (b i) (b i)
  have hB (a c : Qb (𝓡 n) x) : B a c = D.e4 x a c := by
    simp [B, e4, b, LinearMap.sum_apply]
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hv : v = ∑ i, (b.repr v i) • b i := (b.sum_repr v).symm
  rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul, hb]
  rw [← hB, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [hB]; ring)
theorem zd4 [Ja M]
    (D : aO g) (hD : D.adt)
    {f : M → ℝ} {lambda : ℝ} (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qb (𝓡 n) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w) :
    ∃ C : ℝ, ∀ x, D.aF x +
      g.inner x (D.gradient f x) (D.gradient f x) - 2 * lambda * f x = C := by
  have hfs := D.j3G hf adR
  have hnorm : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x => g.inner x (D.gradient f x) (D.gradient f x)) := by
    intro x
    have oR := D.aH7 (hfs x)
    simpa using (contMDiffAt_totalSpace.mp
      (((g.contMDiff x).clm_bundle_apply oR).clm_bundle_apply oR)).2
  have hcont : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x => D.aF x +
        g.inner x (D.gradient f x) (D.gradient f x) - 2 * lambda * f x) :=
    (D.atH.add hnorm).sub (contMDiff_const.mul hfs)
  apply Poincare.Manifold.gky
    (fun x => (hcont x).mdifferentiableAt (by simp))
  intro x v
  rw [mvfderiv_fun_sub
    (g := fun y => D.aF y + g.inner y (D.gradient f y) (D.gradient f y))
    (g' := fun y => 2 * lambda * f y)
    (((D.atH x).add (hnorm x)).mdifferentiableAt (by simp))
    (((contMDiffAt_const (c := 2 * lambda)).mul (hfs x)).mdifferentiableAt (by simp)),
    mvfderiv_fun_add ((D.atH x).mdifferentiableAt (by simp))
      ((hnorm x).mdifferentiableAt (by simp))]
  simp only [sub_apply, add_apply, PoincareMT.bsq]
  rw [D.qh5 hD hf adR,
    D.qh6 (hf x)]
  have hsym := (hD.2.2.2.1 x v (D.gradient f x) (D.gradient f x) v).2.2.2
  have heq := adR x v (D.gradient f x)
  rw [g.symm x v, D.aha] at heq
  linarith only [heq, hsym]
end PoincareMT.aO
namespace PoincareMT.akq
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qj M] [Qm M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Ql M]
theorem zd5
    (S : akq 3 M) (hD : S.connection.adt)
    (x : M) (v : Qb (𝓡 3) x) :
    mvfderiv (𝓡 3) S.connection.aF x v =
      2 * S.connection.e4 x (S.connection.gradient S.potential x) v :=
  S.connection.qh5 hD
    S.b2G S.bMT x v
theorem qh7
    (S : akq 3 M) (hD : S.connection.adt) :
    ∃ C : ℝ, ∀ x, S.connection.aF x +
      S.metric.inner x (S.connection.gradient S.potential x)
        (S.connection.gradient S.potential x) - S.potential x = C := by
  simpa using S.connection.zd4 hD
    S.b2G S.bMT
end PoincareMT.akq
end
end
section
noncomputable section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.bY.Splitting
variable {N C : Type*} [Qc N] [Qc C]
  [Qd (Qa ℝ (Fin 2)) N] [Qe (𝓡 2) ∞ N]
  [Qd (Qa ℝ (Fin 3)) C] [Qe (𝓡 3) ∞ C]
theorem qjx
    {r : C → ℝ} (hr : Qg (𝓡 3) 𝓘(ℝ, ℝ) ∞ r)
    (e : (N × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ C)
    (jU : ∀ x, (e.symm x).2 = r x)
    (z : N × ℝ) (a : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) :
    mvfderiv (𝓡 3) r (e z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z a) = a.2 := by
  have hcomp : r ∘ e = (Prod.snd : N × ℝ → ℝ) := by
    funext y
    exact (jU (e y)).symm.trans (congrArg Prod.snd (e.symm_apply_apply y))
  have hd := mfderiv_comp z (hr.mdifferentiable (by simp) _)
    (e.contMDiff.mdifferentiable (by simp) z)
  rw [hcomp, mfderiv_snd] at hd
  exact congrArg (fun L => L a) hd.symm
theorem brv.j3D
    (s : N ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
    (h : RiemannianMetric 2 N)
    (hs : ∀ x (a b : Qb (𝓡 2) x),
      h.inner x a b = 2 * (Poincare.Geometry.Riemannian.akh.ady 2).inner
        (s x) (mfderiv (𝓡 2) (𝓡 2) s x a) (mfderiv (𝓡 2) (𝓡 2) s x b))
    (t : ℝ) (ht : t < 0) (x : N) (a b : Qb (𝓡 2) x) :
    (brv.metric s t).inner x a b = (-t) * h.inner x a b := by
  change brv.scale t *
    (Poincare.Geometry.Riemannian.akh.ady 2).inner (s x)
      (mfderiv (𝓡 2) (𝓡 2) s x a) (mfderiv (𝓡 2) (𝓡 2) s x b) = _
  rw [brv.scale, if_pos ht, hs]
  ring
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem zhO
    (F : ℝ → RiemannianMetric 3 M) (g : RiemannianMetric 3 C)
    (h : RiemannianMetric 2 N)
    {r : C → ℝ} (hr : Qg (𝓡 3) 𝓘(ℝ, ℝ) ∞ r)
    (e : (N × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ C)
    (jU : ∀ x, (e.symm x).2 = r x)
    (projection : C → M) (hp : Qg (𝓡 3) (𝓡 3) ∞ projection)
    (z5 : ∀ (z : N × ℝ)
      (a b : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
      g.inner (e z) (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z a)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z b) =
          h.inner z.1 a.1 b.1 + a.2 * b.2)
    (jg : ∀ t, t < 0 → ∀ (x : C) (a b : Qb (𝓡 3) x),
      (F t).inner (projection x) (mfderiv (𝓡 3) (𝓡 3) projection x a)
        (mfderiv (𝓡 3) (𝓡 3) projection x b) = (-t) * (g.inner x a b -
        mvfderiv (𝓡 3) r x a * mvfderiv (𝓡 3) r x b) +
          mvfderiv (𝓡 3) r x a * mvfderiv (𝓡 3) r x b)
    (t : ℝ) (ht : t < 0) (z : N × ℝ)
    (a b : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) :
    (F t).inner ((projection ∘ e) z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (projection ∘ e) z a)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (projection ∘ e) z b) =
        (-t) * h.inner z.1 a.1 b.1 + a.2 * b.2 := by
  rw [mfderiv_comp z (hp.mdifferentiable (by simp) _)
    (e.contMDiff.mdifferentiable (by simp) z)]
  change (F t).inner (projection (e z))
    (mfderiv (𝓡 3) (𝓡 3) projection (e z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z a))
    (mfderiv (𝓡 3) (𝓡 3) projection (e z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z b)) = _
  rw [jg t ht, z5,
    qjx hr e jU z a,
    qjx hr e jU z b]
  ring
end PoincareMT.bY.Splitting
end
end
section
noncomputable section
open Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.bY.Splitting
variable {M N : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qj M] [Qm M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Ql M]
  [Qc N] [Qd (Qa ℝ (Fin 2)) N]
  [Qe (𝓡 2) ∞ N]
  {S : akq 3 M}
def zhV
    (G : apL S) (g : RiemannianMetric 2 N)
    (q : aZ → N) (hq : Qg (𝓡 2) (𝓡 2) ∞ q)
    (hsurj : Function.Surjective q)
    (hpair : ∀ x y, q x = q y ↔ y = x ∨ y = -x)
    (d7 : ∀ x (v w : Qb (𝓡 2) x),
      g.inner (q x) (mfderiv (𝓡 2) (𝓡 2) q x v)
        (mfderiv (𝓡 2) (𝓡 2) q x w) = 2 * (ady 2).inner x v w)
    (e : (N × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ M)
    (an1 : ∀ t : ℝ, t < 0 → ∀ (z : N × ℝ)
      (v w : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
      (G.flow.metric t).inner (e z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
          (-t) * g.inner z.1 v.1 w.1 + v.2 * w.2) :
    a3l G := by
  let B := ULift.{u} aZ
  let : Qd (Qa ℝ (Fin 2)) B :=
    Poincare.Manifold.aMS (Qa ℝ (Fin 2)) aZ
  let : Qe (𝓡 2) ∞ B := Poincare.Manifold.aTa (𝓡 2) aZ
  let s : B ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ :=
    Poincare.Manifold.bdh (𝓡 2) aZ
  let neg : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ :=
    av0 (LinearIsometryEquiv.neg ℝ)
  have hneg (x : aZ) : neg x = -x := Subtype.ext rfl
  let σ : B ≃ₘ⟮𝓡 2, 𝓡 2⟯ B := (s.trans neg).trans s.symm
  have hσ (x : B) : s (σ x) = -(s x) := by
    change s (s.symm (neg (s x))) = _
    rw [s.apply_symm_apply, hneg]
  have hσσ : Function.Involutive σ := by
    intro x
    apply s.injective
    change s (σ (σ x)) = s x
    rw [hσ, hσ, neg_neg]
  have zik (x : B) : σ x ≠ x := by
    intro heq
    have he := congrArg s heq
    rw [hσ] at he
    have hz : (s x).val = 0 := by
      ext i
      have hi := congrArg (fun z : aZ => z.val i) he
      change -(s x).val i = (s x).val i at hi
      change (s x).val i = 0
      linarith
    have hn := (s x).property
    simp only [Metric.mem_sphere, dist_zero_right, hz, norm_zero] at hn
    norm_num at hn
  let T := σ.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  have hTT : Function.Involutive T := by
    intro z
    exact Prod.ext (hσσ z.1) rfl
  have zil (z : B × ℝ) : T z ≠ z := by
    intro heq
    exact zik z.1 (congrArg Prod.fst heq)
  let r : B → N := q ∘ s
  have hr : Qg (𝓡 2) (𝓡 2) ∞ r := hq.comp s.contMDiff
  let f : B × ℝ → N × ℝ := Prod.map r id
  have hf : Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ f :=
    hr.prodMap contMDiff_id
  let j : B × ℝ → M := e ∘ f
  have hj : Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j := e.contMDiff.comp hf
  have ma9 : Function.Surjective j :=
    e.surjective.comp ((hsurj.comp s.surjective).prodMap Function.surjective_id)
  have zim (z w : B × ℝ) : j z = j w ↔ w = z ∨ w = T z := by
    change e (r z.1, z.2) = e (r w.1, w.2) ↔ _
    have hcancel : e (r z.1, z.2) = e (r w.1, w.2) ↔
        (r z.1, z.2) = (r w.1, w.2) :=
      ⟨fun he => e.injective he, fun he => congrArg e he⟩
    rw [hcancel, Prod.mk.injEq]
    constructor
    · rintro ⟨he, hz⟩
      rcases (hpair (s z.1) (s w.1)).mp he with hs | hs
      · exact Or.inl (Prod.ext (s.injective hs) hz.symm)
      · right
        exact Prod.ext (s.injective (hs.trans (hσ z.1).symm)) hz.symm
    · rintro (rfl | rfl)
      · exact ⟨rfl, rfl⟩
      · exact ⟨(hpair (s z.1) (s (σ z.1))).mpr (Or.inr (hσ z.1)), rfl⟩
  let : Qd (Qa ℝ (Fin 3)) (B × ℝ) :=
    RiemannianMetric.aAN (n := 2) (M := B)
  let : Qe (𝓡 3) ∞ (B × ℝ) :=
    RiemannianMetric.aKB (n := 2) (M := B)
  let a := RiemannianMetric.bN9 (n := 2) (M := B)
  let τ : (B × ℝ) ≃ₘ⟮𝓡 3, 𝓡 3⟯ (B × ℝ) := (a.symm.trans T).trans a
  have hτ (z : B × ℝ) : τ z = a (T (a.symm z)) := rfl
  have hττ : Function.Involutive τ := by
    intro z
    rw [hτ, hτ, a.symm_apply_apply, hTT, a.apply_symm_apply]
  have zio (z : B × ℝ) : τ z ≠ z := by
    intro heq
    have he := congrArg a.symm heq
    rw [hτ, a.symm_apply_apply] at he
    exact zil (a.symm z) he
  let projection : B × ℝ → M := j ∘ a.symm
  have aAx : Qg (𝓡 3) (𝓡 3) ∞ projection :=
    hj.comp a.symm.contMDiff
  have ziq (z w : B × ℝ) : projection z = projection w ↔ w = z ∨ w = τ z := by
    change j (a.symm z) = j (a.symm w) ↔ _
    rw [zim]
    constructor
    · rintro (he | he)
      · exact Or.inl (a.symm.injective he)
      · right
        apply a.symm.injective
        change a.symm w = a.symm (τ z)
        rw [hτ, a.symm_apply_apply]
        exact he
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · right
        rw [hτ, a.symm_apply_apply]
  have hcomp : projection ∘ a = j := by
    funext z
    change j (a.symm (a z)) = j z
    rw [a.symm_apply_apply]
  apply mmx G s
    (brv.metric s) (brv.connection s)
    (fun t _ => brv.round s t) (brv.inner s)
    a τ hττ zio projection aAx (ma9.comp a.symm.surjective) ziq
  intro t ht z v w
  change EuclideanSpace ℝ (Fin 2) × ℝ at v w
  rw [hcomp]
  change (G.flow.metric t).inner ((e ∘ f) z)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (e ∘ f) z v)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (e ∘ f) z w) = _
  rw [mfderiv_comp z (e.contMDiff.mdifferentiable (by simp) _)
    (hf.mdifferentiable (by simp) z)]
  change (G.flow.metric t).inner (e (f z))
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (f z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) f z v))
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (f z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) f z w)) = _
  rw [an1 t ht]
  change (-t) * g.inner (q (s z.1))
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Prod.map r id) z v).1
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Prod.map r id) z w).1 +
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Prod.map r id) z v).2 *
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Prod.map r id) z w).2 = _
  rw [mfderiv_prodMap (hr.mdifferentiable (by simp) z.1) mdifferentiableAt_id, mfderiv_id]
  change (-t) * g.inner (q (s z.1))
    (mfderiv (𝓡 2) (𝓡 2) (q ∘ s) z.1 v.1)
    (mfderiv (𝓡 2) (𝓡 2) (q ∘ s) z.1 w.1) + v.2 * w.2 = _
  rw [mfderiv_comp z.1 (hq.mdifferentiable (by simp) _)
    (s.contMDiff.mdifferentiable (by simp) _)]
  change (-t) * g.inner (q (s z.1))
    (mfderiv (𝓡 2) (𝓡 2) q (s z.1) (mfderiv (𝓡 2) (𝓡 2) s z.1 v.1))
    (mfderiv (𝓡 2) (𝓡 2) q (s z.1) (mfderiv (𝓡 2) (𝓡 2) s z.1 w.1)) +
      v.2 * w.2 = _
  erw [d7, buU]
  have hd := mfderiv_comp z.1
    ((contMDiff_coe_sphere (m := ∞) (n := 2)).mdifferentiable (by simp) _)
    (s.contMDiff.mdifferentiable (by simp) _)
  change mfderiv (𝓡 2) (𝓡 3) (fun y : B => (s y).1) z.1 = _ at hd
  rw [hd]
  simp only [RiemannianMetric.a8E, ContinuousLinearMap.comp_apply]
  ring
end PoincareMT.bY.Splitting
end
end
section
noncomputable section
open Set TopologicalSpace Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle
namespace PoincareMT.bY.Splitting
open RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin (n + 1))) M]
  [Qe (𝓡 (n + 1)) ∞ M]
  {r : M → ℝ} (hr : Qg (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ r)
  (hreg : ∀ x, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) r x ≠ 0)
  (τ : M ≃ₘ⟮𝓡 (n + 1), 𝓡 (n + 1)⟯ M)
  (hτ : Function.Involutive τ) (ano : ∀ x, r (τ x) = -r x)
local instance : Fact (Module.finrank ℝ (Qa ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
def iF5 :
    letI := ahu hr (⊤ : Opens M) (fun x _ => hreg x) n 0
    aty r ≃ₘ⟮𝓡 n, 𝓡 n⟯ aty r := by
  letI := ahu hr (⊤ : Opens M) (fun x _ => hreg x) n 0
  let s : aty r → aty r := fun x =>
    ⟨⟨τ (aFs r x), mem_univ _⟩, by
      change r (τ (aFs r x)) = 0
      have hx : r (aFs r x) = 0 := x.2
      rw [ano, hx, neg_zero]⟩
  have hss : Function.Involutive s := by
    intro x
    apply Subtype.ext
    exact Subtype.ext (hτ (aFs r x))
  have hs : ContMDiff (𝓡 n) (𝓡 n) ∞ s := by
    intro x
    apply (cxU hr n 0 (⊤ : Opens M)
      (fun x _ => hreg x) s x).mpr
    exact τ.contMDiffAt.comp x (aTb hr (⊤ : Opens M)
      (fun x _ => hreg x) n 0 x)
  exact {
    toFun := s
    invFun := s
    left_inv := hss
    right_inv := hss
    contMDiff_toFun := hs
    contMDiff_invFun := hs }
@[simp] theorem aftF :
    letI := ahu hr (⊤ : Opens M) (fun x _ => hreg x) n 0
    ∀ x, aFs r (iF5 hr hreg τ hτ ano x) =
      τ (aFs r x) := by
  intros
  rfl
theorem zis (hfree : ∀ x, τ x ≠ x) :
    letI := ahu hr (⊤ : Opens M) (fun x _ => hreg x) n 0
    ∀ x, iF5 hr hreg τ hτ ano x ≠ x := by
  letI := ahu hr (⊤ : Opens M) (fun x _ => hreg x) n 0
  intro x hx
  exact hfree (aFs r x) (congrArg (aFs r) hx)
theorem zit (g : RiemannianMetric (n + 1) M)
    (d7 : ∀ (x : M) (u v : TangentSpace (𝓡 (n + 1)) x),
      g.inner (τ x) (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) τ x u)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) τ x v) = g.inner x u v) :
    letI := ahu hr (⊤ : Opens M) (fun x _ => hreg x) n 0
    letI := alx hr (⊤ : Opens M) (fun x _ => hreg x) n 0
    let s := iF5 hr hreg τ hτ ano
    let h := arI hr (⊤ : Opens M) (fun x _ => hreg x) 0 g
    ∀ (x : aty r) (u v : TangentSpace (𝓡 n) x),
      h.inner (s x) (mfderiv (𝓡 n) (𝓡 n) s x u)
        (mfderiv (𝓡 n) (𝓡 n) s x v) = h.inner x u v := by
  letI := ahu hr (⊤ : Opens M) (fun x _ => hreg x) n 0
  letI := alx hr (⊤ : Opens M) (fun x _ => hreg x) n 0
  let s := iF5 hr hreg τ hτ ano
  let incl := aFs r
  have hi : ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ incl :=
    aTb hr (⊤ : Opens M) (fun x _ => hreg x) n 0
  dsimp only
  intro x u v
  have hd : (mfderiv (𝓡 n) (𝓡 (n + 1)) incl (s x)).comp
        (mfderiv (𝓡 n) (𝓡 n) s x) =
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) τ (incl x)).comp
        (mfderiv (𝓡 n) (𝓡 (n + 1)) incl x) := by
    rw [← mfderiv_comp x (hi.mdifferentiable (by simp) _)
        (s.contMDiff.mdifferentiable (by simp) x),
      ← mfderiv_comp x (τ.contMDiff.mdifferentiable (by simp) _)
        (hi.mdifferentiable (by simp) x)]
    rfl
  change g.inner (τ (incl x))
    (mfderiv (𝓡 n) (𝓡 (n + 1)) incl (s x) (mfderiv (𝓡 n) (𝓡 n) s x u))
    (mfderiv (𝓡 n) (𝓡 (n + 1)) incl (s x) (mfderiv (𝓡 n) (𝓡 n) s x v)) = _
  rw [← ContinuousLinearMap.comp_apply, hd, ← ContinuousLinearMap.comp_apply, hd]
  exact d7 (incl x) (mfderiv (𝓡 n) (𝓡 (n + 1)) incl x u)
    (mfderiv (𝓡 n) (𝓡 (n + 1)) incl x v)
end PoincareMT.bY.Splitting
end
end
section
open Set MeasureTheory
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.aO.Dirichlet
variable {M : Type*} [Qc M] [Qj M] [Qm M]
  [T3Space M] [Ja M] [CompactSpace M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
theorem zkN (D : aO g)
    (i : a5g D univ) (hi : eigenvalue D univ i = 0) :
    ∃ c : ℝ, (aWc D univ (by norm_num) isOpen_univ
      (by simpa using isCompact_univ) i : M → ℝ) =ᵐ[g.e6.restrict univ]
        fun _ => c := by
  obtain ⟨U, hUs, bKY, hUeq⟩ := nST D
    (by norm_num) isOpen_univ
    (eKl D univ (by norm_num) isOpen_univ
      (by simpa using isCompact_univ) i) (eigenvalue D univ i)
    (n8X D univ (by norm_num) isOpen_univ
      (by simpa using isCompact_univ) i)
  obtain ⟨c, hc⟩ := D.zkO
    (contMDiffOn_univ.mp hUs) (fun x => by simpa [hi] using hUeq x (mem_univ x))
  refine ⟨c, ?_⟩
  have hdom := toDomainL2_ae
    (eKl D univ (by norm_num) isOpen_univ
      (by simpa using isCompact_univ) i)
  rw [toDomainL2_energyEigenfunction] at hdom
  filter_upwards [hdom, bKY] with x hx hy
  exact hx.trans (hy.symm.trans (hc x))
theorem nUN (D : aO g)
    (F : Lp ℝ 2 (g.e6.restrict univ))
    (hF : (∫ x, F x ∂g.e6) = 0)
    (i : a5g D univ) (hi : eigenvalue D univ i = 0) :
    (aWc D univ (by norm_num) isOpen_univ
      (by simpa using isCompact_univ)).repr F i = 0 := by
  obtain ⟨c, hc⟩ := zkN D i hi
  rw [HilbertBasis.repr_apply_apply, L2.inner_def]
  have heq : (∫ x, ⟪aWc D univ (by norm_num) isOpen_univ
      (by simpa using isCompact_univ) i x, F x⟫_ℝ ∂g.e6.restrict univ) =
      ∫ x, c * F x ∂g.e6 := by
    rw [setIntegral_univ]
    apply integral_congr_ae
    have hc' : (aWc D univ (by norm_num) isOpen_univ
        (by simpa using isCompact_univ) i : M → ℝ) =ᵐ[g.e6] fun _ => c := by
      simpa only [Measure.restrict_univ] using hc
    filter_upwards [hc'] with x hx
    simp [hx, mul_comm]
  rw [heq, integral_const_mul, hF, mul_zero]
omit [Ja M] in
theorem sOp (D : aO g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : a5g D univ, |(eigenvalue D univ i)⁻¹| ≤ C := by
  have hfinite := tmT D univ (by norm_num) isOpen_univ
    (by simpa using isCompact_univ) 1
  obtain ⟨C, hC⟩ := (hfinite.image (fun i => |(eigenvalue D univ i)⁻¹|)).bddAbove
  refine ⟨max C 1, le_trans zero_le_one (le_max_right _ _), fun i => ?_⟩
  by_cases hi : eigenvalue D univ i ≤ 1
  · exact (hC (mem_image_of_mem _ hi)).trans (le_max_left _ _)
  · have hp : 1 ≤ eigenvalue D univ i := (lt_of_not_ge hi).le
    rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hp))]
    exact (inv_le_one_of_one_le₀ hp).trans (le_max_right _ _)
end PoincareMT.aO.Dirichlet
end
section
set_option backward.isDefEq.respectTransparency true
open Set MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT.bY
variable {M : Type*} [Qc M] [Qj M] [Qm M]
  [T3Space M] [CompactSpace M] [Qd (Qa ℝ (Fin 2)) M]
  [Qe (𝓡 2) ∞ M] {J : Set ℝ}
theorem mni
    (F : bY 2 M J) {t : ℝ} (ht : t ∈ interior J)
    {u : ℝ → M → ℝ} {v : M → ℝ}
    (hu : ∀ s ∈ interior J, ∀ y : M,
      Qk (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => u p.1 p.2) (s, y))
    (hv : ∀ x, Qn (fun s => u s x) (v x) t) :
    Qn (fun s => ∫ x, u s x ∂(F.metric s).e6)
      (∫ x, v x - (F.connection t).aF x * u t x
        ∂(F.metric t).e6) t := by
  simpa only [(hv _).deriv] using F.zkH ht hu
end PoincareMT.bY
end
section
open scoped Manifold ContDiff Bundle
open Bundle
universe u
namespace PoincareMT.aO
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [Ja M] {g : RiemannianMetric 2 M}
theorem qj4 (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (hf : Qg (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qb (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w) :
    ∃ A : ℝ, ∀ x, D.aF x * Real.exp (-f x) = A := by
  have hfs := D.dGu hf adR
  have hcont : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun x => D.aF x * Real.exp (-f x)) :=
    D.atH.mul (Real.contDiff_exp.contMDiff.comp hfs.neg)
  exact Poincare.Manifold.gky
    (fun x => (hcont x).mdifferentiableAt (by simp))
    (D.zk8 hf adR)
theorem j4g (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (hf : Qg (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qb (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w) :
    ∃ C : ℝ, ∀ x, D.aF x +
      g.inner x (D.gradient f x) (D.gradient f x) - 2 * lambda * f x = C := by
  have hfs := D.dGu hf adR
  have hnorm : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun x => g.inner x (D.gradient f x) (D.gradient f x)) := by
    intro x
    have oR := D.aH7 (hfs x)
    simpa using (contMDiffAt_totalSpace.mp
      (((g.contMDiff x).clm_bundle_apply oR).clm_bundle_apply oR)).2
  have hcont : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun x => D.aF x +
        g.inner x (D.gradient f x) (D.gradient f x) - 2 * lambda * f x) :=
    (D.atH.add hnorm).sub (contMDiff_const.mul hfs)
  exact Poincare.Manifold.gky
    (fun x => (hcont x).mdifferentiableAt (by simp))
    (D.zk7 hf adR)
theorem zjL (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (hf : Qg (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qb (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w) :
    ∃ A C : ℝ, (∀ x, D.aF x * Real.exp (-f x) = A) ∧
      (∀ x, D.aF x +
        g.inner x (D.gradient f x) (D.gradient f x) - 2 * lambda * f x = C) := by
  obtain ⟨A, hA⟩ := D.qj4 hf adR
  obtain ⟨C, hC⟩ := D.j4g hf adR
  exact ⟨A, C, hA, hC⟩
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [CompactSpace M] {g : RiemannianMetric 2 M}
theorem j38 (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (hf : Qg (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qb (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    (aeV : aC7 g D) (x : M) :
    D.aF x = 2 * lambda := by
  have hfs := D.dGu hf adR
  obtain ⟨R, _, hR⟩ := (bXu D).mp aeV
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMinOn ⟨x, mem_univ x⟩ hfs.continuous.continuousOn
  obtain ⟨q, _, hq⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩ hfs.continuous.continuousOn
  have hlo := D.qj2 hfs adR
    (hp.isLocalMin (Filter.univ_mem))
  have hhi := D.qj3 hfs adR
    (hq.isLocalMax (Filter.univ_mem))
  rw [hR p] at hlo
  rw [hR q] at hhi
  rw [hR x]
  exact le_antisymm hlo hhi
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
noncomputable section
open Set Metric Filter
open scoped ContDiff Manifold Topology InnerProductSpace
namespace PoincareMT.bY.Splitting.MaximumPrinciple
open Barrier gAO
variable {n : ℕ} {M : Type*} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem vMm
    {D : Set M} (hD : Qq D) (α : M)
    (lC : D ⊆ (chartAt (Qa ℝ (Fin n)) α).source)
    {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (conn : ∀ t, aO (g t))
    (lyj : RiemannianMetric.ahF g J) (lyk : UniqueDiffOn ℝ J)
    {a b : ℝ} (hab : a < b) (hJ : Icc a b ⊆ J)
    {gamma : ℝ → Qa ℝ (Fin n)} (hg : ContDiff ℝ ∞ gamma)
    (abf : ∀ t ∈ Icc a b, ∃ x ∈ interior D, extChartAt (𝓡 n) α x = gamma t)
    {v : M → ℝ → ℝ}
    (hv : Qh (fun z : M × ℝ => v z.1 z.2) (D ×ˢ Icc a b))
    (hvs : dCJ conn (interior D) (Ioo a b) v)
    (oC : ∀ x ∈ D, 0 ≤ v x a)
    (ahi : ∀ x ∈ D, x ∉ interior D → ∀ t ∈ Icc a b, 0 ≤ v x t)
    {p q : M} (hp : p ∈ interior D) (hq : q ∈ D)
    (hstart : extChartAt (𝓡 n) α p = gamma a) (j6 : extChartAt (𝓡 n) α q = gamma b)
    (hpos : 0 < v p a) : 0 < v q b := by
  have hvc : Qh (fun x => v x a) D :=
    hv.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => ⟨hx, le_rfl, hab.le⟩)
  obtain ⟨ε, r, hε, hr, aqD⟩ := vMn (I := 𝓡 n) α lC hvc hp hpos
  obtain ⟨s, hs, aSe⟩ := vMo (I := 𝓡 n) hD α lC hg.continuous abf
  let rho := min r s
  have jD : 0 < rho := lt_min hr hs
  have hsource : D ⊆ (extChartAt (𝓡 n) α).source := by
    simpa only [extChartAt_source] using lC
  let K := Icc a b ×ˢ (extChartAt (𝓡 n) α '' D)
  have hK : Qq K := isCompact_Icc.prod
    (hD.image_of_continuousOn ((continuousOn_extChartAt α).mono hsource))
  have hKU : K ⊆ J ×ˢ (extChartAt (𝓡 n) α).target := by
    rintro ⟨t, y⟩ ⟨ht, x, hx, rfl⟩
    exact ⟨hJ ht, (extChartAt (𝓡 n) α).map_source (hsource hx)⟩
  obtain ⟨lam, Lam, H₀, aq3, cPU, hH₀, hQ, hH⟩ :=
    vMj (g := g) (K := K) (gamma := gamma)
      lyj lyk α hK hKU hg
  apply vL9 hD α lC conn hab jD aq3 cPU hH₀ hε hg
    hv hvs _ oC _ ahi _ hq j6
  · intro x hx t ht _
    have hz : (t, extChartAt (𝓡 n) α x) ∈ K :=
      ⟨⟨ht.1.le, ht.2.le⟩, mem_image_of_mem _ (interior_subset hx)⟩
    have hrad := hQ (t, extChartAt (𝓡 n) α x) hz (extChartAt (𝓡 n) α x - gamma t)
    have hrest := hH (t, extChartAt (𝓡 n) α x) hz
    exact ⟨hrad.1, hrad.2, hrest⟩
  · intro x hx hdist
    apply aqD x hx
    rw [hstart]
    exact hdist.trans_le (min_le_left _ _)
  · intro x hx hn t ht
    exact (min_le_right _ _).trans (aSe x hx hn t ht)
theorem o27
    {U : Set M} (hU : IsOpen U) (hconn : IsConnected U)
    {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (conn : ∀ t, aO (g t))
    (lyj : RiemannianMetric.ahF g J) (lyk : UniqueDiffOn ℝ J)
    {a b : ℝ} (hab : a < b) (hJ : Icc a b ⊆ J)
    {v : M → ℝ → ℝ}
    (hv : Qh (fun z : M × ℝ => v z.1 z.2) (U ×ˢ Icc a b))
    (hvs : dCJ conn U (Ioo a b) v)
    (hnonneg : ∀ x ∈ U, ∀ t ∈ Icc a b, 0 ≤ v x t)
    {p q : M} (hp : p ∈ U) (hq : q ∈ U) (hpos : 0 < v p a) :
    0 < v q b := by
  obtain ⟨γ, _, _, ⟨S⟩⟩ := vMp (I := 𝓡 n) hU hconn hp hq
  have a85 : ∀ k : ℕ, k ≤ S.count →
      0 < v (γ (S.cut k)) (c1A a b S.count k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa only [S.vMq, Path.source, vMr] using hpos
    | succ k ih =>
      intro hk
      let i : Fin S.count := ⟨k, by omega⟩
      let B := S.ball i
      let l := c1A a b S.count k
      let r := c1A a b S.count (k + 1)
      have hl : l ∈ Icc a b := o28 hab S.count_pos (by omega)
      have hr : r ∈ Icc a b := o28 hab S.count_pos hk
      have hclosed : Icc l r ⊆ Icc a b :=
        fun _ ht => ⟨hl.1.trans ht.1, ht.2.trans hr.2⟩
      have hopen : Ioo l r ⊆ Ioo a b :=
        fun _ ht => ⟨hl.1.trans_lt ht.1, ht.2.trans_le hr.2⟩
      obtain ⟨c, hlt, hc, _, hstart, j6, abf⟩ := S.vMs hab i
      have hBU : interior B.domain ⊆ U := interior_subset.trans B.aIH
      have hleft : γ (S.cut k) ∈ interior B.domain :=
        B.lyl (S.left_mem i)
      have hright : γ (S.cut (k + 1)) ∈ B.domain :=
        interior_subset (B.lyl (S.right_mem i))
      apply vMm B.vMt B.center B.vMu
        conn lyj lyk hlt (hclosed.trans hJ) hc abf
        (hv.mono (Set.prod_mono B.aIH hclosed))
        (fun x hx t ht => hvs x (hBU hx) t (hopen ht))
        (fun x hx => hnonneg x (B.aIH hx) l hl)
        (fun x hx _ t ht => hnonneg x (B.aIH hx) t (hclosed ht))
        hleft hright hstart.symm j6.symm (ih (by omega))
  simpa only [S.aId, Path.target, vMv a b S.count_pos] using
    a85 S.count le_rfl
theorem vMw
    {U : Set M} (hU : IsOpen U) (hconn : IsConnected U)
    {g : ℝ → RiemannianMetric n M} (conn : ∀ t, aO (g t))
    {a b : ℝ} (hab : a < b)
    (hg : RiemannianMetric.ahF g (Icc a b))
    {v : M → ℝ → ℝ}
    (hv : Qh (fun z : M × ℝ => v z.1 z.2) (U ×ˢ Icc a b))
    (hvs : dCJ conn U (Ioo a b) v)
    (hnonneg : ∀ x ∈ U, ∀ t ∈ Icc a b, 0 ≤ v x t)
    {p q : M} (hp : p ∈ U) (hq : q ∈ U) (hpos : 0 < v p a) :
    0 < v q b :=
  o27 hU hconn conn hg (uniqueDiffOn_Icc hab) hab Subset.rfl
    hv hvs hnonneg hp hq hpos
theorem vMx
    {U : Set M} (hU : IsOpen U) (hconn : IsConnected U)
    {g : ℝ → RiemannianMetric n M} (conn : ∀ t, aO (g t))
    {a b : ℝ} (hab : a < b)
    (hg : RiemannianMetric.ahF g (Icc a b))
    {v : M → ℝ → ℝ}
    (hv : Qh (fun z : M × ℝ => v z.1 z.2) (U ×ˢ Icc a b))
    (hvs : dCJ conn U (Ioo a b) v)
    (hnonneg : ∀ x ∈ U, ∀ t ∈ Icc a b, 0 ≤ v x t)
    {q : M} (hq : q ∈ U) (hzero : v q b = 0)
    {t : ℝ} (ht : t ∈ Ico a b) {p : M} (hp : p ∈ U) : v p t = 0 := by
  apply le_antisymm _ (hnonneg p hp t ⟨ht.1, ht.2.le⟩)
  by_contra hn
  have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc ht.1 le_rfl
  have hpos := o27 hU hconn conn hg (uniqueDiffOn_Icc hab) ht.2 hsub
    (hv.mono (prod_mono_right hsub))
    (fun x hx s hs => hvs x hx s ⟨ht.1.trans_lt hs.1, hs.2⟩)
    (fun x hx s hs => hnonneg x hx s (hsub hs)) hp hq (lt_of_not_ge hn)
  exact (ne_of_gt hpos) hzero
theorem lyn
    {U : Set M} (hU : IsOpen U) (hconn : IsConnected U)
    {g : ℝ → RiemannianMetric n M} (conn : ∀ t, aO (g t))
    {a b : ℝ} (hab : a < b)
    (hg : RiemannianMetric.ahF g (Icc a b))
    {v : M → ℝ → ℝ}
    (hv : Qh (fun z : M × ℝ => v z.1 z.2) (U ×ˢ Icc a b))
    (hvs : dCJ conn U (Ioo a b) v)
    (hnonneg : ∀ x ∈ U, ∀ t ∈ Icc a b, 0 ≤ v x t)
    {q : M} (hq : q ∈ U) (hzero : v q b = 0)
    {t : ℝ} (ht : t ∈ Icc a b) {p : M} (hp : p ∈ U) : v p t = 0 := by
  have aeP : ∀ s ∈ Ico a b, v p s ≤ 0 := by
    intro s hs
    exact (vMx hU hconn conn hab hg hv hvs hnonneg hq hzero hs hp).le
  have hc : Qh (v p) (Icc a b) :=
    hv.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs => ⟨hp, hs⟩)
  have hclosed := le_on_closure aeP
    (show ContinuousOn (v p) (closure (Ico a b)) by simpa [closure_Ico hab.ne] using hc)
    (show ContinuousOn (fun _ : ℝ => (0 : ℝ)) (closure (Ico a b)) from continuousOn_const)
  exact le_antisymm (hclosed (by simpa [closure_Ico hab.ne] using ht)) (hnonneg p hp t ht)
theorem vMy
    {U : Set M} (hU : IsOpen U) (hconn : IsConnected U)
    {g : ℝ → RiemannianMetric n M} (conn : ∀ t, aO (g t))
    {a b : ℝ} (hg : RiemannianMetric.ahF g (Icc a b))
    {v : M → ℝ → ℝ}
    (hv : Qh (fun z : M × ℝ => v z.1 z.2) (U ×ˢ Icc a b))
    (hvs : dCJ conn U (Ioo a b) v)
    (hnonneg : ∀ x ∈ U, ∀ t ∈ Icc a b, 0 ≤ v x t)
    {t : ℝ} (ht : t ∈ Ioc a b) {p q : M} (hp : p ∈ U) (hq : q ∈ U) :
    v p t = 0 ↔ v q t = 0 := by
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hg' : RiemannianMetric.ahF g (Icc a t) :=
    hg.mono (prod_mono_left hsub)
  have hv' := hv.mono (prod_mono_right hsub)
  have hvs' : dCJ conn U (Ioo a t) v :=
    fun x hx s hs => hvs x hx s ⟨hs.1, hs.2.trans_le ht.2⟩
  have hn' : ∀ x ∈ U, ∀ s ∈ Icc a t, 0 ≤ v x s :=
    fun x hx s hs => hnonneg x hx s (hsub hs)
  constructor
  · intro hz
    exact lyn hU hconn conn ht.1 hg' hv' hvs' hn' hp hz
      ⟨ht.1.le, le_rfl⟩ hq
  · intro hz
    exact lyn hU hconn conn ht.1 hg' hv' hvs' hn' hq hz
      ⟨ht.1.le, le_rfl⟩ hp
end PoincareMT.bY.Splitting.MaximumPrinciple
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
noncomputable def l6y {F : kW.{u}}
    (L : bIG F) (T : ℝ) (hT : T ∈ F.lG)
    (hpost : Nonempty (F.slice T).carrier) :
    letI := hpost
    a8b (F.slice (F.event T hT).kQ) (F.slice T) := by
  let := hpost
  exact (Classical.choice (L.fZt T hT)).conclusion
theorem pUD (G54 : dBp.{u})
    {F : kW.{u}} (L : bIG F)
    (hzero : cvj (F.slice 0))
    (T : ℝ) (hT : T ∈ F.vO) : cvj (F.slice T) := by
  apply pUI F hzero _ T hT
  intro s hs hpost hpre
  apply pUA (l6y L s hs hpost)
  intro i hi x
  let E := Classical.choice (G54.effects (l6y L s hs hpost))
  let := hpre (E.fZu i hi x)
  exact (E.l6l i hi x).jW5
noncomputable def x8s (G54 : dBp.{u})
    (G55 : eOt.{u})
    {F : kW.{u}} (L : bIG F)
    (hzero : cvj (F.slice 0)) : aFb F := by
  let C := l6y L
  let E := fun T hT hpost => Classical.choice (G54.effects (C T hT hpost))
  have parent : ∀ (T : ℝ) (hT : T ∈ F.lG)
      (hpost : Nonempty (F.slice T).carrier), letI := hpost
      ∀ i : Fin (C T hT hpost).a4D,
        ∀ hi : (C T hT hpost).kind i = .awG,
          ∀ x : ((C T hT hpost).piece i).carrier,
            Subsingleton (FundamentalGroup (F.slice (F.event T hT).kQ).carrier
              ((E T hT hpost).fZu i hi x)) := by
    intro T hT hpost i hi x
    let := hpost
    exact pUD G54 L hzero _
      (F.aJc.out F.zero_mem (F.aiI hT)
        ⟨(F.event T hT).ayz, (F.event T hT).ag9.le⟩) _
  exact {
    topology := C
    effects := E
    foq := parent
    children := fun T hT hpost => Classical.choice
      (G55.components G54 (C T hT hpost) (E T hT hpost) rfl (parent T hT hpost)) }
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem x81
    {A : l5.{u}} (C : aAY A)
    (f : aZ → A.carrier) (hf : Qy f)
    (hne : (C.inclusion ⁻¹' range f).Nonempty) :
    range f ⊆ range C.inclusion := by
  let : PathConnectedSpace aZ :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp))
      (0 : Qa ℝ (Fin 3)) zero_le_one)
  obtain ⟨x, hx⟩ := hne
  have hxC : C.inclusion x ∈ connectedComponent (C.inclusion C.basepoint) :=
    C.cRh ▸ (show C.inclusion x ∈ range C.inclusion from ⟨x, rfl⟩)
  rw [C.cRh, connectedComponent_eq hxC]
  exact (isConnected_range hf).subset_connectedComponent hx
theorem x82
    {A : l5.{u}} (C : aAY A)
    (f : aZ → A.carrier) (hf : range f ⊆ range C.inclusion) :
    range (C.inverse ∘ f) = C.inclusion ⁻¹' range f := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p, (jXa C (hf ⟨p, rfl⟩)).symm⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, (congrArg C.inverse hp).trans (C.tA x)⟩
theorem x83
    (P02 : bLV.{u}) (G53 : esr.{u})
    {A : l5.{u}} (C : aAY A)
    [SimplyConnectedSpace C.carrier.carrier]
    (f : aZ → A.carrier)
    (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (hne : (C.inclusion ⁻¹' range f).Nonempty) :
    gJA (C.inclusion ⁻¹' range f) := by
  have hsub := x81 C f hf.contMDiff.continuous hne
  have hinj : Function.Injective (C.inverse ∘ f) := by
    intro x y hxy
    apply hf.isEmbedding.injective
    exact (jXa C (hsub ⟨x, rfl⟩)).symm.trans
      ((congrArg C.inclusion hxy).trans (jXa C (hsub ⟨y, rfl⟩)))
  have hemb := hf.gJz
    (fun x => x8Z C (f x) (hsub ⟨x, rfl⟩)) hinj
  let : CompactSpace C.carrier.carrier := ⟨C.compact⟩
  let : Ql C.carrier.carrier := connectedSpace_iff_univ.mpr C.connected
  let S : dFB (M := C.carrier.carrier) :=
    { sphere := C.inverse ∘ f
      fZy := hemb
      eOE := x8X P02 _ hemb.contMDiff.continuous }
  obtain ⟨G⟩ := G53.separation (M := C.carrier.carrier)
  have h := G.separating S
  change gJA (range (C.inverse ∘ f)) at h
  rwa [x82 C f hsub] at h
theorem x8U
    (P02 : bLV.{u}) (G53 : esr.{u})
    {g₀ : k5} (D : ayb.{u} g₀)
    (T : ℝ) (hT : T ∈ D.flow.lG) [Nonempty (D.flow.slice T).carrier]
    (parent : aAY (D.flow.slice (D.flow.event T hT).kQ))
    [SimplyConnectedSpace parent.carrier.carrier]
    (i : Fin (D.flow.event T hT).w6)
    (hne : (parent.inclusion ⁻¹' ((D.flow.event T hT).aaA.inverse ''
      ((D.flow.event T hT).vP i).b9.lK)).Nonempty) :
    gJA (parent.inclusion ⁻¹' ((D.flow.event T hT).aaA.inverse ''
      ((D.flow.event T hT).vP i).b9.lK)) := by
  let E := D.flow.event T hT
  let N := (E.vP i).b9
  let q : aZ → E.terminal.carrier := fun p => N.cO (p, 0)
  have hi : Function.Injective E.aaA.inverse := by
    intro x y hxy
    exact (E.aaA.z7 (mem_univ x)).symm.trans
      ((congrArg E.aaA.map hxy).trans (E.aaA.z7 (mem_univ y)))
  have hemb : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞
      (E.aaA.inverse ∘ q) :=
    N.gCT.gJz
      (fun x => x8Y E.aaA
        E.aBF_open isOpen_univ (q x) (mem_univ _))
      (hi.comp N.gCT.isEmbedding.injective)
  have hrange : range (E.aaA.inverse ∘ q) =
      E.aaA.inverse '' N.lK := by
    rw [range_comp, N.bkT]
  rw [← hrange] at hne ⊢
  exact x83 P02 G53 parent _ hemb hne
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
namespace PoincareMT.je
theorem xHB {X : Type*} {U : Set X}
    (hne : U.Nonempty) (R R' : X → ℝ) (hbounded : BddAbove (R '' U))
    {nu : ℝ} (lZ : ∀ x ∈ U, |R' x - R x| ≤ nu) :
    |sSup (R' '' U) - sSup (R '' U)| ≤ nu := by
  have lZ6 : BddAbove (R' '' U) := by
    obtain ⟨B, hB⟩ := hbounded
    refine ⟨B + nu, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hdiff := (abs_le.mp (lZ x hx)).2
    have j4 := hB (mem_image_of_mem R hx)
    linarith
  have j4 : sSup (R' '' U) ≤ sSup (R '' U) + nu := by
    apply csSup_le (hne.image R')
    rintro _ ⟨x, hx, rfl⟩
    have hdiff := (abs_le.mp (lZ x hx)).2
    have hold := le_csSup hbounded (mem_image_of_mem R hx)
    linarith
  have jG : sSup (R '' U) ≤ sSup (R' '' U) + nu := by
    apply csSup_le (hne.image R)
    rintro _ ⟨x, hx, rfl⟩
    have hdiff := (abs_le.mp (lZ x hx)).1
    have hnew := le_csSup lZ6 (mem_image_of_mem R' hx)
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩
variable {M X : Type*} [Qc M] [Qc X]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qd (Qa ℝ (Fin 3)) X]
  [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ X]
  [Qj M] [Qm M] [T3Space M]
theorem xyy {g : RiemannianMetric 3 M}
    (N : nJ g) (h : RiemannianMetric 3 X) (D : aO h)
    (f : M → X) {nu : ℝ}
    (lZ : ∀ x ∈ N.carrier, |D.aF (f x) -
      N.connection.aF x| ≤ nu) :
    |aem h D (f '' N.carrier) -
      aem g N.connection N.carrier| ≤ nu := by
  obtain ⟨o, ho⟩ := N.aA1
  have hoc : o ∈ N.carrier := by
    have hclosed : o ∈ N.vQ :=
      interior_subset (N.ar6 ▸ ho)
    exact (N.al8 ▸ hclosed).1
  have hbounded : BddAbove (N.connection.aF '' N.carrier) := by
    simpa only [image_eq_range] using N.ptQ subset_rfl
  have yJ := xHB ⟨o, hoc⟩
    N.connection.aF (D.aF ∘ f) hbounded lZ
  simpa only [aem, ← image_eq_range, image_image, Function.comp_def] using yJ
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
namespace PoincareMT.M13
export PoincareMT.aDq.aXs
  (eVl gKa dFd)
end PoincareMT.M13
end
