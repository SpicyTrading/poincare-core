/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UniformSpace.CompactConvergence
import PoincareCore.Part341
import PoincareCore.Part342
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => Continuous
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => ContMDiffOn
local notation:max "Qf" => TangentBundle
local notation:max "Qg" => IsManifold
local notation:max "Qh" => ContinuousOn
local notation:max "Qi" => DifferentiableAt
local notation:max "Qj" => ContDiff
local notation:max "Qk" => TangentSpace
local notation:max "Ql" => AddCircle
local notation:max "Qm" => NormedAddCommGroup
local notation:max "Qn" => ContMDiff
local notation:max "Qo" => HasDerivAt
local notation:max "Qp" => AbsolutelyContinuousOnInterval
local notation:max "Qq" => MDifferentiableAt
local notation:max "Qr" => HasCompactSupport
local notation:max "Qs" => NormedSpace
local notation:max "Qt" => IsCompact
local notation:max "Qu" => ContDiffOn
local notation:max "Qv" => ContDiffAt
local notation:max "Qw" => MeasurableSpace
local notation:max "Qx" => IntervalIntegrable
local notation:max "Qy" => CompleteSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
open Set Function TopologicalSpace MeasureTheory
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Topology Bundle
universe u
theorem PoincareMT.sv2
    {n k : ℕ} (hdim : n = 2+k) (M : Type*)
    [Qb M] [T3Space M] [Qw M] [BorelSpace M]
    [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    (δ H η : ℝ) :
    PoincareMT.dxd n 2 k hdim M δ H η (8*Real.pi+2) := by
  intro g D _ _ f h hf _ U _ _ _ _ _ F hF hreg c
  let : Fact (Module.finrank ℝ (Qa ℝ (Fin n)) = 2+k) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact hdim⟩
  let := ajb (m := 2) hF U hreg c
  let := akU (m := 2) hF U hreg c
  let L := afj F U c
  let incl := abe F U c
  let gL : PoincareMT.RiemannianMetric 2 L :=
    PoincareMT.RiemannianMetric.Induced.aOU g incl
      (aF1 (m := 2) hF U hreg c)
      (bRL (m := 2) hF U hreg c)
  dsimp only
  intro hcompact hconnected _ _ _ K hK b4k cee
  let : CompactSpace L := hcompact
  let : ConnectedSpace L := hconnected
  have hb := gL.abj.nNM hK b4k cee
  have hI : 0 ≤ ∫ x, K x ∂gL.e6 := integral_nonneg b4k
  nlinarith [mul_nonneg Real.pi_pos.le hI]
end
section
open Set MeasureTheory
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
private theorem sva
    {S : Type*} [Qb S]
    [Qd (Qa ℝ (Fin 2)) S] [Qg (𝓡 2) ∞ S]
    {g : PoincareMT.RiemannianMetric 2 S} (D : PoincareMT.aO g)
    (x : S) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ u v : Qk (𝓡 2) x,
      g.inner x u u = 1 → g.inner x v v = 1 → g.inner x u v = 0 →
        -K ≤ D.oH x u v) :
    ∀ u v : Qk (𝓡 2) x, -K ≤ D.oH x u v := by
  let : Bundle.RiemannianBundle (Qk (𝓡 2) : S → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hd : Module.finrank ℝ (Qk (𝓡 2) x) = 2 := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin 2)), finrank_euclideanSpace]
    simp
  let b : OrthonormalBasis (Fin 2) ℝ (Qk (𝓡 2) x) :=
    (g.orthonormalBasis x).reindex (finCongr hd)
  have hb (i j : Fin 2) : g.inner x (b i) (b j) = if i = j then 1 else 0 :=
    b.inner_eq_ite i j
  have hp := hbound (b 0) (b 1) (by simp [hb]) (by simp [hb]) (by simp [hb])
  intro u v
  by_cases hz : g.inner x u u * g.inner x v v - (g.inner x u v)^2 = 0
  · rw [D.gk2 x u v hz]
    linarith
  · rw [D.e8Q x u v hz,
      D.nNS x b]
    linarith
theorem PoincareMT.aO.stQ
    {M : Type*} [TopologicalSpace M] [T3Space M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {g : PoincareMT.RiemannianMetric 3 M} (D : PoincareMT.aO g)
    {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (t : ℝ) (hcompact : IsCompact (f ⁻¹' {t}))
    (hreg : ∀ x, f x = t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0)
    {K : M → ℝ} (hKc : ContinuousOn K (g.ahS hf))
    (hK : ∀ x, f x = t → 0 ≤ K x)
    (hsec : ∀ x, f x = t → ∀ v w : TangentSpace (𝓡 3) x,
      -K x ≤ D.oH x v w)
    {β : ℝ} (hβ : 0 ≤ β)
    (agQ : ∀ x, f x = t → ∀ v : TangentSpace (𝓡 3) x,
      g.inner x (D.gradient f x) v = 0 →
        D.k8 f x v v / Real.sqrt (D.aiZ f x) ≤ β * g.inner x v v)
    (N : ℕ) :
    let U := g.ahS hf
    let hr := g.atu hf
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf U hr 2 t
    letI := alx hf U hr 2 t
    let L := akZ f U t
    let gL := g.arI hf U hr t
    Nat.card (ConnectedComponents L) ≤ N →
    (∫ z, max 0 (gL.abj.aF z)
      ∂g.awL hf U hr t) ≤
      8 * Real.pi * (N : ℝ) + 2 *
        ∫ z, D.bVD f K β (aai f U t z)
          ∂g.awL hf U hr t := by
  classical
  let U := g.ahS hf
  let hr := g.atu hf
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hf U hr 2 t
  let := alx hf U hr 2 t
  let L := akZ f U t
  let gL := g.arI hf U hr t
  let DL := gL.abj
  let incl := aai f U t
  let E := fun z : L => D.bVD f K β (incl z)
  dsimp only
  intro hcount
  have hsub : f ⁻¹' {t} ⊆ (U : Set M) :=
    fun x hx => (g.cx4 hf x).mpr (hreg x hx)
  have hLc : IsCompact (univ : Set L) := by
    apply (bHy f U t).isCompact_iff.mpr
    rw [image_univ, emw, inter_eq_right.mpr hsub]
    exact hcompact
  let : CompactSpace L := isCompact_univ_iff.mp hLc
  have hEc : Continuous E :=
    (D.kG0 hf hKc β).comp_continuous
      (aTb hf U hr 2 t).continuous (fun z => z.1.2)
  have hEn (z : L) : 0 ≤ E z :=
    D.kGV f K hβ (hK (incl z) z.2)
  have hEs (z : L) : ∀ u v : TangentSpace (𝓡 2) z,
      -E z ≤ DL.oH z u v := by
    apply sva DL z (hEn z)
    intro u v hu hv huv
    have aks (w : TangentSpace (𝓡 2) z) :
        g.inner (incl z) (D.gradient f (incl z))
          (mfderiv (𝓡 2) (𝓡 3) incl z w) = 0 := by
      have hk : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (incl z)
          (mfderiv (𝓡 2) (𝓡 3) incl z w) = 0 := by
        change mfderiv (𝓡 2) (𝓡 3) incl z w ∈
          (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (incl z)).ker
        rw [← e8w hf U hr 2 t z]
        exact ⟨w, rfl⟩
      rw [D.aha]
      have hk' := congrArg (fun q => NormedSpace.fromTangentSpace (f (incl z)) q) hk
      convert hk' using 1 <;>
        simp only [mvfderiv, ContinuousLinearMap.coe_comp, Function.comp_apply, map_zero]; rfl
    have hs := D.nNG (m := 1)
      hf U hr t (K (incl z)) β hβ DL z
      (fun a b _ _ _ => hsec (incl z) z.2 a b)
      (fun w => agQ (incl z) z.2 _ (aks w)) u v hu hv huv
    change -(K (incl z) + (max 0 (-D.a3M f (incl z)) +
      (2:ℝ) * β) * β) ≤ DL.oH z u v
    norm_num at hs
    linarith only [hs]
  have hb := DL.suN hEc hEn hEs
  have hc : (Nat.card (ConnectedComponents L) : ℝ) ≤ N := by exact_mod_cast hcount
  have hb' := hb.trans (add_le_add
    (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 8 * Real.pi)) le_rfl)
  exact hb'
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
namespace PoincareMT
theorem oxY
    {X E : Type*} [Qw X] [Qm E] [Qs ℝ E]
    {mu : Measure X} {S K : Set X} [DecidablePred (· ∈ K)]
    (hK : MeasurableSet K) (hKS : K ⊆ S)
    (u0 u1 v0 v1 : X → E) (phi psi : X → ℝ) (delta : E)
    (hu0 : MemLp u0 2 (mu.restrict S)) (hu1 : MemLp u1 2 (mu.restrict K))
    (hv0 : MemLp v0 2 (mu.restrict S)) (hv1 : MemLp v1 2 (mu.restrict K))
    (jw : MemLp phi 2 (mu.restrict S)) (aad : MemLp psi 2 (mu.restrict S))
    (alh : (∫ x in K, phi x • v1 x ∂mu) + (∫ x in K, psi x • u1 x ∂mu) =
      (∫ x in K, phi x • v0 x ∂mu) + (∫ x in K, psi x • u0 x ∂mu) + delta) :
    (∫ x in S, phi x • K.piecewise v1 v0 x ∂mu) +
      (∫ x in S, psi x • K.piecewise u1 u0 x ∂mu) =
      (∫ x in S, phi x • v0 x ∂mu) + (∫ x in S, psi x • u0 x ∂mu) + delta := by
  have hpK := jw.mono_measure (Measure.restrict_mono hKS le_rfl)
  have hqK := aad.mono_measure (Measure.restrict_mono hKS le_rfl)
  have heqv : (fun x => phi x • K.piecewise v1 v0 x) =
      K.piecewise (fun x => phi x • v1 x) (fun x => phi x • v0 x) := by
    funext x
    by_cases hx : x ∈ K <;> simp only [piecewise, hx, if_true, if_false]
  have fFk : (fun x => psi x • K.piecewise u1 u0 x) =
      K.piecewise (fun x => psi x • u1 x) (fun x => psi x • u0 x) := by
    funext x
    by_cases hx : x ∈ K <;> simp only [piecewise, hx, if_true, if_false]
  rw [heqv, fFk,
    gt4 hK hKS (bLJ hv1 hpK)
      (bLJ hv0 jw),
    gt4 hK hKS (bLJ hu1 hqK)
      (bLJ hu0 aad)]
  calc
    _ = ((∫ x in S, phi x • v0 x ∂mu) + (∫ x in S, psi x • u0 x ∂mu)) +
        ((∫ x in K, phi x • v1 x ∂mu) + (∫ x in K, psi x • u1 x ∂mu)) -
        ((∫ x in K, phi x • v0 x ∂mu) + (∫ x in K, psi x • u0 x ∂mu)) := by abel
    _ = _ := by rw [alh]; abel
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {E : Type*} [Qm E] [Qs ℝ E]
  {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem uvf
    (F : bY n M (Icc a b)) (r : ℝ) {t : ℝ} (ht : t ∈ Ioo a b)
    {dQ : ℝ × E → M} {O : Set (ℝ × E)} (hO : IsOpen O)
    (aaV : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓡 n) ∞ dQ O)
    {h : aW → E} {p : aW} (hh : DifferentiableAt ℝ h p)
    (hp : (0, h p) ∈ O) :
    let v := fun s q => dQ (s, h q)
    let d := mfderiv (𝓡 2) (𝓡 n) (v 0) p
    HasDerivAt (fun s => aE9 (F.metric (t + s)) r (v s) p)
      (deriv (fun s => aE9 (F.metric t) r (v s) p) 0 -
        r * (F.connection t).e4 (v 0 p)
          (d (EuclideanSpace.basisFun (Fin 2) ℝ 0))
          (d (EuclideanSpace.basisFun (Fin 2) ℝ 0)) -
        r⁻¹ * (F.connection t).e4 (v 0 p)
          (d (EuclideanSpace.basisFun (Fin 2) ℝ 1))
          (d (EuclideanSpace.basisFun (Fin 2) ℝ 1))) 0 := by
  let H := fun q : aW => h p + fderiv ℝ h p (q - p)
  have hHp : H p = h p := by simp [H]
  have hH : HasFDerivAt H (fderiv ℝ h p) p := by
    simpa only [H, ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using!
      (((fderiv ℝ h p).hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p)).const_add (h p))
  have hHs : ContDiff ℝ ∞ H := by dsimp only [H]; fun_prop
  let v := fun s q => dQ (s, h q)
  let w := fun s q => dQ (s, H q)
  have lat : ContMDiffAt 𝓘(ℝ, ℝ × aW) (𝓡 n) ∞
      (fun q => w q.1 q.2) (0, p) := by
    have heq : ((0 : ℝ), H p) = (0, h p) := Prod.ext rfl hHp
    exact (heq.symm ▸ aaV.contMDiffAt (hO.mem_nhds hp)).comp (0, p)
      ((contDiffAt_fst.prodMk (hHs.contDiffAt.comp (0, p) contDiffAt_snd)).contMDiffAt)
  have iJ : ∀ᶠ s in 𝓝 (0 : ℝ), (s, h p) ∈ O :=
    (continuous_id.prodMk continuous_const).continuousAt (hO.mem_nhds hp)
  have heq (g : RiemannianMetric n M) (s : ℝ) (hs : (s, h p) ∈ O) :
      aE9 g r (v s) p = aE9 g r (w s) p :=
    uuU g r
      ((aaV.contMDiffAt (hO.mem_nhds hs)).mdifferentiableAt (by simp))
      hh hH.differentiableAt hHp.symm hH.fderiv.symm
  have nT : (fun s => aE9 (F.metric t) r (v s) p) =ᶠ[𝓝 0]
      fun s => aE9 (F.metric t) r (w s) p :=
    iJ.mono fun s hs => heq (F.metric t) s hs
  have aJy : (fun s => aE9 (F.metric (t + s)) r (v s) p) =ᶠ[𝓝 0]
      fun s => aE9 (F.metric (t + s)) r (w s) p :=
    iJ.mono fun s hs => heq (F.metric (t + s)) s hs
  have hcol (d : aW) : mfderiv (𝓡 2) (𝓡 n) (w 0) p d =
      mfderiv (𝓡 2) (𝓡 n) (v 0) p d :=
    (uuT
      ((aaV.contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp))
      hh hH.differentiableAt hHp.symm hH.fderiv.symm d).symm
  have awc (i : Fin 2) :
      (F.connection t).e4 (w 0 p)
        (mfderiv (𝓡 2) (𝓡 n) (w 0) p (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (mfderiv (𝓡 2) (𝓡 n) (w 0) p (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      (F.connection t).e4 (v 0 p)
        (mfderiv (𝓡 2) (𝓡 n) (v 0) p (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (mfderiv (𝓡 2) (𝓡 n) (v 0) p (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
    have z4 : (w 0 p,
        (mfderiv (𝓡 2) (𝓡 n) (w 0) p (EuclideanSpace.basisFun (Fin 2) ℝ i) :
          EuclideanSpace ℝ (Fin n))) =
        (v 0 p,
        (mfderiv (𝓡 2) (𝓡 n) (v 0) p (EuclideanSpace.basisFun (Fin 2) ℝ i) :
          EuclideanSpace ℝ (Fin n))) :=
      Prod.ext (congrArg (fun q => dQ (0, q)) hHp) (hcol _)
    exact congrArg (fun q : M × EuclideanSpace ℝ (Fin n) =>
      (F.connection t).e4 q.1 q.2 q.2) z4
  have hd := ud4 F r ht p lat
  apply (hd.congr_of_eventuallyEq aJy).congr_deriv
  change deriv (fun s => aE9 (F.metric t) r (w s) p) 0 -
    r * (F.connection t).e4 (w 0 p)
      (mfderiv (𝓡 2) (𝓡 n) (w 0) p (EuclideanSpace.basisFun (Fin 2) ℝ 0))
      (mfderiv (𝓡 2) (𝓡 n) (w 0) p (EuclideanSpace.basisFun (Fin 2) ℝ 0)) -
    r⁻¹ * (F.connection t).e4 (w 0 p)
      (mfderiv (𝓡 2) (𝓡 n) (w 0) p (EuclideanSpace.basisFun (Fin 2) ℝ 1))
      (mfderiv (𝓡 2) (𝓡 n) (w 0) p (EuclideanSpace.basisFun (Fin 2) ℝ 1)) = _
  rw [awc 0, awc 1, ← nT.deriv_eq]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
def cZ1 (f : aW → M) (i : Fin 2)
    (p : aW) : Qf (𝓡 n) M :=
  ⟨f p, mfderivWithin (𝓡 2) (𝓡 n) f pJ p
    (EuclideanSpace.basisFun (Fin 2) ℝ i)⟩
theorem guU {f : aW → M}
    (hf : Qe (𝓡 2) (𝓡 n) 1 f pJ) (i : Fin 2) :
    Qh (cZ1 (n := n) f i) pJ :=
  (hf.continuousOn_tangentMapWithin le_rfl k6P.uniqueMDiffOn).comp
    (((tangentBundleModelSpaceHomeomorph (𝓡 2)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn) (fun _ hp => hp)
variable {k : ℕ} {N : Type*} [Qb N]
  [Qd (Qa ℝ (Fin k)) N] [Qg (𝓡 k) ∞ N]
def jv2 (dQ : ℝ × M → N)
    (w : ℝ × Qf (𝓡 n) M) : Qf (𝓡 k) N :=
  ⟨dQ (w.1, w.2.proj),
    mfderiv ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 k) dQ (w.1, w.2.proj) (0, w.2.snd)⟩
theorem uu7 {T : Set ℝ} (hT : IsOpen T)
    {O : Set M} (hO : IsOpen O) (dQ : ℝ × M → N)
    (aaV : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 k) ∞ dQ (T ×ˢ O)) :
    Qe ((𝓘(ℝ, ℝ)).prod ((𝓡 n).prod (𝓡 n))) ((𝓡 k).prod (𝓡 k)) ∞
      (jv2 (n := n) (k := k) dQ)
      (T ×ˢ {v : Qf (𝓡 n) M | v.proj ∈ O}) := by
  let P := (𝓘(ℝ, ℝ)).prod (𝓡 n)
  have hz : Qn ((𝓘(ℝ, ℝ)).prod ((𝓡 n).prod (𝓡 n)))
      ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) ∞
      (fun w : ℝ × Qf (𝓡 n) M =>
        (⟨w.1, (0 : ℝ)⟩ : Qf 𝓘(ℝ, ℝ) ℝ)) :=
    (Bundle.contMDiff_zeroSection (IB := 𝓘(ℝ, ℝ)) (F := ℝ) (𝕜 := ℝ)
      (E := Qk 𝓘(ℝ, ℝ))).comp contMDiff_fst
  have hlift : Qn ((𝓘(ℝ, ℝ)).prod ((𝓡 n).prod (𝓡 n)))
      (P.prod 𝓘(ℝ, ℝ × Qa ℝ (Fin n))) ∞
      (fun w : ℝ × Qf (𝓡 n) M =>
        (⟨(w.1, w.2.proj), (0, w.2.snd)⟩ : Qf P (ℝ × M))) :=
    contMDiff_equivTangentBundleProd_symm.comp (hz.prodMk contMDiff_snd)
  have aks := aaV.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    ((hT.prod hO).uniqueMDiffOn)
  have h := aks.comp
    (hlift.contMDiffOn (s := T ×ˢ {v : Qf (𝓡 n) M | v.proj ∈ O}))
    (fun _ hw => ⟨hw.1, hw.2⟩)
  apply h.congr
  intro w hw
  change (⟨dQ (w.1, w.2.proj),
    mfderiv P (𝓡 k) dQ (w.1, w.2.proj) (0, w.2.snd)⟩ : Qf (𝓡 k) N) =
      ⟨dQ (w.1, w.2.proj), mfderivWithin P (𝓡 k) dQ (T ×ˢ O)
        (w.1, w.2.proj) (0, w.2.snd)⟩
  have he := mfderivWithin_of_isOpen (I := P) (I' := 𝓡 k) (f := dQ)
    (x := (w.1, w.2.proj)) (hT.prod hO) ⟨hw.1, hw.2⟩
  exact congrArg (fun L : Qk P (w.1, w.2.proj) →L[ℝ]
      Qk (𝓡 k) (dQ (w.1, w.2.proj)) =>
    (⟨dQ (w.1, w.2.proj), L (0, w.2.snd)⟩ : Qf (𝓡 k) N)) he.symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {E : Type*} [Qm E] [Qs ℝ E]
  {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem las
    {g : RiemannianMetric n M} (D : aO g)
    {dQ : ℝ × E → M} {O : Set (ℝ × E)} (hO : IsOpen O)
    (aaV : Qe 𝓘(ℝ, ℝ × E) (𝓡 n) ∞ dQ O)
    {h : ℝ → E} {t x : ℝ} (hh : Qi ℝ h x) (hp : (t, h x) ∈ O) :
    Qo
      (fun s => (1 / 2 : ℝ) * g.inner (dQ (s, h x))
        (jV (fun y => dQ (s, h y)) x)
        (jV (fun y => dQ (s, h y)) x))
      (g.inner (dQ (t, h x))
        (adf D (fun y => dQ (t, h y))
          (fun y => jV (fun s => dQ (s, h y)) t) x)
        (jV (fun y => dQ (t, h y)) x)) t := by
  let H := fun y : ℝ => h x + (y - x) • deriv h x
  have hHx : H x = h x := by simp [H]
  have hH : Qo H (deriv h x) x := by
    simpa only [H, id_eq, one_smul] using!
      (((hasDerivAt_id x).sub_const x).smul_const (deriv h x)).const_add (h x)
  have hHs : ContDiff ℝ ∞ H := by dsimp only [H]; fun_prop
  let j := fun q : ℝ × ℝ => (q.1, H q.2)
  have hj : Qn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × E) ∞ j :=
    (contDiff_fst.prodMk (hHs.comp contDiff_snd)).contMDiff
  have hW : IsOpen (j ⁻¹' O) := hO.preimage hj.continuous
  have lat : Qe 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞
      (fun q : ℝ × ℝ => dQ (q.1, H q.2)) (j ⁻¹' O) :=
    aaV.comp hj.contMDiffOn (fun _ hq => hq)
  have htx : (t, x) ∈ j ⁻¹' O := by simpa only [mem_preimage, j, hHx] using hp
  have abx (s : ℝ) (hs : (s, h x) ∈ O) :
      jV (n := n) (fun y => dQ (s, H y)) x =
        jV (fun y => dQ (s, h y)) x := by
    have bFv := (aaV.contMDiffAt (hO.mem_nhds hs)).mdifferentiableAt (by simp)
    rw [oAO (hHx.symm ▸ bFv) hH.differentiableAt,
      oAO bFv hh, hHx, hH.deriv]
  have hpoint := aaV.contMDiffAt (hO.mem_nhds hp)
  have sO : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) ∞
      (fun q : E => (t, q)) (h x) := (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
  have hV := (jv1 hO aaV hp).comp (h x) sO
  have nQ := uuR D hh
    (f := fun q => dQ (t, q)) (Y := fun q => jV (fun s => dQ (s, q)) t)
    ((hpoint.comp (h x) sO).mdifferentiableAt (by simp))
    (hV.mdifferentiableAt (by simp))
  have zQ := udd D
    (c := fun s y => dQ (s, H y)) hW lat htx
  have heq : (fun s => (1 / 2 : ℝ) * g.inner (dQ (s, h x))
      (jV (fun y => dQ (s, h y)) x)
      (jV (fun y => dQ (s, h y)) x)) =ᶠ[𝓝 t]
      (fun s => (1 / 2 : ℝ) * g.inner (dQ (s, H x))
        (jV (fun y => dQ (s, H y)) x)
        (jV (fun y => dQ (s, H y)) x)) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt
      (hO.mem_nhds hp)] with s hs
    rw [hHx, abx s hs]
  apply (zQ.congr_of_eventuallyEq heq).congr_deriv
  have z4 :
      (dQ (t, H x),
      (adf D (fun y => dQ (t, H y))
        (fun y => jV (fun s => dQ (s, H y)) t) x : Qa ℝ (Fin n)),
      (jV (fun y => dQ (t, H y)) x : Qa ℝ (Fin n))) =
      (dQ (t, h x),
      (adf D (fun y => dQ (t, h y))
        (fun y => jV (fun s => dQ (s, h y)) t) x : Qa ℝ (Fin n)),
      (jV (fun y => dQ (t, h y)) x : Qa ℝ (Fin n))) :=
    Prod.ext (congrArg (fun q => dQ (t, q)) hHx) (Prod.ext nQ.symm (abx t hp))
  exact congrArg (fun q : M × Qa ℝ (Fin n) × Qa ℝ (Fin n) =>
    g.inner q.1 q.2.1 q.2.2) z4
theorem oAP
    {g : RiemannianMetric n M} (D : aO g)
    {dQ : ℝ × E → M} {O : Set (ℝ × E)} (hO : IsOpen O)
    (aaV : Qe 𝓘(ℝ, ℝ × E) (𝓡 n) ∞ dQ O)
    {h : ℝ → E} {t x : ℝ} (hh : Qi ℝ h x) (hp : (t, h x) ∈ O)
    (hX : Qq 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) (fun y =>
      (⟨dQ (t, h y), jV (fun z => dQ (t, h z)) y⟩ :
        Qf (𝓡 n) M)) x) :
    deriv (fun s => (1 / 2 : ℝ) * g.inner (dQ (s, h x))
        (jV (fun y => dQ (s, h y)) x)
        (jV (fun y => dQ (s, h y)) x)) t =
      deriv (fun y => g.inner (dQ (t, h y))
        (jV (fun s => dQ (s, h y)) t)
        (jV (fun z => dQ (t, h z)) y)) x -
      g.inner (dQ (t, h x)) (jV (fun s => dQ (s, h x)) t)
        (adf D (fun y => dQ (t, h y))
          (fun y => jV (fun z => dQ (t, h z)) y) x) := by
  have harg := (hasDerivAt_const x t).prodMk hh.hasDerivAt
  have hc := ((aaV.contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp)).comp x
    harg.differentiableAt.mdifferentiableAt
  have hV := ((jv1 hO aaV hp).mdifferentiableAt
    (by simp)).comp x harg.differentiableAt.mdifferentiableAt
  have hpair := oY.bSs D
    (γ := fun y => dQ (t, h y))
    (Y := fun y => jV (fun s => dQ (s, h y)) t)
    (Z := fun y => jV (fun z => dQ (t, h z)) y) hc hV hX
  have zQ := las D hO aaV hh hp
  rw [zQ.deriv, hpair.deriv]
  ring
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
local notation "S" => interior pJ
def eMS : aW := g8 0 1
local notation "v" => eMS
def bWu : Set aW :=
  {p | 0 < p 0 ∧ p 0 < c9 ∧ -1 < p 1 ∧ p 1 < 1}
def cQz : Set aW := (fun p => v + p) ⁻¹' S
theorem k8X : IsOpen bWu := by
  have h0 : Qc (fun p : aW => p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  have h1 : Qc (fun p : aW => p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
  exact (isOpen_lt continuous_const h0).inter
    ((isOpen_lt h0 continuous_const).inter
      ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)))
theorem oyu : IsOpen cQz :=
  isOpen_interior.preimage (continuous_const.add continuous_id)
theorem guA (p : aW) :
    p ∈ cQz ↔
      0 < p 0 ∧ p 0 < c9 ∧ -1 < p 1 ∧ p 1 < 0 := by
  change v + p ∈ S ↔ _
  rw [aZJ]
  simp only [eMS, g8, PiLp.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
  constructor
  · rintro ⟨h0, hP, nW, tW⟩
    exact ⟨h0, hP, by linarith, by linarith⟩
  · rintro ⟨h0, hP, nW, tW⟩
    exact ⟨h0, hP, by linarith, by linarith⟩
theorem jvt : S ⊆ bWu := by
  intro p hp
  obtain ⟨h0, hP, nW, tW⟩ := (aZJ p).mp hp
  exact ⟨h0, hP, by linarith, tW⟩
theorem oyx : cQz ⊆ bWu := by
  intro p hp
  obtain ⟨h0, hP, nW, tW⟩ := (guA p).mp hp
  exact ⟨h0, hP, nW, by linarith⟩
theorem k8Y : Disjoint S cQz := by
  apply disjoint_left.mpr
  intro p hp hq
  exact lt_asymm ((aZJ p).mp hp).2.2.1
    ((guA p).mp hq).2.2.2
theorem gtZ (c : ℝ) : volume {p : aW | p 1 = c} = 0 := by
  let e : aW → (Fin 2 → ℝ) := @WithLp.ofLp 2 (Fin 2 → ℝ)
  let q : (Fin 2 → ℝ) → ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  have hq : MeasurePreserving q volume volume := volume_preserving_finTwoArrow ℝ
  have hcomp : MeasurePreserving (q ∘ e) volume volume := hq.comp he
  let K : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ {c}
  have hK : NullMeasurableSet K volume := by measurability
  have hzero : volume K = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hpre := hcomp.measure_preimage hK
  have heq : (q ∘ e) ⁻¹' K = {p : aW | p 1 = c} := by
    ext p
    simp [q, e, K, MeasurableEquiv.finTwoArrow_apply]
  rw [← heq, hpre, hzero]
theorem oyv :
    bWu =ᵐ[volume] (S ∪ cQz : Set aW) := by
  have hn : ∀ᵐ p : aW ∂volume, p 1 ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_not] using gtZ 0
  filter_upwards [hn] with p hp
  apply propext
  constructor
  · intro h
    rcases lt_or_gt_of_ne hp with hl | hr
    · exact Or.inr ((guA p).mpr ⟨h.1, h.2.1, h.2.2.1, hl⟩)
    · exact Or.inl ((aZJ p).mpr ⟨h.1, h.2.1, hr, h.2.2.2⟩)
  · rintro (h | h)
    · exact jvt h
    · exact oyx h
theorem uoy :
    MeasurePreserving (fun p : aW => v + p)
      (volume.restrict cQz) (volume.restrict S) :=
  (measurePreserving_add_left (volume : Measure aW) v).restrict_preimage_emb
    (MeasurableEquiv.addLeft v).measurableEmbedding S
theorem uoA :
    MeasurePreserving (fun p : aW => p - v)
      (volume.restrict S) (volume.restrict cQz) := by
  have h := (measurePreserving_add_left (volume : Measure aW) (-v)).restrict_preimage_emb
    (MeasurableEquiv.addLeft (-v)).measurableEmbedding cQz
  have hpre : (fun p : aW => -v + p) ⁻¹' cQz = S := by
    ext p
    simp only [cQz, mem_preimage, add_neg_cancel_left]
  rw [hpre] at h
  convert h using 1
  funext p
  abel
def cQt {E : Type*} (f g : aW → E) (p : aW) : E :=
  if p 1 < 0 then f (v + p) else g p
theorem guv {E : Type*} (f g : aW → E)
    {p : aW} (hp : p ∈ S) : cQt f g p = g p := by
  simp only [cQt, not_lt.mpr ((aZJ p).mp hp).2.2.1.le,
    ↓reduceIte]
theorem oyw {E : Type*} (f g : aW → E)
    {p : aW} (hp : p ∈ cQz) : cQt f g p = f (v + p) := by
  simp only [cQt, ((guA p).mp hp).2.2.2, ↓reduceIte]
theorem uoB {E : Type*} (f g : aW → E)
    {p : aW} (hp : p ∈ S) : cQt f g (p - v) = f p := by
  have heq : v + (p - v) = p := by abel
  have hm : p - v ∈ cQz := by
    change v + (p - v) ∈ S
    simpa only [heq] using hp
  rw [oyw f g hm, heq]
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak
theorem k84 {m k : ℕ} {O : Set aW}
    {u W : aW → Qa ℝ (Fin m)} {i : Fin 2}
    (hu : MemLp u 2 (volume.restrict O))
    (hW : MemLp W 2 (volume.restrict O))
    (hw : ∀ b, aaK i (fun p => W p b) (fun p => u p b) O)
    (L : Qa ℝ (Fin m) →L[ℝ] Qa ℝ (Fin k)) (a : Fin k) :
    aaK i (fun p => L (W p) a) (fun p => L (u p) a) O := by
  intro phi jw hc hs
  let azE := fun p => fderiv ℝ phi p (EuclideanSpace.single i 1)
  have hp : MemLp phi 2 (volume.restrict O) :=
    (jw.continuous.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  have hdp : MemLp azE 2 (volume.restrict O) :=
    (((jw.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)).mono_measure Measure.restrict_le_self
  have oyK := bLJ hu hdp
  have oyL := bLJ hW hp
  have hvec : (∫ p in O, azE p • u p) = -(∫ p in O, phi p • W p) := by
    ext b
    change (EuclideanSpace.proj (𝕜 := ℝ) b) (∫ p in O, azE p • u p) =
      (EuclideanSpace.proj (𝕜 := ℝ) b) (-(∫ p in O, phi p • W p))
    rw [map_neg, ← (EuclideanSpace.proj (𝕜 := ℝ) b).integral_comp_comm oyK,
      ← (EuclideanSpace.proj (𝕜 := ℝ) b).integral_comp_comm oyL]
    simpa only [EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul, mul_comm,
      azE] using hw b phi jw hc hs
  let T := (EuclideanSpace.proj (𝕜 := ℝ) a).comp L
  have h := congrArg T hvec
  rw [map_neg, ← T.integral_comp_comm oyK, ← T.integral_comp_comm oyL] at h
  simpa only [T, ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj,
    map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm, azE] using h
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "S" => interior pJ
omit [Qg (𝓡 n) ∞ M] in
theorem amP.oyM
    (A : amP (n := n) e c0 c1)
    (he : Qc e) (yA : q6.aKE (n := n) e)
    (hA : Qh A.map S) {a : aW} (ha : a ∈ S) :
    ∃ (b : M) (L : Qa ℝ (Fin m) →L[ℝ] Qa ℝ (Fin n))
      (R : ℝ), 0 < R ∧ Metric.closedBall a R ⊆ S ∧
      (∀ p ∈ Metric.closedBall a R,
        A.map p ∈ (extChartAt (𝓡 n) b).source ∧
          L (e (A.map p)) = extChartAt (𝓡 n) b (A.map p)) ∧
      Qh (fun p => L (e (A.map p))) (Metric.closedBall a R) ∧
      MemLp (fun p => L (e (A.map p))) 2 (volume.restrict (Metric.ball a R)) ∧
      (∀ i, MemLp (fun p => L (A.column i p)) 2 (volume.restrict (Metric.ball a R))) ∧
      ∀ i j, aaK i (fun p => L (A.column i p) j)
        (fun p => L (e (A.map p)) j) (Metric.ball a R) := by
  obtain ⟨b, hb, L, hL⟩ := yA (A.map a)
  have hAa : ContinuousAt A.map a := hA.continuousAt (isOpen_interior.mem_nhds ha)
  have iJ : {p | A.map p ∈ (extChartAt (𝓡 n) b).source ∧
      L (e (A.map p)) = extChartAt (𝓡 n) b (A.map p)} ∈ 𝓝 a := by
    exact inter_mem
      (hAa.preimage_mem_nhds ((isOpen_extChartAt_source b).mem_nhds hb))
      (hL.comp_tendsto hAa)
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (isOpen_interior.mem_nhds ha) iJ)
  have hRS : Metric.closedBall a R ⊆ S := fun p hp => (hball hp).1
  have hBS : Metric.ball a R ⊆ S := Metric.ball_subset_closedBall.trans hRS
  refine ⟨b, L, R, hR, hRS, (fun p hp => (hball hp).2), ?_, ?_, ?_, ?_⟩
  · exact (L.continuous.comp_continuousOn (he.comp_continuousOn hA)).mono hRS
  · exact (L.comp_memLp' A.a5r).mono_measure (Measure.restrict_mono hBS le_rfl)
  · intro i
    exact (L.comp_memLp' (Lp.memLp (A.column i))).mono_measure
      (Measure.restrict_mono hBS le_rfl)
  · intro i j
    exact (k84 A.a5r (Lp.memLp (A.column i))
      (A.bIp i) L j).restrict Metric.isOpen_ball hBS
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal ENNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak Poincare.Analysis.Sobolev.bgM
theorem oyA
    {X : Type*} [Qw X] {mu : Measure X}
    {f : ℕ → X → ℝ} {u v : X → ℝ}
    (hf : ∀ j, MemLp (f j) 2 mu) (hu : MemLp u 2 mu) (hv : MemLp v 2 mu)
    (hlim : Tendsto (fun j => eLpNorm (fun x => f j x - u x) 2 mu) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, v x * f j x ∂mu) atTop (𝓝 (∫ x, v x * u x ∂mu)) := by
  have hL := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf u hu).mpr hlim
  have h := ((bqv v hv).continuous.tendsto (hu.toLp u)).comp hL
  simpa only [Function.comp_def, dPN, smul_eq_mul] using h
theorem uoJ
    {u W psi : aW → ℝ} {i : Fin 2}
    (hu : MemLp u 2 volume) (hW : MemLp W 2 volume)
    (hw : aaK i W u univ)
    (aad : aLN 2 psi univ) (hc : Qr psi) :
    (∫ p, u p * aad.ak8 p i) = -(∫ p, W p * psi p) := by
  let gux : aLN (ENNReal.ofReal (2 : ℝ)) psi univ := {
    memLp := by simpa only [ENNReal.ofReal_ofNat] using aad.memLp
    ak8 := aad.ak8
    aJC := fun j => by
      simpa only [ENNReal.ofReal_ofNat] using aad.aJC j
    aWg := aad.aWg }
  obtain ⟨f, hf, hfc, -, hval, hder⟩ :=
    jvm (p := (2 : ℝ)) (by norm_num)
      gux hc
  have hfl (j : ℕ) : MemLp (f j) 2 volume :=
    (hf j).continuous.memLp_of_hasCompactSupport (hfc j)
  have hDl (j : ℕ) : MemLp (fun p => fderiv ℝ (f j) p (EuclideanSpace.single i 1)) 2 volume :=
    (((hf j).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hfc j).fderiv_apply ℝ (EuclideanSpace.single i 1))
  have uoK : MemLp psi 2 volume := by simpa only [Measure.restrict_univ] using aad.memLp
  have oR : MemLp (fun p => aad.ak8 p i) 2 volume := by
    simpa only [Measure.restrict_univ] using aad.aJC i
  have hl := oyA hDl oR hu
    (by simpa only [gux, ENNReal.ofReal_ofNat] using hder i)
  have hr := (oyA hfl uoK hW
    (by simpa only [ENNReal.ofReal_ofNat] using hval)).neg
  apply tendsto_nhds_unique hl
  apply hr.congr'
  filter_upwards [] with j
  simpa only [Measure.restrict_univ] using (hw (f j) (hf j) (hfc j) (subset_univ _)).symm
theorem uoL
    {psi : aW → ℝ} {K : ℝ≥0}
    (aad : LipschitzWith K psi) (hc : Qr psi) (j : Fin 2) :
    MemLp (fun p => fderiv ℝ psi p (EuclideanSpace.single j 1)) 2 volume := by
  classical
  let D := fun p => fderiv ℝ psi p (EuclideanSpace.single j 1)
  let : IsFiniteMeasure (volume.restrict (tsupport psi)) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hc.measure_lt_top (μ := volume)⟩
  have ht : MemLp D ⊤ volume := by
    simpa only [Measure.restrict_univ] using
      b0L isOpen_univ aad.lipschitzOnWith
        (EuclideanSpace.single j 1)
  have hlocal : MemLp D 2 (volume.restrict (tsupport psi)) :=
    (ht.mono_measure Measure.restrict_le_self).mono_exponent le_top
  have heq : (tsupport psi).indicator D = D := by
    funext p
    by_cases hp : p ∈ tsupport psi
    · exact indicator_of_mem hp D
    · rw [indicator_of_notMem hp]
      change 0 = fderiv ℝ psi p (EuclideanSpace.single j 1)
      rw [fderiv_of_notMem_tsupport ℝ hp, zero_apply]
  change MemLp D 2 volume
  rw [← heq]
  exact (memLp_indicator_iff_restrict (isClosed_tsupport psi).measurableSet).mpr hlocal
theorem uoM
    {u W psi : aW → ℝ} {i : Fin 2} {K : ℝ≥0}
    (hu : MemLp u 2 volume) (hW : MemLp W 2 volume)
    (hw : aaK i W u univ)
    (aad : LipschitzWith K psi) (hc : Qr psi) :
    (∫ p, u p * fderiv ℝ psi p (EuclideanSpace.single i 1)) = -(∫ p, W p * psi p) := by
  let D := fun j p => fderiv ℝ psi p (EuclideanSpace.single j 1)
  have hD := uoL aad hc
  have aaj (j : Fin 2) : aaK j (D j) psi univ := by
    apply bWv EventuallyEq.rfl ?_
      (gup aad j)
    rw [Measure.restrict_univ]
    filter_upwards [aad.ae_differentiableAt (μ := volume)] with p hp
    exact hp.lineDeriv_eq_fderiv
  let H : aLN 2 psi univ := {
    memLp := by simpa only [Measure.restrict_univ] using
      aad.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc
    ak8 := fun p => WithLp.toLp 2 (fun j => D j p)
    aJC := fun j => by simpa only [Measure.restrict_univ] using hD j
    aWg := aaj }
  exact uoJ hu hW hw H hc
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open MeasureTheory
namespace PoincareMT
theorem laf {X : Type*} [Qw X] {mu : Measure X}
    {u v phi psi : X → ℝ} (hu : MemLp u 2 mu) (hv : MemLp v 2 mu)
    (hp : MemLp phi 2 mu) (hq : MemLp psi 2 mu) :
    (∫ x, phi x * v x ∂mu) + (∫ x, psi x * u x ∂mu) =
      ∫ x, v x * phi x + u x * psi x ∂mu := by
  have hi1 : Integrable (fun x => phi x * v x) mu := bLJ hv hp
  have hi2 : Integrable (fun x => psi x * u x) mu := bLJ hu hq
  rw [← integral_add hi1 hi2]
  congr 1
  funext x
  ring
theorem oAy {X : Type*} [Qw X] {mu : Measure X}
    {N : ℕ} {u v : X → Qa ℝ (Fin N)} {phi psi : X → ℝ}
    (hu : MemLp u 2 mu) (hv : MemLp v 2 mu)
    (hp : MemLp phi 2 mu) (hq : MemLp psi 2 mu) (j : Fin N) :
    ((∫ x, phi x • v x ∂mu) + (∫ x, psi x • u x ∂mu)) j =
      ∫ x, v x j * phi x + u x j * psi x ∂mu := by
  have hi1 := bLJ hv hp
  have hi2 := bLJ hu hq
  rw [PiLp.add_apply, eval_integral_piLp hi1.eval_piLp j,
    eval_integral_piLp hi2.eval_piLp j]
  simp only [PiLp.smul_apply, smul_eq_mul]
  exact laf (hu.eval_piLp j) (hv.eval_piLp j) hp hq
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
local notation "S" => interior pJ
local notation "a" => c9 / 2
local notation "v" => g8 (c9 / 2) 0
def a6B (p : aW) : aW :=
  if p 0 < c9 / 2 then p + g8 (c9 / 2) 0
  else p - g8 (c9 / 2) 0
def csU : Set aW :=
  {p | 0 < p 0 ∧ p 0 < c9 / 2 ∧ 0 < p 1 ∧ p 1 < 1}
def c94 : Set aW :=
  {p | c9 / 2 < p 0 ∧ p 0 < c9 ∧ 0 < p 1 ∧ p 1 < 1}
theorem k9S : Measurable a6B := by
  exact Measurable.ite (isOpen_lt
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).measurableSet
    (measurable_id.add measurable_const) (measurable_id.sub measurable_const)
theorem jvv : IsOpen csU := by
  exact (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
    ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const).inter
      ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous continuous_const)))
theorem jvx : IsOpen c94 := by
  exact (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
    ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const).inter
      ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous continuous_const)))
theorem usk : Disjoint csU c94 := by
  apply disjoint_left.mpr
  intro p hp hq
  exact lt_asymm hp.2.1 hq.1
theorem oyV :
    S =ᵐ[volume] (csU ∪ c94 : Set aW) := by
  have hn : ∀ᵐ p : aW ∂volume, p 0 ≠ a := by
    apply ae_iff.mpr
    simpa only [not_not] using k9T a
  have hP : 0 < c9 := by unfold c9; positivity
  filter_upwards [hn] with p hp
  apply propext
  change p ∈ S ↔ p ∈ csU ∪ c94
  rw [aZJ]
  change _ ↔ (0 < p 0 ∧ p 0 < a ∧ 0 < p 1 ∧ p 1 < 1) ∨
    (a < p 0 ∧ p 0 < c9 ∧ 0 < p 1 ∧ p 1 < 1)
  rcases lt_or_gt_of_ne hp with h | h <;> constructor <;> intro hs
  · exact Or.inl ⟨hs.1, h, hs.2.2⟩
  · rcases hs with hs | hs
    · exact ⟨hs.1, by linarith [hs.2.1], hs.2.2⟩
    · exact ⟨by linarith [hs.1], hs.2⟩
  · exact Or.inr ⟨h, hs.2⟩
  · rcases hs with hs | hs
    · exact ⟨hs.1, by linarith [hs.2.1], hs.2.2⟩
    · exact ⟨by linarith [hs.1], hs.2⟩
theorem usl :
    volume.restrict S = volume.restrict csU +
      volume.restrict c94 := by
  rw [Measure.restrict_congr_set oyV,
    Measure.restrict_union usk jvx.measurableSet]
theorem usm :
    MeasurePreserving (fun p : aW => p + v)
      (volume.restrict csU) (volume.restrict c94) := by
  have h := (measurePreserving_add_right (volume : Measure aW) v).restrict_preimage_emb
    (MeasurableEquiv.addRight v).measurableEmbedding c94
  have hpre : (fun p : aW => p + v) ⁻¹' c94 =
      csU := by
    ext p
    simp only [mem_preimage, c94, mem_ofPred_eq, PiLp.add_apply,
      g8, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, csU]
    constructor <;> intro hp <;> exact ⟨by linarith [hp.1], by linarith [hp.2.1], hp.2.2⟩
  simpa only [hpre] using h
theorem usn :
    MeasurePreserving (fun p : aW => p - v)
      (volume.restrict c94) (volume.restrict csU) := by
  have h := (measurePreserving_add_right (volume : Measure aW) (-v)).restrict_preimage_emb
    (MeasurableEquiv.addRight (-v)).measurableEmbedding csU
  have hpre : (fun p : aW => p + -v) ⁻¹' csU =
      c94 := by
    ext p
    simp only [mem_preimage, csU, mem_ofPred_eq, PiLp.add_apply,
      PiLp.neg_apply, g8, Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_zero, add_zero, c94]
    constructor <;> intro hp <;> exact ⟨by linarith [hp.1], by linarith [hp.2.1], hp.2.2⟩
  simpa only [hpre, sub_eq_add_neg] using h
theorem eq5 :
    MeasurePreserving a6B (volume.restrict S) (volume.restrict S) := by
  refine ⟨k9S, ?_⟩
  rw [usl,
    Measure.map_add _ _ k9S]
  have hl : a6B =ᵐ[volume.restrict csU]
      (fun p : aW => p + v) := by
    filter_upwards [ae_restrict_mem jvv.measurableSet] with p hp
    exact if_pos hp.2.1
  have hr : a6B =ᵐ[volume.restrict c94]
      (fun p : aW => p - v) := by
    filter_upwards [ae_restrict_mem jvx.measurableSet] with p hp
    exact if_neg (not_lt.mpr hp.1.le)
  rw [Measure.map_congr hl, Measure.map_congr hr,
    usm.map_eq, usn.map_eq,
    add_comm]
theorem fKr
    {E : Type*} [Qm E] {q : ENNReal} {f : aW → E}
    (hf : MemLp f q (volume.restrict S)) :
    MemLp (f ∘ a6B) q (volume.restrict S) :=
  hf.comp_measurePreserving eq5
theorem oyS :
    ∀ᵐ p ∂volume.restrict S, a6B (a6B p) = p := by
  have hn : ∀ᵐ p : aW ∂volume, p 0 ≠ a := by
    apply ae_iff.mpr
    simpa only [not_not] using k9T a
  filter_upwards [ae_restrict_of_ae hn,
    ae_restrict_mem isOpen_interior.measurableSet] with p hp hS
  have hc := (aZJ p).mp hS
  rcases lt_or_gt_of_ne hp with hl | hr
  · have hsum : ¬(p + v) 0 < a := by
      simp only [PiLp.add_apply, g8, Matrix.cons_val_zero]
      linarith [hc.1]
    simp only [a6B, if_pos hl, if_neg hsum, add_sub_cancel_right]
  · have hsub : (p - v) 0 < a := by
      simp only [PiLp.sub_apply, g8, Matrix.cons_val_zero]
      linarith [hc.2.1]
    simp only [a6B, if_neg (not_lt.mpr hr.le), if_pos hsub, sub_add_cancel]
theorem k9d
    {E : Type*} [Qm E] [Qs ℝ E] [Qy E]
    {f : aW → E} (hf : AEStronglyMeasurable f (volume.restrict S)) :
    (∫ p in S, f (a6B p)) = ∫ p in S, f p := by
  have hh : AEStronglyMeasurable f (Measure.map a6B (volume.restrict S)) := by
    rw [eq5.map_eq]
    exact hf
  have h := integral_map k9S.aemeasurable hh
  rw [eq5.map_eq] at h
  exact h.symm
theorem jvL
    {E : Type*} [Qm E] [Qs ℝ E] [Qy E]
    {phi : aW → ℝ} {f : aW → E}
    (hp : AEStronglyMeasurable phi (volume.restrict S))
    (hf : AEStronglyMeasurable f (volume.restrict S)) :
    (∫ p in S, phi p • f (a6B p)) =
      ∫ p in S, phi (a6B p) • f p := by
  have hpm := hp.comp_quasiMeasurePreserving
    eq5.quasiMeasurePreserving
  have hpair : AEStronglyMeasurable
      (fun p => phi (a6B p) • f p) (volume.restrict S) := hpm.smul hf
  rw [← k9d hpair]
  apply integral_congr_ae
  filter_upwards [oyS] with p hp
  rw [hp]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff Topology
namespace PoincareMT
def bg6 (a : aW) (R : ℝ) (p : aW) : ℝ :=
  Real.smoothTransition ((4 / 3 : ℝ) * (1 - ‖R⁻¹ • (p - a)‖ ^ 2))
theorem jvN (a : aW) (R : ℝ) :
    Qj ℝ ∞ (bg6 a R) := by
  apply Real.smoothTransition.contDiff.comp
  exact contDiff_const.mul (contDiff_const.sub
    ((contDiff_norm_sq ℝ).comp (by fun_prop :
      Qj ℝ ∞ (fun p : aW => R⁻¹ • (p - a)))))
theorem ozX (a : aW) (R : ℝ) (p : aW) :
    0 ≤ bg6 a R p := Real.smoothTransition.nonneg _
theorem ozY (a : aW) (R : ℝ) (p : aW) :
    bg6 a R p ≤ 1 := Real.smoothTransition.le_one _
theorem ozZ {a p : aW} {R : ℝ}
    (hR : 0 < R) (hp : ‖p - a‖ ≤ R / 2) : bg6 a R p = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hn : ‖R⁻¹ • (p - a)‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    nlinarith [mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hR.le),
      inv_mul_cancel₀ hR.ne']
  nlinarith [norm_nonneg (R⁻¹ • (p - a))]
theorem k9X {a p : aW} {R : ℝ}
    (hR : 0 < R) (hp : R ≤ ‖p - a‖) : bg6 a R p = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hn : 1 ≤ ‖R⁻¹ • (p - a)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    nlinarith [mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hR.le),
      inv_mul_cancel₀ hR.ne']
  nlinarith
theorem usA {a p q : aW} {R : ℝ}
    (_hR : 0 < R) (hpq : ‖p - a‖ ≤ ‖q - a‖) :
    bg6 a R q ≤ bg6 a R p := by
  apply Real.smoothTransition.monotone
  have hn : ‖R⁻¹ • (p - a)‖ ≤ ‖R⁻¹ • (q - a)‖ := by
    simp only [norm_smul]
    exact mul_le_mul_of_nonneg_left hpq (norm_nonneg _)
  nlinarith [norm_nonneg (R⁻¹ • (p - a)), norm_nonneg (R⁻¹ • (q - a))]
theorem oz0 {a p : aW} {R : ℝ}
    (hR : 0 < R) (hp : ‖p - a‖ ≤ R / 2 ∨ R ≤ ‖p - a‖) :
    fderiv ℝ (bg6 a R) p = 0 := by
  rcases hp with hp | hp
  · apply IsLocalMax.fderiv_eq_zero
    exact Filter.Eventually.of_forall (fun q => by
      rw [ozZ hR hp]
      exact ozY a R q)
  · apply IsLocalMin.fderiv_eq_zero
    exact Filter.Eventually.of_forall (fun q => by
      rw [k9X hR hp]
      exact ozX a R q)
theorem usB (a : aW) {R : ℝ}
    (hR : 0 < R) : Qr (bg6 a R) := by
  apply HasCompactSupport.intro (isCompact_closedBall a R)
  intro p hp
  apply k9X hR
  exact le_of_lt (by simpa only [Metric.mem_closedBall, dist_eq_norm, not_le] using hp)
theorem usC (a : aW) {R : ℝ}
    (hR : 0 < R) (i : Fin 2) : Integrable (fun p =>
      (fderiv ℝ (bg6 a R) p (EuclideanSpace.single i 1)) ^ 2) := by
  have hc : Qc (fun p =>
      fderiv ℝ (bg6 a R) p (EuclideanSpace.single i 1)) :=
    ((jvN a R).continuous_fderiv (by simp)).clm_apply
      continuous_const
  have hcompact := (usB a hR).fderiv_apply
    (𝕜 := ℝ) (EuclideanSpace.single i 1)
  apply (hc.pow 2).integrable_of_hasCompactSupport
  simpa only [pow_two] using (hcompact.mul_right (f' := fun p =>
    fderiv ℝ (bg6 a R) p (EuclideanSpace.single i 1)))
theorem usD (a p : aW) {R : ℝ}
    (_hR : 0 < R) (i : Fin 2) :
    fderiv ℝ (bg6 a R) p (EuclideanSpace.single i 1) =
      R⁻¹ * fderiv ℝ (bg6 0 1) (R⁻¹ • (p - a))
        (EuclideanSpace.single i 1) := by
  have heq : bg6 a R =
      bg6 0 1 ∘ (fun p : aW => R⁻¹ • (p - a)) := by
    ext p
    simp only [Function.comp_apply, bg6, inv_one, sub_zero, one_smul]
  rw [heq]
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) p).sub_const a).const_smul (R⁻¹)
  change HasFDerivAt (fun p : aW => R⁻¹ • (p - a))
    (R⁻¹ • ContinuousLinearMap.id ℝ aW) p at hd
  rw [fderiv_comp p ((jvN 0 1).differentiable (by simp) _)
    hd.differentiableAt, ContinuousLinearMap.comp_apply, hd.fderiv]
  simp
theorem usE (a : aW) {R : ℝ}
    (hR : 0 < R) (i : Fin 2) :
    (∫ p, (fderiv ℝ (bg6 a R) p
      (EuclideanSpace.single i 1)) ^ 2) =
      ∫ p, (fderiv ℝ (bg6 0 1) p
        (EuclideanSpace.single i 1)) ^ 2 := by
  simp_rw [usD a _ hR i, mul_pow]
  rw [integral_const_mul]
  rw [integral_sub_right_eq_self (fun q : aW =>
    (fderiv ℝ (bg6 0 1) (R⁻¹ • q)
      (EuclideanSpace.single i 1)) ^ 2) a]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun p : aW =>
    (fderiv ℝ (bg6 0 1) p (EuclideanSpace.single i 1)) ^ 2) hR.le]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, inv_pow]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hR.ne'), one_mul]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace PoincareMT
local notation "S" => interior pJ
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
def cz3 (f : aW → ℝ) (p : aW) : ℝ :=
  ∫ s in p 1..1, f (g8 (p 0) s)
theorem lah {f : aW → ℝ} (hf : Qj ℝ ∞ f) :
    Qj ℝ ∞ (cz3 f) := by
  let F : aW × ℝ → ℝ := fun q =>
    f (g8 (q.1 0) (q.1 1 + (1 - q.1 1) * q.2))
  have hF : Qj ℝ ∞ F := by
    apply hf.comp
    have heq : (fun q : aW × ℝ =>
        g8 (q.1 0) (q.1 1 + (1 - q.1 1) * q.2)) =
        fun q => q.1 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (q.1 1 + (1 - q.1 1) * q.2) • e1 := by
      funext q
      ext i
      fin_cases i <;> simp [g8]
    rw [heq]
    have h0 : Qj ℝ ∞ (fun q : aW × ℝ => q.1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst
    have h1 : Qj ℝ ∞ (fun q : aW × ℝ => q.1 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst
    exact (h0.smul contDiff_const).add
      ((h1.add ((contDiff_const.sub h1).mul contDiff_snd)).smul contDiff_const)
  have hh := Poincare.Analysis.gna hF 0 1
  have heq : cz3 f = fun p : aW =>
      (1 - p 1) * ∫ s in (0 : ℝ)..1, F (p, s) := by
    funext p
    symm
    simpa only [F, cz3, smul_eq_mul, mul_zero, add_zero, mul_one,
      add_sub_cancel] using
      intervalIntegral.smul_integral_comp_add_mul
        (fun s => f (g8 (p 0) s)) (1 - p 1) (p 1)
        (a := 0) (b := 1)
  rw [heq]
  exact (contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).mul hh
theorem ut2 (f : aW → ℝ) (x : ℝ) :
    cz3 f (g8 x 1) = 0 := by
  simp [cz3, g8]
theorem ut3 {f : aW → ℝ}
    (hf : Qj ℝ ∞ f) (p : aW) :
    fderiv ℝ (cz3 f) p e1 = -f p := by
  have hc : Qc (fun s => f (g8 (p 0) s)) :=
    hf.continuous.comp (by unfold g8; fun_prop)
  have hd := intervalIntegral.integral_hasDerivAt_left
    (hc.intervalIntegrable (p 1) 1) hc.aestronglyMeasurable.stronglyMeasurableAtFilter
    hc.continuousAt
  have hcomp := ((lah hf).differentiable (by simp)
    (g8 (p 0) (p 1))).hasFDerivAt.comp_hasDerivAt (p 1)
      (cZT (p 0) (p 1))
  have heq : g8 (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl
  have hfun : (fun s => cz3 f (g8 (p 0) s)) =
      fun s => ∫ t in s..1, f (g8 (p 0) t) := by
    funext s
    simp only [cz3, g8, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  change HasDerivAt (fun s => cz3 f (g8 (p 0) s)) _ _ at hcomp
  rw [hfun] at hcomp
  simpa only [heq] using hcomp.unique hd
theorem oAD {f : aW → ℝ}
    (hf : Qj ℝ ∞ f) (x : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (cz3 f (g8 x s)) ^ 2 ≤
      ∫ t in Icc (0 : ℝ) 1, (f (g8 x t)) ^ 2 := by
  have hc : Qc (fun t => f (g8 x t)) :=
    hf.continuous.comp (by unfold g8; fun_prop)
  have hi : MemLp (fun t => f (g8 x t)) 2 (volume.restrict (Icc s 1)) :=
    (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
      (hc.pow 2).integrableOn_Icc
  have hsq := agK.dPO
    (f := fun _ : ℝ => (1 : ℝ)) (memLp_const (1 : ℝ)) hi
  simp only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Icc_of_le hs.2] at hsq
  have cQ : (∫ t in Icc s 1, (f (g8 x t)) ^ 2) ≤
      ∫ t in Icc (0 : ℝ) 1, (f (g8 x t)) ^ 2 :=
    setIntegral_mono_set (hc.pow 2).integrableOn_Icc
      (ae_of_all _ (fun _ => sq_nonneg _))
      (ae_of_all _ (fun _ ht => ⟨hs.1.trans ht.1, ht.2⟩))
  have hbound : (1 - s) * (∫ t in Icc s 1, (f (g8 x t)) ^ 2) ≤
      ∫ t in Icc (0 : ℝ) 1, (f (g8 x t)) ^ 2 := by
    calc
      _ ≤ 1 * (∫ t in Icc s 1, (f (g8 x t)) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith [hs.1])
          (integral_nonneg (fun _ => sq_nonneg _))
      _ ≤ _ := by simpa only [one_mul] using cQ
  have heq : cz3 f (g8 x s) =
      ∫ t in Icc s 1, f (g8 x t) := by
    change (∫ t in s..1, f (g8 x t)) = _
    rw [intervalIntegral.integral_of_le hs.2, ← integral_Icc_eq_integral_Ioc]
  rw [heq]
  exact hsq.trans hbound
theorem ut4 {f : aW → ℝ}
    (hf : Qj ℝ ∞ f) :
    (∫ p in S, (cz3 f p) ^ 2) ≤ (∫ p in S, (f p) ^ 2) ∧
      (∫ x in Icc (0 : ℝ) c9,
        (cz3 f (g8 x 0)) ^ 2) ≤ (∫ p in S, (f p) ^ 2) := by
  let phi := cz3 f
  have jw : Qc phi := (lah hf).continuous
  have hF : Integrable (fun q : ℝ × ℝ => (f (g8 q.1 q.2)) ^ 2)
      ((volume.restrict (Icc (0 : ℝ) c9)).prod
        (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    have hc : Qc (fun q : ℝ × ℝ => (f (g8 q.1 q.2)) ^ 2) :=
      (hf.continuous.comp (by unfold g8; fun_prop)).pow 2
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hG : Integrable (fun q : ℝ × ℝ => (phi (g8 q.1 q.2)) ^ 2)
      ((volume.restrict (Icc (0 : ℝ) c9)).prod
        (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    have hc : Qc (fun q : ℝ × ℝ => (phi (g8 q.1 q.2)) ^ 2) :=
      (jw.comp (by unfold g8; fun_prop)).pow 2
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hpoint (x : ℝ) :
      (∫ s in Icc (0 : ℝ) 1, (phi (g8 x s)) ^ 2) ≤
        ∫ s in Icc (0 : ℝ) 1, (f (g8 x s)) ^ 2 := by
    have hc : Qc (fun s => phi (g8 x s)) :=
      jw.comp (by unfold g8; fun_prop)
    have hh := setIntegral_mono_on (hc.pow 2).integrableOn_Icc
      (integrableOn_const (μ := volume)
        (C := ∫ t in Icc (0 : ℝ) 1, (f (g8 x t)) ^ 2)
        isCompact_Icc.measure_ne_top)
      measurableSet_Icc (fun s hs => oAD hf x hs)
    simpa only [Pi.pow_apply, setIntegral_const, Real.volume_real_Icc, sub_zero,
      max_eq_left zero_le_one, smul_eq_mul, one_mul] using hh
  constructor
  · change (∫ p in S, (phi p) ^ 2) ≤ (∫ p in S, (f p) ^ 2)
    rw [gt7 (fun p => (phi p) ^ 2) (jw.pow 2),
      gt7 (fun p => (f p) ^ 2) (hf.continuous.pow 2)]
    exact integral_mono hG.integral_prod_left hF.integral_prod_left hpoint
  · rw [gt7 (fun p => (f p) ^ 2) (hf.continuous.pow 2)]
    have hc : Qc (fun x => (phi (g8 x 0)) ^ 2) :=
      (jw.comp (by unfold g8; fun_prop)).pow 2
    exact integral_mono hc.integrableOn_Icc hF.integral_prod_left
      (fun x => oAD hf x ⟨le_rfl, zero_le_one⟩)
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.M64
open Proofs.lT
local notation "S" => interior pJ
def bLK (x rho : ℝ) (p : aW) : aW :=
  g8 x 0 + (rho * Real.exp (-p 1)) • lO (p 0 / 2)
theorem k9H (x rho : ℝ) :
    Qj ℝ ∞ (bLK x rho) := by
  have h0 : ContDiff ℝ ∞ (fun p : aW => p 0) := by fun_prop
  have h1 : ContDiff ℝ ∞ (fun p : aW => p 1) := by fun_prop
  exact contDiff_const.add ((contDiff_const.mul h1.neg.exp).smul
    (aDi.comp (h0.div_const 2)))
theorem urR (x rho : ℝ) (p v : aW) :
    fderiv ℝ (bLK x rho) p v =
      (-v 1 * (rho * Real.exp (-p 1))) • lO (p 0 / 2) +
        (v 0 / 2 * (rho * Real.exp (-p 1))) • aoc (p 0 / 2) := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := p)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := p)
  have hr := h1.neg.exp.const_mul rho
  have kF : HasFDerivAt (fun q : aW => q 0 / 2)
      ((1 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p := by
    simpa [div_eq_mul_inv, mul_comm] using h0.const_mul (1 / 2 : ℝ)
  have ht := (b4w (p 0 / 2)).hasFDerivAt.comp p kF
  have hh := (hasFDerivAt_const (g8 x 0) p).add (hr.smul ht)
  change HasFDerivAt (bLK x rho) _ p at hh
  rw [hh.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, neg_apply,
    EuclideanSpace.coe_proj, Function.comp_apply, Pi.neg_apply, smul_smul, zero_add]
  module
theorem ozz (x rho : ℝ) (p : aW) :
    (fderiv ℝ (bLK x rho) p).det = (rho * Real.exp (-p 1)) ^ 2 / 2 := by
  change LinearMap.det (fderiv ℝ (bLK x rho) p).toLinearMap = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    ContinuousLinearMap.coe_coe]
  change (fderiv ℝ (bLK x rho) p (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 0 *
      (fderiv ℝ (bLK x rho) p (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 1 -
    (fderiv ℝ (bLK x rho) p (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 0 *
      (fderiv ℝ (bLK x rho) p (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 1 = _
  simp only [urR]
  simp [EuclideanSpace.basisFun_apply, lO, aoc]
  nlinarith [congrArg (fun t : ℝ => (rho * Real.exp (-p 1)) ^ 2 * t)
    (Real.sin_sq_add_cos_sq (p 0 / 2))]
theorem k9I (x : ℝ) {rho : ℝ} (jD : 0 < rho) :
    InjOn (bLK x rho) S := by
  intro p hp q hq heq
  have hp' := (aZJ p).mp hp
  have hq' := (aZJ q).mp hq
  have hpT : (rho * Real.exp (-p 1), p 0 / 2) ∈ polarCoord.target := by
    change 0 < rho * Real.exp (-p 1) ∧ -Real.pi < p 0 / 2 ∧ p 0 / 2 < Real.pi
    unfold c9 at hp'
    exact ⟨by positivity, by linarith [Real.pi_pos], by linarith⟩
  have hqT : (rho * Real.exp (-q 1), q 0 / 2) ∈ polarCoord.target := by
    change 0 < rho * Real.exp (-q 1) ∧ -Real.pi < q 0 / 2 ∧ q 0 / 2 < Real.pi
    unfold c9 at hq'
    exact ⟨by positivity, by linarith [Real.pi_pos], by linarith⟩
  have fEo : polarCoord.symm (rho * Real.exp (-p 1), p 0 / 2) =
      polarCoord.symm (rho * Real.exp (-q 1), q 0 / 2) := by
    apply bl5.symm.injective
    rw [d3o, d3o]
    exact add_left_cancel heq
  have hpq := polarCoord.symm.injOn hpT hqT fEo
  have hangle := congrArg Prod.snd hpq
  have hr := mul_left_cancel₀ jD.ne' (congrArg Prod.fst hpq)
  have ju := neg_injective (Real.exp_injective hr)
  ext i
  fin_cases i
  · change p 0 / 2 = q 0 / 2 at hangle
    change p 0 = q 0
    linarith
  · exact ju
def cQC (x rho : ℝ) : Set aW :=
  (Metric.closedBall (g8 x 0) rho \
    Metric.closedBall (g8 x 0) (rho * Real.exp (-1))) ∩ {p | 0 < p 1}
theorem ozA (x : ℝ) {rho : ℝ} (jD : 0 < rho) :
    MapsTo (bLK x rho) S (cQC x rho) := by
  intro p hp
  have hc := (aZJ p).mp hp
  have hdist : dist (bLK x rho p) (g8 x 0) =
      rho * Real.exp (-p 1) := by
    rw [dist_eq_norm]
    change ‖g8 x 0 + (rho * Real.exp (-p 1)) • lO (p 0 / 2) -
      g8 x 0‖ = _
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      amC, mul_one]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Metric.mem_closedBall, hdist]
    exact mul_le_of_le_one_right jD.le (Real.exp_le_one_iff.mpr (by linarith [hc.2.2.1]))
  · rw [Metric.mem_closedBall, hdist, not_le]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith [hc.2.2.2])) jD
  · change 0 < 0 + (rho * Real.exp (-p 1)) * Real.sin (p 0 / 2)
    have hangle : p 0 / 2 ∈ Ioo (0 : ℝ) Real.pi := by
      unfold c9 at hc
      constructor <;> linarith
    simpa only [zero_add] using mul_pos (by positivity : 0 < rho * Real.exp (-p 1))
      (Real.sin_pos_of_pos_of_lt_pi hangle.1 hangle.2)
theorem urS {x rho : ℝ}
    (hx : rho < x) (hP : x + rho < c9) (hr : rho < 1) :
    cQC x rho ⊆ S := by
  intro p hp
  have hd := Metric.mem_closedBall.mp hp.1.1
  rw [dist_eq_norm] at hd
  have h0 := (PiLp.norm_apply_le (p - g8 x 0) 0).trans hd
  have h1 := (PiLp.norm_apply_le (p - g8 x 0) 1).trans hd
  change ‖p 0 - x‖ ≤ rho at h0
  change ‖p 1 - 0‖ ≤ rho at h1
  rw [Real.norm_eq_abs] at h0 h1
  apply (aZJ p).mpr
  have ha0 := (abs_le.mp h0)
  have ha1 := (abs_le.mp h1)
  exact ⟨by linarith [ha0.1], by linarith [ha0.2], hp.2, by linarith [ha1.2]⟩
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal NNReal
namespace PoincareMT.M64
open Poincare.Analysis.Sobolev.Weak
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem ovD
    (P : oY.ac5 F circumference) (t : ℝ)
    {c0 c1 : ℝ → P.charts.Point} (A : agw (P.flow.metric t) c0 c1)
    (hA : Qe (𝓡 2) (𝓡 (n + 1)) 1 A.map S)
    (L0 L1 : ℝ → ℝ) (hL0 : Qc L0) (hL1 : Qc L1)
    (hzero : ∀ x ∈ Icc (0 : ℝ) c9, P.circle.quotient (L0 x) = (c0 x).2)
    (hone : ∀ x ∈ Icc (0 : ℝ) c9, P.circle.quotient (L1 x) = (c1 x).2)
    {D : ℝ} (hdegree : L0 c9 = L0 0 + D) :
    ∃ (L : aW → ℝ) (k : ℤ),
      Qc L ∧ Qu ℝ 1 L S ∧ MemLp L 2 mu ∧
      (∀ i : Fin 2,
        MemLp (fun p => fderiv ℝ L p (EuclideanSpace.single i 1)) 2 mu ∧
        aaK i (fun p => fderiv ℝ L p (EuclideanSpace.single i 1)) L S) ∧
      (∀ p ∈ pJ, P.circle.quotient (L p) = (A.map p).2) ∧
      (∀ x ∈ Icc (0 : ℝ) c9, L (g8 x 0) = L0 x) ∧
      (∀ x ∈ Icc (0 : ℝ) c9,
        L (g8 x 1) = L1 x + k * circumference) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        L (g8 c9 s) = L (g8 0 s) + D) ∧
      (∀ phi : aW → ℝ, Qj ℝ 1 phi →
        (∫ p in S, phi p * fderiv ℝ L p e1) +
          (∫ p in S, fderiv ℝ phi p e1 * L p) =
            ∫ x in Icc (0 : ℝ) c9,
              phi (g8 x 1) * (L1 x + k * circumference) -
                phi (g8 x 0) * L0 x) ∧
      (∀ phi : aW → ℝ, Qj ℝ 1 phi →
        (∀ s ∈ Icc (0 : ℝ) 1,
          phi (g8 c9 s) = phi (g8 0 s)) →
        (∫ p in S, phi p * fderiv ℝ L p e0) +
          (∫ p in S, fderiv ℝ phi p e0 * L p) =
            D * ∫ s in Icc (0 : ℝ) 1, phi (g8 0 s)) := by
  obtain ⟨L, hL, csX, hquot, jG, -⟩ :=
    urI P t A hA L0 hL0 hzero
  have zO := urJ P t A hA L hL csX hquot
  have htop : ∀ x ∈ Icc (0 : ℝ) c9,
      P.circle.quotient (L1 x) = (A.map (g8 x 1)).2 := by
    intro x hx
    rw [A.bLx]
    exact hone x hx
  obtain ⟨k, j4⟩ := urK P.circle
    (fun p => (A.map p).2) L hL hquot L1 hL1 htop
  have hP : 0 ≤ c9 := by unfold c9; positivity
  have ajN : ∀ s ∈ Icc (0 : ℝ) 1,
      L (g8 c9 s) = L (g8 0 s) + D := by
    apply urL P.circle (fun p => (A.map p).2)
      L hL hquot
    · intro s _
      simpa only [zero_add] using congrArg Prod.snd (A.periodic 0 s)
    · rw [jG c9 ⟨hP, le_rfl⟩, jG 0 ⟨le_rfl, hP⟩]
      exact hdegree
  refine ⟨L, k, hL, csX, ox3 zO, ?_,
    hquot, jG, j4, ajN, ?_, ?_⟩
  · intro i
    let : IsFiniteMeasure mu := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono interior_subset).trans_lt aR3.measure_lt_top⟩
    exact ⟨(b0L isOpen_interior
      (zO.mono interior_subset) (EuclideanSpace.single i 1)).mono_exponent le_top,
      oyq zO i⟩
  · intro phi jw
    rw [oys zO jw]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [j4 x hx, jG x hx]
  · intro phi jw aDY
    rw [oyt zO jw, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [ajN s hs, aDY s hs]
    ring
end PoincareMT.M64
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
open Poincare.Analysis.Sobolev.bgM
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem urB
    {e : M → E} (hei : IsEmbedding e) {c0 c1 : ℕ → ℝ → M} {d0 d1 : ℝ → M}
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qc B)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ q, ‖B q‖ ≤ K)
    (hpos : ∀ q v, 0 ≤ B q v v) (hsymm : ∀ q v w, B q v w = B q w v)
    (A : ∀ j, amP (n := n) e (c0 j) (c1 j))
    (L : amP (n := n) e d0 d1) (i : Fin 2)
    {C : ℝ} (hC : ∀ j, ‖(A j).column i‖ ^ 2 ≤ C)
    (aaj : aLL (fun j => (A j).column i) (L.column i))
    (hlim : ∀ᵐ p ∂mu, Tendsto (fun j => (A j).map p) atTop (𝓝 (L.map p))) :
    (∫ p in S, B (L.map p) (L.column i p) (L.column i p)) ≤
      liminf (fun j => ∫ p in S, B ((A j).map p) ((A j).column i p)
        ((A j).column i p)) atTop := by
  have hC0 : 0 ≤ C := (sq_nonneg ‖(A 0).column i‖).trans (hC 0)
  apply ouW (fun j p => B ((A j).map p)) (fun p => B (L.map p))
    (fun j => hB.comp_aestronglyMeasurable ((A j).h7G hei))
    (hB.comp_aestronglyMeasurable (L.h7G hei)) hK
    (fun j => Eventually.of_forall fun p => hb ((A j).map p))
  · filter_upwards [hlim] with p hp
    exact (hB.tendsto _).comp hp
  · exact fun j => Eventually.of_forall fun p v => hpos ((A j).map p) v
  · exact fun j => Eventually.of_forall fun p v w => hsymm ((A j).map p) v w
  · exact aaj
  · intro j
    exact show ‖(A j).column i‖ ≤ Real.sqrt C by
      nlinarith [Real.sq_sqrt hC0, Real.sqrt_nonneg C, norm_nonneg ((A j).column i), hC j]
theorem uqX
    {e : M → E} (hei : IsEmbedding e) {c0 c1 : ℕ → ℝ → M} {d0 d1 : ℝ → M}
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qc B)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ q, ‖B q‖ ≤ K)
    (hpos : ∀ q v, 0 ≤ B q v v) (hsymm : ∀ q v w, B q v w = B q w v)
    {lo hi r0 : ℝ} (hlo : 0 < lo) (hr0 : r0 ∈ Icc lo hi)
    (r : ℕ → ℝ) (hr : ∀ j, r j ∈ Icc lo hi) (bOW : Tendsto r atTop (𝓝 r0))
    (A : ∀ j, amP (n := n) e (c0 j) (c1 j))
    (L : amP (n := n) e d0 d1)
    {C : ℝ} (hC : ∀ j i, ‖(A j).column i‖ ^ 2 ≤ C)
    (aaj : ∀ i, aLL (fun j => (A j).column i) (L.column i))
    (hlim : ∀ᵐ p ∂mu, Tendsto (fun j => (A j).map p) atTop (𝓝 (L.map p))) :
    L.anI B r0 ≤ liminf (fun j => (A j).anI B (r j)) atTop := by
  let q : Fin 2 → ℕ → ℝ := fun i j =>
    ∫ p in S, B ((A j).map p) ((A j).column i p) ((A j).column i p)
  have ckg (i : Fin 2) (j : ℕ) : 0 ≤ q i j := integral_nonneg fun p => hpos _ _
  have bj8 (i : Fin 2) (j : ℕ) : q i j ≤ K * C :=
    ((A j).ueB B hB hei hb i).trans
      (mul_le_mul_of_nonneg_left (hC j i) hK)
  have hcol (i : Fin 2) :
      (∫ p in S, B (L.map p) (L.column i p) (L.column i p)) ≤ liminf (q i) atTop :=
    urB hei B hB hK hb hpos hsymm A L i
      (fun j => hC j i) (aaj i) hlim
  have aqO (i : Fin 2) {w : ℕ → ℝ} {w0 W : ℝ}
      (fae : Tendsto w atTop (𝓝 w0)) (hw : ∀ j, 0 ≤ w j) (hw0 : 0 ≤ w0)
      (a8M : ∀ j, w j ≤ W) :
      w0 * (∫ p in S, B (L.map p) (L.column i p) (L.column i p)) ≤
        liminf (fun j => w j * q i j) atTop := by
    have hh : liminf w atTop * liminf (q i) atTop ≤
        liminf (fun j => w j * q i j) atTop := le_liminf_mul (Eventually.of_forall hw)
      (isBoundedUnder_of_eventually_le (Eventually.of_forall a8M))
      (Eventually.of_forall (ckg i))
      (isBoundedUnder_of_eventually_le (Eventually.of_forall (bj8 i))).isCoboundedUnder_ge
    rw [fae.liminf_eq] at hh
    exact (mul_le_mul_of_nonneg_left (hcol i) hw0).trans hh
  have hrpos (j : ℕ) : 0 < r j := hlo.trans_le (hr j).1
  have k9G : 0 < r0 := hlo.trans_le hr0.1
  have hinv (j : ℕ) : (r j)⁻¹ ≤ lo⁻¹ := (inv_le_inv₀ (hrpos j) hlo).mpr (hr j).1
  let W := max hi lo⁻¹
  have hW : 0 ≤ W := ((hlo.le.trans hr0.1).trans hr0.2).trans (le_max_left _ _)
  have hw0 (j : ℕ) : r j / 2 ≤ W := by
    have hh := (hr j).2.trans (le_max_left hi lo⁻¹)
    dsimp only [W]
    linarith [hrpos j]
  have hw1 (j : ℕ) : (r j)⁻¹ / 2 ≤ W := by
    have hh := (hinv j).trans (le_max_right hi lo⁻¹)
    dsimp only [W]
    linarith [inv_pos.mpr (hrpos j)]
  have h0 := aqO 0 (bOW.div_const 2)
    (fun j => div_nonneg (hrpos j).le (by norm_num))
    (div_nonneg k9G.le (by norm_num)) hw0
  have h1 := aqO 1 ((bOW.inv₀ k9G.ne').div_const 2)
    (fun j => div_nonneg (inv_nonneg.mpr (hrpos j).le) (by norm_num))
    (div_nonneg (inv_nonneg.mpr k9G.le) (by norm_num)) hw1
  let f0 := fun j => (r j / 2) * q 0 j
  let f1 := fun j => ((r j)⁻¹ / 2) * q 1 j
  have urC (j : ℕ) : 0 ≤ f0 j :=
    mul_nonneg (div_nonneg (hrpos j).le (by norm_num)) (ckg 0 j)
  have urD (j : ℕ) : 0 ≤ f1 j :=
    mul_nonneg (div_nonneg (inv_nonneg.mpr (hrpos j).le) (by norm_num)) (ckg 1 j)
  have jvG (j : ℕ) : f0 j ≤ W * (K * C) :=
    mul_le_mul (hw0 j) (bj8 0 j) (ckg 0 j) hW
  have urE (j : ℕ) : f1 j ≤ W * (K * C) :=
    mul_le_mul (hw1 j) (bj8 1 j) (ckg 1 j) hW
  have hsum (j : ℕ) : f0 j + f1 j = (A j).anI B (r j) :=
    ((A j).gt5 B hB hei hb (r j)).symm
  calc
    _ = (r0 / 2) * (∫ p in S, B (L.map p) (L.column 0 p) (L.column 0 p)) +
        (r0⁻¹ / 2) * (∫ p in S, B (L.map p) (L.column 1 p) (L.column 1 p)) :=
      L.gt5 B hB hei hb r0
    _ ≤ liminf f0 atTop + liminf f1 atTop := add_le_add h0 h1
    _ ≤ liminf (fun j => f0 j + f1 j) atTop := le_liminf_add
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall urC))
      (isBoundedUnder_of_eventually_le (Eventually.of_forall jvG))
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall urD))
      (isBoundedUnder_of_eventually_le (Eventually.of_forall urE)).isCoboundedUnder_ge
    _ = _ := by simp only [hsum]
end PoincareMT.M64
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
open Poincare.Analysis.Sobolev.bgM
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [CompactSpace M] [T2Space M]
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "nu" => volume.restrict (Icc (0 : ℝ) c9)
private theorem urF
    (e : M → E) (he : Qn (𝓡 n) (𝓡 m) 1 e) (hei : IsEmbedding e)
    (yA : q6.aKE (n := n) e) {c0 c1 : ℕ → ℝ → M}
    (A : ∀ j, amP (n := n) e (c0 j) (c1 j))
    (v : aW → M) (W : Lp E 2 mu) (i : Fin 2)
    (aaj : aLL (fun j => (A j).column i) W)
    (hlim : ∀ᵐ p ∂mu, Tendsto (fun j => (A j).map p) atTop (𝓝 (v p))) :
    ∀ᵐ p ∂mu, W p ∈ range (mfderiv (𝓡 n) (𝓡 m) e (v p)) := by
  obtain ⟨P, K, hP, hK, hb, hfix, hrange⟩ := ov1 e he yA
  let R := fun j p => ContinuousLinearMap.id ℝ E - P ((A j).map p)
  let R0 := fun p => ContinuousLinearMap.id ℝ E - P (v p)
  have hR (j : ℕ) : AEStronglyMeasurable (R j) mu :=
    aestronglyMeasurable_const.sub
      (hP.comp_aestronglyMeasurable ((A j).h7G hei))
  have hbound (j : ℕ) : ∀ᵐ p ∂mu, ‖R j p‖ ≤ 1 + K := Eventually.of_forall fun p =>
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le (hb _))
  have dPm : ∀ᵐ p ∂mu, Tendsto (fun j => R j p) atTop (𝓝 (R0 p)) := by
    filter_upwards [hlim] with p hp
    exact tendsto_const_nhds.sub ((hP.tendsto _).comp hp)
  have hzero (j : ℕ) : ∀ᵐ p ∂mu, R j p ((A j).column i p) = 0 := by
    filter_upwards [(A j).tangent i] with p hp
    obtain ⟨w, hw⟩ := hp
    change (A j).column i p - P ((A j).map p) ((A j).column i p) = 0
    have nT : P ((A j).map p) ((A j).column i p) = (A j).column i p := by
      rw [← hw]
      exact hfix _ _
    exact sub_eq_zero.mpr nT.symm
  have hz := ouZ R R0 hR (by positivity : 0 ≤ 1 + K)
    hbound dPm aaj hzero
  filter_upwards [hz] with p hp
  change W p - P (v p) (W p) = 0 at hp
  have heq : P (v p) (W p) = W p := (sub_eq_zero.mp hp).symm
  simpa only [heq] using hrange (v p) (W p)
theorem uq7
    (e : M → E) (he : Qn (𝓡 n) (𝓡 m) 1 e) (hei : IsClosedEmbedding e)
    (yA : q6.aKE (n := n) e) {c0 c1 : ℕ → ℝ → M}
    (hc0 : ∀ j, Qc (c0 j)) (hc1 : ∀ j, Qc (c1 j))
    {d0 d1 : ℝ → M}
    (dOw : ∀ᵐ x ∂volume, Tendsto (fun j => c0 j x) atTop (𝓝 (d0 x)))
    (hX8 : ∀ᵐ x ∂volume, Tendsto (fun j => c1 j x) atTop (𝓝 (d1 x)))
    (A : ∀ j, amP (n := n) e (c0 j) (c1 j))
    {C : ℝ} (hC : ∀ j i, ‖(A j).column i‖ ^ 2 ≤ C) :
    ∃ (k : ℕ → ℕ) (L : amP (n := n) e d0 d1),
      StrictMono k ∧ Tendsto (fun j => (A (k j)).value) atTop (𝓝 L.value) ∧
      (∀ i, aLL (fun j => (A (k j)).column i) (L.column i)) ∧
      ∀ᵐ p ∂mu, Tendsto (fun j => (A (k j)).map p) atTop (𝓝 (L.map p)) := by
  classical
  obtain ⟨R, hR⟩ := (isCompact_range he.continuous).isBounded.exists_norm_le
  have hnorm (j : ℕ) (i : Fin 2) : (∫ p in S, ‖(A j).column i p‖ ^ 2) ≤ C := by
    rw [← caw.eqZ]
    exact hC j i
  obtain ⟨k, U, W, hk, awx, aaj, hae⟩ := unm
    (fun j => e ∘ (A j).map) (fun j i => (A j).column i)
    (fun j => (A j).a5r) (fun j i => Lp.memLp ((A j).column i))
    (fun j i b => (A j).bIp i b) (fun _ _ => hR _ (mem_range_self _)) hnorm
  simp only [Lp.toLp_coeFn] at aaj
  have ozv : aLL (fun j => (A (k j)).value) U :=
    fun T => (T.continuous.tendsto U).comp awx
  have htarget : ∀ᵐ p ∂mu, U p ∈ range e := by
    filter_upwards [hae] with p hp
    exact hei.isClosed_range.mem_of_tendsto hp
      (Eventually.of_forall fun j => mem_range_self ((A (k j)).map p))
  let v : aW → M := fun p =>
    if hp : U p ∈ range e then Classical.choose hp else (A 0).map 0
  have hev : ∀ᵐ p ∂mu, e (v p) = U p := by
    filter_upwards [htarget] with p hp
    simp only [v, dif_pos hp]
    exact Classical.choose_spec hp
  have hlim : ∀ᵐ p ∂mu, Tendsto (fun j => (A (k j)).map p) atTop (𝓝 (v p)) := by
    filter_upwards [hae, hev] with p hp hpv
    apply hei.isEmbedding.tendsto_nhds_iff.mpr
    rw [hpv]
    exact hp
  have hv : MemLp (e ∘ v) 2 mu := (Lp.memLp U).ae_eq (EventuallyEq.symm hev)
  have azZ (i : Fin 2) : ∀ᵐ p ∂mu, W i p ∈ range (mfderiv (𝓡 n) (𝓡 m) e (v p)) :=
    urF e he hei.isEmbedding yA (fun j => A (k j))
      v (W i) i (aaj i) hlim
  have hpartial (i : Fin 2) (b : Fin m) :
      Poincare.Analysis.Sobolev.Weak.aaK i
        (fun p => W i p b) (fun p => e (v p) b) S := by
    apply bWv
      ((EventuallyEq.symm hev).mono fun _ hp => congrArg (fun x : E => x b) hp)
      EventuallyEq.rfl
    apply une ozv (aaj i) i b
    intro j
    exact bWv
      ((A (k j)).a5r.coeFn_toLp.symm.mono
        fun _ hp => congrArg (fun x : E => x b) hp) EventuallyEq.rfl ((A (k j)).bIp i b)
  have af3 (phi : aW → ℝ) (i : Fin 2)
      (jw : Qj ℝ 1 phi) {c : ℕ → E} {c' : E}
      (hc : Tendsto c atTop (𝓝 c'))
      (hseq : ∀ j, (∫ p in S, phi p • (A (k j)).column i p) +
        (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) • e ((A (k j)).map p)) = c j) :
      (∫ p in S, phi p • W i p) +
        (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) • e (v p)) = c' := by
    have urG (j : ℕ) : (∫ p in S, phi p • (A (k j)).column i p) +
        (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) • (A (k j)).value p) = c j := by
      convert hseq j using 2
      apply integral_congr_ae
      filter_upwards [(A (k j)).a5r.coeFn_toLp] with p hp
      exact congrArg (fun x : E => fderiv ℝ phi p (EuclideanSpace.single i 1) • x) hp
    have hh := urA ozv (aaj i) i phi jw hc urG
    convert hh using 2
    apply integral_congr_ae
    filter_upwards [hev] with p hp
    exact congrArg (fun x : E => fderiv ℝ phi p (EuclideanSpace.single i 1) • x) hp
  have htrace (phi : aW → ℝ) (jw : Qj ℝ 1 phi) :
      Tendsto (fun j => ∫ x in Icc (0 : ℝ) c9,
        phi (g8 x 1) • e (c1 (k j) x) -
          phi (g8 x 0) • e (c0 (k j) x)) atTop
        (𝓝 (∫ x in Icc (0 : ℝ) c9,
          phi (g8 x 1) • e (d1 x) - phi (g8 x 0) • e (d0 x))) := by
    have hp (s : ℝ) : Qc (fun x => phi (g8 x s)) := by
      apply jw.continuous.comp
      unfold g8
      fun_prop
    apply tendsto_integral_of_dominated_convergence
      (fun x => (‖phi (g8 x 1)‖ + ‖phi (g8 x 0)‖) * R)
    · intro j
      exact (((hp 1).smul (he.continuous.comp (hc1 (k j)))).sub
        ((hp 0).smul (he.continuous.comp (hc0 (k j))))).aestronglyMeasurable
    · exact (((hp 1).norm.add (hp 0).norm).mul continuous_const).integrableOn_Icc
    · intro j
      apply Eventually.of_forall
      intro x
      calc
        _ ≤ ‖phi (g8 x 1) • e (c1 (k j) x)‖ +
            ‖phi (g8 x 0) • e (c0 (k j) x)‖ := norm_sub_le _ _
        _ = ‖phi (g8 x 1)‖ * ‖e (c1 (k j) x)‖ +
            ‖phi (g8 x 0)‖ * ‖e (c0 (k j) x)‖ := by rw [norm_smul, norm_smul]
        _ ≤ ‖phi (g8 x 1)‖ * R + ‖phi (g8 x 0)‖ * R :=
          add_le_add (mul_le_mul_of_nonneg_left (hR _ (mem_range_self _)) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (hR _ (mem_range_self _)) (norm_nonneg _))
        _ = _ := by ring
    · filter_upwards [ae_restrict_of_ae dOw, ae_restrict_of_ae hX8] with x hx0 hx1
      exact (tendsto_const_nhds.smul
        ((he.continuous.tendsto _).comp (hx1.comp hk.tendsto_atTop))).sub
          (tendsto_const_nhds.smul
            ((he.continuous.tendsto _).comp (hx0.comp hk.tendsto_atTop)))
  let L : amP (n := n) e d0 d1 :=
    { map := v
      a5r := hv
      column := W
      tangent := azZ
      bIp := hpartial
      boundary := fun phi jw => af3 phi 1 jw (htrace phi jw)
        (fun j => (A (k j)).boundary phi jw)
      aAh := fun phi jw ajN => af3 phi 0 jw tendsto_const_nhds
        (fun j => (A (k j)).aAh phi jw ajN) }
  have hvalue : L.value = U := by
    apply Lp.ext
    exact hv.coeFn_toLp.trans hev
  refine ⟨k, L, hk, ?_, aaj, hlim⟩
  rwa [hvalue]
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Metric Topology
open scoped ContDiff
namespace PoincareMT
open Proofs.lT Poincare.Analysis.Sobolev.Weak
local notation "S" => ball (0 : aW) 1
local notation "mu" => volume.restrict S
theorem ozi
    {u : aW → ℝ} {V : Fin 2 → aW → ℝ}
    (hu : MemLp u 2 mu) (hV : ∀ i, MemLp (V i) 2 mu)
    (hw : ∀ i, aaK i (V i) u S) (hc : Qc u)
    (phi : aW → ℝ) (jw : Qj ℝ 1 phi) (i : Fin 2) :
    (∫ p in S, phi p * V i p) +
      (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) * u p) =
      ∫ t in Icc (-Real.pi) Real.pi,
        lO t i * (phi (lO t) * u (lO t)) := by
  let U : aW → Qa ℝ (Fin 1) :=
    fun p => (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => u p)
  let W : Fin 2 → aW → Qa ℝ (Fin 1) :=
    fun i p => (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => V i p)
  have hU : MemLp U 2 mu := MemLp.of_eval_piLp (fun _ => hu)
  have hW (i : Fin 2) : MemLp (W i) 2 mu := MemLp.of_eval_piLp (fun _ => hV i)
  have hUc : Qc U :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp (continuous_pi fun _ => hc)
  have alh := uoS U W hU hW
    (fun i _ => hw i) hUc.continuousOn phi jw i
  have af3 {f : aW → ℝ} (hf : Qc f) : MemLp f 2 mu := by
    apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    exact (hf.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : aW) 1) |>.mono_set ball_subset_closedBall
  have hIV := bLJ (hW i) (af3 jw.continuous)
  have hIU := bLJ hU (af3
    ((jw.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := EuclideanSpace.single i 1))))
  have hIR : IntegrableOn (fun t : ℝ => lO t i •
      (phi (lO t) • U (lO t))) (Icc (-Real.pi) Real.pi) :=
    (((EuclideanSpace.proj i).continuous.comp aDi.continuous).smul
      ((jw.continuous.comp aDi.continuous).smul
        (hUc.comp aDi.continuous))).continuousOn.integrableOn_compact
      isCompact_Icc
  let T : Qa ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have r8 := congrArg T alh
  simp only [map_add] at r8
  rw [← T.integral_comp_comm hIV, ← T.integral_comp_comm hIU,
    ← T.integral_comp_comm hIR] at r8
  simpa +instances only [T, Function.comp_apply, map_smul, EuclideanSpace.coe_proj,
    U, W, smul_eq_mul] using! r8
theorem uqU
    {u : aW → ℝ} {V : Fin 2 → aW → ℝ}
    (hu : MemLp u 2 mu) (hV : ∀ i, MemLp (V i) 2 mu)
    (hw : ∀ i, aaK i (V i) u S) (hc : Qc u)
    (a : aW) {r : ℝ} (hr : 0 < r)
    (phi : aW → ℝ) (jw : Qj ℝ 1 phi) (i : Fin 2) :
    (∫ p in ball a r, phi p * (r⁻¹ * V i (czV a r p))) +
      (∫ p in ball a r, fderiv ℝ phi p (EuclideanSpace.single i 1) *
        u (czV a r p)) =
      r * ∫ t in Icc (-Real.pi) Real.pi,
        lO t i * (phi (a + r • lO t) * u (lO t)) := by
  let psi := fun z : aW => phi (a + r • z)
  have aad : Qj ℝ 1 psi :=
    jw.comp (contDiff_const.add (contDiff_id.const_smul r))
  have hd (z : aW) : fderiv ℝ psi z (EuclideanSpace.single i 1) =
      r * fderiv ℝ phi (a + r • z) (EuclideanSpace.single i 1) := by
    rw [show psi = (fun z : aW => phi (a + r • z)) from rfl, q6.dxz]
    rfl
  have hleft : (∫ p in ball a r, phi p * (r⁻¹ * V i (czV a r p))) =
      r * ∫ z in S, psi z * V i z := by
    rw [h7d _ a hr, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [h7c a hr, smul_eq_mul, psi]
    field_simp [hr.ne']
  have hright : (∫ p in ball a r, fderiv ℝ phi p (EuclideanSpace.single i 1) *
      u (czV a r p)) =
      r * ∫ z in S, fderiv ℝ psi z (EuclideanSpace.single i 1) * u z := by
    rw [h7d _ a hr, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [h7c a hr, hd, smul_eq_mul]
    ring
  rw [hleft, hright, ← mul_add, ozi hu hV hw hc psi aad i]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Bundle
open scoped Manifold ContDiff Topology Bundle ENNReal
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
theorem uf9 {f : aW → M} {p : aW}
    (hf : Qq (𝓡 2) (𝓡 n) f p) :
    mfderiv (𝓡 2) (𝓡 n) f p (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s => f (g8 (p 0) s)) (p 1) 1 := by
  have w8 : Qo (g8 (p 0))
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) (p 1) := by
    convert cZT (p 0) (p 1) using 1
    ext i
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have hp : g8 (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl
  have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (g8 (p 0)) (p 1) 1 =
      EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using! w8.deriv
  have hc := mfderiv_comp_apply_of_eq (p 1) hf
    w8.differentiableAt.mdifferentiableAt hp (1 : ℝ)
  rw [hd] at hc
  exact hc.symm
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
def a4b : aW ≃ₜ aW :=
  aPu.toHomeomorph.trans (Homeomorph.addLeft (g8 0 1))
theorem fKh (p : aW) :
    a4b p = g8 0 1 + aPu p := rfl
theorem cZX (x s : ℝ) :
    a4b (g8 x s) = g8 x (1 - s) := by
  ext i
  fin_cases i <;> simp [fKh, cOz, g8,
    sub_eq_add_neg]
theorem k8F : Function.Involutive a4b := by
  intro p
  ext i
  fin_cases i <;> simp [fKh, cOz, g8]
theorem eM1 : Qj ℝ ∞ a4b :=
  contDiff_const.add aPu.toContinuousLinearEquiv.contDiff
theorem k7N :
    a4b ⁻¹' interior pJ = interior pJ := by
  ext p
  simp only [mem_preimage, aZJ, fKh,
    PiLp.add_apply, cOz, g8, Matrix.cons_val_zero,
    Matrix.cons_val_one, ite_true, zero_add,
    show (1 : Fin 2) ≠ 0 from by decide, ite_false]
  constructor <;> rintro ⟨h0, hP, h1, h2⟩ <;> exact ⟨h0, hP, by linarith, by linarith⟩
theorem umB :
    MeasurePreserving a4b volume volume :=
  (measurePreserving_add_left (volume : Measure aW) (g8 0 1)).comp
    aPu.measurePreserving
theorem dPZ :
    MeasurePreserving a4b
      (volume.restrict (interior pJ))
      (volume.restrict (interior pJ)) := by
  have h := umB.restrict_preimage_emb
    a4b.measurableEmbedding (interior pJ)
  rwa [k7N] at h
theorem k8G
    {E : Type*} [Qm E] [Qs ℝ E] [Qy E]
    (f : aW → E) :
    (∫ p in interior pJ, f (a4b p)) =
      ∫ p in interior pJ, f p :=
  dPZ.integral_comp
    a4b.measurableEmbedding f
theorem umC
    {E : Type*} [Qm E] [Qs ℝ E]
    {f : aW → E} (hf : Differentiable ℝ f) (p : aW) (i : Fin 2) :
    fderiv ℝ (f ∘ a4b) p (EuclideanSpace.single i 1) =
      (if i = 0 then (1 : ℝ) else -1) •
        fderiv ℝ f (a4b p) (EuclideanSpace.single i 1) := by
  have aCw : HasFDerivAt a4b
      aPu.toContinuousLinearEquiv.toContinuousLinearMap p :=
    aPu.toContinuousLinearEquiv.hasFDerivAt.const_add (g8 0 1)
  rw [fderiv_comp p (hf _) aCw.differentiableAt, ContinuousLinearMap.comp_apply, aCw.fderiv]
  have hb : aPu (EuclideanSpace.single i 1) =
      (if i = 0 then (1 : ℝ) else -1) • EuclideanSpace.single i 1 := by
    ext j
    fin_cases i <;> fin_cases j <;> simp [cOz]
  change fderiv ℝ f (a4b p) (aPu (EuclideanSpace.single i 1)) = _
  rw [hb, map_smul]
theorem fey
    {E : Type*} [Qm E] [Qs ℝ E] [Qy E]
    (u V : aW → E) {phi : aW → ℝ} (hp : Qj ℝ 1 phi) (i : Fin 2) :
    (∫ p in interior pJ, phi p •
      ((if i = 0 then (1 : ℝ) else -1) • V (a4b p))) +
      (∫ p in interior pJ,
        fderiv ℝ phi p (EuclideanSpace.single i 1) • u (a4b p)) =
      (if i = 0 then (1 : ℝ) else -1) •
        ((∫ p in interior pJ, (phi ∘ a4b) p • V p) +
          ∫ p in interior pJ,
            fderiv ℝ (phi ∘ a4b) p (EuclideanSpace.single i 1) • u p) := by
  rw [smul_add]
  congr 1
  · calc
      _ = ∫ p in interior pJ, (if i = 0 then (1 : ℝ) else -1) •
          ((phi ∘ a4b) (a4b p) •
            V (a4b p)) := by
        apply integral_congr_ae
        filter_upwards [] with p
        simp only [Function.comp_apply]
        rw [k8F p]
        exact smul_comm (phi p) (if i = 0 then (1 : ℝ) else -1) (V (a4b p))
      _ = ∫ p in interior pJ, (if i = 0 then (1 : ℝ) else -1) •
          ((phi ∘ a4b) p • V p) :=
        k8G (fun p =>
          (if i = 0 then (1 : ℝ) else -1) • ((phi ∘ a4b) p • V p))
      _ = _ := integral_smul _ _
  · calc
      _ = ∫ p in interior pJ, (if i = 0 then (1 : ℝ) else -1) •
          (fderiv ℝ (phi ∘ a4b) (a4b p)
            (EuclideanSpace.single i 1) • u (a4b p)) := by
        apply integral_congr_ae
        filter_upwards [] with p
        rw [umC (hp.differentiable (by simp)),
          k8F]
        split_ifs <;> simp
      _ = ∫ p in interior pJ, (if i = 0 then (1 : ℝ) else -1) •
          (fderiv ℝ (phi ∘ a4b) p (EuclideanSpace.single i 1) • u p) :=
        k8G (fun p => (if i = 0 then (1 : ℝ) else -1) •
          (fderiv ℝ (phi ∘ a4b) p (EuclideanSpace.single i 1) • u p))
      _ = _ := integral_smul _ _
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff
namespace PoincareMT
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "nu" => volume.restrict (Icc (0 : ℝ) c9)
local notation "sigma" => volume.restrict (Icc (0 : ℝ) 1)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
local instance : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr
  ((measure_mono interior_subset).trans_lt aR3.measure_lt_top).ne
theorem ue8
    {f d : aW → ℝ} {b0 b1 : ℝ → ℝ}
    (hf : Integrable f mu) (hd2 : MemLp d 2 mu)
    (hfs : Qu ℝ 1 f S)
    (b4M : d =ᵐ[mu] (fun p => fderiv ℝ f p e1))
    (k7n : ∀ᵐ x ∂nu, (∫ s in Icc (0 : ℝ) 1,
      f (g8 x s) + (s - 1) * d (g8 x s)) = b0 x)
    (k7o : ∀ᵐ x ∂nu, (∫ s in Icc (0 : ℝ) 1,
      f (g8 x s) + s * d (g8 x s)) = b1 x) :
    ∀ᵐ x ∂nu, ∀ s ∈ Ioo (0 : ℝ) 1,
      f (g8 x s) - b0 x = ∫ t in (0 : ℝ)..s, d (g8 x t) ∧
      b1 x - f (g8 x s) = ∫ t in s..(1 : ℝ), d (g8 x t) := by
  have c7G : Integrable (fun p => d p ^ 2) mu := by
    simpa only [Real.norm_eq_abs, sq_abs] using hd2.norm.integrable_sq
  have hd : Integrable d mu := hd2.integrable (by norm_num)
  have ufp := bO0.integrable_comp_of_integrable c7G
  have ufq := bO0.integrable_comp_of_integrable hd
  have ae0S := bO0.integrable_comp_of_integrable hf
  have ufr := bO0.quasiMeasurePreserving.ae b4M
  have ufs := Measure.ae_ae_of_ae_prod ufr
  have hinter : ∀ᵐ x ∂nu, x ∈ Ioo (0 : ℝ) c9 := by
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)))]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [k7n, k7o, ufs, ufq.prod_right_ae,
    ufp.prod_right_ae, hinter] with x hx0 hx1 hxe hdi ouV c9Z
  have dAk : IntegrableOn (fun t => d (g8 x t))
      (Icc (0 : ℝ) 1) volume := by
    change IntegrableOn (fun t => d (g8 x t)) (Icc (0 : ℝ) 1) volume at hdi
    exact hdi
  have uft : IntegrableOn (fun t => d (g8 x t) ^ 2)
      (Icc (0 : ℝ) 1) volume := by
    change IntegrableOn (fun t => d (g8 x t) ^ 2) (Icc (0 : ℝ) 1) volume at ouV
    exact ouV
  have hxe' : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      d (g8 x t) =
        fderiv ℝ f (g8 x t) e1 := by
    simpa only [Function.comp_apply] using hxe
  have k7w : IntegrableOn (fun t => fderiv ℝ f (g8 x t) e1)
      (Icc (0 : ℝ) 1) volume := dAk.congr hxe'
  have ae0T : IntegrableOn (fun t => (fderiv ℝ f (g8 x t) e1) ^ 2)
      (Icc (0 : ℝ) 1) volume := by
    apply uft.congr
    filter_upwards [hxe'] with t ht
    rw [ht]
  have hdx : Qx (fun t => fderiv ℝ f (g8 x t) e1)
      volume 0 1 := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr k7w
  have hder (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      Qo (fun s => f (g8 x s))
        (fderiv ℝ f (g8 x t) e1) t := by
    have hp : g8 x t ∈ S :=
      (aZJ _).mpr ⟨c9Z.1, c9Z.2, ht.1, ht.2⟩
    have hc := (hfs.contDiffAt (isOpen_interior.mem_nhds hp)).differentiableAt (by simp)
    have hcomp := hc.hasFDerivAt.comp_hasDerivAt t
      (cZT x t)
    exact hcomp
  have k7p : (∫ s in Icc (0 : ℝ) 1,
      f (g8 x s) + (s - 1) * fderiv ℝ f (g8 x s) e1) = b0 x := by
    calc
      _ = ∫ s in Icc (0 : ℝ) 1,
          f (g8 x s) + (s - 1) * d (g8 x s) := by
            apply integral_congr_ae
            filter_upwards [hxe'] with s hs
            rw [hs]
      _ = b0 x := hx0
  have k7q : (∫ s in Icc (0 : ℝ) 1,
      f (g8 x s) + s * fderiv ℝ f (g8 x s) e1) = b1 x := by
    calc
      _ = ∫ s in Icc (0 : ℝ) 1,
          f (g8 x s) + s * d (g8 x s) := by
            apply integral_congr_ae
            filter_upwards [hxe'] with s hs
            rw [hs]
      _ = b1 x := hx1
  obtain ⟨F, hF, hFeq, fKb, hF0, hF1⟩ :=
    ufu hder hdx
  have k7x : F 0 = b0 x := hF0.symm.trans k7p
  have ufv : F 1 = b1 x := hF1.symm.trans k7q
  intro s hs
  have hfs := hFeq hs
  have hfs' : F s = f (g8 x s) := by simpa using hfs
  have hleft : f (g8 x s) - b0 x =
      ∫ t in (0 : ℝ)..s, d (g8 x t) := by
    have hprim := fKb s
    rw [hfs', k7x] at hprim
    have ufw : uIoc (0 : ℝ) s ⊆ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le hs.1.le]
      exact Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs.2.le)
    have k7y : ∀ᵐ t ∂volume.restrict (uIoc (0 : ℝ) s),
        d (g8 x t) = fderiv ℝ f (g8 x t) e1 :=
      ae_restrict_of_ae_restrict_of_subset ufw hxe'
    have hi := intervalIntegral.integral_congr_ae_restrict k7y
    rw [← hi] at hprim
    linarith [hprim]
  have hright : b1 x - f (g8 x s) =
      ∫ t in s..(1 : ℝ), d (g8 x t) := by
    have fek : Qx (fun t => fderiv ℝ f (g8 x t) e1)
        volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1.le).mpr
        (k7w.mono_set (Icc_subset_Icc le_rfl hs.2.le))
    have gua : Qx (fun t => fderiv ℝ f (g8 x t) e1)
        volume s 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.2.le).mpr
        (k7w.mono_set (Icc_subset_Icc hs.1.le le_rfl))
    have hadd := intervalIntegral.integral_add_adjacent_intervals fek gua
    have b4q : ∫ t in (0 : ℝ)..1,
        fderiv ℝ f (g8 x t) e1 = b1 x - b0 x := by
      linarith [fKb 1, ufv, k7x]
    rw [b4q] at hadd
    have k7y : ∀ᵐ t ∂volume.restrict (uIoc s (1 : ℝ)),
        d (g8 x t) = fderiv ℝ f (g8 x t) e1 :=
      ae_restrict_of_ae_restrict_of_subset
        (by
          rw [uIoc_of_le hs.2.le]
          exact Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1.le le_rfl)) hxe'
    have hi := intervalIntegral.integral_congr_ae_restrict k7y
    rw [← hi] at hadd
    have hprim := fKb s
    rw [hfs', k7x] at hprim
    linarith
  constructor
  · exact hleft
  · exact hright
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Bundle
open scoped Topology Manifold ContDiff
namespace PoincareMT.agK
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {m n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin m)
theorem ujA
    (g : RiemannianMetric n M) {f : E → M} {U : Set E} (hU : IsOpen U)
    (hf : Qe (𝓡 m) (𝓡 n) 1 f U)
    {u : Plane → E} {v : ℕ → Plane → E} {x : Plane}
    (hu : Qi ℝ u x) (hv : ∀ j, Qi ℝ (v j) x)
    (huU : u x ∈ U) (hvU : ∀ j, v j x ∈ U)
    (hval : Tendsto (fun j => v j x) atTop (𝓝 (u x)))
    (hcol : ∀ i : Fin 2, Tendsto
      (fun j => fderiv ℝ (v j) x (EuclideanSpace.single i 1)) atTop
      (𝓝 (fderiv ℝ u x (EuclideanSpace.single i 1)))) (i k : Fin 2) :
    Tendsto (fun j => xZ g (f ∘ v j) x i k) atTop
      (𝓝 (xZ g (f ∘ u) x i k)) := by
  let : Bundle.RiemannianBundle (Qk (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qk (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let B := fun p : E × (E × E) =>
    g.inner (f p.1) (mfderiv (𝓡 m) (𝓡 n) f p.1 p.2.1)
      (mfderiv (𝓡 m) (𝓡 n) f p.1 p.2.2)
  have hB : Qh B (U ×ˢ univ) := q6.kJS hU hf
  have hb := (hB.continuousAt ((hU.prod isOpen_univ).mem_nhds
    (show (u x, fderiv ℝ u x (EuclideanSpace.single i 1),
      fderiv ℝ u x (EuclideanSpace.single k 1)) ∈ U ×ˢ univ from ⟨huU, mem_univ _⟩))).tendsto
  have hlim := hb.comp (hval.prodMk_nhds ((hcol i).prodMk_nhds (hcol k)))
  have heq (w : Plane → E) (hw : Qi ℝ w x) (hwU : w x ∈ U) :
      xZ g (f ∘ w) x i k =
        B (w x, fderiv ℝ w x (EuclideanSpace.single i 1),
          fderiv ℝ w x (EuclideanSpace.single k 1)) := by
    have hfd := (hf.contMDiffAt (hU.mem_nhds hwU)).mdifferentiableAt one_ne_zero
    simp only [xZ, mfderiv_comp x hfd
      (mdifferentiableAt_iff_differentiableAt.mpr hw), mfderiv_eq_fderiv,
      EuclideanSpace.basisFun_apply, ContinuousLinearMap.comp_apply, B,
      Function.comp_apply]
    rfl
  have heqv : (fun j => xZ g (f ∘ v j) x i k) =
      B ∘ (fun j => (v j x, fderiv ℝ (v j) x (EuclideanSpace.single i 1),
        fderiv ℝ (v j) x (EuclideanSpace.single k 1))) :=
    funext fun j => heq (v j) (hv j) (hvU j)
  rw [heqv, heq u hu huU]
  exact hlim
theorem ujB
    (g : RiemannianMetric n M) {f : E → M} {U : Set E} (hU : IsOpen U)
    (hf : Qe (𝓡 m) (𝓡 n) 1 f U)
    {u : Plane → E} {v : ℕ → Plane → E} {x : Plane}
    (hu : Qi ℝ u x) (hv : ∀ j, Qi ℝ (v j) x)
    (huU : u x ∈ U) (hvU : ∀ j, v j x ∈ U)
    (hval : Tendsto (fun j => v j x) atTop (𝓝 (u x)))
    (hcol : ∀ i : Fin 2, Tendsto
      (fun j => fderiv ℝ (v j) x (EuclideanSpace.single i 1)) atTop
      (𝓝 (fderiv ℝ u x (EuclideanSpace.single i 1)))) :
    Tendsto (fun j => abV g (f ∘ v j) x) atTop
      (𝓝 (abV g (f ∘ u) x)) := by
  have hg := ujA g hU hf hu hv huU hvU hval hcol
  have hd := ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))
  simpa only [abV, Matrix.det_fin_two] using
    ((show Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) from tendsto_const_nhds).max hd).sqrt
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
open aO.Dirichlet
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem uj2 {H : Plane → ℝ}
    (hHs : Qe (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0) :
    Qh (b5y D H) ajY := by
  have hdu := (eq9 hHs).continuousOn_fderiv_of_isOpen
    bO2 (by simp)
  have hb := (h7h D hHs ab7).1.continuousOn
  exact ((hdu.clm_apply continuousOn_const).mul (hb.clm_apply continuousOn_const)).sub
    ((hdu.clm_apply continuousOn_const).mul (hb.clm_apply continuousOn_const))
theorem uj3 (w : aeI D aaP)
    {H : Plane → ℝ} (hHs : Qe (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (aXS : H =ᵐ[g.e6.restrict aaP]
      (cfP D aaP bcb
        bqx bs5 w : Plane → ℝ))
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0) :
    ∃ r ∈ Ioo (1 : ℝ) 2, ∃ s ∈ Ioo (1 : ℝ) 2,
      r < s ∧ bSC D H r < bSC D H s := by
  let J := b5y D H
  have hJc := uj2 D hHs ab7
  obtain ⟨hI, -, mo⟩ := ju1 D w hHs aXS
  have hn : 0 ≤ᵐ[volume.restrict (Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1)] J := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
    exact h7l D hHs hz.1
  have hsupport := (setIntegral_pos_iff_support_of_nonneg_ae hn hI).mp mo
  obtain ⟨z, hzJ, hz⟩ := nonempty_of_measure_ne_zero hsupport.ne'
  have k8i : 0 < J z := by
    have uj4 := h7l D hHs hz.1
    exact lt_of_le_of_ne uj4 (Ne.symm hzJ)
  obtain ⟨r, hr1, hrz⟩ := exists_between hz.1.1
  obtain ⟨s, hzs, hs2⟩ := exists_between hz.1.2
  have hr : r ∈ Ioo (1 : ℝ) 2 := ⟨hr1, hrz.trans hz.1.2⟩
  have hs : s ∈ Ioo (1 : ℝ) 2 := ⟨hz.1.1.trans hzs, hs2⟩
  have hrs : r < s := hrz.trans hzs
  let K := Icc (r, (0 : ℝ)) (s, 1)
  have hK : K ⊆ ajY :=
    fun y hy => ⟨hr1.trans_le hy.1.1, hy.2.1.trans_lt hs2⟩
  let U := (Ioo r s ×ˢ Ioo (0 : ℝ) 1) ∩ J ⁻¹' Ioi 0
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have fev : y ∈ ajY := ⟨hr1.trans hy.1.1.1, hy.1.1.2.trans hs2⟩
    exact inter_mem ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hy.1)
      ((hJc.continuousAt (bO2.mem_nhds fev)).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds hy.2))
  have hUsub : U ⊆ Function.support J ∩ K := by
    intro y hy
    exact ⟨ne_of_gt hy.2, ⟨hy.1.1.1.le, hy.1.2.1.le⟩,
      ⟨hy.1.1.2.le, hy.1.2.2.le⟩⟩
  have dmh : IntegrableOn J K := (hJc.mono hK).integrableOn_compact isCompact_Icc
  have hJn : 0 ≤ᵐ[volume.restrict K] J := by
    filter_upwards [ae_restrict_mem (show MeasurableSet K from measurableSet_Icc)] with y hy
    exact h7l D hHs (hK hy)
  have owO : 0 < ∫ y in K, J y := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae hJn dmh).mpr
    exact (hU.measure_pos volume ⟨z, ⟨⟨hrz, hzs⟩, hz.2⟩, k8i⟩).trans_le
      (measure_mono hUsub)
  have alh := k77 D hHs ab7 hr hs hrs.le
  change (∫ y in K, J y) = _ at alh
  rw [alh] at owO
  exact ⟨r, hr, s, hs, hrs, sub_pos.mp owO⟩
theorem guo (w : aeI D aaP)
    {H : Plane → ℝ} (hHc : Qc H)
    (hHs : Qe (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (aXS : H =ᵐ[g.e6.restrict aaP]
      (cfP D aaP bcb
        bqx bs5 w : Plane → ℝ))
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    {r : ℝ} (hr : r ∈ Ioo (1 : ℝ) 2) : 0 < bmD D H r := by
  have hE := ju3 D w hHs aXS
  obtain ⟨a, ha, b, hb, -, hstrict⟩ := uj3 D w hHs aXS ab7
  have uj5 := (owh D hHc hHs ab7 hE hinner o9 ha).1
  have owP := (owh D hHc hHs ab7 hE hinner o9 hb).2
  rw [k78 D hHs ab7 hb hr] at owP
  exact (uj5.trans_lt hstrict).trans_le owP
theorem uj6 :
    ∃ (H : Plane → ℝ) (w : aeI D aaP) (V : Cover → ℝ),
      Qc H ∧ Qe (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP ∧
      H =ᵐ[g.e6.restrict aaP]
        (cfP D aaP bcb
          bqx bs5 w : Plane → ℝ) ∧
      (∀ x ∈ aaP, D.laplacian H x = 0) ∧
      (∀ x : Plane, ‖x‖ = 1 → H x = 0) ∧
      (∀ x : Plane, ‖x‖ = 2 → H x = 1) ∧
      (∀ x ∈ aaP, H x ∈ Ioo (0 : ℝ) 1) ∧
      0 < bmD D H (3 / 2) ∧
      Qu ℝ ∞ V ajY ∧
      (∀ z ∈ ajY, HasFDerivAt V (aVH D H z) z) ∧
      ∀ z ∈ ajY,
        V (z + (0, 1)) = V z + bmD D H (3 / 2) := by
  obtain ⟨H, w, hHc, hHs, aXS, ab7, hinner, o9, hrange, -, -⟩ :=
    uj7 D
  obtain ⟨V, hVs, hdV, av3⟩ := uiu D hHs ab7
  exact ⟨H, w, V, hHc, hHs, aXS, ab7, hinner, o9, hrange,
    guo D w hHc hHs aXS ab7 hinner o9 (by norm_num),
    hVs, hdV, av3⟩
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem juK [CompactSpace M]
    {g : RiemannianMetric n M} {c0 c1 : ℝ → M} (A : agw g c0 c1)
    (e : M → E) (he : Qn (𝓡 n) (𝓡 m) 1 e) :
    ∃ W : amP (n := n) e c0 c1, W.map = A.map ∧
      ∀ i, ∀ᵐ p ∂mu, W.column i p =
        fderiv ℝ (e ∘ A.map) p (EuclideanSpace.single i 1) := by
  let f : aW → E := e ∘ A.map
  obtain ⟨K, zO⟩ := umS A e he
  have hA : ∀ᵐ p ∂mu, Qq (𝓡 2) (𝓡 n) A.map p := by
    filter_upwards [ae_restrict_of_ae A.beY,
      ae_restrict_mem isOpen_interior.measurableSet] with p hp hm
    exact hp (interior_subset hm)
  have hdiff : ∀ᵐ p ∂mu, Qi ℝ f p := by
    filter_upwards [hA] with p hp
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((he.mdifferentiable (by simp) _).comp p hp)
  let D : Fin 2 → aW → E := fun i p =>
    fderiv ℝ f p (EuclideanSpace.single i 1)
  have aPw (i : Fin 2) : MemLp (D i) 2 mu :=
    unt zO hdiff i
  let column : Fin 2 → Lp E 2 mu := fun i => (aPw i).toLp (D i)
  have hcoe (i : Fin 2) : column i =ᵐ[mu] D i := (aPw i).coeFn_toLp
  have azZ (i : Fin 2) :
      ∀ᵐ p ∂mu, D i p ∈ range (mfderiv (𝓡 n) (𝓡 m) e (A.map p)) := by
    filter_upwards [hA] with p hp
    refine ⟨mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.single i 1), ?_⟩
    have hc := mfderiv_comp p (he.mdifferentiable (by simp) _) hp
    have hd := congrArg (fun L => L (EuclideanSpace.single i 1)) hc
    rw [mfderiv_eq_fderiv] at hd
    exact hd.symm
  let W : amP (n := n) e c0 c1 := {
    map := A.map
    a5r := ox3 zO
    column := column
    tangent := fun i => by
      filter_upwards [hcoe i, azZ i] with p hp ht
      exact hp ▸ ht
    bIp := fun i b => bWv EventuallyEq.rfl
      ((hcoe i).symm.mono fun p hp => congrArg (fun v : E => v b) hp)
      (unu zO hdiff i b)
    boundary := by
      intro phi jw
      have hh := unv zO hdiff jw
      have heq : (∫ p in S, phi p • column 1 p) = ∫ p in S, phi p • D 1 p :=
        integral_congr_ae ((hcoe 1).mono fun p hp => congrArg (fun v : E => phi p • v) hp)
      rw [heq]
      simpa only [D, f, Function.comp_apply, A.bLx, A.bFl] using hh
    aAh := by
      intro phi jw ajN
      have heq : (∫ p in S, phi p • column 0 p) = ∫ p in S, phi p • D 0 p :=
        integral_congr_ae ((hcoe 0).mono fun p hp => congrArg (fun v : E => phi p • v) hp)
      rw [heq]
      apply unw zO hdiff jw _ ajN
      intro s _
      simpa only [Function.comp_apply, zero_add] using congrArg e (A.periodic 0 s) }
  exact ⟨W, rfl, hcoe⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Manifold ContDiff
namespace PoincareMT.amP
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
theorem unE
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qc B)
    (hei : IsEmbedding e) {K : ℝ} (hb : ∀ q, ‖B q‖ ≤ K)
    (A : amP (n := n) e c0 c1) {r : ℝ} (hr : 0 < r) :
    Qo (fun s => A.anI B s)
      ((∫ p in S, B (A.map p) (A.column 0 p) (A.column 0 p)) / 2 -
        (∫ p in S, B (A.map p) (A.column 1 p) (A.column 1 p)) / (2 * r ^ 2)) r := by
  let E0 := ∫ p in S, B (A.map p) (A.column 0 p) (A.column 0 p)
  let E1 := ∫ p in S, B (A.map p) (A.column 1 p) (A.column 1 p)
  have hd := (((hasDerivAt_id r).div_const 2).mul_const E0).add
    (((hasDerivAt_inv hr.ne').div_const 2).mul_const E1)
  convert! hd using 1
  · funext s
    exact A.gt5 B hB hei hb s
  · dsimp only [E0, E1]
    ring
theorem unF
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qc B)
    (hei : IsEmbedding e) {K : ℝ} (hb : ∀ q, ‖B q‖ ≤ K)
    (A : amP (n := n) e c0 c1) {r : ℝ} (hr : 0 < r)
    (ai4 : ∀ s : ℝ, 0 < s → A.anI B r ≤ A.anI B s) :
    r * (∫ p in S, B (A.map p) (A.column 0 p) (A.column 0 p)) =
      r⁻¹ * (∫ p in S, B (A.map p) (A.column 1 p) (A.column 1 p)) := by
  have hlocal : IsLocalMin (fun s => A.anI B s) r := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact ai4 s hs
  have hz := hlocal.hasDerivAt_eq_zero (A.unE B hB hei hb hr)
  field_simp at hz ⊢
  nlinarith
end PoincareMT.amP
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
local notation "S" => interior pJ
local notation "I" => Icc (0 : ℝ) c9
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem um8
    {u V : aW → ℝ} (hu : MemLp u 2 (volume.restrict S))
    (hV : MemLp V 2 (volume.restrict S)) (b : ℝ → ℝ)
    (alh : ∀ phi : aW → ℝ, Qj ℝ 1 phi →
      (∀ x : ℝ, phi (g8 x 1) = 0) →
      (∫ p in S, phi p * V p) + (∫ p in S, fderiv ℝ phi p e1 * u p) =
        -(∫ x in I, phi (g8 x 0) * b x))
    {oF phi : aW → ℝ} (alb : Qj ℝ 1 oF)
    (jw : Qj ℝ 1 phi) (htop : ∀ x : ℝ, phi (g8 x 1) = 0) :
    (∫ p in S, phi p * (oF p * V p + fderiv ℝ oF p e1 * u p)) +
      (∫ p in S, fderiv ℝ phi p e1 * (oF p * u p)) =
        -(∫ x in I, phi (g8 x 0) * (oF (g8 x 0) * b x)) := by
  have hprod (p : aW) : fderiv ℝ (fun q => oF q * phi q) p e1 =
      oF p * fderiv ℝ phi p e1 + phi p * fderiv ℝ oF p e1 := by
    have hd := ((alb.differentiable one_ne_zero p).hasFDerivAt.mul
      (jw.differentiable one_ne_zero p).hasFDerivAt).fderiv
    exact congrArg (fun L : aW →L[ℝ] ℝ => L e1) hd
  have kMn : Qc (fun p => fderiv ℝ oF p e1) :=
    (alb.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have gsg : Qc (fun p => fderiv ℝ phi p e1) :=
    (jw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hA : IntegrableOn (fun p => phi p * oF p * V p) S :=
    (biZ (jw.continuous.mul alb.continuous)).integrable_mul hV
  have hB : IntegrableOn (fun p => phi p * fderiv ℝ oF p e1 * u p) S :=
    (biZ (jw.continuous.mul kMn)).integrable_mul hu
  have hC : IntegrableOn (fun p => oF p * fderiv ℝ phi p e1 * u p) S :=
    (biZ (alb.continuous.mul gsg)).integrable_mul hu
  have hg := alh (fun p => oF p * phi p) (alb.mul jw)
    (fun x => by rw [htop, mul_zero])
  have hleft : (∫ p in S, phi p * (oF p * V p + fderiv ℝ oF p e1 * u p)) =
      (∫ p in S, phi p * oF p * V p) + ∫ p in S, phi p * fderiv ℝ oF p e1 * u p := by
    rw [← integral_add hA hB]
    apply integral_congr_ae
    exact Eventually.of_forall (fun p => by ring)
  have agG : (∫ p in S, fderiv ℝ (fun q => oF q * phi q) p e1 * u p) =
      (∫ p in S, oF p * fderiv ℝ phi p e1 * u p) +
        ∫ p in S, phi p * fderiv ℝ oF p e1 * u p := by
    rw [← integral_add hC hB]
    apply integral_congr_ae
    exact Eventually.of_forall (fun p => by dsimp only; rw [hprod]; ring)
  rw [agG] at hg
  rw [hleft]
  have hpair : (∫ p in S, (oF p * phi p) * V p) =
      ∫ p in S, phi p * oF p * V p := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun p => by ring)
  have dmw : (∫ p in S, fderiv ℝ phi p e1 * (oF p * u p)) =
      ∫ p in S, oF p * fderiv ℝ phi p e1 * u p := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun p => by ring)
  have h7F : (∫ x in I, (oF (g8 x 0) * phi (g8 x 0)) * b x) =
      ∫ x in I, phi (g8 x 0) * (oF (g8 x 0) * b x) := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by ring)
  rw [hpair, h7F] at hg
  rw [dmw]
  linarith
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
theorem oxV
    {X E : Type*} [Qw X] [Qm E] [Qs ℝ E]
    {mu : Measure X} {S K : Set X} [DecidablePred (· ∈ K)]
    (hK : MeasurableSet K) (hKS : K ⊆ S)
    (u0 u1 v0 v1 : X → E) (phi psi : X → ℝ)
    (hu0 : MemLp u0 2 (mu.restrict S)) (hu1 : MemLp u1 2 (mu.restrict K))
    (hv0 : MemLp v0 2 (mu.restrict S)) (hv1 : MemLp v1 2 (mu.restrict K))
    (jw : MemLp phi 2 (mu.restrict S)) (aad : MemLp psi 2 (mu.restrict S))
    (alh : (∫ x in K, phi x • v1 x ∂mu) + (∫ x in K, psi x • u1 x ∂mu) =
      (∫ x in K, phi x • v0 x ∂mu) + (∫ x in K, psi x • u0 x ∂mu)) :
    (∫ x in S, phi x • K.piecewise v1 v0 x ∂mu) +
      (∫ x in S, psi x • K.piecewise u1 u0 x ∂mu) =
      (∫ x in S, phi x • v0 x ∂mu) + (∫ x in S, psi x • u0 x ∂mu) := by
  classical
  have hpK := jw.mono_measure (Measure.restrict_mono hKS le_rfl)
  have hqK := aad.mono_measure (Measure.restrict_mono hKS le_rfl)
  have heqv : (fun x => phi x • K.piecewise v1 v0 x) =
      K.piecewise (fun x => phi x • v1 x) (fun x => phi x • v0 x) := by
    funext x
    by_cases hx : x ∈ K <;> simp [hx]
  have fFk : (fun x => psi x • K.piecewise u1 u0 x) =
      K.piecewise (fun x => psi x • u1 x) (fun x => psi x • u0 x) := by
    funext x
    by_cases hx : x ∈ K <;> simp [hx]
  rw [heqv, fFk,
    gt4 hK hKS (bLJ hv1 hpK)
      (bLJ hv0 jw),
    gt4 hK hKS (bLJ hu1 hqK)
      (bLJ hu0 aad)]
  calc
    _ = ((∫ x in S, phi x • v0 x ∂mu) + (∫ x in S, psi x • u0 x ∂mu)) +
        ((∫ x in K, phi x • v1 x ∂mu) + (∫ x in K, psi x • u1 x ∂mu)) -
        ((∫ x in K, phi x • v0 x ∂mu) + (∫ x in K, psi x • u0 x ∂mu)) := by abel
    _ = _ := by rw [alh, add_sub_cancel_right]
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology Manifold ContDiff BigOperators
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
namespace amP
theorem unx
    (A : amP (n := n) e c0 c1)
    (hd : Qj ℝ 1 (fun x => e (c1 x) - e (c0 x))) (b : Fin m) :
    (∫ p in S, (e (c1 (p 0)) - e (c0 (p 0))) b * A.column 1 p b) =
      ∫ x in Icc (0 : ℝ) c9, ((e (c1 x) - e (c0 x)) b) ^ 2 := by
  let d : ℝ → E := fun x => e (c1 x) - e (c0 x)
  let phi : aW → ℝ := fun p => d (p 0) b
  have hd' : Qj ℝ 1 d := hd
  have hD : Qj ℝ 1 (fun p : aW => d (p 0)) :=
    hd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have jw : Qj ℝ 1 phi := (EuclideanSpace.proj (𝕜 := ℝ) b).contDiff.comp hD
  have hpd (p : aW) :
      fderiv ℝ phi p (EuclideanSpace.single (1 : Fin 2) 1) = 0 := by
    have hfd := (hd'.differentiable (by simp) (p 0)).hasFDerivAt
    have hdp := hfd.comp p (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have hh := (EuclideanSpace.proj (𝕜 := ℝ) b).hasFDerivAt.comp p hdp
    change HasFDerivAt phi _ p at hh
    rw [hh.fderiv]
    simp
  have fq := A.boundary phi jw
  simp only [hpd, zero_smul, integral_zero, add_zero] at fq
  have hright : (fun x => phi (g8 x 1) • e (c1 x) -
      phi (g8 x 0) • e (c0 x)) = fun x => d x b • d x := by
    funext x
    simp [phi, d, g8, smul_sub]
  rw [hright] at fq
  have hli := bLJ (Lp.memLp (A.column 1))
    (biZ jw.continuous)
  have hri : IntegrableOn (fun x => d x b • d x) (Icc (0 : ℝ) c9) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) b).continuous.comp hd'.continuous).smul
      hd'.continuous).integrableOn_Icc
  have hh := congrArg (EuclideanSpace.proj (𝕜 := ℝ) b) fq
  rw [← (EuclideanSpace.proj (𝕜 := ℝ) b).integral_comp_comm hli,
    ← (EuclideanSpace.proj (𝕜 := ℝ) b).integral_comp_comm hri] at hh
  simpa only [EuclideanSpace.coe_proj, Function.comp_apply, PiLp.smul_apply,
    smul_eq_mul, ← sq, phi, d] using hh
theorem uny
    (A : amP (n := n) e c0 c1)
    (hd : Qj ℝ 1 (fun x => e (c1 x) - e (c0 x))) (b : Fin m) :
    (∫ x in Icc (0 : ℝ) c9, ((e (c1 x) - e (c0 x)) b) ^ 2) ≤
      ∫ p in S, (A.column 1 p b) ^ 2 := by
  let d : ℝ → E := fun x => e (c1 x) - e (c0 x)
  let phi : aW → ℝ := fun p => d (p 0) b
  have hpc : Qc phi :=
    (EuclideanSpace.proj (𝕜 := ℝ) b).continuous.comp
      (hd.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
  have hp : MemLp phi 2 mu := biZ hpc
  have hv : MemLp (fun p => A.column 1 p b) 2 mu :=
    (EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' (Lp.memLp (A.column 1))
  have eM5 := (memLp_two_iff_integrable_sq hp.aestronglyMeasurable).mp hp
  have dyC := (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mp hv
  have hpair : Integrable (fun p => phi p * A.column 1 p b) mu := by
    simpa only [smul_eq_mul] using bLJ hv hp
  have hbase : (∫ p in S, phi p ^ 2) =
      ∫ x in Icc (0 : ℝ) c9, d x b ^ 2 := by
    have hiter := fej
      (fun p : aW => phi p ^ 2) eM5
    calc
      _ = ∫ x in Icc (0 : ℝ) c9,
          ∫ s in Icc (0 : ℝ) 1, (phi (g8 x s)) ^ 2 := hiter
      _ = _ := by simp [phi, d, g8]
  have hi := integral_mono (hpair.const_mul 2) (eM5.add dyC)
    (fun p => by
      change 2 * (phi p * A.column 1 p b) ≤ phi p ^ 2 + (A.column 1 p b) ^ 2
      nlinarith [sq_nonneg (phi p - A.column 1 p b)])
  have hi2 := hi
  rw [integral_const_mul] at hi2
  have hadd : (∫ p in S, (fun p => phi p ^ 2) p +
      (fun p => (A.column 1 p b) ^ 2) p) =
      (∫ p in S, phi p ^ 2) + ∫ p in S, (A.column 1 p b) ^ 2 := by
    simpa only [Pi.add_apply] using integral_add eM5 dyC
  have hi' : 2 * (∫ p in S, phi p * A.column 1 p b) ≤
      (∫ p in S, phi p ^ 2) + ∫ p in S, (A.column 1 p b) ^ 2 :=
    hi2.trans_eq hadd
  rw [hbase] at hi'
  have jvq := A.unx hd b
  change (∫ p in S, phi p * A.column 1 p b) = ∫ x in Icc (0 : ℝ) c9, d x b ^ 2
    at jvq
  rw [jvq] at hi'
  change (∫ x in Icc (0 : ℝ) c9, d x b ^ 2) ≤ _
  linarith
theorem unz
    (A : amP (n := n) e c0 c1)
    (hd : Qj ℝ 1 (fun x => e (c1 x) - e (c0 x))) :
    (∫ x in Icc (0 : ℝ) c9, ‖e (c1 x) - e (c0 x)‖ ^ 2) ≤
      ∫ p in S, ‖A.column 1 p‖ ^ 2 := by
  have hleft (b : Fin m) : IntegrableOn (fun x => ((e (c1 x) - e (c0 x)) b) ^ 2)
      (Icc (0 : ℝ) c9) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) b).continuous.comp hd.continuous).pow 2).integrableOn_Icc
  have hright (b : Fin m) : IntegrableOn (fun p => (A.column 1 p b) ^ 2) S := by
    have hv := (EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' (Lp.memLp (A.column 1))
    exact (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mp hv
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun b _ => hleft b),
    integral_finsetSum _ (fun b _ => hright b)]
  exact Finset.sum_le_sum fun b _ => A.uny hd b
theorem unA
    (A : amP (n := n) e c0 c1)
    (Q : M → E →L[ℝ] E →L[ℝ] ℝ) (hQ : Qc Q)
    (hei : IsEmbedding e) {K : ℝ} (hK : ∀ q, ‖Q q‖ ≤ K)
    (hpos : ∀ q v, 0 ≤ Q q v v) {C : ℝ}
    (atg : ∀ (q : M) (v : E), v ∈ range (mfderiv (𝓡 n) (𝓡 m) e q) →
      ‖v‖ ^ 2 ≤ C * Q q v v)
    (hd : Qj ℝ 1 (fun x => e (c1 x) - e (c0 x)))
    {r : ℝ} (hr : 0 < r) :
    (r⁻¹ / (2 * max C 1)) *
        (∫ x in Icc (0 : ℝ) c9, ‖e (c1 x) - e (c0 x)‖ ^ 2) ≤
      A.anI Q r := by
  let C' := max C 1
  have hC' : 0 < C' := by dsimp [C']; exact lt_max_of_lt_right zero_lt_one
  have bdI : 0 ≤ C' := hC'.le
  have unB (q : M) (v : E)
      (hv : v ∈ range (mfderiv (𝓡 n) (𝓡 m) e q)) :
      ‖v‖ ^ 2 ≤ C' * Q q v v := by
    exact (atg q v hv).trans (mul_le_mul_of_nonneg_right
      (le_max_left C 1) (hpos q v))
  have fer : IntegrableOn (fun p => ‖A.column 1 p‖ ^ 2) S volume := by
    exact (memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable (A.column 1))).mp (Lp.memLp (A.column 1))
  have aEo := A.czS Q hQ hei hK 1
  have unD : (∫ p in S, ‖A.column 1 p‖ ^ 2) ≤
      C' * ∫ p in S, Q (A.map p) (A.column 1 p) (A.column 1 p) := by
    have hae : ∀ᵐ p ∂volume.restrict S,
        ‖A.column 1 p‖ ^ 2 ≤ C' * Q (A.map p) (A.column 1 p) (A.column 1 p) := by
      filter_upwards [A.tangent 1] with p hp
      exact unB (A.map p) (A.column 1 p) hp
    have ox4 := integral_mono_ae fer (aEo.const_mul C') hae
    rw [integral_const_mul] at ox4
    exact ox4
  have fq := A.unz hd
  have hright : (r⁻¹ / (2 * C')) *
      (∫ x in Icc (0 : ℝ) c9, ‖e (c1 x) - e (c0 x)‖ ^ 2) ≤
      (r⁻¹ / 2) * ∫ p in S, Q (A.map p) (A.column 1 p) (A.column 1 p) := by
    calc
      _ ≤ (r⁻¹ / (2 * C')) * (∫ p in S, ‖A.column 1 p‖ ^ 2) :=
        mul_le_mul_of_nonneg_left fq (by positivity)
      _ ≤ _ := by
        calc
          _ ≤ (r⁻¹ / (2 * C')) *
              (C' * ∫ p in S, Q (A.map p) (A.column 1 p) (A.column 1 p)) :=
            mul_le_mul_of_nonneg_left unD (by positivity)
          _ = _ := by field_simp [hC'.ne', hr.ne']
  rw [A.gt5 Q hQ hei hK r]
  have hzero : 0 ≤ (r / 2) *
      (∫ p in S, Q (A.map p) (A.column 0 p) (A.column 0 p)) :=
    mul_nonneg (by positivity) (integral_nonneg fun p => hpos _ _)
  linarith
end amP
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)}
theorem udB
    (hcompact : Qt (univ : Set M))
    {c0 c1 : ℝ → ℝ → M}
    (hc0 : akG F c0 (Icc a b))
    (hc1 : akG F c1 (Icc a b))
    (A : agw (F.metric a) (fun x => c0 x a) (fun x => c1 x a)) :
    Qh (fun t => aMt (F.metric t)
      (fun x => c0 x t) (fun x => c1 x t)) (Icc a b) := by
  let f := fun t => aMt (F.metric t) (fun x => c0 x t) (fun x => c1 x t)
  intro s hs
  obtain ⟨As⟩ := otU hcompact hc0 hc1
    ⟨le_rfl, hs.1.trans hs.2⟩ hs A
  obtain ⟨K, C, _hK, _hC, hcomp⟩ := udC hcompact hc0 hc1 hs As
  let k : ℝ → ℝ := fun t => Real.exp ((n : ℝ) * K * |t - s|) ^ 2
  have hk (t : ℝ) : 0 < k t := sq_pos_of_pos (Real.exp_pos _)
  have c9r : Continuous k := by unfold k; fun_prop
  let lower : ℝ → ℝ := fun t => (f s - C * |t - s|) / k t
  let upper : ℝ → ℝ := fun t => k t * (f s + C * |t - s|)
  have habs : Qc (fun t : ℝ => |t - s|) := (continuous_id.sub continuous_const).abs
  have udD : Qc lower :=
    (continuous_const.sub (continuous_const.mul habs)).div c9r (fun t => (hk t).ne')
  have c9V : Qc upper :=
    c9r.mul (continuous_const.add (continuous_const.mul habs))
  have bfw : lower s = f s := by simp [lower, k]
  have aw6 : upper s = f s := by simp [upper, k]
  have nW : Tendsto lower (𝓝[Icc a b] s) (𝓝 (f s)) := by
    rw [← bfw]
    exact udD.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have apz : Tendsto upper (𝓝[Icc a b] s) (𝓝 (f s)) := by
    rw [← aw6]
    exact c9V.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  change Tendsto f (𝓝[Icc a b] s) (𝓝 (f s))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' nW apz
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change (f s - C * |t - s|) / k t ≤ f t
    apply (div_le_iff₀ (hk t)).mpr
    have h := (hcomp t ht).2
    change f s ≤ k t * f t + C * |t - s| at h
    nlinarith
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hcomp t ht).1
theorem k6O
    (hcompact : Qt (univ : Set M))
    {circumference : ℝ} (a0x : 0 < circumference)
    (P : oY.ac5 F circumference)
    {c0 c1 : ℝ → ℝ → P.charts.Point}
    (hc0 : akG P.flow c0 (Icc a b))
    (hc1 : akG P.flow c1 (Icc a b))
    (A : agw (P.flow.metric a) (fun x => c0 x a) (fun x => c1 x a)) :
    Qh (bLC P c0 c1) (Icc a b) := by
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  let : Fact (0 < circumference) := ⟨a0x⟩
  have cPS : Qt (univ : Set P.charts.Point) := isCompact_univ
  exact udB cPS hc0 hc1 A
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem ucI
    {M : Type u} [Qb M] [T2Space M]
    [Qd lQ M] [Qg (𝓡 3) ∞ M]
    {a b : ℝ} (F : bY 3 M (Icc a b)) (t : ℝ)
    (hcompact : Qt (univ : Set M))
    {Z : Type*} [Qb Z] [CompactSpace Z]
    (Gamma : Z → yW (M := M)) (ahj : Qc Gamma)
    {mu : ℝ} (hmu : 0 < mu) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ z w : Z,
      (∀ x : ℝ, (F.metric t).edist (qo (Gamma z) x)
        (qo (Gamma w) x) < ENNReal.ofReal epsilon) →
      ∀ circumference : ℝ, ∀ P : oY.ac5 F circumference,
        circumference ≤ c9 →
        ∃ A : agw (P.flow.metric t)
          (aOo P (qo (Gamma z)))
          (aOo P (qo (Gamma w))), A.area < mu := by
  let g := F.metric t
  obtain ⟨r, hr, H, hH, ad5, _hdiag, _hunique⟩ :=
    u9.gq1 g hcompact
  obtain ⟨S, _hS, oM⟩ := jun g Gamma ahj
  obtain ⟨B, hB, hbound⟩ :=
    juo g hcompact hr H hH S
  let C := (B + 1) * volume.real pJ
  have hC : 0 ≤ C := mul_nonneg (by linarith) ENNReal.toReal_nonneg
  have hdenom : 0 < C + 1 := by linarith
  let epsilon := min (r / 2) (mu / (C + 1))
  have hepsilon : 0 < epsilon := lt_min (half_pos hr) (div_pos hmu hdenom)
  have bxZ : epsilon ≤ r / 2 := min_le_left _ _
  have hstrict : (B + 1) * epsilon * volume.real pJ < mu := by
    calc
      _ = C * epsilon := by dsimp only [C]; ring
      _ < (C + 1) * epsilon := by nlinarith
      _ ≤ mu := by
        have h := (le_div_iff₀ hdenom).mp (min_le_right (r / 2) (mu / (C + 1)))
        nlinarith only [h]
  refine ⟨epsilon, hepsilon, ?_⟩
  intro z w tO circumference P a0x
  have jup (x : ℝ) : g.edist (qo (Gamma z) x)
      (qo (Gamma w) x) < ENNReal.ofReal (r / 2) :=
    (tO x).trans_le (ENNReal.ofReal_le_ofReal bxZ)
  have eqX (x : ℝ) : g.edist (qo (Gamma z) x)
      (qo (Gamma w) x) < ENNReal.ofReal r :=
    (jup x).trans ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith))
  let f : aW → M := fun p =>
    H (p 1, qo (Gamma z) (p 0), qo (Gamma w) (p 0))
  have cHA : ∀ p ∈ pJ,
      ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 H
        (p 1, qo (Gamma z) (p 0), qo (Gamma w) (p 0)) := by
    intro p hp
    have htime : p 1 ∈ Ioo (-1 : ℝ) 2 := by
      constructor <;> linarith [hp.2.2.1, hp.2.2.2]
    have hmem : (p 1, qo (Gamma z) (p 0), qo (Gamma w) (p 0)) ∈
        Ioo (-1 : ℝ) 2 ×ˢ {pq : M × M | g.edist pq.1 pq.2 < ENNReal.ofReal r} :=
      ⟨htime, eqX (p 0)⟩
    exact (hH.contMDiffAt ((isOpen_Ioo.prod (k6C g r)).mem_nhds
      hmem)).of_le (m := 1) (by norm_num)
  have hf : ∀ p ∈ pJ, ContMDiffAt (𝓡 2) (𝓡 3) 1 f p :=
    fun p hp => ott (Gamma z) (Gamma w) (cHA p hp)
  have eIQ : ∀ p ∈ pJ,
      g.cV (f p)
          (mfderiv (𝓡 2) (𝓡 3) f p (EuclideanSpace.basisFun (Fin 2) ℝ 0)) ≤ B ∧
      g.cV (f p)
          (mfderiv (𝓡 2) (𝓡 3) f p (EuclideanSpace.basisFun (Fin 2) ℝ 1)) ≤ epsilon := by
    intro p hp
    apply ucn g (Gamma z) (Gamma w) cHA
      ?_ (oM z) (oM w) ?_ tO hp
    · intro q hq v hv v' hv'
      exact hbound (q 1) ⟨hq.2.2.1, hq.2.2.2⟩ _ _ (jup (q 0)).le v hv v' hv'
    · intro x s hs
      exact (ad5 _ _ (eqX x)).2.2.2.1 s
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have aDY : ∀ x s : ℝ,
      f (g8 (x + c9) s) = f (g8 x s) := by
    intro x s
    change H (s, qo (Gamma z) (x + c9),
      qo (Gamma w) (x + c9)) = _
    have hz : qo (Gamma z) (x + c9) = qo (Gamma z) x :=
      Proofs.lT.bEE (Gamma z) x
    have hw : qo (Gamma w) (x + c9) = qo (Gamma w) x :=
      Proofs.lT.bEE (Gamma w) x
    rw [hz, hw]
    rfl
  have jG (x : ℝ) : f (g8 x 0) = qo (Gamma z) x :=
    (ad5 _ _ (eqX x)).1
  have j4 (x : ℝ) : f (g8 x 1) = qo (Gamma w) x :=
    (ad5 _ _ (eqX x)).2.1
  obtain ⟨A, _, hA⟩ := ucN P t f hf aDY
    jG j4 hB hepsilon.le (fun p hp => (eIQ p hp).1)
      (fun p hp => (eIQ p hp).2) a0x hstrict
  exact ⟨A, hA⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT
theorem uIo
    {gamma : ℝ → d6} (hg : Qc gamma) {A B a b : ℝ}
    (hinj : InjOn gamma (Icc A B)) (_hab : a ≤ b) (ha : A < a) (hb : b < B)
    {K : Set d6} (hK : Qt K)
    (kO : ∀ t ∈ Icc a b, gamma t ∉ K)
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (G : OpenPartialHomeomorph ℝ ℝ) {f : ℝ → ℝ}
    (hI : Icc a b ⊆ G.source)
    (r7 : ∀ t ∈ G.source, L (gamma t) = (G t, f (G t))) :
    ∃ W : Set d6, IsOpen W ∧ gamma '' Icc a b ⊆ W ∧
      ∀ z ∈ W, z ∈ gamma '' Icc A B ∪ K ↔ (L z).2 = f (L z).1 := by
  let tail := gamma '' (Icc A B \ G.source)
  have htail : IsClosed tail :=
    ((isCompact_Icc.diff G.open_source).image hg).isClosed
  let W := (fun z : d6 => (L z).1) ⁻¹'
    (G.target ∩ G.symm ⁻¹' Ioo A B) \ (tail ∪ K)
  have hW : IsOpen W :=
    ((G.symm.isOpen_inter_preimage isOpen_Ioo).preimage L.continuous.fst).sdiff
      (htail.union hK.isClosed)
  refine ⟨W, hW, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have htG := hI ht
    have uIp : t ∈ Icc A B := ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩
    refine ⟨?_, ?_⟩
    · change (L (gamma t)).1 ∈ G.target ∧ G.symm (L (gamma t)).1 ∈ Ioo A B
      rw [r7 t htG, G.left_inv htG]
      exact ⟨G.map_source htG, ha.trans_le ht.1, ht.2.trans_lt hb⟩
    · rintro (⟨s, hs, hst⟩ | htk)
      · exact hs.2 ((hinj hs.1 uIp hst) ▸ htG)
      · exact kO t ht htk
  · intro z hz
    have hzG : (L z).1 ∈ G.target := hz.1.1
    have fLB : G.symm (L z).1 ∈ Ioo A B := hz.1.2
    constructor
    · rintro (⟨s, hs, hsz⟩ | hzK)
      · have hsG : s ∈ G.source := by
          by_contra hn
          exact hz.2 (Or.inl ⟨s, ⟨hs, hn⟩, hsz⟩)
        rw [← hsz, r7 s hsG]
      · exact False.elim (hz.2 (Or.inr hzK))
    · intro heq
      refine Or.inl ⟨G.symm (L z).1, Ioo_subset_Icc_self fLB, ?_⟩
      apply L.injective
      rw [r7 _ (G.map_target hzG), G.right_inv hzG]
      exact Prod.ext rfl heq.symm
set_option maxHeartbeats 800000 in
theorem uIl
    {gamma : ℝ → d6} (hg : Qc gamma) {A B a b : ℝ}
    (hinj : InjOn gamma (Icc A B)) (hab : a < b) (ha : A < a) (hb : b < B)
    {K : Set d6} (hK : Qt K)
    (kO : ∀ t ∈ Icc a b, gamma t ∉ K)
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (G : OpenPartialHomeomorph ℝ ℝ) {f : ℝ → ℝ}
    (hf : Qu ℝ ∞ f G.target)
    (hI : Icc a b ⊆ G.source) (hmono : StrictMonoOn G G.source)
    (r7 : ∀ t ∈ G.source, L (gamma t) = (G t, f (G t)))
    (himage : G '' Icc a b = Icc (G a) (G b))
    (htarget : Icc (G a) (G b) ⊆ G.target)
    {ua wa ub wb : ℝ} (P : aF9 f (G a) (G b) ua wa ub wb) :
    ∃ delta > 0, ∃ H : OpenPartialHomeomorph (ℝ × ℝ) d6,
      Icc (0 : ℝ) 1 ×ˢ Ioo (-delta) delta ⊆ H.source ∧
      (∀ q, H q = P.aIh L.symm G.open_target hf q) ∧
      Qu ℝ ∞ H H.source ∧ Qu ℝ ∞ H.symm H.target ∧
      ∀ q ∈ H.source, H q ∈ gamma '' Icc A B ∪ K ↔ q.2 = 0 := by
  obtain ⟨W, hW, hcover, hlocal⟩ := uIo
    hg hinj hab.le ha hb hK kO L G hI r7
  let F := P.aIh L.symm G.open_target hf
  have hGab : G a < G b := hmono (hI (left_mem_Icc.mpr hab.le))
    (hI (right_mem_Icc.mpr hab.le)) hab
  have mJ := feS L G hf hI hGab.le r7 himage P
  let V := F.source ∩ F ⁻¹' W
  have hV : IsOpen V := F.isOpen_inter_preimage hW
  let H := F.restrOpen V hV
  have h9g (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t, (0 : ℝ)) ∈ H.source := by
    have hs := P.d6L L.symm G.open_target hf hGab htarget ht
    refine ⟨hs, hs, hcover ?_⟩
    rw [← mJ]
    exact ⟨t, ht, rfl⟩
  obtain ⟨delta, hdelta, aa9⟩ := fe0 H h9g
  have hFi : Qu ℝ ∞ F.symm F.target :=
    (P.ldc G.open_target hf).comp L.contDiff.contDiffOn
      (fun _ hz => hz.2)
  refine ⟨delta, hdelta, H, aa9, fun _ => rfl,
    (P.gvv L.symm G.open_target hf).mono inter_subset_left,
    hFi.mono inter_subset_left, ?_⟩
  intro q hq
  change F q ∈ gamma '' Icc A B ∪ K ↔ q.2 = 0
  rw [hlocal _ hq.2.2, P.eNA, P.a33,
    L.apply_symm_apply]
  change f _ + q.2 = f _ ↔ q.2 = 0
  exact add_eq_left
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
open ah8 abq
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uMg
    (N : ajz) (q V : ℝ → d6) (t : ℝ) :
    afs N.metric q V 1 t =
      deriv V t + ajp N.metric.jd (q t)
        (deriv q t) (V t) := by
  have hcoeff : N.metric.c7 id = N.metric.jd := by
    ext p v w
    change N.metric.inner p (mfderiv (𝓡 2) (𝓡 2) id p v)
      (mfderiv (𝓡 2) (𝓡 2) id p w) = N.metric.inner p v w
    rw [mfderiv_id]
    rfl
  simp [afs, hcoeff, aco, fderiv_eq_smul_deriv]
theorem uMh
    (N : ajz) {q V : ℝ → d6} {I : Set ℝ}
    (hI : IsOpen I) {t : ℝ} (ht : t ∈ I) (hq : Qi ℝ q t)
    (hV : Qu ℝ ∞ V I) :
    afs N.metric q V 1 t =
      adf N.connection q V t := by
  exact (uMg N q V t).trans
    (jxZ N hI ht hq hV).symm
theorem oHe
    (N : ajz) {radius : ℝ}
    {u : ℝ × ℝ → d6} {S I : Set ℝ}
    (hS : IsOpen S) (hI : IsOpen I) (hzero : (0 : ℝ) ∈ I)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ u (S ×ˢ I))
    (fq : ∀ s ∈ S, u (s, 0) = r9 radius s)
    {normal : ℝ → d6} (hnormal : ContDiff ℝ ∞ normal)
    (aev : ∀ s ∈ S, jV (n := 2) (fun t => u (s, t)) 0 = normal s)
    {a : ℝ} (ha : a ∈ S) :
    let q : ℝ → d6 := fun t => u (a, t)
    let X : ℝ → d6 := fun t => jV (n := 2) (fun s => u (s, t)) a
    afs N.metric q X 1 0 =
      adf N.connection
        (r9 radius) normal a := by
  let q : ℝ → d6 := fun t => u (a, t)
  let X : ℝ → d6 :=
    fun t => jV (n := 2) (fun s => u (s, t)) a
  let base : ℝ → d6 := fun s => u (s, 0)
  let V : ℝ → d6 := fun s => jV (n := 2) (fun t => u (s, t)) 0
  have eGT := hu.contMDiffAt ((hS.prod hI).mem_nhds
    (show (a, 0) ∈ S ×ˢ I from ⟨ha, hzero⟩))
  have hq : DifferentiableAt ℝ q 0 :=
    ((contMDiffAt_iff_contDiffAt.mp eGT).comp 0 (by fun_prop)).differentiableAt (by simp)
  have hbase : DifferentiableAt ℝ base a :=
    ((contMDiffAt_iff_contDiffAt.mp eGT).comp a (by fun_prop)).differentiableAt (by simp)
  have hX : ContDiffOn ℝ ∞ X I := fun t ht =>
    (lge hS hI hu.contDiffOn ha ht).contDiffWithinAt
  have hge : base =ᶠ[𝓝 a] r9 radius := by
    filter_upwards [hS.mem_nhds ha] with s hs
    exact fq s hs
  have biB : V =ᶠ[𝓝 a] normal := by
    filter_upwards [hS.mem_nhds ha] with s hs
    exact aev s hs
  have hcomm := oY.h4e N.connection (fun s t => u (s, t))
    (hS.prod hI) hu (show (a, 0) ∈ S ×ˢ I from ⟨ha, hzero⟩)
  change adf N.connection q X 0 =
    adf N.connection base V a at hcomm
  have hright : adf N.connection base V a =
      adf N.connection
        (r9 radius) normal a := by
    exact (oY.bsN N.connection biB).trans
      (oHf N hS ha hbase
        ((bqB radius).contDiffAt.differentiableAt (by simp))
        hnormal.contDiffOn hge)
  exact (uMh N hI hzero hq hX).trans
    (hcomm.trans hright)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT
private theorem uGQ
    {U : Set d6} (hU : IsOpen U)
    (H : OpenPartialHomeomorph (ℝ × ℝ) d6) {delta : ℝ}
    (hsource : Icc (0 : ℝ) 1 ×ˢ Ioo (-delta) delta ⊆ H.source)
    (cW : ∀ q ∈ H.source, H q ∈ frontier U ↔ q.2 = 0)
    (hpoint : ∃ z ∈ Ioo (0 : ℝ) delta, H (0, z) ∈ U) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Ioo (0 : ℝ) delta, H (t, z) ∈ U := by
  let S := Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) delta
  have hS : S ⊆ H.source :=
    fun q hq => hsource ⟨hq.1, ⟨by linarith [hq.2.1, hq.2.2], hq.2.2⟩⟩
  have hconn : IsPreconnected (H '' S) :=
    (isPreconnected_Icc.prod isPreconnected_Ioo).image H (H.continuousOn.mono hS)
  obtain ⟨z, hz, hzU⟩ := hpoint
  have hsub : H '' S ⊆ U := hconn.subset_of_closure_inter_subset hU
    ⟨H (0, z), ⟨(0, z), ⟨by simp, hz⟩, rfl⟩, hzU⟩ (by
      rintro p ⟨hp, q, hq, rfl⟩
      by_contra hn
      have hpf : H q ∈ frontier U := ⟨hp, by simpa only [hU.interior_eq] using hn⟩
      exact hq.2.1.ne' ((cW q (hS hq)).mp hpf))
  exact fun t ht z hz => hsub ⟨(t, z), ⟨ht, hz⟩, rfl⟩
theorem uDo
    {gamma : ℝ → d6} (hg : Qc gamma) {T a b : ℝ}
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (hab : a < b) (ha : 0 < a) (hb : b < T)
    {U : Set d6} (hU : IsOpen U)
    (cW : frontier U = gamma '' Icc 0 T)
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (G : OpenPartialHomeomorph ℝ ℝ) {f : ℝ → ℝ}
    (hf : Qu ℝ ∞ f G.target)
    (hI : Icc a b ⊆ G.source) (hmono : StrictMonoOn G G.source)
    (r7 : ∀ t ∈ G.source, L (gamma t) = (G t, f (G t)))
    (himage : G '' Icc a b = Icc (G a) (G b))
    (htarget : Icc (G a) (G b) ⊆ G.target)
    {ua wa ub wb : ℝ} (P : aF9 f (G a) (G b) ua wa ub wb)
    (acX : ∀ᶠ r in 𝓝[>] (0 : ℝ), gamma a + r • L.symm (ua, wa) ∈ U) :
    ∃ delta > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) delta,
      (t, z) ∈ (P.aIh L.symm G.open_target hf).source ∧
      P.aIh L.symm G.open_target hf (t, z) ∈ closure U ∧
      (0 < z → P.aIh L.symm G.open_target hf (t, z) ∈ U) := by
  obtain ⟨rho, jD, H, hsource, hmap, _, _, w8⟩ :=
    uFi hg j6 hinj hab ha hb L G hf
      hI hmono r7 himage htarget P
  have ffg : ∀ q ∈ H.source, H q ∈ frontier U ↔ q.2 = 0 := by
    simpa only [cW] using w8
  obtain ⟨epsilon, hepsilon, j8⟩ :=
    P.left.eNE (lt_min jD P.radius_pos)
  have cQ : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) epsilon :=
    Ioo_mem_nhdsGT hepsilon
  obtain ⟨r, hr, hrU⟩ := (cQ.and acX).exists
  have caE := j8 r hr
  let z := P.left.parameter r
  have hz : z ∈ Ioo (0 : ℝ) rho :=
    ⟨caE.2.1, caE.2.2.trans_le (min_le_left _ _)⟩
  have hzP : z ∈ Ioo (-P.radius) P.radius :=
    ⟨by linarith [caE.2.1, P.radius_pos], caE.2.2.trans_le (min_le_right _ _)⟩
  have hpoint : H (0, z) ∈ U := by
    rw [hmap, P.fLm L.symm G.open_target hf hzP,
      ← r7 a (hI (left_mem_Icc.mpr hab.le)), L.symm_apply_apply]
    change gamma a + P.left.parameter.symm (P.left.parameter r) • L.symm (ua, wa) ∈ U
    rw [P.left.parameter.left_inv caE.1]
    exact hrU
  have lU := uGQ hU H hsource ffg ⟨z, hz, hpoint⟩
  obtain ⟨eta, jh, fLt⟩ := fe0
    (P.aIh L.symm G.open_target hf)
    (fun t ht => P.d6L L.symm G.open_target hf
      (hmono (hI (left_mem_Icc.mpr hab.le)) (hI (right_mem_Icc.mpr hab.le)) hab)
      htarget ht)
  have hmin : 0 < min rho eta := lt_min jD jh
  refine ⟨min rho eta / 2, half_pos hmin, ?_⟩
  intro t ht s hs
  have dax : s < min rho eta := hs.2.trans_lt (half_lt_self hmin)
  have hsr : s < rho := dax.trans_le (min_le_left _ _)
  have hse : s < eta := dax.trans_le (min_le_right _ _)
  have hFs : (t, s) ∈ (P.aIh L.symm G.open_target hf).source := by
    exact fLt ⟨ht, ⟨by linarith [hs.1], hse⟩⟩
  refine ⟨hFs, ?_, fun hpos => by simpa only [hmap] using lU t ht s ⟨hpos, hsr⟩⟩
  rcases hs.1.eq_or_lt with hs0 | hpos
  · have hs0' : s = 0 := hs0.symm
    apply frontier_subset_closure
    rw [hs0']
    have hH0 : (t, (0 : ℝ)) ∈ H.source :=
      hsource ⟨ht, ⟨by linarith, jD⟩⟩
    simpa only [hmap] using (ffg _ hH0).mpr rfl
  · exact subset_closure (by simpa only [hmap] using lU t ht s ⟨hpos, hsr⟩)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff
namespace PoincareMT
theorem uF1
    {base alpha beta eta : ℝ → d6}
    (hb : ContDiff ℝ ∞ base) (ha : ContDiff ℝ ∞ alpha) (hc : ContDiff ℝ ∞ beta)
    (he : ContDiff ℝ ∞ eta) {D A B p u L c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : p ∈ Ioo 0 D) (huL : u < L)
    (hbi : InjOn base (Icc 0 D)) (hai : InjOn alpha (Icc 0 A))
    (hci : InjOn beta (Icc 0 B)) (hei : InjOn eta (Icc u L))
    (bqE : base 0 = alpha 0) (bqF : base D = beta 0)
    (nZ : alpha A = beta B) (heu : eta u = base p) (heL : eta L = alpha A)
    (aM6 : ∀ x ∈ Icc 0 D, ∀ t ∈ Icc 0 A, base x = alpha t → x = 0 ∧ t = 0)
    (aO8 : ∀ x ∈ Icc 0 D, ∀ t ∈ Icc 0 B, base x = beta t → x = D ∧ t = 0)
    (hcne : c ≠ 0) (azZ : deriv eta u = c • deriv base p)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hpV : IsPreconnected V) (hbV : ¬ Bornology.IsBounded V) (hd : Disjoint U V)
    (hcover : U ∪ V = (frontier U)ᶜ) (hfV : frontier V = frontier U)
    (hfU : frontier U = base '' Icc 0 D ∪ (alpha '' Icc 0 A ∪ beta '' Icc 0 B))
    (lU : MapsTo eta (Ioo u L) U) :
    ∃ reverse : Bool,
      let zeta : ℝ → d6 := fun t => base (if reverse then D - t else t)
      let sigma := if reverse then beta else alpha
      let T := if reverse then B else A
      let q := if reverse then D - p else p
      let k := if reverse then -c else c
      0 < T ∧ 0 < k ∧ q ∈ Ioo 0 D ∧
      ContDiff ℝ ∞ zeta ∧ ContDiff ℝ ∞ sigma ∧
      InjOn zeta (Icc 0 D) ∧ InjOn sigma (Icc 0 T) ∧
      zeta 0 = sigma 0 ∧ zeta q = eta u ∧ sigma T = eta L ∧
      deriv eta u = k • deriv zeta q ∧
      zeta '' Icc 0 D = base '' Icc 0 D ∧
      zeta '' Icc 0 q = (if reverse then base '' Icc p D else base '' Icc 0 p) ∧
      (∀ x ∈ Icc 0 D, ∀ t ∈ Icc 0 T, zeta x = sigma t → x = 0 ∧ t = 0) ∧
      ∃ U' V' : Set d6,
        IsOpen U' ∧ IsOpen V' ∧ IsPathConnected U' ∧ IsPathConnected V' ∧
        Bornology.IsBounded U' ∧ ¬ Bornology.IsBounded V' ∧ Disjoint U' V' ∧
        U' ∪ V' = (frontier U')ᶜ ∧ frontier V' = frontier U' ∧
        IsCompact (closure U') ∧ closure U' ⊆ closure U ∧
        (∀ x ∈ Icc 0 q, ∀ t ∈ Icc u L, zeta x = eta t → x = q ∧ t = u) ∧
        (∀ s ∈ Icc 0 T, ∀ t ∈ Icc u L, sigma s = eta t → s = T ∧ t = L) ∧
        frontier U' = zeta '' Icc 0 q ∪ (sigma '' Icc 0 T ∪ eta '' Icc u L) := by
  obtain ⟨reverse, hk, hq, hz, hzi, hzq, hdz, bIw, uF2⟩ :=
    uF3 hb hp hbi hcne azZ
  let zeta : ℝ → d6 := fun t => base (if reverse then D - t else t)
  let sigma := if reverse then beta else alpha
  let T := if reverse then B else A
  let q := if reverse then D - p else p
  have hT : 0 < T := by cases reverse <;> assumption
  have hs : ContDiff ℝ ∞ sigma := by cases reverse <;> assumption
  have hsi : InjOn sigma (Icc 0 T) := by cases reverse <;> assumption
  have hstart : zeta 0 = sigma 0 := by
    cases reverse
    · exact bqE
    · simpa only [zeta, sigma, ↓reduceIte, sub_zero] using bqF
  have yP : sigma T = eta L := by
    cases reverse
    · exact heL.symm
    · exact nZ.symm.trans heL.symm
  have hba : ∀ x ∈ Icc 0 D, ∀ t ∈ Icc 0 T,
      zeta x = sigma t → x = 0 ∧ t = 0 := by
    intro x hx t ht hxt
    cases reverse
    · exact aM6 x hx t ht hxt
    · have hh := aO8 (D - x)
        ⟨by linarith [hx.2], by linarith [hx.1]⟩ t ht hxt
      exact ⟨by linarith [hh.1], hh.2⟩
  have avH : MapsTo zeta (Icc 0 D) (frontier U) := by
    intro t ht
    rw [hfU]
    exact Or.inl (bIw ▸ mem_image_of_mem zeta ht)
  have cQN : MapsTo sigma (Icc 0 T) (frontier U) := by
    intro t ht
    rw [hfU]
    cases reverse
    · exact Or.inr (Or.inl (mem_image_of_mem alpha ht))
    · exact Or.inr (Or.inr (mem_image_of_mem beta ht))
  obtain ⟨U', V', hU', hV', dAL, dmU, dav, d67, hd', asK, daw,
      hK', ake, hze, hse, bLD⟩ :=
    uF4 hq hT huL hz.continuous.continuousOn
      hs.continuous he.continuous hzi hsi hei hstart (heu.trans hzq.symm)
      yP.symm hba hU hV hpV hbV hd hcover hfV avH cQN lU
  exact ⟨reverse, hT, hk, hq, hz, hs, hzi, hsi, hstart, hzq.trans heu.symm,
    yP, hdz, bIw, uF2, hba, U', V', hU', hV', dAL, dmU,
    dav, d67, hd', asK, daw, hK', ake, hze, hse, bLD⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology Bundle ENNReal NNReal
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [T2Space M]
  [Qd lQ M] [Qg (𝓡 3) ∞ M]
theorem uBG
    (g : RiemannianMetric 3 M) (D : aO g)
    {r S B zeta : ℝ} (hS : 0 ≤ S) (hB : 0 ≤ B)
    (H : ℝ × (M × M) → M)
    (hH : Qe
      (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) ∞ H
      (Ioo (-1 : ℝ) 2 ×ˢ
        {pq : M × M | g.edist pq.1 pq.2 < ENNReal.ofReal r}))
    (aDX : ∀ p q : M, g.edist p q < ENNReal.ofReal r →
      H (0, p, q) = p ∧ H (1, p, q) = q ∧
      g.og (fun t => H (t, p, q)) (Ioo (-1 : ℝ) 2) ∧
      (∀ t ∈ Ioo (-1 : ℝ) 2,
        g.cV (H (t, p, q))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => H (s, p, q)) t 1) =
            (g.edist p q).toReal) ∧
      g.pathELength (fun t => H (t, p, q)) 0 1 = g.edist p q)
    {N : ℕ} (hN : 0 < N) (gamma : yW (M := M))
    (polygon : aO2 g D N)
    (bWD : csF gamma polygon)
    (hbound : ∀ x ∈ Icc (0 : ℝ) c9,
      g.cV (qo gamma x)
        (jV (qo gamma) x) ≤ S)
    (tO : ∀ x : ℝ,
      g.edist (qo gamma x) (polygon.map x) < ENNReal.ofReal r)
    (c9y : ∀ᵐ p ∂volume.restrict pJ,
      g.cV (H (p 1, qo gamma (p 0), polygon.map (p 0)))
        (mfderiv (𝓡 2) (𝓡 3)
          (fun q : aW => H (q 1, qo gamma (q 0),
            polygon.map (q 0))) p (EuclideanSpace.basisFun (Fin 2) ℝ 0)) ≤ B)
    (hstrict : B * (2 * S * agY N) * volume.real pJ < zeta) :
    ∃ A : agw g (qo gamma) polygon.map,
      eqT A ∧ eqU D A ∧
        0 ≤ A.area ∧ A.area < zeta := by
  let U : Set (M × M) := {pq | g.edist pq.1 pq.2 < ENNReal.ofReal r}
  let f : aW → M := fun p =>
    H (p 1, qo gamma (p 0), polygon.map (p 0))
  have eNp : ∀ x : ℝ, (qo gamma x, polygon.map x) ∈ U := tO
  have hpair : ∀ j : Fin N, ∀ p ∈ baj j,
      (qo gamma (p 0), (polygon.side j).map
        (p 0 - acv N j)) ∈ U := by
    intro j p hp
    exact lbM polygon tO j hp
  have kN := Proofs.lT.bn9 gamma
  have afe : Qh f pJ :=
    oC0 polygon hH kN.continuous eNp f rfl
  have aDY : ∀ x s : ℝ,
      f (g8 (x + c9) s) = f (g8 x s) :=
    uBj polygon
      (Proofs.lT.bEE gamma) f rfl
  obtain ⟨L, zO⟩ := uBc g hN polygon
    (k6C g r) hH kN eNp
  have fef : ∀ x y : pJ,
      g.edist (f x) (f y) ≤
        ENNReal.ofReal (L : ℝ) * ENNReal.ofReal ‖(x : aW) - y‖ := by
    simpa only [ENNReal.ofReal_coe_nnreal] using zO
  have dzN := uBD
    g D hS H hH aDX hN gamma polygon bWD hbound tO
  have hfinite : volume ay3 ≠ (⊤ : ENNReal) := by
    rw [← measure_congr cfM]
    exact dmp
  have jG : ∀ x : ℝ, f (g8 x 0) = qo gamma x := by
    intro x
    exact (aDX _ _ (tO x)).1
  have j4 : ∀ x : ℝ, f (g8 x 1) = polygon.map x := by
    intro x
    exact (aDX _ _ (tO x)).2.1
  have fKV : ∀ j : Fin N, Qe (𝓡 2) (𝓡 3) 1 f
      {p | dAA N j.castSucc ≤ p 0 ∧
        p 0 ≤ dAA N j.succ ∧ 0 ≤ p 1 ∧ p 1 ≤ 1} := by
    intro j
    rw [uBH]
    exact uBI polygon hH kN.contMDiffOn hpair j
  let side : ∀ x : ℝ, cfk g D 1
      (qo gamma x) (polygon.map x) := fun x =>
    Classical.choose (oCZ g D
      (tO x) (oC6 hH (eNp x))
      (aDX (qo gamma x) (polygon.map x)))
  have hmap : ∀ x s : ℝ, f (g8 x s) = (side x).map s := by
    intro x s
    exact (Classical.choose_spec (oCZ g D
      (tO x) (oC6 hH (eNp x))
      (aDX (qo gamma x) (polygon.map x))) s).symm
  exact uBJ g D f afe aDY
    jG j4 L.coe_nonneg hB fef hfinite c9y dzN hstrict
    hN (dAA N) (uBK hN)
    uBL (uBM hN) fKV side hmap
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Bundle intervalIntegral ENNReal
universe u
namespace PoincareMT
open u9 Proofs.lT
theorem uB5
    {M : Type u} [Qb M] [T2Space M]
    [Qd lQ M] [Qg (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (D : aO g)
    (hcompact : Qt (Set.univ : Set M))
    (Gamma : C(abk, yW (M := M)))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ N0 : ℕ, 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      ∃ polygon : abk →
        aO2 g D N,
        (∀ z (j : Fin N), (polygon z).vertices j =
          qo (Gamma z) (acv N j)) ∧
        ∃ family : C(abk, yW (M := M)),
          (∀ z x, qo (family z) x =
            aZx (polygon z) x) ∧
          (∀ z, Qn 𝓘(ℝ, ℝ) (𝓡 3) ∞
            (qo (family z))) ∧
          Qc (fun p : abk × ℝ =>
            bsK (n := 3) (qo (family p.1)) p.2) ∧
          Qc (fun p : abk × ℝ =>
            dOm D
              (qo (family p.1)) p.2) ∧
          ∀ z (x : q9),
            g.edist (family z x) (Gamma z x) < ENNReal.ofReal epsilon := by
  classical
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  let : RiemannianBundle (Qk (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle lQ (Qk (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  let fHA : Metric.sphere (0 : lQ) 1 ≃ₜ abk :=
    Homeomorph.setCongr (by ext z; exact mem_sphere_zero_iff_norm)
  let : CompactSpace abk := fHA.compactSpace
  let gamma : abk → ℝ → M := fun z => qo (Gamma z)
  let speed : abk → ℝ → ℝ := fun z t =>
    g.cV (gamma z t) (jV (gamma z) t)
  have hP : 0 < c9 := Real.two_pi_pos
  have kN (z : abk) : Qn 𝓘(ℝ, ℝ) (𝓡 3) 1 (gamma z) :=
    bn9 (Gamma z)
  have p8 (z : abk) : Function.Periodic (gamma z) c9 :=
    bEE (Gamma z)
  have oM (z : abk) : Qc (speed z) :=
    dxo g (Gamma z)
  have nQ : Qc (fun w : abk × ℝ =>
      bsK (gamma w.1) w.2) :=
    fcw.comp
      ((Gamma.continuous.comp continuous_fst).prodMk continuous_snd)
  have hvalue : Qc (fun w : abk × ℝ => gamma w.1 w.2) :=
    (FiberBundle.continuous_proj lQ (Qk (𝓡 3))).comp nQ
  have hQ7 : Qc
      (fun w : abk × Icc (0 : ℝ) c9 =>
        bsK (gamma w.1) w.2) :=
    nQ.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have fHB : Qc (fun w : abk × Icc (0 : ℝ) c9 =>
      speed w.1 w.2) :=
    (hQ7.inner_bundle hQ7).sqrt
  obtain ⟨S0, hS0⟩ := (isCompact_range fHB).bddAbove
  let S : ℝ := max S0 0
  have hS : 0 ≤ S := le_max_right _ _
  have fHC (z : abk) {t : ℝ} (ht : t ∈ Icc 0 c9) :
      speed z t ≤ S := by
    have hm : speed z t ∈ range
        (fun w : abk × Icc (0 : ℝ) c9 => speed w.1 w.2) :=
      ⟨(z, ⟨t, ht⟩), rfl⟩
    exact (hS0 hm).trans (le_max_left _ _)
  have hQ8 (z : abk) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
      (ht : t ≤ c9) : g.edist (gamma z s) (gamma z t) ≤
        ENNReal.ofReal (S * (t - s)) := by
    have hd := g.crT (kN z).contMDiffOn
      (show t ∈ Icc s t from ⟨hst, le_rfl⟩)
    rw [M04.cey g (kN z) hst] at hd
    apply hd.trans (ENNReal.ofReal_le_ofReal ?_)
    have hi := intervalIntegral.integral_mono_on (μ := volume) hst
      ((oM z).intervalIntegrable s t) (continuous_const.intervalIntegrable s t)
      (fun v hv => fHC z ⟨hs.trans hv.1, hv.2.trans ht⟩)
    simpa +instances only [intervalIntegral.integral_const, smul_eq_mul, mul_comm,
      speed, M04.aPt, jV] using! hi
  obtain ⟨r, hr, H, hH, ad5, _hdiag, _huniq⟩ :=
    gq1 g hcompact
  let eta : ℝ := min r (epsilon / 3)
  have jh : 0 < eta := lt_min hr (by positivity)
  obtain ⟨N0, hN0, cQH⟩ := jwM (S := (S + 1) / 2) jh
  refine ⟨N0, hN0, ?_⟩
  intro N cfS
  have hN : 0 < N := hN0.trans_le cfS
  let ell := agY N
  have hell : 0 < ell := bve hN
  have cPB : (N : ℝ) * ell = c9 := bLm hN
  have aIG : (S + 1) * ell < eta := by
    nlinarith only [cQH N cfS]
  have hQ9 : S * ell < eta :=
    (mul_lt_mul_of_pos_right (lt_add_one S) hell).trans aIG
  have fHE (j : Fin N) : 0 ≤ acv N j ∧
      acv N j + ell ≤ c9 := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hell.le, ?_⟩
    have hj : (j.val : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    calc
      _ = ((j.val : ℝ) + 1) * ell := by dsimp only [acv, ell]; ring
      _ ≤ (N : ℝ) * ell := mul_le_mul_of_nonneg_right hj hell.le
      _ = c9 := cPB
  let vertices : abk → Fin N → M := fun z j => gamma z (acv N j)
  have bHN (j : Fin N) : Qc (fun z => vertices z j) :=
    hvalue.comp (continuous_id.prodMk continuous_const)
  have hRY (z : abk) (j : Fin N) :
      g.edist (vertices z j) (vertices z (finRotate N j)) ≤ ENNReal.ofReal (S * ell) := by
    have hh := hQ8 z (fHE j).1 (le_add_of_nonneg_right hell.le)
      (fHE j).2
    rw [← fcy (p8 z) hN j] at hh
    simpa only [add_sub_cancel_left] using hh
  have hadj (z : abk) (j : Fin N) :
      g.edist (vertices z j) (vertices z (finRotate N j)) < ENNReal.ofReal r :=
    (hRY z j).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr
      (hQ9.trans_le (min_le_left _ _)))
  have hunit : Icc (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 2 := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  have jg {s : ℝ} (hs : s ∈ Icc 0 ell) : ell⁻¹ * s ∈ Icc (0 : ℝ) 1 := by
    refine ⟨mul_nonneg (inv_nonneg.mpr hell.le) hs.1, ?_⟩
    calc
      ell⁻¹ * s ≤ ell⁻¹ * ell := mul_le_mul_of_nonneg_left hs.2 (by positivity)
      _ = 1 := inv_mul_cancel₀ hell.ne'
  let side (z : abk) (j : Fin N) :
      cfk g D ell
        (vertices z j) (vertices z (finRotate N j)) := by
    let p := vertices z j
    let q := vertices z (finRotate N j)
    let alpha : ℝ → M := fun s => H (ell⁻¹ * s, p, q)
    let V : Set ℝ := (fun s : ℝ => ell⁻¹ * s) ⁻¹' Ioo (-1 : ℝ) 2
    have ow := (ad5 p q (hadj z j)).2.2.1
    have aal : g.og alpha V := ow.comp_mul ell⁻¹
    have hsub : Icc 0 ell ⊆ V := fun _ hs => hunit (jg hs)
    have hconstant (s : ℝ) (hs : s ∈ Icc 0 ell) :
        g.cV (alpha s) (jV alpha s) = (g.edist p q).toReal / ell := by
      have hdiff := (ow.contMDiffAt_infty (hsub hs)).mdifferentiableAt (by simp)
      have u7 : Qo (fun v : ℝ => ell⁻¹ * v) ell⁻¹ s := by
        simpa using (hasDerivAt_id s).const_mul ell⁻¹
      have hCs : g.cV (H (ell⁻¹ * s, p, q))
          (jV (n := 3) (fun v => H (v, p, q)) (ell⁻¹ * s)) =
            (g.edist p q).toReal := by
        simpa only [jV] using! (ad5 p q (hadj z j)).2.2.2.1 _ (hsub hs)
      change g.cV (H (ell⁻¹ * s, p, q))
        (jV (fun v => H (ell⁻¹ * v, p, q)) s) = _
      rw [b47 hdiff u7, g.ckU,
        abs_of_nonneg (inv_nonneg.mpr hell.le), hCs]
      exact (div_eq_inv_mul _ _).symm
    exact {
      map := alpha
      domain := V
      aHN := isOpen_Ioo.preimage (continuous_const.mul continuous_id)
      adn := hsub
      smooth := aal.contMDiffOn_infty
      start := by simpa only [alpha, mul_zero] using (ad5 p q (hadj z j)).1
      finish := by simpa only [alpha, inv_mul_cancel₀ hell.ne'] using
        (ad5        p q (hadj z j)).2.1
      speed := (g.edist p q).toReal / ell
      eK1 := div_nonneg ENNReal.toReal_nonneg hell.le
      epr := hconstant
      equation := fun _ hs => aal.joT D hs
      minimizing := by
        rw [g.cPA hconstant, sub_zero,
          ← ENNReal.ofReal_mul (div_nonneg ENNReal.toReal_nonneg hell.le),
          div_mul_cancel₀ _ hell.ne', ENNReal.ofReal_toReal]
        exact ne_top_of_lt (hadj z j) }
  let polygon : abk → aO2 g D N :=
    fun z => kWP hN ⟨vertices z⟩ (side z)
  let beta : abk → ℝ → M := fun z => aZx (polygon z)
  have aam (z : abk) : Qn 𝓘(ℝ, ℝ) (𝓡 3) ∞ (beta z) :=
    gqY (polygon z) hN
  have hR5 (z : abk) : Function.Periodic (beta z) c9 :=
    kWz (polygon z) hN
  let rN : ℝ → ℝ := fun s => ell⁻¹ * aM1 N s
  have hrN : Qj ℝ ∞ rN := contDiff_const.mul (gqR N)
  have fHF : ContDiff ℝ ∞ (deriv rN) := by simpa using hrN.iterate_deriv 1
  have kXa : ContDiff ℝ ∞ (deriv (deriv rN)) := by simpa using hrN.iterate_deriv 2
  have dy3 {s : ℝ} (hs : s ∈ Icc 0 ell) : rN s ∈ Icc (0 : ℝ) 1 := by
    apply jg
    simpa only [Int.cast_zero, zero_mul, zero_add, sub_zero] using
      hO5 hN 0 hs
  have kXb : rN 0 = 0 := by simp [rN, gqS]
  have kXc : rN ell = 1 := by
    have hh : aM1 N ell = ell := by
      simpa only [Int.cast_one, one_mul] using hO6 hN 1
    change ell⁻¹ * aM1 N ell = 1
    rw [hh, inv_mul_cancel₀ hell.ne']
  have hR6 (s : ℝ) : deriv rN s = ell⁻¹ * aPH N s :=
    ((fcv N s).const_mul ell⁻¹).deriv
  have kXd (s : ℝ) : deriv (deriv rN) s = ell⁻¹ * deriv (aPH N) s := by
    rw [show deriv rN = (fun v => ell⁻¹ * aPH N v) from funext hR6]
    exact (((d45 N).differentiable (by simp) s).hasDerivAt.const_mul _).deriv
  have hflat (j : ℤ) : deriv rN ((j : ℝ) * ell) = 0 ∧
      deriv (deriv rN) ((j : ℝ) * ell) = 0 := by
    rw [hR6, kXd]
    constructor
    · simpa only [iteratedDeriv_zero, mul_zero] using
        congrArg (fun x : ℝ => ell⁻¹ * x) (fHo hN 0 j)
    · simpa only [iteratedDeriv_one, mul_zero] using
        congrArg (fun x : ℝ => ell⁻¹ * x) (fHo hN 1 j)
  have dlH : deriv rN 0 = 0 ∧ deriv (deriv rN) 0 = 0 := by simpa using hflat 0
  have hR7 : deriv rN ell = 0 ∧ deriv (deriv rN) ell = 0 := by simpa using hflat 1
  have hR8 (z : abk) (j : Fin N) {s : ℝ} (hs : s ∈ Icc 0 ell) :
      beta z (acv N j + s) =
        H (rN s, vertices z j, vertices z (finRotate N j)) := by
    have hh := hO4 (polygon z) hN j hs
    have hf : aM1 N (acv N j + s) - acv N j =
        aM1 N s := by
      have hshift : aM1 N (s + acv N j) =
          aM1 N s + acv N j := by
        simpa only [Int.cast_natCast, acv] using
          hO7 hN s (j.val : ℤ)
      rw [add_comm (acv N j) s, hshift, add_sub_cancel_right]
    rw [hf] at hh
    exact hh
  let z0 : abk := ⟨EuclideanSpace.single (0 : Fin 3) 1, by simp⟩
  let : Nonempty M := ⟨gamma z0 0⟩
  obtain ⟨d, e, he, hemb, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  obtain ⟨U, rho, hU, heU, jD, bEJ, _hnearest, _hunique⟩ :=
    czj e hemb he hinj
  let W := Qa ℝ (Fin d)
  let I := (𝓘(ℝ, ℝ)).prod ((𝓡 3).prod (𝓡 3))
  let Omega : Set (ℝ × (M × M)) := Ioo (-1 : ℝ) 2 ×ˢ
    {pq : M × M | g.edist pq.1 pq.2 < ENNReal.ofReal r}
  have aoV : IsOpen Omega := isOpen_Ioo.prod
    (isOpen_lt (continuous_fst.edist continuous_snd) continuous_const)
  let T0 : ℝ × (M × M) → W := fun w => e (H w)
  let T1 : ℝ × (M × M) → W := fun w => deriv (fun s => T0 (s, w.2)) w.1
  let T2 : ℝ × (M × M) → W := fun w => deriv (fun s => T1 (s, w.2)) w.1
  have hpartial (f : ℝ × (M × M) → W)
      (hf : Qe I 𝓘(ℝ, W) ∞ f Omega) :
      Qe I 𝓘(ℝ, W) ∞ (fun w => deriv (fun s => f (s, w.2)) w.1) Omega := by
    have hone : Qn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ)).tangent ∞
        (fun s : ℝ => (⟨s, 1⟩ : Qf 𝓘(ℝ, ℝ) ℝ)) :=
      contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
    have hzero : Qn ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)).tangent ∞
        (fun pq : M × M => (⟨pq, 0⟩ : Qf ((𝓡 3).prod (𝓡 3)) (M × M))) :=
      contMDiff_zeroSection ℝ (Qk ((𝓡 3).prod (𝓡 3)))
    have adi : Qn I I.tangent ∞
        (fun w : ℝ × (M × M) => (⟨w, (1, 0)⟩ : Qf I (ℝ × (M × M)))) :=
      contMDiff_equivTangentBundleProd_symm.comp
        ((hone.comp contMDiff_fst).prodMk (hzero.comp contMDiff_snd))
    have ht := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) aoV.uniqueMDiffOn
    have hc := (contMDiff_snd_tangentBundle_modelSpace W 𝓘(ℝ, W)).comp_contMDiffOn
      (ht.comp adi.contMDiffOn (fun w (hw : w ∈ Omega) => hw))
    apply hc.congr
    intro w hw
    have hdf := (hf.contMDiffAt (aoV.mem_nhds hw)).mdifferentiableAt (by simp)
    have hi : Qq 𝓘(ℝ, ℝ) I (fun s : ℝ => (s, w.2)) w.1 :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have hchain := mfderiv_comp_apply w.1 hdf hi (1 : ℝ)
    have cZi : mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => (s, w.2)) w.1 1 = (1, 0) := by
      have hprod := mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
        (I'' := (𝓡 3).prod (𝓡 3)) (f := id)
        (g := fun _ : ℝ => w.2) (x := w.1) mdifferentiableAt_id mdifferentiableAt_const
      rw [mfderiv_id, mfderiv_const] at hprod
      exact congrArg (fun L : ℝ →L[ℝ] (ℝ × (lQ × lQ)) => L 1) hprod
    rw [cZi] at hchain
    change deriv (fun s => f (s, w.2)) w.1 = mfderivWithin I 𝓘(ℝ, W) f Omega w (1, 0)
    rw [mfderivWithin_of_isOpen aoV hw]
    simpa +instances only [Function.comp_def, mfderiv_eq_fderiv] using! hchain
  have hT0 : Qe I 𝓘(ℝ, W) ∞ T0 Omega := he.comp_contMDiffOn hH
  have hT1 : Qe I 𝓘(ℝ, W) ∞ T1 Omega := hpartial T0 hT0
  have hT2 : Qe I 𝓘(ℝ, W) ∞ T2 Omega := hpartial T1 hT1
  have sO (f : ℝ × (M × M) → W) (hf : Qe I 𝓘(ℝ, W) ∞ f Omega)
      (z : abk) (j : Fin N) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) :
      Qi ℝ (fun s => f (s, vertices z j, vertices z (finRotate N j))) t := by
    have hm : (t, vertices z j, vertices z (finRotate N j)) ∈ Omega := ⟨ht, hadj z j⟩
    exact mdifferentiableAt_iff_differentiableAt.mp
      (((hf.contMDiffAt (aoV.mem_nhds hm)).mdifferentiableAt (by simp)).comp t
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const))
  let B : abk → ℝ → W := fun z x => e (beta z x)
  have hB (z : abk) : Qj ℝ ∞ (B z) := (he.comp (aam z)).contDiff
  have hB1 (z : abk) : Qj ℝ ∞ (deriv (B z)) := by
    simpa using (hB z).iterate_deriv 1
  let J : abk → ℝ → (W × W) × W := fun z x =>
    ((B z x, deriv (B z) x), deriv (deriv (B z)) x)
  let cell : Fin N → abk → ℝ → (W × W) × W := fun j z s =>
    ((T0 (rN s, vertices z j, vertices z (finRotate N j)),
      deriv rN s • T1 (rN s, vertices z j, vertices z (finRotate N j))),
      (deriv rN s) ^ 2 • T2 (rN s, vertices z j, vertices z (finRotate N j)) +
        deriv (deriv rN) s • T1 (rN s, vertices z j, vertices z (finRotate N j)))
  have kXe (z : abk) (j : Fin N) {s : ℝ} (hs : s ∈ Icc 0 ell) :
      J z (acv N j + s) = cell j z s := by
    let q : ℝ → W := fun v => T0 (rN v, vertices z j, vertices z (finRotate N j))
    let q1 : ℝ → W := fun v => deriv rN v •
      T1 (rN v, vertices z j, vertices z (finRotate N j))
    have hqd (v : ℝ) (hv : v ∈ Icc 0 ell) : Qo q (q1 v) v := by
      exact ((sO T0 hT0 z j (hunit (dy3 hv))).hasDerivAt.scomp v
        ((hrN.differentiable (by simp) v).hasDerivAt))
    have hR9 (v : ℝ) (hv : v ∈ Icc 0 ell) : Qo q1
        ((deriv rN v) ^ 2 • T2 (rN v, vertices z j, vertices z (finRotate N j)) +
          deriv (deriv rN) v • T1 (rN v, vertices z j, vertices z (finRotate N j))) v := by
      have hd := ((fHF.differentiable (by simp) v).hasDerivAt).smul
        ((sO T1 hT1 z j (hunit (dy3 hv))).hasDerivAt.scomp v
          ((hrN.differentiable (by simp) v).hasDerivAt))
      simpa +instances only [q1, T2, Pi.smul_apply, Function.comp_def, smul_smul, pow_two]
        using! hd
    have heq : EqOn (fun v => B z (acv N j + v)) q (Icc 0 ell) :=
      fun v hv => congrArg e (hR8 z j hv)
    have fO (v : ℝ) (hv : v ∈ Icc 0 ell) :
        deriv (B z) (acv N j + v) = q1 v := by
      have hu := uniqueDiffOn_Icc hell v hv
      have hdf : Qi ℝ (fun w => B z (acv N j + w)) v :=
        ((hB z).differentiable (by simp) _).comp v
          ((differentiableAt_const (acv N j)).add differentiableAt_id)
      have hd := derivWithin_congr heq (heq hv)
      rw [hdf.derivWithin hu, (hqd v hv).differentiableAt.derivWithin hu,
        deriv_comp_const_add, (hqd v hv).deriv] at hd
      exact hd
    have kJ : deriv (deriv (B z)) (acv N j + s) =
        (cell j z s).2 := by
      have hu := uniqueDiffOn_Icc hell s hs
      have hdf : Qi ℝ (fun w => deriv (B z) (acv N j + w)) s :=
        ((hB1 z).differentiable (by simp) _).comp s
          ((differentiableAt_const (acv N j)).add differentiableAt_id)
      have hd := derivWithin_congr fO (fO s hs)
      rw [hdf.derivWithin hu, (hR9 s hs).differentiableAt.derivWithin hu,
        deriv_comp_const_add, (hR9 s hs).deriv] at hd
      exact hd
    exact Prod.ext (Prod.ext (heq hs) (fO s hs)) kJ
  let clamp : ℝ → ℝ := fun s => projIcc 0 1 (by norm_num) (rN s)
  have bqd : Qc clamp := continuous_subtype_val.comp
    (continuous_projIcc.comp hrN.continuous)
  have kXf (s : ℝ) : clamp s ∈ Icc (0 : ℝ) 1 := (projIcc _ _ _ _).property
  have kXg {s : ℝ} (hs : s ∈ Icc 0 ell) : clamp s = rN s := by
    exact congrArg Subtype.val (projIcc_of_mem (by norm_num) (dy3 hs))
  let data : Fin N → abk × ℝ → (W × W) × W := fun j w =>
    ((T0 (clamp w.2, vertices w.1 j, vertices w.1 (finRotate N j)),
      deriv rN w.2 • T1 (clamp w.2, vertices w.1 j, vertices w.1 (finRotate N j))),
      (deriv rN w.2) ^ 2 • T2 (clamp w.2, vertices w.1 j, vertices w.1 (finRotate N j)) +
        deriv (deriv rN) w.2 • T1 (clamp w.2, vertices w.1 j, vertices w.1 (finRotate N j)))
  have z4 (j : Fin N) : Qc (data j) := by
    let input : abk × ℝ → ℝ × (M × M) := fun w =>
      (clamp w.2, vertices w.1 j, vertices w.1 (finRotate N j))
    have hi : Qc input := (bqd.comp continuous_snd).prodMk
      (((bHN j).comp continuous_fst).prodMk ((bHN (finRotate N j)).comp continuous_fst))
    have hm (w : abk × ℝ) : input w ∈ Omega :=
      ⟨hunit (kXf w.2), hadj w.1 j⟩
    have h0 := hT0.continuousOn.comp_continuous (f := input) hi hm
    have h1 := hT1.continuousOn.comp_continuous (f := input) hi hm
    have h2 := hT2.continuousOn.comp_continuous (f := input) hi hm
    exact (h0.prodMk ((fHF.continuous.comp continuous_snd).smul h1)).prodMk
      ((((fHF.continuous.comp continuous_snd).pow 2).smul h2).add
        ((kXa.continuous.comp continuous_snd).smul h1))
  let alpha : Fin N → ℝ → C(abk, (W × W) × W) := fun j s =>
    ⟨fun z => data j (z, s), (z4 j).comp (continuous_id.prodMk continuous_const)⟩
  have aal (j : Fin N) : Qc (alpha j) :=
    ContinuousMap.continuous_of_continuous_uncurry _ ((z4 j).comp continuous_swap)
  have fHG (j : Fin N) (z : abk) {s : ℝ} (hs : s ∈ Icc 0 ell) :
      alpha j s z = cell j z s := by
    change data j (z, s) = cell j z s
    dsimp only [data]
    rw [kXg hs]
  have hmatch (j : Fin N) : alpha j ell = alpha (finRotate N j) 0 := by
    apply ContinuousMap.ext
    intro z
    rw [fHG j z ⟨hell.le, le_rfl⟩,
      fHG (finRotate N j) z ⟨le_rfl, hell.le⟩]
    simp only [cell, kXb, kXc, dlH.1, dlH.2, hR7.1, hR7.2,
      zero_smul, zero_pow (by omega : (2 : ℕ) ≠ 0), zero_add]
    rw [show T0 (1, vertices z j, vertices z (finRotate N j)) =
      e (vertices z (finRotate N j)) from congrArg e (ad5 _ _ (hadj z j)).2.1,
      show T0 (0, vertices z (finRotate N j), vertices z (finRotate N (finRotate N j))) =
        e (vertices z (finRotate N j)) from congrArg e (ad5 _ _ (hadj z (finRotate N j))).1]
  obtain ⟨Q, hQ, hQP, kXh⟩ := kWQ hN hell alpha
    (fun j => (aal j).continuousOn) hmatch
  rw [cPB] at hQP
  have hcover {x : ℝ} (hx : x ∈ Icc 0 c9) :
      ∃ j : Fin N, ∃ s ∈ Icc 0 ell, x = acv N j + s := by
    rcases lt_or_eq_of_le hx.2 with hlt | rfl
    · have dy4 : 0 ≤ x / ell := div_nonneg hx.1 hell.le
      have hj : Nat.floor (x / ell) < N := (Nat.floor_lt dy4).mpr
        ((div_lt_iff₀ hell).mpr (by simpa only [cPB] using hlt))
      let j : Fin N := ⟨Nat.floor (x / ell), hj⟩
      refine ⟨j, x - acv N j, ⟨?_, ?_⟩, by ring⟩
      · exact sub_nonneg.mpr ((le_div_iff₀ hell).mp (Nat.floor_le dy4))
      · have hh := (div_lt_iff₀ hell).mp (Nat.lt_floor_add_one (x / ell))
        change x - (Nat.floor (x / ell) : ℝ) * ell ≤ ell
        nlinarith only [hh]
    · let j : Fin N := ⟨N - 1, by omega⟩
      refine ⟨j, ell, ⟨hell.le, le_rfl⟩, ?_⟩
      have hn : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast (by omega : N - 1 + 1 = N)
      change c9 = ((N - 1 : ℕ) : ℝ) * ell + ell
      rw [← cPB, ← hn]
      ring
  have kXi (z : abk) : Function.Periodic (J z) c9 := by
    have hp0 : Function.Periodic (B z) c9 := fun x => congrArg e (hR5 z x)
    have hp1 := hp0.a2J ((hB z).differentiable (by simp))
    have hp2 := hp1.a2J ((hB1 z).differentiable (by simp))
    exact fun x => Prod.ext (Prod.ext (hp0 x) (hp1 x)) (hp2 x)
  have aoW (z : abk) (x : ℝ) : Q x z = J z x := by
    have hon {x : ℝ} (hx : x ∈ Icc 0 c9) : Q x z = J z x := by
      obtain ⟨j, s, hs, rfl⟩ := hcover hx
      rw [show acv N j = (j.val : ℝ) * ell from rfl, kXh j s hs]
      exact (fHG j z hs).trans (kXe z j hs).symm
    let k : ℤ := Int.floor (x / c9)
    let y : ℝ := x - (k : ℝ) * c9
    have hy : y ∈ Icc 0 c9 := by
      have h0 := (le_div_iff₀ hP).mp (Int.floor_le (x / c9))
      have h1 := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (x / c9))
      dsimp only [y, k]
      constructor <;> linarith only [h0, h1]
    have hx : x = y + (k : ℝ) * c9 := by dsimp [y]; ring
    rw [hx, hQP.int_mul k y, (kXi z).int_mul k y]
    exact hon hy
  have hJ : Qc (fun w : abk × ℝ => J w.1 w.2) := by
    have hc := continuous_eval.comp ((hQ.comp continuous_snd).prodMk continuous_fst)
    exact hc.congr (fun w => aoW w.1 w.2)
  obtain ⟨kXj, hSh, kXk⟩ :=
    uBB D beta
      (fun z => (aam z).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
      he hU heU jD bEJ hJ.fst.fst hJ.fst.snd hJ.snd
  obtain ⟨family, acg⟩ := joU beta hR5
    (fun z => (aam z).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)) kXj hSh
  have fHH (z : abk) : qo (family z) = beta z := funext (acg z)
  refine ⟨polygon, fun _ _ => rfl, family, acg,
    fun z => by rw [fHH z]; exact aam z, ?_, ?_, ?_⟩
  · simpa only [fHH] using hSh
  · simpa only [fHH] using kXk
  · intro z x
    obtain ⟨t, ht, htx⟩ := cOw x
    have ht' : t ∈ Icc 0 c9 := ht
    obtain ⟨j, s, hs, hts⟩ := hcover ht'
    have hpoint : g.edist (beta z t) (vertices z j) ≤ ENNReal.ofReal (S * ell) := by
      rw [hts, hR8 z j hs]
      have hh := (ad5 _ _ (hadj z j)).2.2.2.2.2
        (rN s) (dy3 hs) 0 ⟨le_rfl, zero_le_one⟩
      rw [(ad5 _ _ (hadj z j)).1, sub_zero,
        abs_of_nonneg (dy3 hs).1] at hh
      rw [hh]
      calc
        _ ≤ 1 * g.edist (vertices z j) (vertices z (finRotate N j)) :=
          mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal (dy3 hs).2) _
        _ ≤ _ := by simpa only [one_mul] using hRY z j
    have bon : g.edist (vertices z j) (gamma z t) ≤ ENNReal.ofReal (S * ell) := by
      have horder : acv N j ≤ t := by linarith only [hs.1, hts]
      have hh := hQ8 z (fHE j).1 horder ht'.2
      apply hh.trans (ENNReal.ofReal_le_ofReal ?_)
      apply mul_le_mul_of_nonneg_left _ hS
      linarith only [hs.2, hts]
    have iJ : g.edist (beta z t) (gamma z t) < ENNReal.ofReal epsilon := by
      apply (edist_triangle _ (vertices z j) _).trans_lt
      apply (add_le_add hpoint bon).trans_lt
      rw [← ENNReal.ofReal_add (mul_nonneg hS hell.le) (mul_nonneg hS hell.le)]
      apply (ENNReal.ofReal_lt_ofReal_iff hepsilon).mpr
      have hh := hQ9.trans_le (min_le_right r (epsilon / 3))
      linarith only [hh, hepsilon]
    have agL : (⟨lO t, amC t⟩ : q9) = x :=
      Subtype.ext htx
    have fq (loop : yW (M := M)) :
        qo loop t = loop x := by
      calc
        _ = loop ⟨lO t, amC t⟩ :=
          loop.boundary ⟨lO t, amC t⟩
        _ = loop x := congrArg loop agL
    have htrace : family z x = beta z t :=
      (fq (family z)).symm.trans (acg z t)
    have bon : gamma z t = Gamma z x := fq (Gamma z)
    change g.edist (family z x) (Gamma z x) < _
    rw [htrace, ← bon]
    exact iJ
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Filter Set
open scoped Topology ContDiff ComplexConjugate
namespace Complex
theorem orF {f : ℂ → ℂ} {z : ℂ}
    (hf : Qi ℝ f z)
    (heq : fderiv ℝ f z 1 + I * fderiv ℝ f z I = 0) :
    Qi ℂ f z := by
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨hf, ?_⟩
  change fderiv ℝ f z I = I * fderiv ℝ f z 1
  have hh := congrArg (fun a : ℂ => I * a) heq
  simp only [mul_add, ← mul_assoc, I_mul_I, neg_one_mul, mul_zero] at hh
  linear_combination -hh
theorem orG (f : ℂ ≃ₜ ℂ) {z : ℂ}
    (hf : Qi ℂ (f : ℂ → ℂ) (f.symm z))
    (hfi : Qi ℝ (f.symm : ℂ → ℂ) z) :
    deriv (f : ℂ → ℂ) (f.symm z) ≠ 0 ∧ Qi ℂ (f.symm : ℂ → ℂ) z := by
  let c := deriv (f : ℂ → ℂ) (f.symm z)
  let L := fderiv ℝ (f.symm : ℂ → ℂ) z
  have hprod : ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).comp L =
      ContinuousLinearMap.id ℝ ℂ := by
    have hh := ((hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp z hfi.hasFDerivAt).fderiv
    simpa only [Function.comp_def, f.apply_symm_apply, fderiv_fun_id] using hh.symm
  have hmul (v : ℂ) : L v * c = v := congrArg (fun A : ℂ →L[ℝ] ℂ => A v) hprod
  have hc : c ≠ 0 := by
    intro hzero
    have hh := hmul 1
    rw [hzero, mul_zero] at hh
    exact zero_ne_one hh
  refine ⟨hc, differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hfi, ?_⟩⟩
  change L I = I * L 1
  apply mul_right_cancel₀ hc
  rw [hmul, mul_assoc, hmul, mul_one]
theorem orx (f μ : ℂ → ℂ)
    (hf : Differentiable ℝ f) (hμ : Qr μ)
    (heq : ∀ z, fderiv ℝ f z 1 + I * fderiv ℝ f z I =
      μ z * (fderiv ℝ f z 1 - I * fderiv ℝ f z I)) :
    ∀ᶠ z in cocompact ℂ, Qi ℂ f z := by
  filter_upwards [hμ.compl_mem_cocompact] with z hz
  apply orF (hf z)
  rw [heq, image_eq_zero_of_notMem_tsupport hz, zero_mul]
theorem t7s (f : ℂ ≃ₜ ℂ)
    (hfi : Differentiable ℝ (f.symm : ℂ → ℂ))
    (hf : ∀ᶠ z in cocompact ℂ, Qi ℂ (f : ℂ → ℂ) z) :
    ∀ᶠ z in cocompact ℂ, Qi ℂ (f.symm : ℂ → ℂ) z := by
  filter_upwards [f.symm.isClosedEmbedding.tendsto_cocompact.eventually hf] with z hz
  exact (orG f hz (hfi z)).2
theorem t7t (f : ℂ ≃ₜ ℂ) (hf0 : f 0 = 0)
    (hf : Qj ℝ ∞ (f : ℂ → ℂ)) (hfi : Qj ℝ ∞ (f.symm : ℂ → ℂ))
    (μ : ℂ → ℂ) (hμ : Qr μ)
    (heq : ∀ z, fderiv ℝ (f : ℂ → ℂ) z 1 + I * fderiv ℝ (f : ℂ → ℂ) z I =
      μ z * (fderiv ℝ (f : ℂ → ℂ) z 1 - I * fderiv ℝ (f : ℂ → ℂ) z I)) :
    Qj ℝ ∞ (fJQ f hf0 : ℂ → ℂ) ∧
      Qj ℝ ∞ ((fJQ f hf0).symm : ℂ → ℂ) := by
  have cZE := orx f μ
    (hf.differentiable (by simp)) hμ heq
  have hi := t7s f (hfi.differentiable (by simp)) cZE
  exact ⟨orH f hf0 hf cZE,
    orH f.symm
      (f.injective (by simpa only [f.apply_symm_apply] using hf0.symm)) hfi hi⟩
end Complex
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 3
open Set Bundle
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem k6d (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (hc : aeE P.flow c) :
    Qu ℝ ∞ (fun z : ℝ × ℝ => aoD P c z.2 z.1) (univ ×ˢ Ioo a b) := by
  let := P.charts.chartedSpace
  have hB : Qn (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
      (T% P.charts.aWi) := (oY.ck1 P).c8V
  exact oY.clf P.flow c hc.aoa _ _
    (oY.czy P.flow c hc)
    (hB.comp_contMDiffOn hc.aoa)
theorem uaO (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (hc : aeE P.flow c)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    am2 P.flow c t (aoD P c t) x =
      deriv (deriv (aoD P c t)) x / oc P.flow c t x ^ 2 -
        deriv (oc P.flow c t) x * deriv (aoD P c t) x /
          oc P.flow c t x ^ 3 := by
  have hu : Qj ℝ ∞ (aoD P c t) :=
    (k6d P c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hdu : Qo (deriv (aoD P c t)) (deriv (deriv (aoD P c t)) x) x :=
    ((hu.contDiffAt.derivWithin (m := ∞) (by simp)).differentiableAt
      (by simp)).hasDerivAt
  have hv := ((oY.c8U P.flow c hc (Ioo_subset_Icc_self ht)).differentiable
    (by norm_num) x).hasDerivAt
  have hpos := (oY.aDl P.flow c hc (Ioo_subset_Icc_self ht) x).ne'
  have hprod := (hv.fun_inv hpos).fun_mul hdu
  unfold am2 ab4
  rw [hprod.deriv]
  field_simp
  ring
theorem uaP (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (hc : aeE P.flow c)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    Qo (fun r => aoD P c r x)
      (deriv (deriv (aoD P c t)) x / oc P.flow c t x ^ 2 -
        deriv (oc P.flow c t) x * deriv (aoD P c t) x /
          oc P.flow c t x ^ 3 +
        (abB P.flow c t x + ajm P.flow c t x) *
          aoD P c t x) t := by
  simpa only [uaO P c hc ht x] using oY.jq7 P c hc ht x
theorem osY
    (P : oY.ac5 F circumference) (c : ℝ → ℝ → P.charts.Point)
    (t x : ℝ) :
    ajm P.flow c t x + abB P.flow c t x =
      (F.connection t).e4 (c x t).1
        (P.charts.split (c x t) (afv P.flow c t x)).1
        (P.charts.split (c x t) (afv P.flow c t x)).1 +
      (F.metric t).inner (c x t).1
        (P.charts.split (c x t) (adK P.flow c t x)).1
        (P.charts.split (c x t) (adK P.flow c t x)).1 +
      ((P.flow.metric t).inner (c x t) (adK P.flow c t x)
        (P.charts.aWi (c x t))) ^ 2 := by
  rw [ajm, (oY.ck1 P).e4_split]
  have hsplit := juh P t (c x t) (adK P.flow c t x)
  change _ = abB P.flow c t x - _ at hsplit
  linarith
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle intervalIntegral
namespace PoincareMT.bSv
private theorem jsj : IsCoveringMap al7 := by
  have h := (AddCircle.isCoveringMap_coe (2 * Real.pi)).homeomorph_comp cQg
  convert! h using 1
  funext x
  exact (ep7 x).symm
private theorem h4S (x y : ℝ) :
    al7 x = al7 y ↔ ∃ n : ℤ, x = y + n * (2 * Real.pi) := by
  have he : al7 x = al7 y ↔ Circle.exp x = Circle.exp y := by
    unfold al7
    rw [← ep7 x, ← ep7 y]
    constructor
    · intro h
      exact congrArg AddCircle.homeomorphCircle' (cQg.injective h)
    · intro h
      apply congrArg cQg
      exact AddCircle.homeomorphCircle'.injective h
  exact he.trans Circle.exp_eq_exp
private theorem gsS : Function.Periodic al7 (2 * Real.pi) := by
  intro x
  exact (h4S _ _).mpr ⟨1, by simp⟩
private theorem tTM (beta : q9 ≃ₜ q9) :
    ∃ h : ℝ ≃ₜ ℝ, ∀ x : ℝ, al7 (h x) = beta (al7 x) := by
  let f : C(ℝ, q9) := ⟨fun x => beta (al7 x),
    beta.continuous.comp dzI.1⟩
  obtain ⟨y, hy⟩ := dzI.2 (f 0)
  obtain ⟨h, ⟨h0, hh⟩, _⟩ := jsj.existsUnique_continuousMap_lifts f 0 y hy
  have hhx (x : ℝ) : al7 (h x) = beta (al7 x) := congrFun hh x
  let f' : C(ℝ, q9) := ⟨fun x => beta.symm (al7 x),
    beta.symm.continuous.comp dzI.1⟩
  obtain ⟨g, ⟨g0, hg⟩, _⟩ := jsj.existsUnique_continuousMap_lifts f' y 0 (by
    change al7 0 = beta.symm (al7 y)
    rw [hy]
    exact (beta.symm_apply_apply _).symm)
  have hgx (x : ℝ) : al7 (g x) = beta.symm (al7 x) := congrFun hg x
  have hgh : (fun x => g (h x)) = id := jsj.eq_of_comp_eq
    (g.continuous.comp h.continuous) continuous_id (by
      funext x
      change al7 (g (h x)) = al7 x
      rw [hgx, hhx, beta.symm_apply_apply]) 0 (by simp only [h0, g0, id_eq])
  have hhg : (fun x => h (g x)) = id := jsj.eq_of_comp_eq
    (h.continuous.comp g.continuous) continuous_id (by
      funext x
      change al7 (h (g x)) = al7 x
      rw [hhx, hgx, beta.apply_symm_apply]) y (by simp only [h0, g0, id_eq])
  exact ⟨{
    toFun := h
    invFun := g
    left_inv := congrFun hgh
    right_inv := congrFun hhg
    continuous_toFun := h.continuous
    continuous_invFun := g.continuous }, hhx⟩
private theorem tTN (h : ℝ ≃ₜ ℝ) : StrictMono h ∨ StrictAnti h := by
  have hi := h.continuous.continuousOn.strictMonoOn_of_injOn_Icc'
    (show (0 : ℝ) ≤ 1 by norm_num) h.injective.injOn
  rcases hi with hi | hi
  · exact Or.inl (h.continuous.strictMonoOn_of_inj_rigidity h.injective (by norm_num) hi)
  · right
    have hn : StrictMonoOn (fun x : ℝ => -h x) (Icc 0 1) := fun x hx y hy hxy =>
      neg_lt_neg (hi hx hy hxy)
    have hni : Function.Injective (fun x : ℝ => -h x) := neg_injective.comp h.injective
    have hm := h.continuous.neg.strictMonoOn_of_inj_rigidity hni (by norm_num) hn
    intro x y hxy
    exact neg_lt_neg_iff.mp (hm hxy)
private theorem tTO
    (beta : q9 ≃ₜ q9) (h : ℝ → ℝ) (hc : Qc h) (hm : StrictMono h)
    (he : ∀ x : ℝ, al7 (h x) = beta (al7 x)) (x : ℝ) :
    h (x + 2 * Real.pi) = h x + 2 * Real.pi := by
  have hP : 0 < 2 * Real.pi := by positivity
  have hinc : h x < h (x + 2 * Real.pi) := hm (by linarith)
  have heq : al7 (h (x + 2 * Real.pi)) = al7 (h x) := by
    rw [he, he, gsS x]
  obtain ⟨n, hn⟩ := (h4S _ _).mp heq
  have tTP : (0 : ℝ) < n := by nlinarith
  have hnpos : (0 : ℤ) < n := by exact_mod_cast tTP
  have hn1 : (1 : ℤ) ≤ n := by omega
  have tTQ : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hle : h x + 2 * Real.pi ≤ h (x + 2 * Real.pi) := by nlinarith
  apply le_antisymm _ hle
  by_contra! hgt
  obtain ⟨y, hy, hhy⟩ := intermediate_value_Ioo (by linarith : x ≤ x + 2 * Real.pi)
    hc.continuousOn ⟨by linarith, hgt⟩
  have a0u : al7 y = al7 x := by
    apply beta.injective
    rw [← he y, ← he x, hhy, gsS (h x)]
  obtain ⟨m, hmy⟩ := (h4S _ _).mp a0u
  have hm0 : (0 : ℝ) < m := by nlinarith [hy.1]
  have hm1 : (m : ℝ) < 1 := by nlinarith [hy.2]
  have tTR : (0 : ℤ) < m := by exact_mod_cast hm0
  have tTS : m < (1 : ℤ) := by exact_mod_cast hm1
  omega
private theorem tTT
    (beta : q9 ≃ₜ q9) (h : ℝ → ℝ) (hc : Qc h) (hm : StrictAnti h)
    (he : ∀ x : ℝ, al7 (h x) = beta (al7 x)) (x : ℝ) :
    h (x + 2 * Real.pi) = h x - 2 * Real.pi := by
  have hP : 0 < 2 * Real.pi := by positivity
  have hinc : h (x + 2 * Real.pi) < h x := hm (by linarith)
  have heq : al7 (h (x + 2 * Real.pi)) = al7 (h x) := by
    rw [he, he, gsS x]
  obtain ⟨n, hn⟩ := (h4S _ _).mp heq
  have tTU : (n : ℝ) < 0 := by nlinarith
  have dPn : n < (0 : ℤ) := by exact_mod_cast tTU
  have hn1 : n ≤ (-1 : ℤ) := by omega
  have tTQ : (n : ℝ) ≤ -1 := by exact_mod_cast hn1
  have hle : h (x + 2 * Real.pi) ≤ h x - 2 * Real.pi := by nlinarith
  apply le_antisymm hle
  by_contra! hlt
  obtain ⟨y, hy, hhy⟩ := intermediate_value_Ioo' (by linarith : x ≤ x + 2 * Real.pi)
    hc.continuousOn ⟨hlt, by linarith⟩
  have a0u : al7 y = al7 x := by
    apply beta.injective
    rw [← he y, ← he x, hhy, gsS.sub_eq (h x)]
  obtain ⟨m, hmy⟩ := (h4S _ _).mp a0u
  have hm0 : (0 : ℝ) < m := by nlinarith [hy.1]
  have hm1 : (m : ℝ) < 1 := by nlinarith [hy.2]
  have tTR : (0 : ℤ) < m := by exact_mod_cast hm0
  have tTS : m < (1 : ℤ) := by exact_mod_cast hm1
  omega
set_option backward.isDefEq.respectTransparency false in
private theorem tTV
    {M : Type*} [Qb M] [Qd lQ M]
    [Qg (𝓡 3) ∞ M] (c eta : ℝ → M) (h : ℝ → ℝ)
    (hc : Qn (𝓘(ℝ, ℝ)) (𝓡 3) ∞ c)
    (hreg : ∀ x, jV (n := 3) c x ≠ 0)
    (jh : Qn (𝓘(ℝ, ℝ)) (𝓡 3) 1 eta) (hh : Qc h)
    (he : ∀ x, eta x = c (h x)) : Qj ℝ 1 h := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let q := chartAt lQ (c (h x))
  let I := c ⁻¹' q.source
  let C := q ∘ c
  have hs : c (h x) ∈ q.source := mem_chart_source lQ _
  have hI : IsOpen I := q.open_source.preimage hc.continuous
  have hC : Qu ℝ ∞ C I :=
    (contMDiffOn_chart.comp hc.contMDiffOn (fun _ ht => ht)).contDiffOn
  have hqd := (mdifferentiable_chart (I := 𝓡 3) (c (h x))).mdifferentiableAt hs
  have hcd := (hc (h x)).mdifferentiableAt (by simp)
  have hchain := congrArg (fun L : ℝ →L[ℝ] lQ => L 1)
    (mfderiv_comp (h x) hqd hcd)
  have hd : deriv C (h x) = mfderiv (𝓡 3) (𝓡 3) q (c (h x))
      (jV c (h x)) := by
    simpa +instances only [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      fderiv_apply_one_eq_deriv, jV, C] using! hchain
  have b5n : deriv C (h x) ≠ 0 := by
    intro hz
    apply hreg (h x)
    apply ((mdifferentiable_chart (I := 𝓡 3) (c (h x))).mfderiv hs).injective
    change mfderiv (𝓡 3) (𝓡 3) q (c (h x)) (jV c (h x)) =
      mfderiv (𝓡 3) (𝓡 3) q (c (h x)) 0
    rw [← hd, hz, map_zero]
  obtain ⟨j, U, J, sigma, V, hU, hJ, hCx, hhx, _, _, hsig, _, hinv, _⟩ :=
    atB.jrZ hI hs hC b5n
  have hs' : eta x ∈ q.source := by rw [he x]; exact hs
  have hqe : Qv ℝ 1 (q ∘ eta) x :=
    ((contMDiffOn_chart.contMDiffAt (q.open_source.mem_nhds hs')).comp x (jh x)).contDiffAt
  have tTW : Qv ℝ 1 sigma (q (eta x)) := by
    rw [he x]
    exact (hsig.contDiffAt (hU.mem_nhds hCx)).of_le (by simp)
  have hlocal : h =ᶠ[𝓝 x] sigma ∘ q ∘ eta := by
    filter_upwards [hh.continuousAt.preimage_mem_nhds (hJ.mem_nhds hhx)] with y hy
    change h y = sigma (q (eta y))
    rw [he y]
    exact (hinv (h y) hy).symm
  exact (tTW.comp x hqe).congr_of_eventuallyEq hlocal
variable {M : Type*} [Qb M] [T2Space M]
  [Qd lQ M] [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {D : aO g} {gamma : yW (M := M)}
theorem jsh (S : aAy g D gamma)
    (hsmooth : Qn (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (qo gamma))
    (l7 : ∀ x, jV (n := 3) (qo gamma) x ≠ 0) :
    ∃ h : ℝ ≃ₜ ℝ, Qj ℝ 1 h ∧
      (∀ x, S.disk.map (Proofs.lT.lO x) = qo gamma (h x)) ∧
      ((StrictMono h ∧ ∀ x, h (x + 2 * Real.pi) = h x + 2 * Real.pi) ∨
        (StrictAnti h ∧ ∀ x, h (x + 2 * Real.pi) = h x - 2 * Real.pi)) := by
  let beta : q9 ≃ₜ q9 := {
    toFun := S.disk.reparameterization.map
    invFun := S.disk.reparameterization.inverse
    left_inv := S.disk.reparameterization.tA
    right_inv := S.disk.reparameterization.z7
    continuous_toFun := S.disk.reparameterization.continuous_map
    continuous_invFun := S.disk.reparameterization.bp3 }
  obtain ⟨h, hh⟩ := tTM beta
  have he (x : ℝ) : S.disk.map (Proofs.lT.lO x) =
      qo gamma (h x) := by
    change S.disk.map (al7 x : aW) = _
    rw [S.disk.aBy]
    change gamma (beta (al7 x)) = _
    rw [← hh x]
    exact (gamma.boundary (al7 (h x))).symm
  refine ⟨h, tTV (qo gamma)
    (S.disk.map ∘ Proofs.lT.lO) h hsmooth l7
    S.jrX.1 h.continuous he, he, ?_⟩
  rcases tTN h with hm | hm
  · exact Or.inl ⟨hm, tTO beta h h.continuous hm hh⟩
  · exact Or.inr ⟨hm, tTT beta h h.continuous hm hh⟩
omit [T2Space M] in
private theorem omz (g : RiemannianMetric 3 M)
    (gamma : yW (M := M)) (s : ℝ) :
    g.pathELength (qo gamma) s (s + 2 * Real.pi) =
      ENNReal.ofReal (ayZ g gamma) := by
  rw [M04.cey g
    (Proofs.lT.bn9 gamma) (by linarith [Real.pi_pos])]
  apply congrArg ENNReal.ofReal
  simpa only [acA, zero_add, M04.aPt, ayZ, jV] using
    (Proofs.lT.gl2 g gamma).intervalIntegral_add_eq s 0
set_option backward.isDefEq.respectTransparency false in
theorem tTX (S : aAy g D gamma)
    (hsmooth : Qn (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (qo gamma))
    (l7 : ∀ x, jV (n := 3) (qo gamma) x ≠ 0) :
    (∫ theta in (-Real.pi)..Real.pi,
      g.cV (S.disk.map (Proofs.lT.lO theta))
        (jV (n := 3) (S.disk.map ∘ Proofs.lT.lO) theta)) =
      ayZ g gamma := by
  obtain ⟨h, hC1, he, aAg⟩ := jsh S hsmooth l7
  let eta := S.disk.map ∘ Proofs.lT.lO
  have jh : Qn (𝓘(ℝ, ℝ)) (𝓡 3) 1 eta := S.jrX.1
  have heq : eta = qo gamma ∘ (h : ℝ → ℝ) := funext he
  have hab : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have uj : g.pathELength eta (-Real.pi) Real.pi =
      ENNReal.ofReal (ayZ g gamma) := by
    let : Bundle.RiemannianBundle (Qk (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    rw [heq]
    rcases aAg with ⟨hm, hp⟩ | ⟨hm, hp⟩
    · have hl : g.pathELength (qo gamma ∘ (h : ℝ → ℝ))
          (-Real.pi) Real.pi =
          g.pathELength (qo gamma) (h (-Real.pi)) (h Real.pi) :=
        Manifold.pathELength_comp_of_monotoneOn (I := 𝓡 3) (M := M) hab (hm.monotone.monotoneOn _)
          (hC1.differentiable one_ne_zero).differentiableOn
          (hsmooth.mdifferentiable (by simp)).mdifferentiableOn
      have j6 : h Real.pi = h (-Real.pi) + 2 * Real.pi := by
        simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring] using hp (-Real.pi)
      rw [hl, j6]
      exact omz g gamma _
    · have hl : g.pathELength (qo gamma ∘ (h : ℝ → ℝ))
          (-Real.pi) Real.pi =
          g.pathELength (qo gamma) (h Real.pi) (h (-Real.pi)) :=
        Manifold.pathELength_comp_of_antitoneOn (I := 𝓡 3) (M := M) hab (hm.antitone.antitoneOn _)
          (hC1.differentiable one_ne_zero).differentiableOn
          (hsmooth.mdifferentiable (by simp)).mdifferentiableOn
      have j6 : h (-Real.pi) = h Real.pi + 2 * Real.pi := by
        have hq := hp (-Real.pi)
        rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hq
        linarith
      rw [hl, j6]
      exact omz g gamma _
  rw [M04.cey g jh hab] at uj
  exact (ENNReal.ofReal_eq_ofReal_iff
    (intervalIntegral.integral_nonneg hab (fun _ _ => M04.cGn g eta _))
    (Proofs.lT.jgq g gamma)).mp uj
set_option backward.isDefEq.respectTransparency false in
theorem tTY (S : aAy g D gamma) (theta : ℝ) :
    g.cV (S.disk.map (Proofs.lT.lO theta))
      (mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7
        (Proofs.lT.lO theta) (Proofs.lT.lO theta)) =
      g.cV (S.disk.map (Proofs.lT.lO theta))
        (jV (n := 3) (S.disk.map ∘ Proofs.lT.lO) theta) := by
  let z := Proofs.lT.lO theta
  have hz : z ∈ n7 := by
    change ‖Proofs.lT.lO theta - 0‖ ≤ 1
    rw [sub_zero, Proofs.lT.amC]
  have hsum (v : aW) :
      (∑ i : Fin 2, v i • S.bLv z i) =
        mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7 z v := by
    let L := mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7 z
    have hh := congrArg L ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v)
    simpa only [map_sum, map_smul, EuclideanSpace.basisFun_repr, L,
      aAy.bLv] using hh
  have hn : ‖Proofs.lT.aoc theta‖ ^ 2 = 1 := by
    simp [Proofs.lT.aoc, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Real.sin_sq_add_cos_sq]
  rw [S.jrX.2 theta, hsum]
  unfold RiemannianMetric.cV
  rw [S.jr2 hz, S.jr2 hz,
    hn, Proofs.lT.amC, one_pow]
theorem tTZ (S : aAy g D gamma)
    (hsmooth : Qn (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (qo gamma))
    (l7 : ∀ x, jV (n := 3) (qo gamma) x ≠ 0) :
    Qx (fun theta =>
      g.cV (S.disk.map (Proofs.lT.lO theta))
        (mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7
          (Proofs.lT.lO theta) (Proofs.lT.lO theta)))
      MeasureTheory.volume (-Real.pi) Real.pi ∧
    (∫ theta in (-Real.pi)..Real.pi,
      g.cV (S.disk.map (Proofs.lT.lO theta))
        (mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7
          (Proofs.lT.lO theta) (Proofs.lT.lO theta))) =
      ayZ g gamma := by
  simp_rw [tTY S]
  exact ⟨(M04.bR2 g S.jrX.1).intervalIntegrable _ _,
    tTX S hsmooth l7⟩
end PoincareMT.bSv
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology BigOperators intervalIntegral
universe u
namespace PoincareMT.bSv
variable {M : Type u} [Qb M] [Qd lQ M]
  [Qg (𝓡 3) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem tT1 [T2Space M] [CompactSpace M]
    {a b : ℝ} (F : bY 3 M (Icc a b)) {J : Set ℝ} (hJ : IsOpen J)
    (C : bFj F J) (q : ℝ) (hq : q ∈ J)
    (hinj : Function.Injective (C.loops q : q9 → M)) :
    ∃ (d : ℝ) (dQ : M × ℝ → M) (V : (t : ℝ) → (p : M) → Qk (𝓡 3) p), 0 < d ∧
      (∀ s ∈ Ioo (-d) d, q + s ∈ J) ∧
      Qe ((𝓡 3).prod (𝓘(ℝ, ℝ))) (𝓡 3) ∞ dQ (univ ×ˢ Ioo (-d) d) ∧
      (∀ p, dQ (p, 0) = p) ∧
      Qn ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
        (fun w : ℝ × M => (⟨w.2, V w.1 w.2⟩ : Qf (𝓡 3) M)) ∧
      (∀ p s, s ∈ Ioo (-d) d →
        jV (n := 3) (fun r => dQ (p, r)) s = V (q + s) (dQ (p, s))) ∧
      ∀ s ∈ Ioo (-d) d, ∀ x : ℝ,
        dQ (qo (C.loops q) x, s) = qo (C.loops (q + s)) x := by
  have hc : Qe 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞
      (fun z : ℝ × ℝ => qo (C.loops z.1) z.2) (J ×ˢ univ) :=
    C.aoa.comp (contDiff_snd.prodMk contDiff_fst).contMDiff.contMDiffOn
      (fun _ hz => ⟨hz.2, hz.1⟩)
  obtain ⟨T, V, hT, hqT, hTJ, hV, hagree⟩ :=
    tT5 hJ C.loops hc q hq hinj (C.immersed q hq)
  obtain ⟨G, d, dQ, _hG, hMG, hd, htime, aaV, hzero, azn⟩ :=
    omB V T hT hV.contMDiffOn q hqT univ isCompact_univ
      ⟨qo (C.loops q) 0, mem_univ _⟩
  have hGp (p : M) : p ∈ G := hMG (mem_univ p)
  let V' := fun s p => V (q + s) p
  have hV' : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
      (fun z : ℝ × M => (⟨z.2, V' z.1 z.2⟩ : Qf (𝓡 3) M)) (univ ×ˢ univ) :=
    (hV.comp ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd)).contMDiffOn
  have h0 : (0 : ℝ) ∈ Ioo (-d) d := by constructor <;> linarith
  refine ⟨d, dQ, V, hd, (fun s hs => hTJ (htime s hs)),
    aaV.mono (fun z hz => ⟨hGp z.1, hz.2⟩), (fun p => hzero p (hGp p)), hV,
    (fun p s hs => (azn p (hGp p) s hs).2), ?_⟩
  intro s hs x
  have tT7 := omC V' univ isOpen_univ hV' (Ioo (-d) d)
    isOpen_Ioo isPreconnected_Ioo (subset_univ _) (fun r => dQ (qo (C.loops q) x, r))
    (fun r => qo (C.loops (q + r)) x) 0 h0
    (by simpa only [add_zero] using hzero (qo (C.loops q) x) (hGp _))
    (fun r hr => azn _ (hGp _) r hr) (fun r hr => ?_)
  · exact tT7 hs
  have htJ : q + r ∈ J := hTJ (htime r hr)
  have hbase : Qq 𝓘(ℝ, ℝ) (𝓡 3)
      (fun t => qo (C.loops t) x) (q + r) :=
    ((hc.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨htJ, mem_univ x⟩)).comp
      (q + r) (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt).mdifferentiableAt (by simp)
  have hadd : Qq 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => q + t) r :=
    (differentiableAt_const q |>.add differentiableAt_id).mdifferentiableAt
  refine ⟨hbase.comp r hadd, ?_⟩
  have hchain := mfderiv_comp r hbase hadd
  have hshift : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => q + t) r 1 = 1 := by
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv, id_eq] using!
      ((hasDerivAt_id r).const_add q).deriv
  have hh := congrArg (fun L : ℝ →L[ℝ]
      Qk (𝓡 3) (qo (C.loops (q + r)) x) => L 1) hchain
  change jV (n := 3) (fun t => qo (C.loops (q + t)) x) r =
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => qo (C.loops t) x) (q + r)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => q + t) r 1) at hh
  rw [hshift] at hh
  exact hh.trans (hagree (q + r) (htime r hr) x).symm
set_option backward.isDefEq.respectTransparency false in
private theorem tT8 {T : Set ℝ} (hT : IsOpen T)
    (dQ : ℝ × M → M)
    (aaV : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞ dQ (T ×ˢ univ)) :
    Qe ((𝓘(ℝ, ℝ)).prod ((𝓡 3).prod (𝓡 3))) ((𝓡 3).prod (𝓡 3)) ∞
      (fun w : ℝ × Qf (𝓡 3) M =>
        (⟨dQ (w.1, w.2.proj),
          mfderiv ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) dQ (w.1, w.2.proj)
            (0, w.2.snd)⟩ : Qf (𝓡 3) M)) (T ×ˢ univ) := by
  let P := (𝓘(ℝ, ℝ)).prod (𝓡 3)
  have hz : Qn ((𝓘(ℝ, ℝ)).prod ((𝓡 3).prod (𝓡 3)))
      ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) ∞
      (fun w : ℝ × Qf (𝓡 3) M =>
        (⟨w.1, (0 : ℝ)⟩ : Qf 𝓘(ℝ, ℝ) ℝ)) :=
    (Bundle.contMDiff_zeroSection (IB := 𝓘(ℝ, ℝ)) (F := ℝ) (𝕜 := ℝ)
      (E := Qk 𝓘(ℝ, ℝ))).comp contMDiff_fst
  have hlift : Qn ((𝓘(ℝ, ℝ)).prod ((𝓡 3).prod (𝓡 3)))
      (P.prod 𝓘(ℝ, ℝ × lQ)) ∞
      (fun w : ℝ × Qf (𝓡 3) M =>
        (⟨(w.1, w.2.proj), (0, w.2.snd)⟩ : Qf P (ℝ × M))) :=
    contMDiff_equivTangentBundleProd_symm.comp (hz.prodMk contMDiff_snd)
  have aks := aaV.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    ((hT.prod isOpen_univ).uniqueMDiffOn)
  have h := aks.comp (hlift.contMDiffOn (s := T ×ˢ univ))
    (fun w (hw : w ∈ T ×ˢ univ) => ⟨hw.1, mem_univ _⟩)
  apply h.congr
  intro w hw
  change (⟨dQ (w.1, w.2.proj),
    mfderiv P (𝓡 3) dQ (w.1, w.2.proj) (0, w.2.snd)⟩ : Qf (𝓡 3) M) =
      ⟨dQ (w.1, w.2.proj), mfderivWithin P (𝓡 3) dQ (T ×ˢ univ)
        (w.1, w.2.proj) (0, w.2.snd)⟩
  have he := mfderivWithin_of_isOpen (I := P) (I' := 𝓡 3) (f := dQ)
    (x := (w.1, w.2.proj)) (hT.prod isOpen_univ) ⟨hw.1, mem_univ _⟩
  exact congrArg (fun L : Qk P (w.1, w.2.proj) →L[ℝ]
      Qk (𝓡 3) (dQ (w.1, w.2.proj)) =>
    (⟨dQ (w.1, w.2.proj), L (0, w.2.snd)⟩ : Qf (𝓡 3) M)) he.symm
private noncomputable def fJb {a b : ℝ} (F : bY 3 M (Icc a b))
    (dQ : ℝ × M → M) (w : ℝ × Qf (𝓡 3) M) : ℝ :=
  (1 / 2 : ℝ) * (F.metric w.1).inner (dQ (w.1, w.2.proj))
    (mfderiv ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) dQ (w.1, w.2.proj) (0, w.2.snd))
    (mfderiv ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) dQ (w.1, w.2.proj) (0, w.2.snd))
set_option backward.isDefEq.respectTransparency false in
private theorem omD {a b : ℝ} (F : bY 3 M (Icc a b))
    {T : Set ℝ} (hT : IsOpen T) (hTF : T ⊆ Ioo a b) (dQ : ℝ × M → M)
    (aaV : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞ dQ (T ×ˢ univ)) :
    Qe ((𝓘(ℝ, ℝ)).prod ((𝓡 3).prod (𝓡 3))) 𝓘(ℝ, ℝ) ∞
      (fJb F dQ) (T ×ˢ univ) := by
  intro w hw
  have hcol := (tT8 hT dQ aaV).contMDiffAt
    ((hT.prod isOpen_univ).mem_nhds hw)
  have hbase := (Bundle.contMDiffAt_proj (Qk (𝓡 3))).comp w hcol
  have hm := (F.smooth.contMDiffAt
    (prod_mem_nhds (Icc_mem_nhds (hTF hw.1).1 (hTF hw.1).2) univ_mem)).comp w
      (contMDiffAt_fst.prodMk hbase)
  have hp := hm.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hcol hcol
  have hh := (Bundle.contMDiffAt_totalSpace.mp hp).2
  simp only [Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.trivialization_apply] at hh
  exact (contMDiffAt_const.mul hh).contMDiffWithinAt
set_option backward.isDefEq.respectTransparency false in
private theorem tT9 {T : Set ℝ} (hT : IsOpen T)
    (H : ℝ × Qf (𝓡 3) M → ℝ)
    (hH : Qe ((𝓘(ℝ, ℝ)).prod ((𝓡 3).prod (𝓡 3))) 𝓘(ℝ, ℝ) 1 H (T ×ˢ univ)) :
    Qh (fun w : ℝ × Qf (𝓡 3) M => deriv (fun t => H (t, w.2)) w.1)
      (T ×ˢ univ) := by
  intro w hw
  have hp : ContMDiffAt
      (((𝓘(ℝ, ℝ)).prod ((𝓡 3).prod (𝓡 3))).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 1
      (Function.uncurry (fun p : ℝ × Qf (𝓡 3) M => fun t => H (t, p.2)))
      (w, w.1) :=
    (hH.contMDiffAt ((hT.prod isOpen_univ).mem_nhds hw)).comp (w, w.1)
      (contMDiffAt_snd.prodMk contMDiffAt_fst.snd)
  have hd := hp.mfderiv (fun p : ℝ × Qf (𝓡 3) M => fun t => H (t, p.2))
    Prod.fst (m := 0) contMDiffAt_fst (by norm_num)
  have hh := hd.clm_apply (contMDiffAt_const (c := (1 : ℝ)))
  have akj : ContMDiffAt ((𝓘(ℝ, ℝ)).prod ((𝓡 3).prod (𝓡 3))) 𝓘(ℝ, ℝ) 0
      (fun p : ℝ × Qf (𝓡 3) M => deriv (fun t => H (t, p.2)) p.1) w := by
    simpa +instances only [inTangentCoordinates_model_space, mfderiv_eq_fderiv,
      fderiv_apply_one_eq_deriv] using! hh
  exact akj.continuousAt.continuousWithinAt
private noncomputable def bow (f : aW → M) (i : Fin 2)
    (z : aW) : Qf (𝓡 3) M :=
  ⟨f z, mfderivWithin (𝓡 2) (𝓡 3) f n7 z (EuclideanSpace.basisFun (Fin 2) ℝ i)⟩
private noncomputable def gsT {a b : ℝ} (F : bY 3 M (Icc a b))
    (dQ : ℝ × M → M) (f : aW → M) (w : ℝ × aW) : ℝ :=
  ∑ i : Fin 2, fJb F dQ (w.1, bow f i w.2)
private noncomputable def eL4 {a b : ℝ} (F : bY 3 M (Icc a b))
    (dQ : ℝ × M → M) (f : aW → M) (w : ℝ × aW) : ℝ :=
  ∑ i : Fin 2, deriv (fun t => fJb F dQ (t, bow f i w.2)) w.1
set_option backward.isDefEq.respectTransparency false in
private theorem omE {a b : ℝ} (F : bY 3 M (Icc a b))
    {T : Set ℝ} (hT : IsOpen T) (dQ : ℝ × M → M)
    (aaV : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞ dQ (T ×ˢ univ))
    (f : aW → M) (hf : Qe (𝓡 2) (𝓡 3) 1 f n7)
    {t : ℝ} (ht : t ∈ T) {z : aW} (hz : z ∈ Metric.ball (0 : aW) 1) :
    gsT F dQ f (t, z) =
      agl (F.metric t) (fun y => dQ (t, f y)) z := by
  have hn : n7 ∈ 𝓝 z :=
    mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall
  have hd := (hf.contMDiffAt hn).mdifferentiableAt one_ne_zero
  have hP := (aaV.contMDiffAt (x := (t, f z)) ((hT.prod isOpen_univ).mem_nhds
    ⟨ht, mem_univ (f z)⟩)).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp z hP (mdifferentiableAt_const.prodMk hd)
  have hcol (i : Fin 2) : mfderiv (𝓡 2) (𝓡 3) (fun y => dQ (t, f y)) z
      (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      mfderiv ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) dQ (t, f z)
        (0, (bow f i z).snd) := by
    rw [mfderiv_prodMk mdifferentiableAt_const hd, mfderiv_const] at hchain
    have hh := congrArg (fun L : aW →L[ℝ] Qk (𝓡 3) (dQ (t, f z)) =>
      L (EuclideanSpace.basisFun (Fin 2) ℝ i)) hchain
    simpa +instances only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, zero_apply, bow,
      mfderivWithin_of_mem_nhds hn] using! hh
  simp only [gsT, fJb, bow, agl,
    Matrix.trace, Matrix.diag_apply, xZ, hcol, Finset.mul_sum]
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem tUa {a b : ℝ} (F : bY 3 M (Icc a b))
    {T : Set ℝ} (hT : IsOpen T) (hTF : T ⊆ Ioo a b) (dQ : ℝ × M → M)
    (aaV : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞ dQ (T ×ˢ univ))
    (f : aW → M) (hf : Qe (𝓡 2) (𝓡 3) 1 f n7) :
    Qh (gsT F dQ f) (T ×ˢ n7) ∧
      Qh (eL4 F dQ f) (T ×ˢ n7) := by
  have hK := omD F hT hTF dQ aaV
  have hKt := tT9 hT (fJb F dQ)
    (hK.of_le (by simp))
  have harg (i : Fin 2) : Qh
      (fun w : ℝ × aW => (w.1, bow f i w.2)) (T ×ˢ n7) :=
    continuousOn_fst.prodMk
      ((fdI hf (EuclideanSpace.basisFun (Fin 2) ℝ i)).comp
        continuousOn_snd (fun _ hw => hw.2))
  have hE (i : Fin 2) : Qh
      (fun w : ℝ × aW => fJb F dQ (w.1, bow f i w.2))
      (T ×ˢ n7) :=
    hK.continuousOn.comp (harg i) (fun _ hw => ⟨hw.1, mem_univ _⟩)
  have hD (i : Fin 2) : Qh
      (fun w : ℝ × aW => deriv (fun t => fJb F dQ (t, bow f i w.2)) w.1)
      (T ×ˢ n7) := by
    convert! hKt.comp (harg i) (fun _ hw => ⟨hw.1, mem_univ _⟩) using 1
  constructor
  · apply ((hE 0).add (hE 1)).congr
    intro w _
    simp only [gsT, Fin.sum_univ_two, Pi.add_apply]
  · apply ((hD 0).add (hD 1)).congr
    intro w _
    simp only [eL4, Fin.sum_univ_two, Pi.add_apply]
set_option backward.isDefEq.respectTransparency false in
private theorem omF {a b : ℝ} (F : bY 3 M (Icc a b))
    {T : Set ℝ} (hT : IsOpen T) (hTF : T ⊆ Ioo a b) (dQ : ℝ × M → M)
    (aaV : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞ dQ (T ×ˢ univ))
    (f : aW → M) {t : ℝ} (ht : t ∈ T) (z : aW) :
    Qo (fun r => gsT F dQ f (r, z))
      (eL4 F dQ f (t, z)) t := by
  have hK := omD F hT hTF dQ aaV
  apply HasDerivAt.fun_sum
  intro i _
  have hs := (hK.contMDiffAt (x := (t, bow f i z)) ((hT.prod isOpen_univ).mem_nhds
    ⟨ht, mem_univ (bow f i z)⟩)).comp t
      (contMDiffAt_id.prodMk (contMDiffAt_const (c := bow f i z)))
  exact (hs.contDiffAt.differentiableAt (by simp)).hasDerivAt
private theorem tUb {a b : ℝ} (F : bY 3 M (Icc a b))
    {T : Set ℝ} (hT : IsOpen T) (hTF : T ⊆ Ioo a b) (dQ : ℝ × M → M)
    (aaV : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞ dQ (T ×ˢ univ))
    (f : aW → M) (hf : Qe (𝓡 2) (𝓡 3) 1 f n7)
    {t : ℝ} (ht : t ∈ T) :
    IntegrableOn (fun z => eL4 F dQ f (t, z)) n7 volume ∧
      Qo (fun r => ∫ z in n7,
        agl (F.metric r) (fun y => dQ (r, f y)) z)
        (∫ z in n7, eL4 F dQ f (t, z)) t := by
  obtain ⟨δ, hδ, hδT⟩ := Metric.mem_nhds_iff.mp (hT.mem_nhds ht)
  have cQ : Metric.closedBall t (δ / 2) ⊆ T := by
    intro r hr
    exact hδT (Metric.mem_ball.mpr
      (lt_of_le_of_lt (Metric.mem_closedBall.mp hr) (by linarith)))
  obtain ⟨hE, hD⟩ := tUa F hT hTF dQ aaV f hf
  obtain ⟨hI, hder⟩ := tUc
    (gsT F dQ f) (eL4 F dQ f) (by positivity : 0 < δ / 2)
    (hE.mono (prod_mono cQ Subset.rfl)) (hD.mono (prod_mono cQ Subset.rfl))
    (fun z _ r hr => omF F hT hTF dQ aaV f (cQ hr) z)
  refine ⟨hI, hder.congr_of_eventuallyEq ?_⟩
  filter_upwards [hT.mem_nhds ht] with r hr
  apply integral_congr_ae
  filter_upwards [ep8] with z hz
  exact (omE F hT dQ aaV f hf hr hz).symm
set_option backward.isDefEq.respectTransparency false in
private theorem tUd {g : RiemannianMetric 3 M}
    (D : aO g) (W : (p : M) → Qk (𝓡 3) p)
    (hW : Qn (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞
      (fun p => (⟨p, W p⟩ : Qf (𝓡 3) M)))
    (f : aW → M) (hf : Qe (𝓡 2) (𝓡 3) 1 f n7) (i : Fin 2) :
    Qh (fun z => (⟨f z,
      D.connection W (f z) (bow f i z).snd⟩ : Qf (𝓡 3) M)) n7 := by
  have hconn := D.smooth.contMDiff.contMDiff (σ := W) (by simpa using hW.contMDiffOn)
  have hc := hconn.continuousOn.comp hf.continuousOn (fun _ _ => mem_univ _)
  exact hc.clm_bundle_apply
    (fdI hf (EuclideanSpace.basisFun (Fin 2) ℝ i))
set_option backward.isDefEq.respectTransparency false in
private theorem tUe {g : RiemannianMetric 3 M}
    (D : aO g) (u : ℝ → aW → M) {U : Set (ℝ × aW)}
    (hU : IsOpen U)
    (hu : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 3) ∞ (Function.uncurry u) U)
    {t : ℝ} {z : aW} (htz : (t, z) ∈ U)
    (W : (p : M) → Qk (𝓡 3) p)
    (hW : Qn (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞
      (fun p => (⟨p, W p⟩ : Qf (𝓡 3) M)))
    (abx : ∀ y, jV (n := 3) (fun r => u r y) t = W (u t y)) (v : aW) :
    adf D (fun r => u r z)
      (fun r => mfderiv (𝓡 2) (𝓡 3) (u r) z v) t =
        D.connection W (u t z) (mfderiv (𝓡 2) (𝓡 3) (u t) z v) := by
  have sO : Qq (𝓡 2) (𝓡 3) (u t) z :=
    ((hu.contMDiffAt (hU.mem_nhds htz)).comp z
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have w8 : Qq 𝓘(ℝ, ℝ) (𝓡 2) (fun r : ℝ => z + r • v) 0 :=
    (contDiffAt_const (n := ∞) |>.add (contDiffAt_id.smul contDiffAt_const)).contMDiffAt
      |>.mdifferentiableAt (by simp)
  have aak : Qq 𝓘(ℝ, ℝ) (𝓡 3) (fun r : ℝ => u t (z + r • v)) 0 := by
    have hh : Qq (𝓡 2) (𝓡 3) (u t) (z + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using sO
    exact hh.comp 0 w8
  rw [ok6 D u hU hu htz v]
  have heq := oY.bsN D (γ := fun r : ℝ => u t (z + r • v)) (x := 0)
    (Filter.Eventually.of_forall (fun r => abx (z + r • v)))
  rw [heq, oY.dOt D aak W (hW.mdifferentiableAt (by simp))]
  have hpoint : z + (0 : ℝ) • v = z := by simp
  rw [hpoint, k2a sO v]
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem tT2 {a b : ℝ} (F : bY 3 M (Icc a b))
    {T : Set ℝ} (hT : IsOpen T) (hTF : T ⊆ Ioo a b) (dQ : ℝ × M → M)
    (aaV : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞ dQ (T ×ˢ univ))
    (f : aW → M) (hf : Qe (𝓡 2) (𝓡 3) 1 f n7)
    (hfi : Qe (𝓡 2) (𝓡 3) ∞ f (Metric.ball (0 : aW) 1))
    {t : ℝ} (ht : t ∈ T) (W : (p : M) → Qk (𝓡 3) p)
    (hW : Qn (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞
      (fun p => (⟨p, W p⟩ : Qf (𝓡 3) M)))
    (abx : ∀ p, jV (n := 3) (fun r => dQ (r, p)) t = W (dQ (t, p)))
    (abP : ∀ z ∈ Metric.ball (0 : aW) 1,
      ∃ c : ℝ, xZ (F.metric t) (fun y => dQ (t, f y)) z =
        c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (h4T : ∀ z ∈ Metric.ball (0 : aW) 1,
      b91 (F.connection t) (fun y => dQ (t, f y)) z = 0) :
    IntegrableOn (c9x (F.connection t) (fun y => dQ (t, f y)))
        n7 volume ∧
      Qo (fun r => ∫ z in n7,
        agl (F.metric r) (fun y => dQ (r, f y)) z)
        (-(∫ z in n7,
          c9x (F.connection t) (fun y => dQ (t, f y)) z) +
          ∫ θ in (-Real.pi)..Real.pi,
            (F.metric t).inner (dQ (t, f (Proofs.lT.lO θ)))
              (W (dQ (t, f (Proofs.lT.lO θ))))
              (mfderivWithin (𝓡 2) (𝓡 3) (fun y => dQ (t, f y)) n7
                (Proofs.lT.lO θ) (Proofs.lT.lO θ))) t := by
  let u := fun r z => dQ (r, f z)
  let U := T ×ˢ Metric.ball (0 : aW) 1
  have hU : IsOpen U := hT.prod Metric.isOpen_ball
  have hu : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 3) ∞ (Function.uncurry u) U :=
    aaV.comp (contMDiff_fst.contMDiffOn.prodMk
      (hfi.comp contMDiff_snd.contMDiffOn (fun _ hz => hz.2)))
      (fun _ hz => ⟨hz.1, mem_univ _⟩)
  have hPt : Qe (𝓡 3) (𝓡 3) ∞ (fun p => dQ (t, p)) univ :=
    aaV.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun _ _ => ⟨ht, mem_univ _⟩)
  have huf : Qe (𝓡 2) (𝓡 3) 1 (u t) n7 :=
    (hPt.of_le (by simp)).comp hf (fun _ _ => mem_univ _)
  let E := fun z i => (bow (u t) i z).snd
  let A := fun z i => (F.connection t).connection W (u t z) (E z i)
  have hV : Qh (fun z => (⟨u t z, W (u t z)⟩ : Qf (𝓡 3) M))
      n7 := hW.continuous.comp_continuousOn huf.continuousOn
  have hE (i : Fin 2) : Qh
      (fun z => (⟨u t z, E z i⟩ : Qf (𝓡 3) M)) n7 :=
    fdI huf (EuclideanSpace.basisFun (Fin 2) ℝ i)
  have hA (i : Fin 2) : Qh
      (fun z => (⟨u t z, A z i⟩ : Qf (𝓡 3) M)) n7 :=
    tUd (F.connection t) W hW (u t) huf i
  have hEe (z : aW) (hz : z ∈ Metric.ball (0 : aW) 1) (i : Fin 2) :
      E z i = mfderiv (𝓡 2) (𝓡 3) (u t) z (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
    have hn : n7 ∈ 𝓝 z :=
      mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall
    dsimp only [E, bow]
    rw [mfderivWithin_of_mem_nhds hn]
  have hAe (z : aW) (hz : z ∈ Metric.ball (0 : aW) 1) (i : Fin 2) :
      A z i = adf (F.connection t) (fun r => u r z)
        (fun r => mfderiv (𝓡 2) (𝓡 3) (u r) z (EuclideanSpace.basisFun (Fin 2) ℝ i)) t := by
    have hh := tUe (F.connection t) u hU hu ⟨ht, hz⟩ W hW
      (fun y => abx (f y)) (EuclideanSpace.basisFun (Fin 2) ℝ i)
    simpa only [A, hEe z hz i] using hh.symm
  obtain ⟨hAI, aqc⟩ := tUf F u hU hu
    (fun z hz => ⟨ht, hz⟩) (fun z => W (u t z)) E A hV hE hA
    (fun z _ => (abx (f z)).symm) hEe hAe abP h4T
  obtain ⟨hI, hder⟩ := tUb F hT hTF dQ aaV f hf ht
  let R := c9x (F.connection t) (u t)
  let B := fdC F u t
  have hBI : IntegrableOn B n7 volume := hAI
  have nQ : (fun z => eL4 F dQ f (t, z))
      =ᵐ[volume.restrict n7] (fun z => -R z + B z) := by
    filter_upwards [ep8] with z hz
    obtain ⟨c, hc⟩ := abP z hz
    have htwo : ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 3) 2
        (Function.uncurry u) (t, z) :=
      ((hu (t, z) ⟨ht, hz⟩).contMDiffAt (hU.mem_nhds ⟨ht, hz⟩)).of_le (by decide)
    have hp : Qo (fun r => agl (F.metric r) (u r) z)
        (eL4 F dQ f (t, z)) t := by
      apply (omF F hT hTF dQ aaV f ht z).congr_of_eventuallyEq
      filter_upwards [hT.mem_nhds ht] with r hr
      exact (omE F hT dQ aaV f hf hr hz).symm
    exact hp.unique (tRh F u (hTF ht) htwo c hc)
  have hRI : IntegrableOn R n7 volume := by
    apply (hAI.sub hI).congr
    filter_upwards [nQ] with z hz
    change B z - eL4 F dQ f (t, z) = R z
    rw [hz]
    ring
  refine ⟨hRI, hder.congr_deriv ?_⟩
  calc
    _ = ∫ z in n7, -R z + B z := integral_congr_ae nQ
    _ = (∫ z in n7, -R z) + ∫ z in n7, B z := integral_add hRI.neg hBI
    _ = -(∫ z in n7, R z) + ∫ z in n7, B z := by rw [integral_neg]
    _ = _ := by
      rw [aqc]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      let D := mfderivWithin (𝓡 2) (𝓡 3) (u t) n7 (Proofs.lT.lO θ)
      have hrad : (∑ i : Fin 2, (Proofs.lT.lO θ) i •
          D (EuclideanSpace.basisFun (Fin 2) ℝ i)) = D (Proofs.lT.lO θ) := by
        simp_rw [← map_smul]
        rw [← map_sum]
        congr 1
        exact (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (Proofs.lT.lO θ)
      exact congrArg ((F.metric t).inner (u t (Proofs.lT.lO θ))
        (W (u t (Proofs.lT.lO θ)))) hrad
end PoincareMT.bSv
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter Complex
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.aAy
open amO
variable {M : Type*} [Qb M]
  [Qd lQ M] [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {connection : aO g}
  {γ : yW (M := M)}
theorem olf (S : aAy g connection γ)
    {x : aW} (hx : x ∈ Metric.ball (0 : aW) 1) :
    let e := orthonormalBasisOneI.repr
    let H := (chartAt lQ (S.disk.map x)) ∘ S.disk.map ∘ e
    let z0 := e.symm x
    ∃ (m : ℕ) (K : ℂ → Fin 3 → ℂ), ContDiffAt ℝ 1 K z0 ∧ K z0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 z0, amD H z = (z - z0) ^ m • K z := by
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let q := chartAt lQ (S.disk.map x)
  let G := q ∘ S.disk.map
  let H := G ∘ e
  let z0 := e.symm x
  obtain ⟨gE, DE, W, hW, hxW, tQA, hsource, hG, _, heq⟩ :=
    S.jrP hx
  let V := e ⁻¹' W
  have hV : IsOpen V := hW.preimage e.continuous
  have hz0 : z0 ∈ V := by
    change e (e.symm x) ∈ W
    simpa only [e.apply_symm_apply] using hxW
  have hH : ContDiffOn ℝ ∞ H V := hG.comp e.contDiff.contDiffOn (fun _ hz => hz)
  have a7E (z : ℂ) (hz : z ∈ V) :
      ahO (amD H) z = bfp DE H z (amD H z) :=
    jrQ DE (hG.contDiffAt (hW.mem_nhds hz)) (heq (e z) hz)
  have hnot : ¬∀ᶠ z in 𝓝 z0, amD H z = 0 := by
    intro hzero
    have hfinite := S.jrR.preimage e.injective.injOn
    apply (infinite_of_mem_nhds z0 ?_) hfinite
    filter_upwards [hzero, hV.mem_nhds hz0] with z hz hzw
    have hzint := tQA hzw
    refine ⟨Metric.ball_subset_closedBall hzint, ?_⟩
    have hnhds : n7 ∈ 𝓝 (e z) :=
      mem_of_superset (Metric.isOpen_ball.mem_nhds hzint) Metric.ball_subset_closedBall
    rw [mfderivWithin_of_mem_nhds hnhds]
    have hDH : fderiv ℝ H z = 0 := (g9e H z).mp hz
    have hDG := ((hG.contDiffAt (hW.mem_nhds hzw)).differentiableAt (by simp)).hasFDerivAt
    have hd := hDG.comp z e.hasFDerivAt
    have jU (v : aW) : fderiv ℝ G (e z) v = 0 := by
      have hv := congrArg (fun L : ℂ →L[ℝ] lQ => L (e.symm v)) hd.fderiv
      change fderiv ℝ H z (e.symm v) = fderiv ℝ G (e z) (e (e.symm v)) at hv
      simpa only [hDH, zero_apply, e.apply_symm_apply] using hv.symm
    have hf := ((S.clj.contMDiffAt
      (Metric.isOpen_ball.mem_nhds hzint)).mdifferentiableAt (by simp))
    apply ContinuousLinearMap.ext
    intro v
    have hv := h4k (S.disk.map x) hf (hsource hzw) v
    change Proofs.M09.aaf (S.disk.map x) (fderiv ℝ G (e z) v)
      (S.disk.map (e z)) = _ at hv
    rw [jU v] at hv
    simpa only [Proofs.M09.aaf, VectorField.mpullback, map_zero,
      zero_apply] using hv.symm
  exact olg hV hz0
    (k2f DE hV hH) (h4m hV hH) a7E hnot
end PoincareMT.aAy
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.atB
variable {M : Type*} [Qb M]
  [Qd lQ M] [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem k2h (D : aO g)
    {f : aW → M}
    (hf : ContMDiffOn (𝓡 2) (𝓡 3) ∞ f (Metric.ball (0 : aW) 1))
    (hb : ContMDiffOn (𝓡 2) (𝓡 3) 1 f n7)
    (ai3 : ∀ z ∈ Metric.ball (0 : aW) 1, b91 D f z = 0)
    {x : aW} (hx : x ∈ n7) :
    let q := chartAt lQ (f x)
    let G := q ∘ f
    ∃ (gE : RiemannianMetric 3 lQ) (DE : aO gE) (O : Set aW),
      IsOpen O ∧ x ∈ O ∧ MapsTo f (n7 ∩ O) q.source ∧
      ContDiffOn ℝ 1 G (n7 ∩ O) ∧
      ContDiffOn ℝ ∞ G (Metric.ball (0 : aW) 1 ∩ O) ∧
      (∀ z ∈ n7 ∩ O, ∀ᶠ y in 𝓝 (G z), ∀ a b : lQ,
        gE.inner y a b = g.inner (q.symm y)
          (mfderiv (𝓡 3) (𝓡 3) q.symm y a)
          (mfderiv (𝓡 3) (𝓡 3) q.symm y b)) ∧
      ∀ z ∈ Metric.ball (0 : aW) 1 ∩ O,
        (∑ i : Fin 2, fderiv ℝ (fderiv ℝ G) z
          (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)) +
          ∑ i : Fin 2, ak2.ajw DE (G z)
            (fderiv ℝ G z (EuclideanSpace.basisFun (Fin 2) ℝ i))
            (fderiv ℝ G z (EuclideanSpace.basisFun (Fin 2) ℝ i)) = 0 := by
  let q := chartAt lQ (f x)
  let G := q ∘ f
  obtain ⟨gE, DE, hE⟩ := fIT g (f x)
  have d7 : ∀ᶠ y in 𝓝 (G x), ∀ a b : lQ,
      gE.inner y a b = g.inner (q.symm y)
        (mfderiv (𝓡 3) (𝓡 3) q.symm y a)
        (mfderiv (𝓡 3) (𝓡 3) q.symm y b) := by
    simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id, q, G,
      Function.comp_apply, id_eq] using hE
  obtain ⟨V, asj, hVopen, hxV⟩ := mem_nhds_iff.mp d7
  have ax7 : f x ∈ q.source := mem_chart_source lQ (f x)
  have hq : ContMDiffAt (𝓡 3) (𝓡 3) 1 q (f x) :=
    (contMDiffOn_chart (n := 1) _ ax7).contMDiffAt (q.open_source.mem_nhds ax7)
  have hGx : ContinuousWithinAt G n7 x :=
    (hq.comp_contMDiffWithinAt x (hb x hx)).continuousWithinAt
  have hsource : ∀ᶠ z in 𝓝[n7] x, f z ∈ q.source :=
    (hb.continuousOn x hx) (q.open_source.mem_nhds ax7)
  have htarget : ∀ᶠ z in 𝓝[n7] x, G z ∈ V := hGx (hVopen.mem_nhds hxV)
  obtain ⟨W, hW, hWsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hsource.and htarget)
  obtain ⟨O, hOW, bvf, xQ⟩ := mem_nhds_iff.mp hW
  have hall (z : aW) (hz : z ∈ n7 ∩ O) : f z ∈ q.source ∧ G z ∈ V :=
    hWsub ⟨hOW hz.2, hz.1⟩
  have hmap : MapsTo f (n7 ∩ O) q.source := fun z hz => (hall z hz).1
  have hmap' : MapsTo f (Metric.ball (0 : aW) 1 ∩ O) q.source :=
    fun z hz => hmap ⟨Metric.ball_subset_closedBall hz.1, hz.2⟩
  have b4Q : ContDiffOn ℝ 1 G (n7 ∩ O) :=
    (contMDiffOn_chart.comp (hb.mono inter_subset_left) hmap).contDiffOn
  have faY : ContDiffOn ℝ ∞ G (Metric.ball (0 : aW) 1 ∩ O) :=
    (contMDiffOn_chart.comp (hf.mono inter_subset_left) hmap').contDiffOn
  have cr9 (z : aW) (hz : z ∈ n7 ∩ O) :
      ∀ᶠ y in 𝓝 (G z), ∀ a b : lQ,
        gE.inner y a b = g.inner (q.symm y)
          (mfderiv (𝓡 3) (𝓡 3) q.symm y a)
          (mfderiv (𝓡 3) (𝓡 3) q.symm y b) :=
    mem_of_superset (hVopen.mem_nhds (hall z hz).2) asj
  refine ⟨gE, DE, O, bvf, xQ, hmap, b4Q, faY, cr9, ?_⟩
  intro z hz
  exact ak2.k2k D DE (f x) Metric.isOpen_ball hf hz.1
    (hmap' hz) (cr9 z ⟨Metric.ball_subset_closedBall hz.1, hz.2⟩) (ai3 z hz.1)
end PoincareMT.atB
end
section
noncomputable section
open Set Filter Complex
open scoped Topology ContDiff
namespace PoincareMT.atB
def aKb (p : q9) (t : ℝ) : q9 :=
  ⟨orthonormalBasisOneI.repr
    (awh (-orthonormalBasisOneI.repr.symm p) t), by
      rw [LinearIsometryEquiv.norm_map, fIU]
      · simp
      · simp only [norm_neg, LinearIsometryEquiv.norm_map, p.property]⟩
private theorem k2p (p : q9) (t : ℝ) :
    orthonormalBasisOneI.repr.symm (aKb p t : aW) =
      -orthonormalBasisOneI.repr.symm p * (Circle.exp t : ℂ) := by
  simp only [aKb, LinearIsometryEquiv.symm_apply_apply,
    awh, Circle.coe_exp, mul_comm Complex.I (t : ℂ)]
theorem h4t (p : q9) : Qc (aKb p) :=
  (orthonormalBasisOneI.repr.continuous.comp
    ((gsI _).continuous.comp Complex.continuous_ofReal)).subtype_mk _
theorem fdB (p z : q9) :
    aKb p (bOT p z) = z := by
  apply Subtype.ext
  apply orthonormalBasisOneI.repr.symm.injective
  rw [k2p]
  have hp : ‖orthonormalBasisOneI.repr.symm (p : aW)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, p.property]
  have hz : ‖orthonormalBasisOneI.repr.symm (z : aW)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, z.property]
  have hn : ‖-orthonormalBasisOneI.repr.symm (z : aW) /
      orthonormalBasisOneI.repr.symm (p : aW)‖ = 1 := by
    rw [norm_div, norm_neg, hz, hp, div_one]
  have he := norm_mul_exp_arg_mul_I
    (-orthonormalBasisOneI.repr.symm (z : aW) /
      orthonormalBasisOneI.repr.symm (p : aW))
  rw [hn, Complex.ofReal_one, one_mul] at he
  change -orthonormalBasisOneI.repr.symm (p : aW) *
    Complex.exp (↑(bOT p z) * Complex.I) = _
  rw [bOT, he]
  have hp0 : orthonormalBasisOneI.repr.symm (p : aW) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hp]; norm_num)
  simp only [neg_div, neg_mul_neg]
  exact mul_div_cancel₀ _ hp0
theorem ep4 (p : q9) {t : ℝ} (ht : t ∈ Ioo (-Real.pi) Real.pi) :
    bOT p (aKb p t) = t := by
  have hp : orthonormalBasisOneI.repr.symm (p : aW) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [LinearIsometryEquiv.norm_map, p.property]
    norm_num
  rw [bOT, k2p]
  have he : -(-orthonormalBasisOneI.repr.symm (p : aW) * (Circle.exp t : ℂ)) /
      orthonormalBasisOneI.repr.symm (p : aW) = (Circle.exp t : ℂ) := by
    field_simp
  rw [he]
  exact Circle.arg_exp ht.1 ht.2.le
theorem k2q {p z : q9} (hz : z ≠ p) :
    bOT p z ∈ Ioo (-Real.pi) Real.pi := by
  refine ⟨neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) ?_⟩
  intro he
  apply hz
  rw [← fdB p z, he]
  apply Subtype.ext
  apply orthonormalBasisOneI.repr.symm.injective
  rw [k2p, Circle.coe_exp, Complex.exp_pi_mul_I]
  simp
theorem tQO (p : q9) (t : ℝ) :
    ∃ v : aW, v ≠ 0 ∧
      Qo (fun s : ℝ => (aKb p s : aW)) v t := by
  refine ⟨orthonormalBasisOneI.repr
    (Complex.I * awh (-orthonormalBasisOneI.repr.symm p) t), ?_, ?_⟩
  · intro h
    have hp : -orthonormalBasisOneI.repr.symm (p : aW) ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [norm_neg, LinearIsometryEquiv.norm_map, p.property]
      norm_num
    have hz := orthonormalBasisOneI.repr.injective (h.trans (map_zero _).symm)
    exact mul_ne_zero Complex.I_ne_zero (mul_ne_zero hp (exp_ne_zero _)) hz
  · exact orthonormalBasisOneI.repr.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t
      (d5X _ (t : ℂ)).comp_ofReal
theorem tQP (beta : C(q9, q9))
    (aam : czF beta) (hnot : ¬Function.Injective beta) :
    ∃ (p : q9) (a b : ℝ), a < b ∧ Icc a b ⊆ Ioo (-Real.pi) Real.pi ∧
      InjOn (aKb p) (Icc a b) ∧
      ∀ t ∈ Icc a b, beta (aKb p t) = beta (aKb p a) := by
  classical
  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hnot
  let q : q9 := ⟨-(beta x : aW), by simp only [norm_neg, (beta x).property]⟩
  have hq : q ≠ beta x := by
    intro h
    have he : -(beta x : aW) = (beta x : aW) := congrArg Subtype.val h
    have hz : (beta x : aW) = 0 := by
      ext i
      have hi := congrArg (fun v : aW => v i) he
      change -(beta x : aW) i = (beta x : aW) i at hi
      change (beta x : aW) i = 0
      linarith
    have hn := (beta x).property
    rw [hz, norm_zero] at hn
    norm_num at hn
  obtain ⟨p, hp⟩ := aam.surjective q
  have hx : x ≠ p := by intro h; apply hq; rw [← hp, ← h]
  have hy : y ≠ p := by intro h; apply hq; rw [← hp, ← h, ← hxy]
  let u := bOT p x
  let v := bOT p y
  have hu := k2q hx
  have hv := k2q hy
  have huv : u ≠ v := by
    intro h
    apply hne
    rw [← fdB p x, ← fdB p y]
    exact congrArg (aKb p) h
  let a := min u v
  let b := max u v
  have hab : a < b := min_lt_max.mpr huv
  have hI : Icc a b ⊆ Ioo (-Real.pi) Real.pi := by
    intro t ht
    exact ⟨lt_of_lt_of_le (lt_min hu.1 hv.1) ht.1,
      lt_of_le_of_lt ht.2 (max_lt hu.2 hv.2)⟩
  have hsi : InjOn (aKb p) (Icc a b) := by
    intro s hs t ht he
    simpa only [ep4 p (hI hs), ep4 p (hI ht)] using
      congrArg (bOT p) he
  have hav : beta (aKb p a) = beta x := by
    rcases le_total u v with h | h
    · rw [show a = u from min_eq_left h, fdB]
    · rw [show a = v from min_eq_right h, fdB, ← hxy]
  have atC : beta (aKb p b) = beta x := by
    rcases le_total u v with h | h
    · rw [show b = v from max_eq_right h, fdB, ← hxy]
    · rw [show b = u from max_eq_left h, fdB]
  have hsep : beta x ≠ beta p := by rw [hp]; exact hq.symm
  refine ⟨p, a, b, hab, hI, hsi, ?_⟩
  intro t ht
  have hd := olr beta aam (aKb p) hab.le
    (h4t p).continuousOn hsi p (fun s hs he => by
      have ha := ep4 p (hI hs)
      have hpp : bOT p p = Real.pi := by
        have hp0 : orthonormalBasisOneI.repr.symm (p : aW) ≠ 0 := by
          apply norm_ne_zero_iff.mp
          rw [LinearIsometryEquiv.norm_map, p.property]
          norm_num
        change Complex.arg (-orthonormalBasisOneI.repr.symm (p : aW) /
          orthonormalBasisOneI.repr.symm (p : aW)) = Real.pi
        rw [neg_div, div_self hp0, Complex.arg_neg_one]
      rw [he, hpp] at ha
      exact (hI hs).2.ne ha.symm)
    (hav ▸ hsep) (atC ▸ hsep) ht (left_mem_Icc.mpr hab.le)
  rw [hav, atC, sub_self, abs_zero] at hd
  rw [hav]
  exact dist_le_zero.mp hd
end PoincareMT.atB
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.atB
variable {M : Type*} [Qb M] [T2Space M]
  [Qd lQ M] [Qg (𝓡 3) ∞ M]
theorem olx
    {gamma : q9 → M} (kN : Continuous gamma)
    (hinj : Function.Injective gamma)
    (hsmooth : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (gamma ∘ al7))
    (l7 : ∀ s : ℝ, jV (n := 3) (gamma ∘ al7) s ≠ 0)
    (p : M) {s : ℝ} (hsource : gamma (al7 s) ∈ (chartAt lQ p).source) :
    let q := chartAt lQ p
    let c := q ∘ gamma ∘ al7
    let I := (gamma ∘ al7) ⁻¹' q.source
    ∃ (j : Fin 3) (U : Set lQ) (J : Set ℝ)
      (sigma : lQ → ℝ) (V : lQ → lQ),
      IsOpen I ∧ ContDiffOn ℝ ∞ c I ∧ IsOpen U ∧ c s ∈ U ∧
      ContDiffOn ℝ ∞ sigma U ∧ ContDiffOn ℝ ∞ V U ∧
      (∀ t ∈ J, sigma (c t) = t) ∧
      (∀ y ∈ U, sigma y ∈ I ∧ V y = deriv c (sigma y) ∧ V y j ≠ 0) ∧
      (∀ y ∈ U, y ∈ q.target) ∧
      ∀ y ∈ U, q.symm y ∈ range gamma → y ∈ c '' J := by
  let q := chartAt lQ p
  let C := gamma ∘ al7
  let c := q ∘ C
  let I := C ⁻¹' q.source
  have hI : IsOpen I := q.open_source.preimage hsmooth.continuous
  have hs : s ∈ I := hsource
  have hc : ContDiffOn ℝ ∞ c I :=
    (contMDiffOn_chart.comp hsmooth.contMDiffOn (fun _ ht => ht)).contDiffOn
  have hqd := (mdifferentiable_chart (I := 𝓡 3) p).mdifferentiableAt hsource
  have hCd := (hsmooth s).mdifferentiableAt (by simp)
  have hchain := congrArg (fun T : ℝ →L[ℝ] lQ => T 1)
    (mfderiv_comp s hqd hCd)
  have hder : deriv c s = mfderiv (𝓡 3) (𝓡 3) q (C s) (jV C s) := by
    simpa +instances only [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      fderiv_apply_one_eq_deriv, jV, c, C, q] using! hchain
  have hne : deriv c s ≠ 0 := by
    intro hz
    apply l7 s
    apply ((mdifferentiable_chart (I := 𝓡 3) p).mfderiv hsource).injective
    change mfderiv (𝓡 3) (𝓡 3) q (C s) (jV C s) =
      mfderiv (𝓡 3) (𝓡 3) q (C s) 0
    rw [← hder, hz, map_zero]
  obtain ⟨j, U0, J, sigma, V, hU0, hJ, hcs, hsJ, hJI, _, hsig, hV, hinv, z4⟩ :=
    jrZ hI hs hc hne
  obtain ⟨A, hA, hsA, aZD⟩ := tRc kN hinj hJ hsJ
  let U := U0 ∩ (q.target ∩ q.symm ⁻¹' A)
  have hU : IsOpen U := hU0.inter
    (q.symm.continuousOn.isOpen_inter_preimage q.open_target hA)
  have k2C : c s ∈ U := by
    refine ⟨hcs, q.map_source hsource, ?_⟩
    change q.symm (q (C s)) ∈ A
    rw [q.left_inv (show C s ∈ q.source from hsource)]
    exact hsA
  refine ⟨j, U, J, sigma, V, hI, hc, hU, k2C,
    hsig.mono inter_subset_left, hV.mono inter_subset_left, hinv, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨fIX, hVy, hjy⟩ := z4 y hy.1
    exact ⟨hJI fIX, hVy, hjy⟩
  · intro y hy
    exact hy.2.1
  · intro y hy hyr
    obtain ⟨t, ht, he⟩ := aZD (q.symm y) hy.2.2 hyr
    refine ⟨t, ht, ?_⟩
    change q (gamma (al7 t)) = y
    rw [he, q.right_inv hy.2.1]
end PoincareMT.atB
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory Metric
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qg (𝓡 3) ∞ M]
  {N : ℕ} (g : RiemannianMetric 3 M) (connection : aO g)
  (e : M → Qa ℝ (Fin N)) (γ : yW (M := M))
  (a b c : q9)
def tYW : Prop :=
  ∃ F : awE e (γ : q9 → M),
    F.eqo g a b c ∧ F.energy g ≤ als g γ
def tYX : Prop :=
  ∀ F : awE e (γ : q9 → M),
    F.eqo g a b c → F.Conformal g
def k3w : Prop :=
  ∀ F : awE e (γ : q9 → M),
    F.eqo g a b c →
      ∃ f : aW → M, dzS connection F f
def ooy : Prop :=
  ∀ F : awE e (γ : q9 → M),
    F.eqo g a b c → F.Conformal g →
      ∀ q : aW → M, dzS connection F q →
        ∃ f : aW → M, EqOn f q (ball (0 : aW) 1) ∧
          dzS connection F f ∧
          Qe (𝓡 2) (𝓡 3) 1 f n7 ∧
          ∀ z : q9, f z = γ (F.parameter z)
def olB : Prop :=
  ∀ F : awE e (γ : q9 → M),
    F.eqo g a b c → F.Conformal g →
      ∀ f : aW → M, dzS connection F f →
        Qe (𝓡 2) (𝓡 3) 1 f n7 →
          (∀ z : q9, f z = γ (F.parameter z)) →
            ∃ β : q9 ≃ₜ q9, (∀ z, β z = F.parameter z) ∧
              {z : aW | z ∈ n7 ∧
                mfderivWithin (𝓡 2) (𝓡 3) f n7 z = 0}.Finite
theorem tYr
    (he : Qn (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (tYY : tYW g e γ a b c)
    (conformality : tYX g e γ a b c)
    (tYZ : k3w g connection e γ a b c)
    (tY0 : ooy g connection e γ a b c)
    (tY1 : olB g connection e γ a b c) :
    Nonempty (aAy g connection γ) := by
  obtain ⟨F, hmin, zQ⟩ := tYY
  have abP := conformality F hmin
  obtain ⟨q, hq⟩ := tYZ F hmin
  obtain ⟨f, _hext, hf, fq, htrace⟩ := tY0 F hmin abP q hq
  obtain ⟨β, hβ, bfn⟩ := tY1 F hmin abP f hf fq htrace
  have hb (z : q9) : f z = γ (β z) := by rw [hβ z]; exact htrace z
  let D := omH g γ f fq β hb
  have aeW : D.area = F.area g := tXq F he hinj hf
  have hE : D.area = F.energy g := aeW.trans (F.tY2 g abP).symm
  have hbelow : BddBelow (range (fun D' : aok g γ => D'.area)) := by
    refine ⟨0, ?_⟩
    rintro t ⟨D', rfl⟩
    exact D'.bKV
  have hinf : als g γ ≤ D.area := csInf_le hbelow (mem_range_self D)
  exact ⟨{
    disk := D
    k20 := le_antisymm (hE.trans_le zQ) hinf
    clj := hf.smooth
    dmb := k2z F he hinj hf abP
    harmonic := hf.harmonic
    cQf := fq
    jrR := bfn
  }⟩
end PoincareMT
end
section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff SchwartzMap LineDeriv InnerProductSpace
namespace PoincareMT.avb
set_option maxHeartbeats 2000000 in
theorem opI {N : ℕ} (p : aW) {R : ℝ} (hR : 0 < R)
    (Y : atO (fun y : Qa ℝ (Fin N) => y) (ball p (8 * R)))
    (hYc : Qh Y.value (ball p (8 * R)))
    (f : Fin N → aW → ℝ) (hf : ∀ j, IntegrableOn (f j) (ball p (8 * R)))
    (heq : ∀ j (φ : 𝓢(aW, ℝ)), Qr φ →
      tsupport φ ⊆ ball p (8 * R) →
      (∫ z in ball p (8 * R), ∑ i : Fin 2,
        Y.derivative i z j * fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
          -(∫ z in ball p (8 * R), f j z * φ z))
    {C H beta Λ : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H) (hb : 0 < beta) (hΛ : 0 ≤ Λ)
    (hgrowth : ∀ j, ∀ᵐ z ∂volume.restrict (ball p (8 * R)),
      |f j z| ≤ C * ∑ i : Fin 2, ‖Y.derivative i z‖ ^ 2)
    (aru : ∀ x ∈ ball p (8 * R), ∀ z ∈ ball p (8 * R),
      ‖Y.value z - Y.value x‖ ≤ H * dist z x ^ beta)
    (avF : ∀ y ∈ ball p (2 * R), ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ z in closedBall y r, ∑ i : Fin 2, ‖Y.derivative i z‖ ^ 2) ≤
        Λ * r ^ (2 * beta)) :
    Qu ℝ 1 Y.value (ball p R) := by
  classical
  let W := ball p (8 * R)
  let K := closedBall p (4 * R)
  let U := ball p (2 * R)
  have hK : Qt K := isCompact_closedBall _ _
  have hKW : K ⊆ W := closedBall_subset_ball (by linarith)
  have hUK : U ⊆ K := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hUW : U ⊆ W := hUK.trans hKW
  obtain ⟨θ, hθc, hθs, hθ⟩ := aqW.eqh isOpen_ball p
    (show 0 ≤ 4 * R by positivity) hKW
  choose u d hu hd hw using fun j : Fin N => Y.fJi j θ hθc hθs
  have huK (j : Fin N) : (u j : aW → ℝ) =ᵐ[volume.restrict K]
      fun z => Y.value z j := by
    filter_upwards [ae_restrict_of_ae (hu j), ae_restrict_mem hK.measurableSet] with z hz hzK
    rw [hz, (hθ z hzK).2.1, one_mul]
  have hdK (j : Fin N) (i : Fin 2) : (d j i : aW → ℝ) =ᵐ[volume.restrict K]
      fun z => Y.derivative i z j := by
    filter_upwards [ae_restrict_of_ae (hd j i), ae_restrict_mem hK.measurableSet] with z hz hzK
    rw [hz, (hθ z hzK).2.1, (hθ z hzK).2.2]
    simp only [one_mul, zero_apply, zero_mul, add_zero]
  have h5m : (fun z => ∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2)
      =ᵐ[volume.restrict K] fun z => ∑ i : Fin 2, ‖Y.derivative i z‖ ^ 2 := by
    filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr (hdK j))] with z hz
    simp only [hz]
    rw [Finset.sum_comm]
    simp only [EuclideanSpace.real_norm_sq_eq]
  obtain ⟨Bθ, hBθ⟩ := hθc.exists_bound_of_continuous θ.continuous
  obtain ⟨V, hV⟩ := hθc.exists_bound_of_continuousOn (hYc.mono hθs)
  let B := max Bθ 0 * max V 0
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hub (j : Fin N) : ∀ᵐ z ∂volume, ‖u j z‖ ≤ B := by
    filter_upwards [hu j] with z hz
    rw [hz]
    by_cases hzt : z ∈ tsupport θ
    · rw [norm_mul]
      exact mul_le_mul ((hBθ z).trans (le_max_left _ _))
        ((PiLp.norm_apply_le (Y.value z) j).trans ((hV z hzt).trans (le_max_left _ _)))
        (norm_nonneg _) (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hzt, zero_mul, norm_zero]
      exact hB
  let F := fun j => K.indicator (f j)
  have hFI (j : Fin N) : Integrable (F j) :=
    (integrable_indicator_iff hK.measurableSet).mpr ((hf j).mono_set hKW)
  have hFs (j : Fin N) : Function.support (F j) ⊆
      closedBall (0 : aW) (‖p‖ + 4 * R) := by
    apply Set.support_indicator_subset.trans
    exact closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
  have aaj : ∀ j i (φ : 𝓢(aW, ℝ)),
      ⟪d j i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u j z * fderiv ℝ φ z (EuclideanSpace.single i 1)) := by
    simpa only [EuclideanSpace.basisFun_apply] using hw
  have hAm (i : Fin 2) := Y.a0B i K hK hKW
  have h5n (j : Fin N) (φ : 𝓢(aW, ℝ)) (hc : Qr φ)
      (hs : tsupport φ ⊆ U) :
      (∑ i : Fin 2, ⟪d j i, (∂_{EuclideanSpace.single i (1 : ℝ)} φ).toLp 2 volume⟫_ℝ) =
        -(∫ z, F j z * φ z) := by
    have hsK := hs.trans hUK
    have hterm (i : Fin 2) :
        ⟪d j i, (∂_{EuclideanSpace.single i (1 : ℝ)} φ).toLp 2 volume⟫_ℝ =
          ∫ z in K, Y.derivative i z j *
            fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
      rw [bFo.bLz]
      simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun z hz => by
        rw [fderiv_of_notMem_tsupport ℝ (fun ht => hz (hsK ht)), zero_apply, mul_zero])]
      apply integral_congr_ae
      filter_upwards [hdK j i] with z hz
      rw [hz, EuclideanSpace.basisFun_apply]
    have bFe (i : Fin 2) : IntegrableOn
        (fun z => Y.derivative i z j *
          fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i)) K :=
      ((hAm i).eval_piLp j).integrable_mul
        (((∂_{EuclideanSpace.basisFun (Fin 2) ℝ i} φ).memLp 2 volume).restrict K)
    have t2n : (fun z => F j z * φ z) = K.indicator (fun z => f j z * φ z) := by
      funext z
      by_cases hz : z ∈ K
      · simp only [F, indicator_of_mem hz]
      · simp only [F, indicator_of_notMem hz, zero_mul]
    have hleft : (∫ z in W, ∑ i : Fin 2, Y.derivative i z j *
        fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
        ∫ z in K, ∑ i : Fin 2, Y.derivative i z j *
          fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hKW
      intro z hz
      simp only [fderiv_of_notMem_tsupport ℝ (fun ht => hz.2 (hsK ht)), zero_apply,
        mul_zero, Finset.sum_const_zero]
    have hright : (∫ z in W, f j z * φ z) = ∫ z in K, f j z * φ z := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hKW
      intro z hz
      rw [image_eq_zero_of_notMem_tsupport (fun ht => hz.2 (hsK ht)), mul_zero]
    have h := heq j φ hc (hs.trans hUW)
    rw [hleft, hright] at h
    simp_rw [hterm]
    rw [← integral_finsetSum _ (fun i _ => bFe i), t2n, integral_indicator hK.measurableSet]
    exact h
  have hG (j : Fin N) : ∀ᵐ z ∂volume, z ∈ U →
      |F j z| ≤ C * ∑ k : Fin N, ∑ i : Fin 2, (d k i z) ^ 2 := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp (hgrowth j),
      (ae_restrict_iff' hK.measurableSet).mp h5m] with z hg hz hzU
    rw [hz (hUK hzU), show F j z = f j z from indicator_of_mem (hUK hzU) _]
    exact hg (hUW hzU)
  have hv (j : Fin N) : Qh (fun z => Y.value z j) U :=
    (by fun_prop : Continuous (fun y : EuclideanSpace ℝ (Fin N) => y j)).comp_continuousOn
      (hYc.mono hUW)
  have huv (j : Fin N) : (u j : aW → ℝ) =ᵐ[volume.restrict U]
      fun z => Y.value z j := ae_restrict_of_ae_restrict_of_subset hUK (huK j)
  have t2o (x : aW) (hx : x ∈ U) (z : aW) (hz : z ∈ U) (j : Fin N) :
      |Y.value z j - Y.value x j| ≤ H * ‖z - x‖ ^ beta := by
    have jU : |Y.value z j - Y.value x j| ≤ ‖Y.value z - Y.value x‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (Y.value z - Y.value x) j
    exact jU.trans (by simpa only [dist_eq_norm] using aru x (hUW hx) z (hUW hz))
  intro q hq
  have hqU : q ∈ U := ball_subset_ball (by linarith : R ≤ 2 * R) hq
  have k3B (y : aW) (hy : y ∈ ball q R) (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
      (∫ z in closedBall y r, ∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2) ≤
        Λ * r ^ (2 * beta) := by
    have hyq : dist y q < R := hy
    have hqp : dist q p < R := hq
    have hyp : dist y p < 2 * R := by linarith [dist_triangle y q p]
    have hsub : closedBall y r ⊆ K := closedBall_subset_closedBall' (by linarith)
    rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub h5m)]
    exact avF y hyp r hr hrR
  have hC1 := onT u d F (fun j z => Y.value z j)
    hFI isOpen_ball hFs aaj h5n hC hH hb hΛ hR hG hub hv huv t2o hqU k3B
  exact (contDiffAt_euclidean.mpr hC1).contDiffWithinAt
end PoincareMT.avb
end
section
set_option backward.isDefEq.respectTransparency true
open Set MeasureTheory
open scoped Topology
namespace PoincareMT.aqW
theorem tXl {E G : Type*}
    [Qm E] [Qs ℝ E] [Qy E]
    [Qm G] [Qs ℝ G] [Qy G]
    (L : E →L[ℝ] G) (c : E) {v d : ℝ → E} {a b : ℝ}
    (hv : Qp v a b)
    (hd : MemLp d 2 (volume.restrict (Icc a b)))
    (hinc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, v t - v s = ∫ θ in s..t, d θ) :
    Qp (fun θ => L (v θ - c)) a b ∧
      MemLp (fun θ => L (d θ)) 2 (volume.restrict (Icc a b)) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        L (v t - c) - L (v s - c) = ∫ θ in s..t, L (d θ) := by
  have hconst : Qp (fun _ : ℝ => c) a b := by
    simp only [AbsolutelyContinuousOnInterval, dist_self, Finset.sum_const_zero]
    exact tendsto_const_nhds
  refine ⟨jsL (hv.sub hconst) L.lipschitz.lipschitzOnWith
    (fun _ _ => mem_univ _), L.comp_memLp' hd, ?_⟩
  intro s hs t ht
  have hdI : IntegrableOn d (Icc a b) := hd.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hi : Qx d volume s t :=
    (hdI.mono_set (uIcc_subset_Icc hs ht)).intervalIntegrable
  calc
    _ = L (v t - v s) := by
      rw [← map_sub]
      congr 1
      abel
    _ = L (∫ θ in s..t, d θ) := congrArg L (hinc s hs t ht)
    _ = _ := (L.intervalIntegral_comp_comm hi).symm
theorem tXo {E : Type*}
    [Qm E] [Qs ℝ E]
    {v d : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hv : Qh v (Icc a b)) (hd : MemLp d 2 (volume.restrict (Icc a b)))
    (hinc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, v t - v s = ∫ θ in s..t, d θ) :
    (∫ θ in Icc a b, (‖v θ - v a‖ ^ 2 + ‖d θ‖ ^ 2)) ≤
      (1 + (b - a) ^ 2) * ∫ θ in Icc a b, ‖d θ‖ ^ 2 := by
  have hvI : IntegrableOn (fun θ => ‖v θ - v a‖ ^ 2) (Icc a b) :=
    ((hv.sub continuousOn_const).norm.pow 2).integrableOn_compact isCompact_Icc
  have hdI : IntegrableOn (fun θ => ‖d θ‖ ^ 2) (Icc a b) := hd.norm.integrable_sq
  have hpoint := gta hab hd hinc a ⟨le_rfl, hab⟩
  have hint : (∫ θ in Icc a b, ‖v θ - v a‖ ^ 2) ≤
      (b - a) ^ 2 * ∫ θ in Icc a b, ‖d θ‖ ^ 2 := by
    have h := integral_mono_ae hvI
      (integrable_const ((b - a) * ∫ θ in Icc a b, ‖d θ‖ ^ 2))
      (ae_restrict_of_forall_mem measurableSet_Icc hpoint)
    simpa only [integral_const, Measure.restrict_apply_univ, Measure.real,
      Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul,
      ← mul_assoc, ← sq] using h
  rw [integral_add hvI hdI]
  nlinarith only [hint]
theorem tXp {E G : Type*}
    [Qm E] [Qs ℝ E]
    [Qm G] [Qs ℝ G]
    (L : E →L[ℝ] G) {d : ℝ → E} {a b : ℝ}
    (hd : MemLp d 2 (volume.restrict (Icc a b))) :
    (∫ θ in Icc a b, ‖L (d θ)‖ ^ 2) ≤
      ‖L‖ ^ 2 * ∫ θ in Icc a b, ‖d θ‖ ^ 2 := by
  rw [← integral_const_mul]
  apply integral_mono_ae (L.comp_memLp' hd).norm.integrable_sq
    (hd.norm.integrable_sq.const_mul (‖L‖ ^ 2))
  apply ae_of_all
  intro θ
  simpa +instances only [Function.comp_apply, mul_pow] using!
    pow_le_pow_left₀ (norm_nonneg (L (d θ))) (L.le_opNorm (d θ)) 2
end PoincareMT.aqW
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.aqW
variable {E : Type*} [Qm E] [Qs ℝ E]
noncomputable def asZ (r : ℝ) (v0 : E) (v : ℝ → E) (s t : ℝ) : E :=
  v0 + (s / r) • (v t - v0)
theorem cfI {r ρ s t : ℝ} (hr : 0 < r)
    {v0 : E} {v : ℝ → E} (h0 : v0 ∈ closedBall 0 ρ)
    (hv : v t ∈ closedBall 0 ρ) (hs : s ∈ Icc 0 r) :
    asZ r v0 v s t ∈ closedBall 0 ρ := by
  have ha : 0 ≤ s / r := div_nonneg hs.1 hr.le
  have hb : s / r ≤ 1 := (div_le_one hr).mpr hs.2
  have h := (convex_closedBall (0 : E) ρ) h0 hv (sub_nonneg.mpr hb) ha
    (by ring : 1 - s / r + s / r = 1)
  convert h using 1
  simp only [asZ, sub_smul, one_smul, smul_sub]
  abel
theorem onL (r : ℝ) (v0 : E) (v : ℝ → E) (s t : ℝ) :
    Qo (fun q => asZ r v0 v q t) (r⁻¹ • (v t - v0)) s := by
  simpa only [asZ, one_div, id_eq] using
    (((hasDerivAt_id s).div_const r).smul_const (v t - v0)).const_add v0
theorem oom {v : ℝ → E} {a b : ℝ}
    (hv : Qp v a b) (r : ℝ) (v0 : E) (s : ℝ) :
    Qp (fun t => asZ r v0 v s t) a b := by
  have hc : Qp (fun _ : ℝ => v0) a b :=
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  exact hc.fun_add ((hv.fun_sub hc).const_smul (s / r))
theorem oon {v d : ℝ → E} {a b : ℝ}
    (hinc : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, v u - v t = ∫ θ in t..u, d θ)
    (r : ℝ) (v0 : E) (s : ℝ) :
    ∀ t ∈ Icc a b, ∀ u ∈ Icc a b,
      asZ r v0 v s u - asZ r v0 v s t =
        ∫ θ in t..u, (s / r) • d θ := by
  intro t ht u hu
  rw [intervalIntegral.integral_smul, ← hinc t ht u hu]
  simp only [asZ, smul_sub]
  abel
end PoincareMT.aqW
end
section
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff Manifold SchwartzMap
namespace PoincareMT.aLT
theorem tYd {N : ℕ}
    (g : RiemannianMetric N (Qa ℝ (Fin N)))
    (X : aW → Qa ℝ (Fin N))
    (A : Fin 2 → aW → Qa ℝ (Fin N))
    (φ : 𝓢(aW, Qa ℝ (Fin N))) (z : aW) :
    (∑ i : Fin 2, fderiv ℝ g.jd (X z) (φ z) (A i z) (A i z)) +
        2 * ∑ i : Fin 2, g.jd (X z) (A i z)
          (fderiv ℝ φ z (EuclideanSpace.single i 1)) =
      2 * ∑ k : Fin N, dPt g X A
        (fun _ => EuclideanSpace.basisFun (Fin N) ℝ k)
        (φ.postcompCLM (EuclideanSpace.proj k)) z := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hD (k : Fin N) (v : aW) :
      fderiv ℝ (φ.postcompCLM (EuclideanSpace.proj k)) z v = (fderiv ℝ φ z v) k := by
    have hh := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z
      φ.differentiableAt.hasFDerivAt
    exact congrArg (fun L => L v) hh.fderiv
  have d7 (i : Fin 2) :
      (∑ k : Fin N, fderiv ℝ g.jd (X z) (φ z k • b k)
        (A i z) (A i z)) =
        fderiv ℝ g.jd (X z) (φ z) (A i z) (A i z) := by
    simpa only [b, EuclideanSpace.basisFun_repr, map_sum, sum_apply]
      using congrArg (fun v => fderiv ℝ g.jd (X z) v (A i z) (A i z))
        (b.sum_repr (φ z))
  have aPw (i : Fin 2) :
      (∑ k : Fin N, g.jd (X z)
        ((fderiv ℝ φ z (EuclideanSpace.single i 1)) k • b k) (A i z)) =
        g.jd (X z) (A i z)
          (fderiv ℝ φ z (EuclideanSpace.single i 1)) := by
    have hh := congrArg (fun v => g.jd (X z) v (A i z))
      (b.sum_repr (fderiv ℝ φ z (EuclideanSpace.single i 1)))
    have heq : (∑ k : Fin N, g.jd (X z)
        ((fderiv ℝ φ z (EuclideanSpace.single i 1)) k • b k) (A i z)) =
        g.jd (X z)
          (fderiv ℝ φ z (EuclideanSpace.single i 1)) (A i z) := by
      simpa only [b, EuclideanSpace.basisFun_repr, map_sum, sum_apply] using hh
    exact heq.trans (g.symm (X z) _ _)
  symm
  calc
    _ = 2 * ∑ i : Fin 2,
        ((1 / 2 : ℝ) * fderiv ℝ g.jd (X z) (φ z) (A i z) (A i z) +
          g.jd (X z) (A i z)
            (fderiv ℝ φ z (EuclideanSpace.single i 1))) := by
      congr 1
      unfold dPt
      simp only [SchwartzMap.postcompCLM_apply, fderiv_const_apply, zero_apply,
        smul_zero, zero_add, EuclideanSpace.basisFun_apply, hD]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simpa +instances only [b, EuclideanSpace.basisFun_apply] using!
        congrArg₂ (fun a c : ℝ => (1 / 2 : ℝ) * a + c) (d7 i) (aPw i)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
theorem tYe {N : ℕ}
    (g : RiemannianMetric N (Qa ℝ (Fin N)))
    (X : aW → Qa ℝ (Fin N))
    (A : Fin 2 → aW → Qa ℝ (Fin N))
    (φ : 𝓢(aW, Qa ℝ (Fin N))) {z : aW}
    (hz : z ∉ tsupport φ) :
    (∑ i : Fin 2, fderiv ℝ g.jd (X z) (φ z) (A i z) (A i z)) +
        2 * ∑ i : Fin 2, g.jd (X z) (A i z)
          (fderiv ℝ φ z (EuclideanSpace.single i 1)) = 0 := by
  rw [image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport ℝ hz]
  simp only [map_zero, zero_apply, Finset.sum_const_zero, mul_zero, add_zero]
set_option maxHeartbeats 1200000 in
theorem tYf {N : ℕ}
    (g : RiemannianMetric N (EuclideanSpace ℝ (Fin N)))
    (x : aW) {R : ℝ} (hR : 0 < R)
    (X : atO (fun y : EuclideanSpace ℝ (Fin N) => y) (ball x (8 * R)))
    (a : EuclideanSpace ℝ (Fin N)) {ε : ℝ} (hε : 0 < ε)
    (csw : MapsTo X.value (ball x (8 * R)) (ball a (ε / 2)))
    (hcmp : ∀ (V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)), ContDiff ℝ 1 V →
      ∀ CV : NNReal, (∀ y, ‖fderiv ℝ V y‖ ≤ (CV : ℝ)) →
        ∀ (φ : 𝓢(aW, ℝ)), HasCompactSupport φ → tsupport φ ⊆ ball x R →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
            (∫ z in closedBall x (2 * R), csx g X.value X.derivative z) ≤
              ∫ z in closedBall x (2 * R), csx g
                (bSw X.value V φ t) (aTj X.value X.derivative V φ t) z)
    (φ : aW → EuclideanSpace ℝ (Fin N))
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ ball x R) :
    let density := fun z =>
      (∑ i : Fin 2, fderiv ℝ g.jd (X.value z) (φ z)
        (X.derivative i z) (X.derivative i z)) +
        2 * ∑ i : Fin 2, g.jd (X.value z) (X.derivative i z)
          (fderiv ℝ φ z (EuclideanSpace.single i 1))
    IntegrableOn density (ball x R) ∧ (∫ z in ball x R, density z) = 0 := by
  intro density
  let Φ : 𝓢(aW, EuclideanSpace ℝ (Fin N)) := hc.toSchwartzMap hφ
  let ψ (k : Fin N) := Φ.postcompCLM (EuclideanSpace.proj k)
  let V (k : Fin N) (_ : EuclideanSpace ℝ (Fin N)) := EuclideanSpace.basisFun (Fin N) ℝ k
  have hψs (k : Fin N) : tsupport (ψ k) ⊆ tsupport φ :=
    tsupport_comp_subset (map_zero (EuclideanSpace.proj k)) Φ
  have hψc (k : Fin N) : HasCompactSupport (ψ k) :=
    hc.of_isClosed_subset isClosed_closure (hψs k)
  have hV (k : Fin N) : ContDiff ℝ 1 (V k) := contDiff_const
  have hVD (k : Fin N) (y : EuclideanSpace ℝ (Fin N)) : ‖fderiv ℝ (V k) y‖ ≤ (0 : NNReal) := by
    simp only [V, fderiv_const_apply, norm_zero, NNReal.coe_zero, le_refl]
  have hscalar (k : Fin N) := ooo g x hR X a hε csw
    (V k) (hV k) 0 (hVD k) (ψ k) (hψc k) ((hψs k).trans hs)
    (hcmp (V k) (hV k) 0 (hVD k) (ψ k) (hψc k) ((hψs k).trans hs))
  have heq : density = fun z =>
      2 * ∑ k : Fin N, dPt g X.value X.derivative (V k) (ψ k) z := by
    funext z
    exact tYd g X.value X.derivative Φ z
  have hI : IntegrableOn density (closedBall x (2 * R)) := by
    rw [heq]
    exact (integrable_finsetSum _ fun k _ => (hscalar k).1).const_mul 2
  have hzero : (∫ z in closedBall x (2 * R), density z) = 0 := by
    rw [heq, integral_const_mul, integral_finsetSum _ fun k _ => (hscalar k).1]
    simp only [(hscalar _).2, Finset.sum_const_zero, mul_zero]
  have abY (z : aW) (hz : z ∉ ball x R) : density z = 0 :=
    tYe g X.value X.derivative Φ
      (fun hm => hz (hs hm))
  have hsub : ball x R ⊆ closedBall x (2 * R) :=
    (ball_subset_ball (by linarith)).trans ball_subset_closedBall
  refine ⟨hI.mono_set hsub, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero abY]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => abY z (fun hm => hz (hsub hm)))] at hzero
  exact hzero
end PoincareMT.aLT
end
end
section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff Manifold SchwartzMap LineDeriv
namespace PoincareMT.aLT
theorem k3A {N : ℕ}
    {g : RiemannianMetric N (Qa ℝ (Fin N))} (D : aO g)
    {K : Set (Qa ℝ (Fin N))} (hK : Qt K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ a : Qa ℝ (Fin N),
      ‖ak2.ajw D y a a‖ ≤ C * ‖a‖ ^ 2 := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := ak2.ajw D)
    (ak2.bEz D).continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro y hy a
  calc
    _ ≤ ‖ak2.ajw D y‖ * ‖a‖ * ‖a‖ :=
      (ak2.ajw D y).le_opNorm₂ a a
    _ ≤ max C 0 * ‖a‖ * ‖a‖ := by gcongr; exact (hC y hy).trans (le_max_left _ _)
    _ = _ := by ring
theorem onS {N : ℕ} {μ : Measure aW}
    {g : RiemannianMetric N (Qa ℝ (Fin N))} (D : aO g)
    (X A : aW → Qa ℝ (Fin N))
    (hX : AEStronglyMeasurable X μ) (hA : MemLp A 2 μ)
    {K : Set (Qa ℝ (Fin N))} (hK : Qt K) (hcap : ∀ᵐ z ∂μ, X z ∈ K) :
    Integrable (fun z => ak2.ajw D (X z) (A z) (A z)) μ := by
  have hG := (ak2.bEz D).continuous
  have hc : Qc (fun p : Qa ℝ (Fin N) × Qa ℝ (Fin N) =>
      ak2.ajw D p.1 p.2 p.2) :=
    ((hG.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  obtain ⟨C, _hC, hbound⟩ := k3A D hK
  apply ((memLp_two_iff_integrable_sq_norm hA.1).mp hA).const_mul C |>.mono'
    (hc.comp_aestronglyMeasurable (hX.prodMk hA.1))
  filter_upwards [hcap] with z hz
  exact hbound _ hz _
set_option maxHeartbeats 1600000 in
theorem tXN {N : ℕ}
    {g : RiemannianMetric N (Qa ℝ (Fin N))} (D : aO g)
    (x : aW) {R : ℝ} (hR : 0 < R)
    (X : atO (fun y : Qa ℝ (Fin N) => y) (ball x (8 * R)))
    (a : Qa ℝ (Fin N)) {ε : ℝ} (hε : 0 < ε)
    (csw : MapsTo X.value (ball x (8 * R)) (ball a (ε / 2)))
    (hcmp : ∀ (V : Qa ℝ (Fin N) → Qa ℝ (Fin N)), Qj ℝ 1 V →
      ∀ CV : NNReal, (∀ y, ‖fderiv ℝ V y‖ ≤ (CV : ℝ)) →
        ∀ (φ : 𝓢(aW, ℝ)), Qr φ → tsupport φ ⊆ ball x R →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
            (∫ z in closedBall x (2 * R), csx g X.value X.derivative z) ≤
              ∫ z in closedBall x (2 * R), csx g
                (bSw X.value V φ t) (aTj X.value X.derivative V φ t) z) :
    ∀ (k : Fin N) (φ : 𝓢(aW, ℝ)), Qr φ → tsupport φ ⊆ ball x R →
      IntegrableOn (fun z => ∑ i : Fin 2,
        (ak2.ajw D (X.value z) (X.derivative i z) (X.derivative i z)) k)
        (closedBall x (2 * R)) ∧
      (∫ z in closedBall x (2 * R), ∑ i : Fin 2,
        fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i) * (X.derivative i z) k) =
        ∫ z in closedBall x (2 * R), φ z * ∑ i : Fin 2,
          (ak2.ajw D (X.value z)
            (X.derivative i z) (X.derivative i z)) k := by
  intro k φ hc hs
  let K := closedBall x (2 * R)
  let μ := volume.restrict K
  have hK : Qt K := isCompact_closedBall _ _
  have hsub : K ⊆ ball x (8 * R) := closedBall_subset_ball (by linarith)
  have hXm := X.bmw K hK hsub
  have hAm (i : Fin 2) := X.a0B i K hK hsub
  have hcap : ∀ᵐ z ∂μ, X.value z ∈ closedBall a (ε / 2) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact ball_subset_closedBall (csw (hsub hz))
  let Q := fun z => ∑ i : Fin 2,
    (ak2.ajw D (X.value z) (X.derivative i z) (X.derivative i z)) k
  have hQI : Integrable Q μ := by
    apply integrable_finsetSum
    intro i _
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp
      (onS D X.value (X.derivative i) hXm.1 (hAm i)
        (isCompact_closedBall _ _) hcap)
  let L := fun z => ∑ i : Fin 2,
    fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i) * (X.derivative i z) k
  have hLI : Integrable L μ := by
    apply integrable_finsetSum
    intro i _
    exact (((∂_{EuclideanSpace.basisFun (Fin 2) ℝ i} φ).memLp 2 volume).restrict K).integrable_mul
      ((hAm i).eval_piLp k)
  have tYn : Integrable (fun z => φ z * Q z) μ :=
    IntegrableOn.continuousOn_mul φ.continuous.continuousOn hQI hK
  obtain ⟨V, CV, hV, hCV, hVe⟩ := tYo g k a hε
  obtain ⟨_hI, hzero⟩ := ooo g x hR X a hε csw
    V hV CV hCV φ hc hs (hcmp V hV CV hCV φ hc hs)
  have heq : dPt g X.value X.derivative V φ =ᵐ[μ]
      fun z => L z - φ z * Q z := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    have hXε : X.value z ∈ ball a ε :=
      ball_subset_ball (by linarith) (csw (hsub hz))
    exact tYp D X.value X.derivative V φ k z
      (hVe _ hXε).1 (hVe _ hXε).2
  change (∫ z, dPt g X.value X.derivative V φ z ∂μ) = 0 at hzero
  rw [integral_congr_ae heq, integral_sub hLI tYn] at hzero
  exact ⟨hQI, sub_eq_zero.mp hzero⟩
end PoincareMT.aLT
end
section
set_option backward.isDefEq.respectTransparency true
open Set MeasureTheory Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.atO
open aqW
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  {N : ℕ} {e : M → Qa ℝ (Fin N)} {U : Set aW}
theorem k3P (F : atO e U) (g : RiemannianMetric 3 M)
    (he : Qn (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qt (univ : Set M))
    (x : aW) {R : ℝ} (hR : 0 < R) (hRU : closedBall x R ⊆ U) :
    Qp
      (fun s => ∫ z in closedBall x s,
        axJ g e F.value F.derivative z) 0 R ∧
    ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) R),
      IntegrableOn (fun θ =>
        axJ g e F.value F.derivative (ad2 x (r, θ)))
        (Icc (-Real.pi) Real.pi) ∧
      Qo (fun s => ∫ z in closedBall x s,
          axJ g e F.value F.derivative z)
        (r * ∫ θ in Icc (-Real.pi) Real.pi,
          axJ g e F.value F.derivative (ad2 x (r, θ))) r := by
  obtain ⟨hac, hderiv⟩ := ook hR
    (F.boa g he hinj hemb compact (closedBall x R)
      (isCompact_closedBall x R) hRU)
  refine ⟨hac, ?_⟩
  have hμ : volume.restrict (Ioo (-Real.pi) Real.pi) =
      volume.restrict (Icc (-Real.pi) Real.pi) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  filter_upwards [hderiv] with r hr
  simpa only [IntegrableOn, hμ] using hr
end PoincareMT.atO
end
section
noncomputable section
open Set MeasureTheory Filter Complex Metric
open scoped Topology Manifold ContDiff
universe u
namespace PoincareMT
private theorem tZJ (φ : aW → aW)
    (hφ : ∀ z ∈ n7, Qv ℝ 1 φ z) :
    ∃ Φ : aW → aW, Qj ℝ 1 Φ ∧
      ∀ z ∈ n7, Φ =ᶠ[𝓝 z] φ := by
  let U := {z | Qv ℝ 1 φ z}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr
    (fun z hz => (show ContDiffAt ℝ 1 φ z from hz).eventually (by norm_num))
  have hd : Disjoint Uᶜ n7 := by
    rw [disjoint_left]
    intro z hzU hz
    exact hzU (hφ z hz)
  obtain ⟨χ, hzero, hone, _hχrange⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓡 2) hU.isClosed_compl isClosed_closedBall hd (n := 1)
  let Φ := fun z => χ z • φ z
  have hχ : Qj ℝ 1 χ := χ.contMDiff.contDiff
  refine ⟨Φ, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ U
    · exact hχ.contDiffAt.smul hz
    · apply (contDiffAt_const : Qv ℝ 1 (fun _ : aW => (0 : aW)) z)
        |>.congr_of_eventuallyEq
      filter_upwards [hzero.filter_mono (nhds_le_nhdsSet hz)] with w hw
      simp only [Φ, hw, zero_smul]
  · intro z hz
    filter_upwards [hone.filter_mono (nhds_le_nhdsSet hz)] with w hw
    simp only [Φ, hw, one_smul]
private theorem tZK (φ : ℂ → ℂ) (z : aW)
    (hφ : DifferentiableAt ℂ φ (orthonormalBasisOneI.repr.symm z)) :
    let e := orthonormalBasisOneI.repr
    let B := EuclideanSpace.basisFun (Fin 2) ℝ
    let A := fderiv ℝ (fun w : aW => e (φ (e.symm w))) z
    let c := deriv φ (e.symm z)
    A (B 0) = c.re • B 0 + c.im • B 1 ∧
      A (B 1) = -c.im • B 0 + c.re • B 1 := by
  let e := orthonormalBasisOneI.repr
  have hd := e.toContinuousLinearEquiv.hasFDerivAt.comp z
    ((hφ.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp z
      e.symm.toContinuousLinearEquiv.hasFDerivAt)
  dsimp only
  erw [hd.fderiv]
  constructor <;> ext i <;> fin_cases i <;>
    simp [e, Complex.orthonormalBasisOneI_repr_apply,
      Complex.orthonormalBasisOneI_repr_symm_apply, EuclideanSpace.basisFun_apply]
private theorem tZL {N : ℕ}
    (H : Qa ℝ (Fin N) →L[ℝ] Qa ℝ (Fin N) →L[ℝ] ℝ)
    (d : Fin 2 → Qa ℝ (Fin N))
    (A : aW →L[ℝ] aW) (a b : ℝ)
    (h0 : A (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      a • EuclideanSpace.basisFun (Fin 2) ℝ 0 + b • EuclideanSpace.basisFun (Fin 2) ℝ 1)
    (h1 : A (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      -b • EuclideanSpace.basisFun (Fin 2) ℝ 0 + a • EuclideanSpace.basisFun (Fin 2) ℝ 1) :
    (1 / 2 : ℝ) * ∑ i : Fin 2,
      H (∑ j : Fin 2, (A (EuclideanSpace.basisFun (Fin 2) ℝ i)) j • d j)
        (∑ j : Fin 2, (A (EuclideanSpace.basisFun (Fin 2) ℝ i)) j • d j) =
      |A.det| * ((1 / 2 : ℝ) * ∑ i : Fin 2, H (d i) (d i)) := by
  let B := EuclideanSpace.basisFun (Fin 2) ℝ
  have hdet : A.det = a ^ 2 + b ^ 2 := by
    change LinearMap.det A.toLinearMap = _
    rw [← LinearMap.det_toMatrix B.toBasis, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis]
    change (A (B 0)) 0 * (A (B 1)) 1 - (A (B 1)) 0 * (A (B 0)) 1 = _
    dsimp only [B]
    rw [h0, h1]
    norm_num [EuclideanSpace.basisFun_apply]
    ring
  rw [hdet, abs_of_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b))]
  simp only [Fin.sum_univ_two]
  rw [h0, h1]
  simp only [PiLp.add_apply, PiLp.smul_apply]
  norm_num [EuclideanSpace.basisFun_apply]
  ring
variable {M : Type u} [Qb M] [Qd lQ M]
  [Qg (𝓡 3) ∞ M] {N : ℕ} {e : M → Qa ℝ (Fin N)}
  {γ : q9 → M}
theorem tZM (g : RiemannianMetric 3 M)
    (he : Qc e)
    (hγ : Qc γ) (F : awE e γ) (φ ψ : ℂ → ℂ)
    (hφ : ∀ z, ‖z‖ ≤ 1 → Qv ℂ ∞ φ z)
    (hψ : ∀ z, ‖z‖ ≤ 1 → Qv ℂ ∞ ψ z)
    (clq : ∀ z, ‖z‖ ≤ 1 → ‖φ z‖ ≤ 1)
    (cQi : ∀ z, ‖z‖ ≤ 1 → ‖ψ z‖ ≤ 1)
    (cHq : ∀ z, ‖z‖ = 1 → ‖φ z‖ = 1)
    (c9J : ∀ z, ‖z‖ = 1 → ‖ψ z‖ = 1)
    (hleft : ∀ z, ‖z‖ ≤ 1 → ψ (φ z) = z)
    (hright : ∀ z, ‖z‖ ≤ 1 → φ (ψ z) = z) :
    ∃ G : awE e γ, G.energy g = F.energy g ∧
      ∀ z w : q9,
        w.val = orthonormalBasisOneI.repr (φ (orthonormalBasisOneI.repr.symm z)) →
          G.parameter z = F.parameter w := by
  let E := orthonormalBasisOneI.repr
  let φP := fun z : aW => E (φ (E.symm z))
  let ψP := fun z : aW => E (ψ (E.symm z))
  have hnorm (z : aW) : ‖E.symm z‖ = ‖z‖ := E.symm.norm_map z
  have hφP (z : aW) (hz : z ∈ n7) : Qv ℝ 1 φP z := by
    have hh : Qv ℝ 1 φ (E.symm z) :=
      ((hφ _ ((hnorm z).trans_le (mem_closedBall_zero_iff.mp hz))).restrict_scalars ℝ).of_le
        (by simp)
    exact E.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
      (hh.comp z E.symm.toContinuousLinearEquiv.contDiff.contDiffAt)
  have hψP (z : aW) (hz : z ∈ n7) : Qv ℝ 1 ψP z := by
    have hh : Qv ℝ 1 ψ (E.symm z) :=
      ((hψ _ ((hnorm z).trans_le (mem_closedBall_zero_iff.mp hz))).restrict_scalars ℝ).of_le
        (by simp)
    exact E.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
      (hh.comp z E.symm.toContinuousLinearEquiv.contDiff.contDiffAt)
  obtain ⟨Φ, hΦ, fJq⟩ := tZJ φP hφP
  have heq (z : aW) (hz : z ∈ n7) : Φ z = φP z :=
    (fJq z hz).self_of_nhds
  have eMb : MapsTo Φ n7 n7 := by
    intro z hz
    rw [heq z hz]
    apply mem_closedBall_zero_iff.mpr
    simpa only [φP, E.norm_map] using clq (E.symm z)
      ((hnorm z).trans_le (mem_closedBall_zero_iff.mp hz))
  have fdL : MapsTo ψP n7 n7 := by
    intro z hz
    apply mem_closedBall_zero_iff.mpr
    simpa only [ψP, E.norm_map] using cQi (E.symm z)
      ((hnorm z).trans_le (mem_closedBall_zero_iff.mp hz))
  have k4d (z : aW) (hz : ‖z‖ = 1) : ‖Φ z‖ = 1 := by
    rw [heq z (mem_closedBall_zero_iff.mpr hz.le)]
    simpa only [φP, E.norm_map] using cHq (E.symm z) ((hnorm z).trans hz)
  have tZN (z : aW) (hz : ‖z‖ = 1) : ‖ψP z‖ = 1 := by
    simpa only [ψP, E.norm_map] using c9J (E.symm z) ((hnorm z).trans hz)
  have dzY (z : aW) (hz : z ∈ n7) : ψP (Φ z) = z := by
    rw [heq z hz]
    dsimp only [φP, ψP]
    rw [E.symm_apply_apply, hleft _ ((hnorm z).trans_le (mem_closedBall_zero_iff.mp hz)),
      E.apply_symm_apply]
  have fJr (z : aW) (hz : z ∈ n7) : Φ (ψP z) = z := by
    rw [heq (ψP z) (fdL hz)]
    dsimp only [φP, ψP]
    rw [E.symm_apply_apply, hright _ ((hnorm z).trans_le (mem_closedBall_zero_iff.mp hz)),
      E.apply_symm_apply]
  obtain ⟨G, hvalue, apA, aYO⟩ := ooU he hγ F
    Φ ψP hΦ hψP eMb fdL k4d tZN dzY fJr
  refine ⟨G, ?_, ?_⟩
  · let ED := axJ g e F.value (fun i z => F.derivative i z)
    have hdensity : axJ g e G.value (fun i z => G.derivative i z)
        =ᵐ[volume.restrict n7] fun z => |(fderiv ℝ Φ z).det| • ED (Φ z) := by
      filter_upwards [ae_restrict_mem measurableSet_closedBall,
        ae_all_iff.mpr aYO] with z hz hdz
      have hdiff : fderiv ℝ Φ z = fderiv ℝ φP z := (fJq z hz).fderiv_eq
      obtain ⟨h0, h1⟩ := tZK φ z
        ((hφ _ ((hnorm z).trans_le (mem_closedBall_zero_iff.mp hz))).differentiableAt (by simp))
      change _ = _ at h0 h1
      change (1 / 2 : ℝ) * ∑ i : Fin 2,
        aTv g e (G.value z) (G.derivative i z) (G.derivative i z) = _
      simp_rw [hdz, hvalue]
      exact tZL (aTv g e (F.value (Φ z)))
        (fun i => F.derivative i (Φ z)) (fderiv ℝ Φ z) _ _
        (hdiff ▸ h0) (hdiff ▸ h1)
    have tZO : InjOn Φ n7 := by
      intro x hx y hy hxy
      exact (dzY x hx).symm.trans ((congrArg ψP hxy).trans (dzY y hy))
    have himage : Φ '' n7 = n7 := by
      apply Subset.antisymm eMb.image_subset
      intro z hz
      exact ⟨ψP z, fdL hz, fJr z hz⟩
    change (∫ z in n7,
      axJ g e G.value (fun i z => G.derivative i z) z) = _
    calc
      _ = ∫ z in n7, |(fderiv ℝ Φ z).det| • ED (Φ z) := integral_congr_ae hdensity
      _ = ∫ z in Φ '' n7, ED z :=
        (integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_closedBall
          (fun z _ => (hΦ.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt)
          tZO ED).symm
      _ = F.energy g := by rw [himage]; rfl
  · intro z w hw
    rw [apA z]
    apply congrArg F.parameter
    apply Subtype.ext
    exact (heq z (mem_closedBall_zero_iff.mpr z.property.le)).trans hw.symm
theorem tZP (g : RiemannianMetric 3 M)
    (he : Qc e) (hγ : Qc γ) (F : awE e γ)
    (a b c : q9) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ G : awE e γ, G.energy g = F.energy g ∧ G.Normalized a b c := by
  obtain ⟨p, hp⟩ := F.cZG.surjective a
  obtain ⟨q, hq⟩ := F.cZG.surjective b
  obtain ⟨r, hr⟩ := F.cZG.surjective c
  let E := orthonormalBasisOneI.repr
  let P := E.symm p.val
  let Q := E.symm q.val
  let R := E.symm r.val
  have hnorm (z : q9) : ‖E.symm z.val‖ = 1 := (E.symm.norm_map z.val).trans z.property
  have hpq : P ≠ Q := by
    intro hh
    have heq : p = q := Subtype.ext (E.symm.injective hh)
    exact hab (hp.symm.trans ((congrArg F.parameter heq).trans hq))
  have hpr : P ≠ R := by
    intro hh
    have heq : p = r := Subtype.ext (E.symm.injective hh)
    exact hac (hp.symm.trans ((congrArg F.parameter heq).trans hr))
  have hqr : Q ≠ R := by
    intro hh
    have heq : q = r := Subtype.ext (E.symm.injective hh)
    exact hbc (hq.symm.trans ((congrArg F.parameter heq).trans hr))
  obtain ⟨φ, ψ, clq, cQi, cHq, c9J, hleft, hright,
      hφ, hψ, hP, hQ, hR⟩ :=
    ooV (hnorm p) (hnorm q) (hnorm r) hpq hpr hqr
  obtain ⟨G, zQ, apA⟩ := tZM g he hγ F ψ φ
    hψ hφ cQi clq c9J cHq hright hleft
  refine ⟨G, zQ, ?_⟩
  let ooW : q9 := ⟨E 1, by simp⟩
  let ooX : q9 := ⟨E (-1), by simp⟩
  let ip : q9 := ⟨E I, by simp⟩
  let im : q9 := ⟨E (-I), by simp⟩
  change G.parameter ooW = a ∧ G.parameter ooX = b ∧
    (G.parameter ip = c ∨ G.parameter im = c)
  refine ⟨?_, ?_, ?_⟩
  · apply (apA ooW p ?_).trans hp
    change p.val = E (ψ (E.symm (E 1)))
    rw [E.symm_apply_apply, ← hP, hleft _ (hnorm p).le]
    exact (E.apply_symm_apply p.val).symm
  · apply (apA ooX q ?_).trans hq
    change q.val = E (ψ (E.symm (E (-1))))
    rw [E.symm_apply_apply, ← hQ, hleft _ (hnorm q).le]
    exact (E.apply_symm_apply q.val).symm
  · rcases hR with hR | hR
    · apply Or.inl
      apply (apA ip r ?_).trans hr
      change r.val = E (ψ (E.symm (E I)))
      rw [E.symm_apply_apply, ← hR, hleft _ (hnorm r).le]
      exact (E.apply_symm_apply r.val).symm
    · apply Or.inr
      apply (apA im r ?_).trans hr
      change r.val = E (ψ (E.symm (E (-I))))
      rw [E.symm_apply_apply, ← hR, hleft _ (hnorm r).le]
      exact (E.apply_symm_apply r.val).symm
theorem awE.ooY (g : RiemannianMetric 3 M)
    (he : Qc e) (hγ : Qc γ) (F : awE e γ)
    {a b c : q9} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hF : F.eqo g a b c) : F.cQj g := by
  intro G
  obtain ⟨G', zQ, b0E⟩ := tZP g he hγ G a b c hab hac hbc
  exact (hF.2 G' b0E).trans_eq zQ
end PoincareMT
end
end
section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal
namespace PoincareMT
open aqW
private theorem t0O (g : aW → ℝ)
    (hg : Integrable g) (hg0 : ∀ z, 0 ≤ g z) (x : aW)
    {ε R : ℝ} (hε : 0 < ε) :
    Integrable (fun p : ℝ × ℝ => p.1 * g (ad2 x p))
      ((volume.restrict (Icc ε R)).prod (volume.restrict (Icc (-Real.pi) Real.pi))) ∧
    (∫ r in Icc ε R, ∫ t in Icc (-Real.pi) Real.pi,
      r * g (ad2 x (r, t))) ≤ ∫ z, g z := by
  let K := Icc ε R ×ˢ Ioo (-Real.pi) Real.pi
  have hK : MeasurableSet K := measurableSet_Icc.prod measurableSet_Ioo
  have hKU : K ⊆ polarCoord.target := fun p hp => ⟨hε.trans_le hp.1.1, hp.2⟩
  have aa9 :
      (volume.restrict (Icc ε R)).prod (volume.restrict (Icc (-Real.pi) Real.pi)) =
        volume.restrict K := by
    rw [Measure.prod_restrict]
    exact Measure.restrict_congr_set
      (Measure.set_prod_ae_eq (EventuallyEq.refl _ _)
        (Ioo_ae_eq_Icc (α := ℝ) (μ := volume)).symm)
  have hp : Integrable (fun p => g (ad2 x p)) b95 :=
    (csr x).integrable_comp_of_integrable hg
  have hw : IntegrableOn (fun p : ℝ × ℝ => p.1 * g (ad2 x p))
      polarCoord.target := by
    have h := (integrable_withDensity_iff_integrable_smul'
      (measurable_fst.ennreal_ofReal) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mp hp
    apply h.congr
    filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p hp
    simp only [ENNReal.toReal_ofReal hp.1.le, smul_eq_mul]
  have hi : Integrable (fun p : ℝ × ℝ => p.1 * g (ad2 x p))
      ((volume.restrict (Icc ε R)).prod (volume.restrict (Icc (-Real.pi) Real.pi))) := by
    rw [aa9]
    exact hw.mono_set hKU
  refine ⟨hi, ?_⟩
  rw [← integral_prod _ hi, aa9]
  calc
    _ ≤ ∫ p in polarCoord.target, p.1 * g (ad2 x p) := by
      apply setIntegral_mono_set hw
      · filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p hp
        exact mul_nonneg hp.1.le (hg0 _)
      · exact ae_of_all _ (fun p hp => hKU hp)
    _ = ∫ z, g z := by
      have h : (∫ p, g (ad2 x p) ∂b95) = ∫ z, g z := by
        have hm := csr x
        have hg' : AEStronglyMeasurable g (Measure.map (ad2 x) b95) :=
          hm.map_eq.symm ▸ hg.aestronglyMeasurable
        exact (integral_map hm.measurable.aemeasurable hg').symm.trans
          (by rw [hm.map_eq])
      rw [b95, integral_withDensity_eq_integral_toReal_smul
        measurable_fst.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))] at h
      rw [← h]
      apply setIntegral_congr_fun polarCoord.open_target.measurableSet
      intro p hp
      simp only [ENNReal.toReal_ofReal hp.1.le, smul_eq_mul]
private theorem t0P
    {u : Lp ℝ 2 (volume.restrict n7)}
    {d : Fin 2 → Lp ℝ 2 (volume.restrict n7)}
    {b : Lp ℝ 2 aER}
    (htrace : bvq u d (a5q b))
    {ε R : ℝ} (hε : 0 < ε) (hR : R ≤ 1) :
    ∃ A : ℝ → ℝ, IntegrableOn A (Icc ε R) ∧
      (∫ r in Icc ε R, A r) ≤ ‖d 0‖ ^ 2 + ‖d 1‖ ^ 2 ∧
      ∀ᵐ r ∂volume.restrict (Icc ε R),
        (b (Proofs.lT.lO (2 * aUq r)) -
          b (Proofs.lT.lO (-(2 * aUq r)))) ^ 2 ≤
            2 * Real.pi * r * A r := by
  classical
  let g : aW → ℝ := n7.indicator (fun z => (d 0 z) ^ 2 + (d 1 z) ^ 2)
  let x : aW := -EuclideanSpace.basisFun (Fin 2) ℝ 0
  have hd0 := (Lp.memLp (d 0)).integrable_sq
  have hd1 := (Lp.memLp (d 1)).integrable_sq
  have hg : Integrable g := IntegrableOn.integrable_indicator
    (show IntegrableOn (fun z => (d 0 z) ^ 2 + (d 1 z) ^ 2) n7 volume from hd0.add hd1)
    (show MeasurableSet n7 from measurableSet_closedBall)
  have hg0 (z : aW) : 0 ≤ g z := by
    exact indicator_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) z
  have hge : (∫ z, g z) = ‖d 0‖ ^ 2 + ‖d 1‖ ^ 2 := by
    rw [show g = n7.indicator (fun z => (d 0 z) ^ 2 + (d 1 z) ^ 2) from rfl,
      integral_indicator (s := n7) measurableSet_closedBall, integral_add hd0 hd1,
      Lp.dzQ, Lp.dzQ]
    simp only [Real.norm_eq_abs, sq_abs]
  obtain ⟨hprod, aed⟩ := t0O g hg hg0 x hε
  let A (r : ℝ) := ∫ t in Icc (-Real.pi) Real.pi, r * g (ad2 x (r, t))
  refine ⟨A, hprod.integral_prod_left, aed.trans_eq hge, ?_⟩
  filter_upwards [tZw htrace hε hR, hprod.prod_right_ae,
    ae_restrict_mem measurableSet_Icc] with r hr hgr hrange
  obtain ⟨v, _, _, hJ, hinc, hn, hp⟩ := hr
  have hrpos : 0 < r := hε.trans_le hrange.1
  have hr1 : r ≤ 1 := hrange.2.trans hR
  let c := aUq r
  let J (t : ℝ) := -r * Real.sin t * d 0 (ad2 x (r, t)) +
    r * Real.cos t * d 1 (ad2 x (r, t))
  have hc0 : 0 ≤ c := Real.arccos_nonneg _
  have k4a : c ≤ Real.pi := Real.arccos_le_pi _
  have hab : -c ≤ c := by linarith
  have hsub : Icc (-c) c ⊆ Icc (-Real.pi) Real.pi := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have fdV : IntegrableOn (fun t => g (ad2 x (r, t)))
      (Icc (-Real.pi) Real.pi) := by
    have h := hgr.const_mul r⁻¹
    simpa only [IntegrableOn, ← mul_assoc, inv_mul_cancel₀ hrpos.ne', one_mul] using h
  have h5J := fdV.mono_set hsub
  have hJle : (∫ t in Icc (-c) c, J t ^ 2) ≤
      r ^ 2 * ∫ t in Icc (-Real.pi) Real.pi, g (ad2 x (r, t)) := by
    calc
      _ ≤ ∫ t in Icc (-c) c, r ^ 2 * g (ad2 x (r, t)) := by
        apply integral_mono_ae hJ.integrable_sq (h5J.const_mul (r ^ 2))
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have hmem := ooQ hrpos hr1 ht
        have he : g (ad2 x (r, t)) =
            (d 0 (ad2 x (r, t))) ^ 2 + (d 1 (ad2 x (r, t))) ^ 2 :=
          indicator_of_mem hmem _
        rw [he]
        simpa only [J, smul_eq_mul, Real.norm_eq_abs, sq_abs] using
          k3Q (d 0 (ad2 x (r, t)))
            (d 1 (ad2 x (r, t))) r t
      _ = r ^ 2 * ∫ t in Icc (-c) c, g (ad2 x (r, t)) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_mono_set fdV (ae_of_all _ (fun t => hg0 _))
          (ae_of_all _ (fun _ ht => hsub ht))) (sq_nonneg r)
  have aE5 := gta hab hJ hinc
    (-c) ⟨le_rfl, hab⟩ c ⟨hab, le_rfl⟩
  rw [hn, hp] at aE5
  simp only [Real.norm_eq_abs, sq_abs] at aE5
  have hnonneg : 0 ≤ r ^ 2 *
      ∫ t in Icc (-Real.pi) Real.pi, g (ad2 x (r, t)) := by
    exact mul_nonneg (sq_nonneg r) (integral_nonneg (fun _ => hg0 _))
  calc
    _ ≤ (c - -c) * ∫ t in Icc (-c) c, J t ^ 2 := aE5
    _ ≤ (c - -c) * (r ^ 2 * ∫ t in Icc (-Real.pi) Real.pi,
        g (ad2 x (r, t))) :=
      mul_le_mul_of_nonneg_left hJle (sub_nonneg.mpr hab)
    _ ≤ (2 * Real.pi) * (r ^ 2 * ∫ t in Icc (-Real.pi) Real.pi,
        g (ad2 x (r, t))) :=
      mul_le_mul_of_nonneg_right (by linarith) hnonneg
    _ = 2 * Real.pi * r * A r := by
      dsimp only [A]
      rw [integral_const_mul]
      ring
private theorem t0Q {ε R η : ℝ}
    (hε : 0 < ε) (hεR : ε < R) (A gap : ℝ → ℝ)
    (hA : IntegrableOn A (Icc ε R))
    (o8 : ∀ᵐ r ∂volume.restrict (Icc ε R), gap r ≤ 2 * Real.pi * r * A r)
    (aed : 2 * Real.pi * (∫ r in Icc ε R, A r) < η ^ 2 * Real.log (R / ε))
    (P : ℝ → Prop) (hP : ∀ᵐ r ∂volume.restrict (Icc ε R), P r) :
    ∃ r ∈ Icc ε R, P r ∧ gap r < η ^ 2 := by
  by_contra! hno
  have hInv : IntegrableOn (fun r : ℝ => r⁻¹) (Icc ε R) :=
    (continuousOn_id.inv₀ (fun r hr => (hε.trans_le hr.1).ne')).integrableOn_compact isCompact_Icc
  have hlog : (∫ r in Icc ε R, r⁻¹) = Real.log (R / ε) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hεR.le]
    exact integral_inv_of_pos hε (hε.trans hεR)
  have nW : (η ^ 2 / (2 * Real.pi)) * Real.log (R / ε) ≤
      ∫ r in Icc ε R, A r := by
    rw [← hlog, ← integral_const_mul]
    apply integral_mono_ae (hInv.const_mul _) hA
    filter_upwards [o8, hP, ae_restrict_mem measurableSet_Icc] with r hr hp hm
    have hrpos : 0 < r := hε.trans_le hm.1
    have hbound : η ^ 2 ≤ 2 * Real.pi * r * A r := (hno r hm hp).trans hr
    have hdiv : η ^ 2 / (2 * Real.pi * r) ≤ A r :=
      (div_le_iff₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) hrpos)).mpr
        (by nlinarith only [hbound])
    simpa only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using hdiv
  have hmul := mul_le_mul_of_nonneg_left nW
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le)
  have heq : 2 * Real.pi * (η ^ 2 / (2 * Real.pi) * Real.log (R / ε)) =
      η ^ 2 * Real.log (R / ε) := by field_simp
  rw [heq] at hmul
  exact (not_le_of_gt aed) hmul
theorem t0h {ι : Type*} [Fintype ι]
    (u : ι → Lp ℝ 2 (volume.restrict n7))
    (d : ι → Fin 2 → Lp ℝ 2 (volume.restrict n7))
    (b : ι → Lp ℝ 2 aER)
    (htrace : ∀ j, bvq (u j) (d j) (a5q (b j)))
    {ε R η : ℝ} (hε : 0 < ε) (hεR : ε < R) (hR : R ≤ 1)
    (aed : 2 * Real.pi * (∑ j, (‖d j 0‖ ^ 2 + ‖d j 1‖ ^ 2)) <
      η ^ 2 * Real.log (R / ε))
    (P : ℝ → Prop) (hP : ∀ᵐ r ∂volume.restrict (Icc ε R), P r) :
    ∃ r ∈ Icc ε R, P r ∧
      (∑ j, (b j (Proofs.lT.lO (2 * aUq r)) -
        b j (Proofs.lT.lO (-(2 * aUq r)))) ^ 2) < η ^ 2 := by
  choose A hAi hAb hAg using fun j => t0P (htrace j) hε hR
  let total (r : ℝ) := ∑ j, A j r
  have ajC : IntegrableOn total (Icc ε R) :=
    integrable_finsetSum Finset.univ (fun j _ => hAi j)
  have t0R : (∫ r in Icc ε R, total r) ≤
      ∑ j, (‖d j 0‖ ^ 2 + ‖d j 1‖ ^ 2) := by
    rw [show total = fun r => ∑ j, A j r from rfl,
      integral_finsetSum _ (fun j _ => hAi j)]
    exact Finset.sum_le_sum (fun j _ => hAb j)
  apply t0Q hε hεR total _ ajC ?_
    ((mul_le_mul_of_nonneg_left t0R
      (mul_nonneg (by norm_num) Real.pi_pos.le)).trans_lt aed) P hP
  filter_upwards [ae_all_iff.mpr hAg] with r hr
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hr j)
  simpa only [← Finset.mul_sum, total] using h
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [T2Space M] [SecondCountableTopology M]
  [Qd lQ M] [Qg (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Icc a b)}
  {Gamma : ContinuousMap abk (yW (M := M))} {zeta : ℝ}
theorem tWn (ag7 : aVC.{u})
    (aoN : aLi.{u}) (compact : Qt (univ : Set M))
    (V : cln F)
    (C : bmm V.flow.geometry Gamma zeta) (hab : a < b) :
    ∃ c9D : ℝ, 0 < c9D ∧ ∃ L : ℝ, 0 < L ∧
      ∀ circumference (h : 0 < circumference), circumference < 1 → ∀ z : abk,
        (∀ t : Icc a b,
          0 ≤ als (F.metric t) ((C.solutions circumference h).projected t z) ∧
          als (F.metric t) ((C.solutions circumference h).projected t z) ≤ c9D) ∧
        (∀ s t : Icc a b,
          |als (F.metric t) ((C.solutions circumference h).projected t z) -
            als (F.metric s) ((C.solutions circumference h).projected s z)| ≤
              L * |(t : ℝ) - s|) := by
  let K := V.flow.geometry.K2
  have hK : 0 ≤ K := V.flow.geometry.nonnegative.2.2
  let E := Real.exp ((2 * K) * (b - a))
  let T := E * d53 C
  have hE : 0 < E := Real.exp_pos _
  have hT : 0 < T := mul_pos hE (tVW C)
  let W := bCs (F.metric a) C.approximation.family
  have hW := ag7.family (F.metric a) compact C.approximation.family C.approximation.eK3
  have bb2 (z : abk) :
      als (F.metric a) (C.approximation.family z) ≤ W :=
    le_csSup hW.h5g ⟨z, rfl⟩
  let area : ∀ circumference : ℝ, 0 < circumference → abk → Icc a b → ℝ :=
    fun circumference h z t =>
      als (F.metric t) ((C.solutions circumference h).projected t z)
  have htime (s t : Icc a b) : |(t : ℝ) - s| ≤ b - a := by
    apply abs_le.mpr
    constructor <;> linarith [s.2.1, s.2.2, t.2.1, t.2.2]
  have hnonneg (circumference : ℝ) (h : 0 < circumference) (z : abk) (t : Icc a b) :
      0 ≤ area circumference h z t := by
    obtain ⟨D⟩ := jsv aoN compact (C.solutions circumference h) t z
    exact kJ3 _ _ D
  have huniform (circumference : ℝ) (h : 0 < circumference) (hlt : circumference < 1)
      (z : abk) (t : Icc a b) : area circumference h z t ≤ E * W + T * (b - a) := by
    have ht := onz ag7 aoN compact V C hab h hlt z
      ⟨a, le_rfl, hab.le⟩ t
    rw [(C.solutions circumference h).fHm ⟨le_rfl, hab.le⟩] at ht
    change area circumference h z t ≤ Real.exp ((2 * K) * |(t : ℝ) - a|) *
      als (F.metric a) (C.approximation.family z) + T * |(t : ℝ) - a| at ht
    rw [abs_of_nonneg (sub_nonneg.mpr t.2.1)] at ht
    have hexp : Real.exp ((2 * K) * ((t : ℝ) - a)) ≤ E :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right t.2.2 a)
        (mul_nonneg (by norm_num) hK))
    have hmul : Real.exp ((2 * K) * ((t : ℝ) - a)) *
        als (F.metric a) (C.approximation.family z) ≤ E * W :=
      (mul_le_mul_of_nonneg_left (bb2 z) (Real.exp_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hexp hW.nonnegative)
    exact ht.trans (add_le_add hmul
      (mul_le_mul_of_nonneg_left (sub_le_sub_right t.2.2 a) hT.le))
  let c9D := |E * W + T * (b - a)| + 1
  have d55 : 0 < c9D := by dsimp [c9D]; positivity
  have j4 (circumference : ℝ) (h : 0 < circumference) (hlt : circumference < 1)
      (z : abk) (t : Icc a b) : area circumference h z t ≤ c9D :=
    (huniform circumference h hlt z t).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)))
  let L := (2 * K) * E * c9D + T
  have hL : 0 < L := by dsimp [L]; positivity
  have yI (circumference : ℝ) (h : 0 < circumference) (hlt : circumference < 1)
      (z : abk) (s t : Icc a b) :
      area circumference h z t - area circumference h z s ≤ L * |(t : ℝ) - s| := by
    have ht := onz ag7 aoN compact V C hab h hlt z s t
    change area circumference h z t ≤ Real.exp ((2 * K) * |(t : ℝ) - s|) *
      area circumference h z s + T * |(t : ℝ) - s| at ht
    have hx : 0 ≤ (2 * K) * |(t : ℝ) - s| := mul_nonneg (mul_nonneg (by norm_num) hK) (abs_nonneg _)
    have e9u := Real.tWo hx
      (mul_le_mul_of_nonneg_left (htime s t) (mul_nonneg (by norm_num) hK))
    change Real.exp ((2 * K) * |(t : ℝ) - s|) - 1 ≤ (2 * K) * |(t : ℝ) - s| * E at e9u
    have hmul := (mul_le_mul_of_nonneg_right e9u (hnonneg circumference h z s)).trans
      (mul_le_mul_of_nonneg_left (j4 circumference h hlt z s) (mul_nonneg hx hE.le))
    calc
      _ ≤ (Real.exp ((2 * K) * |(t : ℝ) - s|) - 1) * area circumference h z s +
          T * |(t : ℝ) - s| := by linarith
      _ ≤ ((2 * K) * |(t : ℝ) - s| * E) * c9D + T * |(t : ℝ) - s| :=
        add_le_add hmul le_rfl
      _ = L * |(t : ℝ) - s| := by dsimp [L]; ring
  refine ⟨c9D, d55, L, hL, ?_⟩
  intro circumference h hlt z
  refine ⟨fun t => ⟨hnonneg circumference h z t, j4 circumference h hlt z t⟩, ?_⟩
  intro s t
  apply abs_le.mpr
  constructor
  · have ano := yI circumference h hlt z t s
    rw [abs_sub_comm] at ano
    change -(L * |(t : ℝ) - s|) ≤ area circumference h z t - area circumference h z s
    linarith
  · exact yI circumference h hlt z s t
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aKP
variable {M : Type*} [Qb M] [Qd lQ M]
  [Qg (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {a b circumference : ℝ} {J : Set ℝ} {F : bY 3 M (Icc a b)}
theorem t81 (P : oY.ac5 F circumference)
    (hJF : J ⊆ Icc a b) (disks : ∀ q ∈ J, d51 P q)
    (loops : ℝ → yW (M := M)) (hloops : Qh loops J)
    (czN : ∀ q ∈ J, Nonempty (aok (F.metric q) (loops q))) :
    Qh (fun q => als (F.metric q) (loops q)) J := by
  obtain ⟨K0, K1, K2, _, bounds⟩ := oY.jqo F isCompact_univ
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_iff_seqContinuous.mpr
  intro seq q hseq
  change Tendsto (fun n => als (F.metric (seq n)) (loops (seq n))) atTop
    (𝓝 (als (F.metric q) (loops q)))
  have hreal : Tendsto (fun n => (seq n : ℝ)) atTop (𝓝 (q : ℝ)) :=
    (continuous_subtype_val.tendsto q).comp hseq
  have aM0 : Tendsto (fun n => loops (seq n)) atTop (𝓝 (loops q)) :=
    ((continuousOn_iff_continuous_domRestrict.mp hloops).tendsto q).comp hseq
  have nT (n : ℕ) :
      Nonempty (aok (F.metric q) (loops (seq n))) := by
    obtain ⟨D⟩ := czN (seq n) (seq n).property
    exact ⟨k3g bounds (hJF (seq n).property) (hJF q.property) D⟩
  have aeW := (k3d P q (disks q q.property) isCompact_univ
    (fun n => loops (seq n)) (loops q) aM0 nT).2
  let E : ℕ → ℝ := fun n => Real.exp ((2 * K2) * |(seq n : ℝ) - q|)
  have hE : Tendsto E atTop (𝓝 1) := by
    have hzero : Tendsto (fun n => (2 * K2) * |(seq n : ℝ) - q|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero, mul_zero] using
        ((hreal.sub_const (q : ℝ)).abs).const_mul (2 * K2)
    simpa only [E, Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp hzero
  have jG (n : ℕ) :
      als (F.metric q) (loops (seq n)) / E n ≤
        als (F.metric (seq n)) (loops (seq n)) := by
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have h := k3h bounds (hJF (seq n).property)
      (hJF q.property) (loops (seq n)) (czN (seq n) (seq n).property)
    rw [abs_sub_comm] at h
    exact h.trans_eq (mul_comm _ _)
  have j4 (n : ℕ) :
      als (F.metric (seq n)) (loops (seq n)) ≤
        E n * als (F.metric q) (loops (seq n)) :=
    k3h bounds (hJF q.property) (hJF (seq n).property)
      (loops (seq n)) (nT n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [Pi.div_def, div_one] using aeW.div hE one_ne_zero)
    (by simpa only [one_mul] using hE.mul aeW) jG j4
end PoincareMT.aKP
end
end
section
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aKP
variable {M : Type u} [Qb M] [Qd lQ M]
  [Qg (𝓡 3) ∞ M]
theorem t9m [T2Space M] (p : M) (v : Qk (𝓡 3) p) :
    ∃ V : (y : M) → Qk (𝓡 3) y,
      Qn (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞
        (fun y => (⟨y, V y⟩ : Qf (𝓡 3) M)) ∧ V p = v := by
  let Z := FiberBundle.extend lQ v
  obtain ⟨U, hU, hZU⟩ := FiberBundle.exists_contMDiffOn_extend
    (I := 𝓡 3) (F := lQ) (k := (∞ : WithTop ℕ∞)) v
  obtain ⟨W, hWU, hW, hpW⟩ := mem_nhds_iff.mp hU
  obtain ⟨oF, -, alb⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) p).mem_iff.mp (hW.mem_nhds hpW)
  refine ⟨fun y => oF y • Z y, ?_, ?_⟩
  · exact ContMDiffOn.smul_section_of_tsupport (u := W) (s := Z)
      (ψ := oF.toFun) oF.contMDiff.contMDiffOn hW alb (hZU.mono hWU)
  · simp only [oF.eq_one, one_smul, Z, FiberBundle.extend_apply_self]
theorem t9f [T2Space M] [CompactSpace M]
    (p : M) (v : Qk (𝓡 3) p) :
    ∃ (d : ℝ) (dQ : M × ℝ → M), 0 < d ∧
      Qe ((𝓡 3).prod (𝓘(ℝ, ℝ))) (𝓡 3) ∞ dQ
        (univ ×ˢ Ioo (-d) d) ∧
      (∀ y, dQ (y, 0) = y) ∧
      jV (n := 3) (fun r => dQ (p, r)) 0 = v := by
  obtain ⟨V, hV, hpV⟩ := t9m p v
  have htime : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
      (fun z : ℝ × M => (⟨z.2, V z.2⟩ : Qf (𝓡 3) M)) (univ ×ˢ univ) :=
    (hV.comp contMDiff_snd).contMDiffOn
  obtain ⟨G, d, dQ, _hG, hcover, hd, _hT, aaV, hzero, abx⟩ :=
    bSv.omB (fun _ => V) univ isOpen_univ htime 0 (mem_univ _)
      univ isCompact_univ ⟨p, mem_univ _⟩
  have hG : G = univ := univ_subset_iff.mp hcover
  subst G
  refine ⟨d, dQ, hd, aaV, fun y => hzero y (mem_univ _), ?_⟩
  have hv := (abx p (mem_univ _) 0 ⟨neg_neg_of_pos hd, hd⟩).2
  exact hv.trans ((congrArg (fun y => (V y : lQ)) (hzero p (mem_univ _))).trans hpV)
omit [Qb M] [Qd lQ M] [Qg (𝓡 3) ∞ M] in
theorem t9g (x y : q9) (hxy : x ≠ y) :
    ∃ beta : aW → ℝ, Qj ℝ ∞ beta ∧
      (∀ z, beta z ∈ Icc (0 : ℝ) 1) ∧ beta x = 1 ∧ beta y = 0 := by
  have hdist : 0 < dist (y : aW) (x : aW) :=
    dist_pos.mpr (fun h => hxy (Subtype.ext h.symm))
  let beta : ContDiffBump (x : aW) := {
    rIn := dist (y : aW) (x : aW) / 4
    rOut := dist (y : aW) (x : aW) / 2
    rIn_pos := by positivity
    rIn_lt_rOut := by linarith }
  refine ⟨beta, beta.contDiff, fun z => ⟨beta.nonneg, beta.le_one⟩, ?_, ?_⟩
  · exact beta.one_of_mem_closedBall (Metric.mem_closedBall_self beta.rIn_pos.le)
  · exact beta.zero_of_le_dist (by dsimp [beta]; linarith)
end PoincareMT.aKP
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.u9
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem tB6 [T2Space M]
    (F : bY n M (Icc a b)) (hcompact : Qt (univ : Set M))
    {e : M → W} (he : Qn (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {kappa V J1 : ℝ} (aaS : 0 ≤ kappa) (hV : 0 ≤ V) (hJ1 : 0 ≤ J1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ c : ℝ → ℝ → M, aeE F c →
      ∀ sigma tau : ℝ, a ≤ sigma → sigma ≤ tau → tau ≤ b →
      (∀ r ∈ Ioo sigma tau, ∀ x, ah2 F c r x ≤ kappa) →
      (∀ r ∈ Ioo sigma tau, ∀ x, oc F c r x ≤ V) →
      (∀ r ∈ Ioo sigma tau, ∀ x,
        (F.metric r).cV (c x r) (abb F c 1 r x) ≤ J1) →
      ∀ s ∈ Icc sigma tau, ∀ t ∈ Icc sigma tau, ∀ x : ℝ,
        ‖e (c x s) - e (c x t)‖ ≤ C * |s - t| ∧
        ‖deriv (fun y => e (c y s)) x - deriv (fun y => e (c y t)) x‖ ≤
          C * |s - t| := by
  obtain ⟨E1, E2, _E3, ⟨hE1, hE2, _hE3⟩, hE⟩ :=
    epv F hcompact he
  let C := max (E1 * kappa) (V * (E1 * J1 + E2 * kappa))
  have hC : 0 ≤ C := (mul_nonneg hV
    (add_nonneg (mul_nonneg hE1 hJ1) (mul_nonneg hE2 aaS))).trans (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro c hc sigma tau has hst htb hk hv hj s hs t ht x
  by_cases hlt : sigma < tau
  · have hclosed (r : ℝ) (hr : r ∈ Icc sigma tau) : r ∈ Icc a b :=
      ⟨has.trans hr.1, hr.2.trans htb⟩
    have hinter (r : ℝ) (hr : r ∈ Ioo sigma tau) : r ∈ Ioo a b :=
      ⟨has.trans_lt hr.1, hr.2.trans_le htb⟩
    have z4 := b9I (b0q hc) he
    have bVO (r : ℝ) (hr : r ∈ Ioo a b) (y : ℝ) :
        Qo (fun z => e (c y z))
          (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c y r) (adK F c r y) : W) r :=
      (epw (b0q hc) he).2
        r (by simpa only [interior_Icc] using hr) y
    let R : ℝ × ℝ → W := fun z => e (c z.1 z.2)
    have hR : Qu ℝ ∞ R (univ ×ˢ Ioo a b) :=
      (he.comp_contMDiffOn hc.aoa).contDiffOn
    have hpartial (r : ℝ) (hr : r ∈ Ioo a b) :
        Qo (fun z => deriv (fun y => e (c y z)) x)
          (oc F c r x •
            (HAdd.hAdd (α := W) (β := W) (γ := W)
              (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x r) (abb F c 1 r x))
              (auE (F.connection r) e (c x r)
                (afv F c r x) (adK F c r x)))) r := by
      obtain ⟨q, htime, oD⟩ := M08.gqW
        (isOpen_univ.prod isOpen_Ioo) R hR (p := (x, r)) ⟨mem_univ _, hr⟩
      have heq : (fun y => deriv (fun z => R (y, z)) r) =
          (fun y => (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c y r)
            (adK F c r y) : W)) := by
        funext y
        exact (bVO r hr y).deriv
      rw [heq] at oD
      have hvalue := oD.unique (gqX F c hc he hr x)
      exact htime.congr_deriv hvalue
    have hzero (r : ℝ) (hr : r ∈ Ioo sigma tau) :
        Qi ℝ (fun z => e (c x z)) r ∧
          ‖deriv (fun z => e (c x z)) r‖ ≤ C := by
      have hd := bVO r (hinter r hr) x
      refine ⟨hd.differentiableAt, ?_⟩
      rw [hd.deriv]
      exact ((hE r (Ioo_subset_Icc_self (hinter r hr)) (c x r)
        (adK F c r x) 0 0).1.trans
        (mul_le_mul_of_nonneg_left (hk r hr x) hE1)).trans (le_max_left _ _)
    have fO (r : ℝ) (hr : r ∈ Ioo sigma tau) :
        Qi ℝ (fun z => deriv (fun y => e (c y z)) x) r ∧
          ‖deriv (fun z => deriv (fun y => e (c y z)) x) r‖ ≤ C := by
      have hr' := hinter r hr
      have hrc := Ioo_subset_Icc_self hr'
      have hd := hpartial r hr'
      let de : Qk (𝓡 n) (c x r) →L[ℝ] W :=
        mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x r)
      let B : W := auE (F.connection r) e (c x r)
        (afv F c r x) (adK F c r x)
      have hde : ‖de (abb F c 1 r x)‖ ≤ E1 * J1 :=
        ((hE r hrc (c x r) (abb F c 1 r x) 0 0).1).trans
          (mul_le_mul_of_nonneg_left (hj r hr x) hE1)
      have hB : ‖B‖ ≤ E2 * kappa := by
        have hb := (hE r hrc (c x r) (afv F c r x)
          (adK F c r x) 0).2.1
        rw [bxQ F c hc hrc x, mul_one] at hb
        exact hb.trans (mul_le_mul_of_nonneg_left (hk r hr x) hE2)
      refine ⟨hd.differentiableAt, ?_⟩
      rw [hd.deriv]
      change ‖oc F c r x • (de (abb F c 1 r x) + B)‖ ≤ C
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (aPJ F c r x)]
      calc
        _ ≤ oc F c r x * (E1 * J1 + E2 * kappa) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hde hB))
            (aPJ F c r x)
        _ ≤ V * (E1 * J1 + E2 * kappa) :=
          mul_le_mul_of_nonneg_right (hv r hr x) (by positivity)
        _ ≤ C := le_max_right _ _
    have ax8 (f : ℝ → W) (hf : Qh f (Icc sigma tau))
        (hd : ∀ r ∈ Ioo sigma tau, Qi ℝ f r ∧ ‖deriv f r‖ ≤ C) :
        ‖f s - f t‖ ≤ C * |s - t| := by
      have hopen : LipschitzOnWith ⟨C, hC⟩ f (Ioo sigma tau) :=
        (convex_Ioo sigma tau).lipschitzOnWith_of_nnnorm_deriv_le
          (fun r hr => (hd r hr).1) (fun r hr => (hd r hr).2)
      have hcont : Qh f (closure (Ioo sigma tau)) := by
        simpa only [closure_Ioo hlt.ne] using hf
      have hclosure : LipschitzOnWith ⟨C, hC⟩ f (Icc sigma tau) := by
        simpa only [closure_Ioo hlt.ne] using LipschitzOnWith.closure hcont hopen
      simpa only [dist_eq_norm, Real.norm_eq_abs] using! hclosure.dist_le_mul s hs t ht
    refine ⟨ax8 (fun r => e (c x r)) ?_ hzero,
      ax8 (fun r => deriv (fun y => e (c y r)) x) ?_ fO⟩
    · exact z4.2.2.1.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun r hr => ⟨mem_univ _, hclosed r hr⟩)
    · exact z4.2.2.2.1.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun r hr => ⟨mem_univ _, hclosed r hr⟩)
  · have heq : sigma = tau := le_antisymm hst (le_of_not_gt hlt)
    have aap : s = t := by
      rw [heq] at hs ht
      exact (le_antisymm hs.2 hs.1).trans (le_antisymm ht.2 ht.1).symm
    subst t
    simp
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff BigOperators
universe u
namespace PoincareMT
theorem tBU
    {M : Type u} [Qb M] [T2Space M]
    [Qd lQ M] [Qg (𝓡 3) ∞ M]
    {a b : ℝ} (F : bY 3 M (Icc a b))
    (hcompact : Qt (univ : Set M))
    (Gamma : ContinuousMap abk (yW (M := M)))
    (aag : a0w Gamma) {zeta : ℝ} (axi : 0 < zeta) :
    Nonempty (cGY F Gamma zeta) := by
  classical
  obtain ⟨_hbounded, _hattained, hL, uj⟩ :=
    joX (F.metric a) Gamma
  obtain ⟨N0, _hN0pos, ahd⟩ :=
    u9.od1 (F.metric a) hcompact Gamma axi
  obtain ⟨kWu, hOY, hhom⟩ :=
    u9.odY (Z := abk)
      (F.metric a) hcompact
  obtain ⟨b0r, b0s, aeW⟩ :=
    od2 (F.metric a) hcompact
      (Lambda := 2 * cr1 (F.metric a) Gamma)
      (mul_nonneg (by norm_num) hL) axi
  obtain ⟨N, hN, hN0, polygon, bE4, family, aTm, hsmooth,
      fO, kJ, lZ⟩ :=
    u9.tB3 F hcompact Gamma N0
      (lt_min hOY b0s)
  have kWv (z : abk) (x : q9) :
      (F.metric a).edist (family z x) (Gamma z x) < ENNReal.ofReal kWu :=
    (lZ z x).trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have kWw (z : abk) (x : q9) :
      (F.metric a).edist (family z x) (Gamma z x) < ENNReal.ofReal b0r :=
    (lZ z x).trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  have gqU (z : abk) : ayZ (F.metric a) (family z) =
      ∑ j : Fin N, ((F.metric a).edist
        (qo (Gamma z) (acv N j))
        (qo (Gamma z) (acv N (finRotate N j)))).toReal := by
    have hrep : qo (family z) = aZx (polygon z) :=
      funext (aTm z)
    have hflat : ayZ (F.metric a) (family z) =
        aik F (fun x _ => aZx (polygon z) x) a := by
      unfold ayZ
      rw [hrep]
      rfl
    rw [hflat, od3 F a (polygon z) hN]
    apply Finset.sum_congr rfl
    intro j _hj
    have hd := ((polygon z).side j).gqV (bve hN).le
    have tB4 := (congrArg₂ (F.metric a).edist
      (bE4 z j) (bE4 z (finRotate N j))).symm.trans hd
    rw [tB4, ENNReal.toReal_ofReal
      (mul_nonneg (bve hN).le ((polygon z).side j).eK1)]
  have bdl (z : abk) :
      0 ≤ ayZ (F.metric a) (Gamma z) - ayZ (F.metric a) (family z) ∧
      ayZ (F.metric a) (Gamma z) - ayZ (F.metric a) (family z) < zeta := by
    rw [gqU z]
    exact ahd N hN0 z
  obtain ⟨kWx, aE3⟩ := hhom Gamma family kWv
  have fHu : a0w family := fun z => aE3 z (aag z)
  refine ⟨{
    count := N
    gqK := hN
    polygon := polygon
    odE := bE4
    family := family
    eK3 := fHu
    homotopic := kWx
    eK4 := aTm
    dOn := hsmooth
    gqL := fO
    gqM := kJ
    gqN := bdl
    eK5 := ?_ }⟩
  intro z
  apply aeW (Gamma z) (family z) (aag z) (fHu z) (kWw z)
  linarith only [uj z, (bdl z).1]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral Topology
universe u
namespace PoincareMT.u9
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem tCv [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {K R J m V G J1 : ℝ}
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hJ : 0 ≤ J) (hm : 0 < m)
    (hV : 0 ≤ V) (hG : 0 ≤ G) (hJ1 : 0 ≤ J1)
    (af6 : awg F K K K)
    (bdD : ∀ r ∈ Ioo a b, ∀ x, abB F c r x ≤ R)
    (cr2 : ∀ r ∈ Ioo a b, ∀ x,
      (F.metric r).cV (c x r) (abb F c 1 r x) ≤
        J / Real.sqrt (r - a))
    (d46 : ∀ r ∈ Icc a b, ∀ x,
      m ≤ oc F c r x ∧ oc F c r x ≤ V)
    (tCw : ∀ r ∈ Icc a b, ∀ x, |deriv (oc F c r) x| ≤ G)
    {sigma tau : ℝ} (has : a ≤ sigma) (hst : sigma ≤ tau) (htb : tau ≤ b)
    (cZj : ∀ r ∈ Ioo sigma tau, ∀ x,
      (F.metric r).cV (c x r) (abb F c 1 r x) ≤ J1) :
    let C := (K + R) * V * (G / m) +
      V ^ 2 * (K + 2 * K * Real.sqrt R + 2 * Real.sqrt R * J1)
    ∀ s ∈ Icc sigma tau, ∀ t ∈ Icc sigma tau, ∀ x : ℝ,
      |deriv (oc F c s) x - deriv (oc F c t) x| ≤ C * |s - t| := by
  dsimp only
  intro s hs t ht x
  let v : ℝ → ℝ := fun r => oc F c r x
  let g : ℝ → ℝ := fun r => deriv (oc F c r) x
  let u : ℝ → ℝ := fun r => g r / v r
  let Ax : ℝ → ℝ := fun r => deriv (fun y =>
    ajm F c r y + abB F c r y) x
  let Q := K + 2 * K * Real.sqrt R + 2 * Real.sqrt R * J1
  let Cu := V * Q
  let Cv := (K + R) * V
  have hCv : 0 ≤ Cv := mul_nonneg (add_nonneg hK hR) hV
  have hclosed (r : ℝ) (hr : r ∈ Icc sigma tau) : r ∈ Icc a b :=
    ⟨has.trans hr.1, hr.2.trans htb⟩
  have hinter (r : ℝ) (hr : r ∈ Ioo sigma tau) : r ∈ Ioo a b :=
    ⟨has.trans_lt hr.1, hr.2.trans_le htb⟩
  have alA (r : ℝ) (hr : r ∈ Icc sigma tau) : 0 < v r :=
    aDl F c hc (hclosed r hr) x
  have anz (r : ℝ) (hr : r ∈ Icc sigma tau) :
      IntervalIntegrable Ax volume a r ∧
        u r = u a - ∫ z in a..r, Ax z := by
    have h := oef F c hc hK hR hJ hV af6
      (fun z hz y => (d46 z (Ioo_subset_Icc_self hz) y).2) bdD cr2
      (hclosed r hr) x
    exact ⟨h.1, h.2.1⟩
  have hAx (r : ℝ) (hr : r ∈ Ioo sigma tau) : |Ax r| ≤ Cu := by
    have hr' := hinter r hr
    have hk0 := bIe F c r x
    have hk : ah2 F c r x ≤ Real.sqrt R := by
      nlinarith only [bLo F c r x, bdD r hr' x,
        Real.sq_sqrt hR, Real.sqrt_nonneg R]
    have hj0 : 0 ≤ (F.metric r).cV (c x r) (abb F c 1 r x) :=
      Real.sqrt_nonneg _
    have hco : K + 2 * K * ah2 F c r x +
        2 * ah2 F c r x *
          (F.metric r).cV (c x r) (abb F c 1 r x) ≤ Q := by
      apply add_le_add
      · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hk (by positivity))
      · exact (mul_le_mul_of_nonneg_left (cZj r hr x) (by positivity)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) hJ1)
    have eLa : 0 ≤ K + 2 * K * ah2 F c r x +
        2 * ah2 F c r x *
          (F.metric r).cV (c x r) (abb F c 1 r x) := by positivity
    exact (fcx F c hc af6 hr' x).trans
      (mul_le_mul (d46 r (Ioo_subset_Icc_self hr') x).2 hco eLa hV)
  have n9j : |u s - u t| ≤ Cu * |s - t| := by
    have hi := intervalIntegral.integral_interval_sub_left
      (anz t ht).1 (anz s hs).1
    have heq : u s - u t = ∫ r in s..t, Ax r := by
      rw [(anz s hs).2, (anz t ht).2]
      linarith only [hi]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (a := s) (b := t) (f := Ax) (C := Cu) (by
        filter_upwards [volume.ae_ne (max s t)] with r ck0
        intro hr
        have hr' : r ∈ Ioo sigma tau :=
          ⟨(le_min hs.1 ht.1).trans_lt hr.1,
            (lt_of_le_of_ne hr.2 ck0).trans_le (max_le hs.2 ht.2)⟩
        simpa only [Real.norm_eq_abs] using hAx r hr')
    rw [heq]
    simpa only [Real.norm_eq_abs, abs_sub_comm] using hb
  have tCx : |v s - v t| ≤ Cv * |s - t| := by
    by_cases hlt : sigma < tau
    · have hd (r : ℝ) (hr : r ∈ Ioo sigma tau) :
          DifferentiableAt ℝ v r ∧ ‖deriv v r‖ ≤ Cv := by
        have hr' := hinter r hr
        have hrc := Ioo_subset_Icc_self hr'
        have hder := czh F c hc hr' x
        have hunit := (bxQ F c hc hrc x).le
        have awc : |ajm F c r x| ≤ K :=
          af6.e4 r hrc (c x r) (afv F c r x)
            (afv F c r x) hunit hunit
        have hco : |ajm F c r x + abB F c r x| ≤ K + R := by
          calc
            _ ≤ |ajm F c r x| + |abB F c r x| :=
              abs_add_le _ _
            _ ≤ K + R := add_le_add awc (by
              rw [abs_of_nonneg (bOJ F c r x)]
              exact bdD r hr' x)
        refine ⟨hder.differentiableAt, ?_⟩
        rw [hder.deriv, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_nonneg (aPJ F c r x)]
        exact mul_le_mul hco (d46 r hrc x).2 (aPJ F c r x) (add_nonneg hK hR)
      have hcV : ContinuousOn v (Icc sigma tau) :=
        (bdE F c hc).comp
          (continuous_const.prodMk continuous_id).continuousOn
          (fun r hr => ⟨mem_univ _, hclosed r hr⟩)
      have hopen : LipschitzOnWith ⟨Cv, hCv⟩ v (Ioo sigma tau) :=
        (convex_Ioo sigma tau).lipschitzOnWith_of_nnnorm_deriv_le
          (fun r hr => (hd r hr).1) (fun r hr => (hd r hr).2)
      have hcont : ContinuousOn v (closure (Ioo sigma tau)) := by
        simpa only [closure_Ioo hlt.ne] using hcV
      have hclosure : LipschitzOnWith ⟨Cv, hCv⟩ v (Icc sigma tau) := by
        simpa only [closure_Ioo hlt.ne] using LipschitzOnWith.closure hcont hopen
      simpa only [Real.dist_eq] using! hclosure.dist_le_mul s hs t ht
    · have heq : sigma = tau := le_antisymm hst (le_of_not_gt hlt)
      have aap : s = t := by
        rw [heq] at hs ht
        exact (le_antisymm hs.2 hs.1).trans (le_antisymm ht.2 ht.1).symm
      subst t
      simp
  have c8K : |u s| ≤ G / m := by
    change |g s / v s| ≤ G / m
    rw [abs_div, abs_of_pos (alA s hs)]
    exact (div_le_div_of_nonneg_right (tCw s (hclosed s hs) x) (alA s hs).le).trans
      (div_le_div_of_nonneg_left hG hm (d46 s (hclosed s hs) x).1)
  have hprod (r : ℝ) (hr : r ∈ Icc sigma tau) : v r * u r = g r := by
    dsimp only [u]
    field_simp [(alA r hr).ne']
  have heq : g s - g t = (v s - v t) * u s + v t * (u s - u t) := by
    rw [← hprod s hs, ← hprod t ht]
    ring
  calc
    _ = |(v s - v t) * u s + v t * (u s - u t)| := congrArg abs heq
    _ ≤ |(v s - v t) * u s| + |v t * (u s - u t)| := abs_add_le _ _
    _ = |v s - v t| * |u s| + v t * |u s - u t| := by
      rw [abs_mul, abs_mul, abs_of_pos (alA t ht)]
    _ ≤ Cv * |s - t| * (G / m) + V * (Cu * |s - t|) :=
      add_le_add (mul_le_mul tCx c8K (abs_nonneg _) (mul_nonneg hCv (abs_nonneg _)))
        (mul_le_mul (d46 t (hclosed t ht) x).2 n9j (abs_nonneg _) hV)
    _ = ((K + R) * V * (G / m) +
        V ^ 2 * (K + 2 * K * Real.sqrt R + 2 * Real.sqrt R * J1)) * |s - t| := by
      dsimp only [Cv, Cu, Q]
      ring
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem tPq [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) (m : ℕ) (hm : 2 ≤ m)
    {K L : ℝ} (hK : 0 ≤ K) (hL : 1 ≤ L)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ)
    (a6x : ∀ i, i < m →
      (F.metric t).cV (c x t) (abb F c i t x) ≤ L)
    (hRm : ∀ d, d ≤ m →
      ∀ v : Fin (4 + d) → TangentSpace (𝓡 n) (c x t),
        (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) →
          |(F.connection t).aaC
            (F.connection t).wX d (c x t) v| ≤ K)
    (m5 : ∀ d, d ≤ m + 1 →
      ∀ v : Fin (2 + d) → TangentSpace (𝓡 n) (c x t),
        (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) →
          |(F.connection t).aaC
            (F.connection t).v9 d (c x t) v| ≤ K) :
    let D := F.connection t
    let J := abb F c m t x
    let Q := adf D (fun s => c x s)
      (fun s => abb F c m s x) t -
        abb F c (m + 2) t x
    let w := (F.metric t).cV (c x t) J
    let z := (F.metric t).cV (c x t) (abb F c (m + 1) t x)
    let D0 := (Nat.factorial (m + 3) : ℝ) * K * L ^ (m + 3) +
      (2 : ℝ) ^ (m + 1) * L ^ 2
    let D1 := (2 : ℝ) ^ (m + 2) * D0 * L +
      (cZA m : ℝ) * K * L ^ (m + 3)
    let T0 := (2 : ℝ) ^ (m + 1) * L ^ 3
    |(F.metric t).inner (c x t) Q J| ≤ T0 * z + D1 * (w + w ^ 2) := by
  classical
  let g := F.metric t
  let p := c x t
  let D := F.connection t
  let J := abb F c
  let V : ℕ → (y : ℝ) → TangentSpace (𝓡 n) (c y t) := fun i =>
    match i with
    | 0 => afv F c t
    | r + 1 => J r t
  let N := fun i => g.cV p (J i t x)
  let w := N m
  let z := N (m + 1)
  let P := fun i => g.inner p (V i x) (J m t x)
  let c9n := g.inner p (J 0 t x) (J (m + 1) t x)
  let A := fun y => ajm F c t y + abB F c t y
  let Ar := fun r => ((ab4 F c t)^[r]) A x
  let coeff := fun r => ((m + 2).choose (r + 1) : ℝ)
  let Q := adf D (fun s => c x s)
    (fun s => J m s x) t - J (m + 2) t x
  let E := bfm F c D.wX
      (cfB m) t (J m t) x +
    bfm F c D.v9
      (cfC m) t (J m t) x
  let D0 := (Nat.factorial (m + 3) : ℝ) * K * L ^ (m + 3) +
    (2 : ℝ) ^ (m + 1) * L ^ 2
  let eLU := (cZA m : ℝ) * K * L ^ (m + 3)
  let D1 := (2 : ℝ) ^ (m + 2) * D0 * L + eLU
  let T0 := (2 : ℝ) ^ (m + 1) * L ^ 3
  let C0 := D0 * L * (w + w ^ 2)
  have hN (i : ℕ) : 0 ≤ N i := Real.sqrt_nonneg _
  have hw : 0 ≤ w := hN m
  have hz : 0 ≤ z := hN (m + 1)
  have hL0 : 0 ≤ L := le_trans zero_le_one hL
  have hD0 : 0 ≤ D0 := by dsimp only [D0]; positivity
  have h3I : D0 ≤ D0 * L := by
    nlinarith only [mul_nonneg hD0 (sub_nonneg.mpr hL)]
  have am5 : 0 ≤ w + w ^ 2 := add_nonneg hw (sq_nonneg w)
  have hC0 : 0 ≤ C0 := mul_nonneg (mul_nonneg hD0 hL0) am5
  have hunit : g.cV p (V 0 x) = 1 :=
    bxQ F c hc (Ioo_subset_Icc_self ht) x
  have hinner (Y Z : TangentSpace (𝓡 n) p) :
      |g.inner p Y Z| ≤ g.cV p Y * g.cV p Z := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have hn (W : TangentSpace (𝓡 n) p) : ‖W‖ = g.cV p W := by
      rw [norm_eq_sqrt_real_inner]
      rfl
    change |inner ℝ Y Z| ≤ _
    simpa only [hn] using abs_real_inner_le_norm Y Z
  have hP0 : |P 0| ≤ w := by
    have h := hinner (V 0 x) (J m t x)
    simpa only [hunit, one_mul] using h
  have hPm : |P (m + 1)| ≤ w ^ 2 := by
    simpa only [P, V, ← pow_two] using hinner (J m t x) (J m t x)
  have h3J (i : ℕ) (hi : i < m) : |P (i + 1)| ≤ L * w :=
    (hinner (J i t x) (J m t x)).trans
      (mul_le_mul_of_nonneg_right (a6x i hi) hw)
  have hnorm := tNG F c hc m hm hK hL ht x a6x m5
  change (∀ r, r < m → |Ar r| ≤ D0) ∧ |Ar m| ≤ D0 * (1 + w) ∧
    |Ar (m + 1) - 2 * c9n| ≤ D0 * (1 + w) at hnorm
  have hrow (r : ℕ) (hr : r ≤ m) : |Ar r * P (m + 1 - r)| ≤ C0 := by
    by_cases hr0 : r = 0
    · subst r
      simp only [Nat.sub_zero]
      have hb := mul_le_mul (hnorm.1 0 (by omega)) hPm (abs_nonneg _) hD0
      rw [← abs_mul] at hb
      calc
        _ ≤ D0 * w ^ 2 := hb
        _ ≤ D0 * (w + w ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith only [hw]) hD0
        _ ≤ C0 := mul_le_mul_of_nonneg_right h3I am5
    · by_cases hrm : r = m
      · subst r
        have hindex : m + 1 - m = 1 := by omega
        rw [hindex]
        have hb := mul_le_mul hnorm.2.1 (h3J 0 (by omega))
          (abs_nonneg _) (mul_nonneg hD0 (by positivity))
        rw [← abs_mul] at hb
        exact hb.trans_eq (by dsimp only [C0]; ring)
      · have hrlt : r < m := by omega
        have hindex : m + 1 - r = (m - r) + 1 := by omega
        rw [hindex]
        have hb := mul_le_mul (hnorm.1 r hrlt) (h3J (m - r) (by omega))
          (abs_nonneg _) hD0
        rw [← abs_mul] at hb
        calc
          _ ≤ D0 * (L * w) := hb
          _ ≤ C0 := by
            have h := mul_nonneg (mul_nonneg hD0 hL0) (sq_nonneg w)
            dsimp only [C0]
            nlinarith only [h]
  have al5 (k : ℕ) :
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  have azZ : |P 0| ≤ (2 : ℝ) ^ m * L ^ 2 := by
    have aks := ojI F c hc (m - 1) ht x
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at aks
    change |g.inner p (J m t x) (V 0 x)| ≤
      ∑ i ∈ Finset.range m, (m.choose i : ℝ) * N i * N (m - 1 - i) at aks
    have hsym : P 0 = g.inner p (J m t x) (V 0 x) := g.symm p _ _
    rw [hsym]
    calc
      _ ≤ ∑ i ∈ Finset.range m, (m.choose i : ℝ) * N i * N (m - 1 - i) := aks
      _ ≤ ∑ i ∈ Finset.range m, (m.choose i : ℝ) * L ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have him := Finset.mem_range.mp hi
        have hprod := mul_le_mul (a6x i him) (a6x (m - 1 - i) (by omega))
          (hN (m - 1 - i)) hL0
        have h := mul_le_mul_of_nonneg_left hprod
          (Nat.cast_nonneg (m.choose i) : (0 : ℝ) ≤ _)
        simpa only [mul_assoc, pow_two] using h
      _ = (∑ i ∈ Finset.range m, (m.choose i : ℝ)) * L ^ 2 :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * L ^ 2 :=
        mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.le_succ m)) (fun i _ _ => Nat.cast_nonneg _))
          (sq_nonneg L)
      _ = (2 : ℝ) ^ m * L ^ 2 := by rw [al5]
  let lead := 2 * c9n * P 0
  have k1q : |c9n| ≤ L * z :=
    (hinner (J 0 t x) (J (m + 1) t x)).trans
      (mul_le_mul_of_nonneg_right (a6x 0 (by omega)) hz)
  have hlead : |lead| ≤ T0 * z := by
    have h := mul_le_mul
      (mul_le_mul_of_nonneg_left k1q (by norm_num : (0 : ℝ) ≤ 2)) azZ
      (abs_nonneg (P 0)) (by positivity)
    calc
      |lead| = 2 * |c9n| * |P 0| := by
        simp only [lead, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * (L * z) * ((2 : ℝ) ^ m * L ^ 2) := h
      _ = T0 * z := by dsimp only [T0]; rw [pow_succ]; ring
  have awd : |Ar (m + 1) * P 0 - lead| ≤ C0 := by
    rw [show Ar (m + 1) * P 0 - lead = (Ar (m + 1) - 2 * c9n) * P 0 by
      dsimp only [lead]
      ring]
    rw [abs_mul]
    calc
      _ ≤ (D0 * (1 + w)) * w :=
        mul_le_mul hnorm.2.2 hP0 (abs_nonneg _) (mul_nonneg hD0 (by positivity))
      _ = D0 * (w + w ^ 2) := by ring
      _ ≤ C0 := mul_le_mul_of_nonneg_right h3I am5
  have htop : |Ar (m + 1) * P 0| ≤ C0 + T0 * z := by
    calc
      _ = |(Ar (m + 1) * P 0 - lead) + lead| := by congr 1; ring
      _ ≤ |Ar (m + 1) * P 0 - lead| + |lead| := abs_add_le _ _
      _ ≤ C0 + T0 * z := add_le_add awd hlead
  have hcoeff (r : ℕ) : 0 ≤ coeff r := Nat.cast_nonneg _
  have h3M : coeff (m + 1) = 1 := by
    simp only [coeff, Nat.add_assoc, Nat.choose_self, Nat.cast_one]
  have k1r : (∑ r ∈ Finset.range (m + 2), coeff r) ≤ (2 : ℝ) ^ (m + 2) := by
    have h := al5 (m + 2)
    rw [Finset.sum_range_succ'] at h
    change (∑ r ∈ Finset.range (m + 2), coeff r) +
      ((m + 2).choose 0 : ℝ) = (2 : ℝ) ^ (m + 2) at h
    have hnon := (Nat.cast_nonneg ((m + 2).choose 0) : (0 : ℝ) ≤ _)
    linarith only [h, hnon]
  have k1s : (∑ r ∈ Finset.range (m + 1), coeff r) + 1 ≤
      (2 : ℝ) ^ (m + 2) := by
    rwa [Finset.sum_range_succ, h3M] at k1r
  have k1t : |∑ r ∈ Finset.range (m + 1), coeff r * Ar r * P (m + 1 - r)| ≤
      (∑ r ∈ Finset.range (m + 1), coeff r) * C0 := by
    calc
      _ ≤ ∑ r ∈ Finset.range (m + 1), |coeff r * Ar r * P (m + 1 - r)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Finset.range (m + 1), coeff r * C0 := by
        apply Finset.sum_le_sum
        intro r hr
        have h := mul_le_mul_of_nonneg_left (hrow r (by
          have := Finset.mem_range.mp hr
          omega)) (hcoeff r)
        simpa only [abs_mul, abs_of_nonneg (hcoeff r), mul_assoc] using h
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hsplit : (∑ r ∈ Finset.range (m + 2), coeff r * Ar r * P (m + 1 - r)) =
      (∑ r ∈ Finset.range (m + 1), coeff r * Ar r * P (m + 1 - r)) +
        Ar (m + 1) * P 0 := by
    rw [Finset.sum_range_succ, h3M, one_mul, Nat.sub_self]
  have hsum : |∑ r ∈ Finset.range (m + 2), coeff r * Ar r * P (m + 1 - r)| ≤
      (2 : ℝ) ^ (m + 2) * C0 + T0 * z := by
    rw [hsplit]
    calc
      _ ≤ |∑ r ∈ Finset.range (m + 1), coeff r * Ar r * P (m + 1 - r)| +
          |Ar (m + 1) * P 0| := abs_add_le _ _
      _ ≤ (∑ r ∈ Finset.range (m + 1), coeff r) * C0 + (C0 + T0 * z) :=
        add_le_add k1t htop
      _ = ((∑ r ∈ Finset.range (m + 1), coeff r) + 1) * C0 + T0 * z := by ring
      _ ≤ (2 : ℝ) ^ (m + 2) * C0 + T0 * z :=
        add_le_add (mul_le_mul_of_nonneg_right k1s hC0) le_rfl
  have hE := tNo F c hc m hK hL ht x
    a6x hRm m5 (J m t)
  change |E| ≤ eLU * (1 + w) * w at hE
  have hrep := ojP F c hc m m ht x
  change g.inner p Q (J m t x) =
    (∑ r ∈ Finset.range (m + 2), coeff r * Ar r * P (m + 1 - r)) + E at hrep
  change |g.inner p Q (J m t x)| ≤ T0 * z + D1 * (w + w ^ 2)
  rw [hrep]
  exact ((abs_add_le _ _).trans (add_le_add hsum hE)).trans_eq (by
    dsimp only [D1, C0]
    ring)
theorem tOC [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) (m : ℕ) (hm : 2 ≤ m)
    {K L : ℝ} (hK : 0 ≤ K) (hL : 1 ≤ L)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ)
    (a6x : ∀ i, i < m →
      (F.metric t).cV (c x t) (abb F c i t x) ≤ L)
    (hRm : ∀ d, d ≤ m →
      ∀ v : Fin (4 + d) → TangentSpace (𝓡 n) (c x t),
        (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) →
          |(F.connection t).aaC
            (F.connection t).wX d (c x t) v| ≤ K)
    (m5 : ∀ d, d ≤ m + 1 →
      ∀ v : Fin (2 + d) → TangentSpace (𝓡 n) (c x t),
        (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) →
          |(F.connection t).aaC
            (F.connection t).v9 d (c x t) v| ≤ K) :
    let D0 := (Nat.factorial (m + 3) : ℝ) * K * L ^ (m + 3) +
      (2 : ℝ) ^ (m + 1) * L ^ 2
    let D1 := (2 : ℝ) ^ (m + 2) * D0 * L +
      (cZA m : ℝ) * K * L ^ (m + 3)
    let T0 := (2 : ℝ) ^ (m + 1) * L ^ 3
    let C := 2 * K + 4 * D1 + T0 ^ 2
    0 ≤ C ∧
      deriv (fun s => aiN F c m s x) t -
        am2 F c t (aiN F c m t) x ≤
      -aiN F c (m + 1) t x +
        C * aiN F c m t x + C := by
  let g := F.metric t
  let p := c x t
  let D := F.connection t
  let J := abb F c m t x
  let okI := abb F c (m + 1) t x
  let Q := adf D (fun s => c x s)
    (fun s => abb F c m s x) t - abb F c (m + 2) t x
  let w := g.cV p J
  let z := g.cV p okI
  let D0 := (Nat.factorial (m + 3) : ℝ) * K * L ^ (m + 3) +
    (2 : ℝ) ^ (m + 1) * L ^ 2
  let D1 := (2 : ℝ) ^ (m + 2) * D0 * L +
    (cZA m : ℝ) * K * L ^ (m + 3)
  let T0 := (2 : ℝ) ^ (m + 1) * L ^ 3
  let C := 2 * K + 4 * D1 + T0 ^ 2
  have hL0 : 0 ≤ L := le_trans zero_le_one hL
  have hD0 : 0 ≤ D0 := by dsimp only [D0]; positivity
  have hD1 : 0 ≤ D1 := by dsimp only [D1]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hw2 : w ^ 2 = aiN F c m t x :=
    Real.sq_sqrt ((g.toRiemannianMetric.toCore p).re_inner_nonneg J)
  have hz2 : z ^ 2 = aiN F c (m + 1) t x :=
    Real.sq_sqrt ((g.toRiemannianMetric.toCore p).re_inner_nonneg okI)
  have hpair := tPq F c hc m hm hK hL ht x
    a6x hRm m5
  change |g.inner p Q J| ≤ T0 * z + D1 * (w + w ^ 2) at hpair
  have k1u : ∀ v : Fin 2 → TangentSpace (𝓡 n) p,
      (∀ i, g.cV p (v i) ≤ 1) → |D.v9 p v| ≤ K :=
    m5 0 (by omega)
  have hr := bz6 g D.v9
    (M04.isSmoothCovariantTensor_ricciEvaluation D) p k1u ![J, J]
  have hr' : |D.e4 p J J| ≤ K * w ^ 2 := by
    simpa only [aO.v9, Fin.prod_univ_succ,
      Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one,
      mul_one, w, pow_two] using hr
  have hdiff := k0L F c hc m ht x
  change deriv (fun s => aiN F c m s x) t -
    am2 F c t (aiN F c m t) x =
      -2 * aiN F c (m + 1) t x - 2 * D.e4 p J J +
        2 * g.inner p Q J at hdiff
  change 0 ≤ C ∧ _
  refine ⟨hC, ?_⟩
  rw [← hw2, ← hz2]
  have z8 : deriv (fun s => aiN F c m s x) t -
      am2 F c t (aiN F c m t) x ≤
      -z ^ 2 + (2 * K + 3 * D1) * w ^ 2 + D1 + T0 ^ 2 := by
    nlinarith only [hdiff, hz2, (abs_le.mp hr').1, (abs_le.mp hpair).2,
      sq_nonneg (z - T0), mul_nonneg hD1 (sq_nonneg (w - 1))]
  nlinarith only [z8, hK, hD1, sq_nonneg T0,
    mul_nonneg (add_nonneg hD1 (sq_nonneg T0)) (sq_nonneg w)]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem tOo [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (af6 : awg F K K K)
    (bFf : ∀ s ∈ Icc a b, ∀ p : M, ∀ v : Fin 5 → TangentSpace (𝓡 n) p,
      (∀ i, (F.metric s).cV p (v i) ≤ 1) →
        |(F.connection s).j7
          (F.connection s).wX p v| ≤ K)
    (aZC : ∀ s ∈ Icc a b, ∀ p : M, ∀ v : Fin 4 → TangentSpace (𝓡 n) p,
      (∀ i, (F.metric s).cV p (v i) ≤ 1) →
        |(F.connection s).j7
          ((F.connection s).j7
            (F.connection s).v9) p v| ≤ K)
    (kq : ∀ s ∈ Ioo a b, ∀ y, abB F c s y ≤ R) :
    let C := 14 * R + 10 * K + 1 + 4 * R ^ 3 + 2 * R * K * (7 * R + 6) +
      (K * (46 * R + 32)) ^ 2
    let lambda := 1 + C
    let D0 := 4 * R ^ 2 + aPK K K K * (2 * R + 1)
    let D := C + lambda * D0
    ∀ x t, t ∈ Ioo a b → t - a ≤ 1 →
      aiN F c 1 t x ≤ (lambda * R + D) / (t - a) := by
  let C := 14 * R + 10 * K + 1 + 4 * R ^ 3 + 2 * R * K * (7 * R + 6) +
    (K * (46 * R + 32)) ^ 2
  let lambda := 1 + C
  let D0 := 4 * R ^ 2 + aPK K K K * (2 * R + 1)
  let D := C + lambda * D0
  let q : ℝ → ℝ → ℝ := fun y s => abB F c s y
  let beta : ℝ → ℝ → ℝ := fun y s => aiN F c 1 s y
  let oF : ℝ → ℝ → ℝ := fun y s => aiN F c 2 s y
  have hC0 : 0 ≤ aPK K K K := by unfold aPK; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have aaY : 0 ≤ lambda := by dsimp only [lambda]; positivity
  have hD0 : 0 ≤ D0 := by dsimp only [D0]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hq (y s : ℝ) : 0 ≤ q y s := bOJ F c s y
  have aam (y s : ℝ) : 0 ≤ beta y s :=
    ((F.metric s).toRiemannianMetric.toCore (c y s)).re_inner_nonneg _
  have alb (y s : ℝ) : 0 ≤ oF y s :=
    ((F.metric s).toRiemannianMetric.toCore (c y s)).re_inner_nonneg _
  have k1e (y s : ℝ) (hs : s ∈ Ioo a b) :
      deriv (beta y) s - am2 F c s (fun z => beta z s) y ≤
        -oF y s + C * beta y s + C :=
    k0H F c hc hK hR af6 hs y (kq s hs y)
      (bFf s (Ioo_subset_Icc_self hs) (c y s))
      (aZC s (Ioo_subset_Icc_self hs) (c y s))
  have gss (y s : ℝ) (hs : s ∈ Ioo a b) :
      deriv (q y) s - am2 F c s (fun z => q z s) y ≤
        -2 * beta y s + D0 := by
    have z8 := epX F c hc hK hK hK af6 hs y
    have hsplit := gsi F c hc hs y
    change beta y s = (F.metric s).inner (c y s)
      (bxT F c s y) (bxT F c s y) +
      q y s ^ 2 at hsplit
    have hqR : q y s ≤ R := kq s hs y
    have hkR : ah2 F c s y ≤ R + 1 := by
      nlinarith only [bLo F c s y, hqR,
        sq_nonneg (ah2 F c s y - 1)]
    have hsum : q y s + ah2 F c s y ≤ 2 * R + 1 := by
      linarith only [hqR, hkR]
    have hq2 : q y s ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (hq y s) hqR 2
    change deriv (q y) s ≤ am2 F c s (fun z => q z s) y -
      2 * (F.metric s).inner (c y s) (bxT F c s y)
        (bxT F c s y) + 2 * q y s ^ 2 +
        aPK K K K * (q y s + ah2 F c s y) at z8
    dsimp only [D0]
    nlinarith only [z8, hsplit, hq2, mul_le_mul_of_nonneg_left hsum hC0]
  have d5N : ContDiffOn ℝ ∞ (Function.uncurry q) (univ ×ˢ Ioo a b) :=
    cG9 F c hc
  have fIJ : ContDiffOn ℝ ∞ (Function.uncurry beta) (univ ×ˢ Ioo a b) :=
    k0S F c hc 1
  have hqs (s : ℝ) (hs : s ∈ Ioo a b) : ContDiff ℝ ∞ (fun y => q y s) :=
    d5N.comp_contDiff (contDiff_id.prodMk contDiff_const)
      (fun _ => ⟨mem_univ _, hs⟩)
  have eLS (s : ℝ) (hs : s ∈ Ioo a b) : ContDiff ℝ ∞ (fun y => beta y s) :=
    fIJ.comp_contDiff (contDiff_id.prodMk contDiff_const)
      (fun _ => ⟨mem_univ _, hs⟩)
  have hvs (s : ℝ) (hs : s ∈ Ioo a b) :
      ContDiff ℝ ∞ (fun y => (oc F c s y)⁻¹) :=
    ((bqj F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, hs⟩)).inv
        (fun y => (aDl F c hc (Ioo_subset_Icc_self hs) y).ne')
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hqt (y s : ℝ) (hs : s ∈ Ioo a b) : DifferentiableAt ℝ (q y) s :=
    ((d5N.contDiffAt (hopen.mem_nhds ⟨mem_univ y, hs⟩)).comp s
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have k1f (y s : ℝ) (hs : s ∈ Ioo a b) : DifferentiableAt ℝ (beta y) s :=
    ((fIJ.contDiffAt (hopen.mem_nhds ⟨mem_univ y, hs⟩)).comp s
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  change ∀ x t, t ∈ Ioo a b → t - a ≤ 1 → beta x t ≤ (lambda * R + D) / (t - a)
  intro x t ht tO
  have bql (sigma : ℝ) (oO : sigma ∈ Ioo a t) :
      (t - sigma) * beta x t ≤ lambda * R + D * (t - sigma) := by
    let Q : ℝ → ℝ → ℝ := fun y s => (s - sigma) * beta y s + lambda * q y s
    let V : ℝ → ℝ → ℝ := fun y s => beta y s + (s - sigma) * deriv (beta y) s +
      lambda * deriv (q y) s
    have hclosed (s : ℝ) (hs : s ∈ Icc sigma t) : s ∈ Ioo a b :=
      ⟨lt_of_lt_of_le oO.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have hinner (s : ℝ) (hs : s ∈ Ioo sigma t) : s ∈ Ioo a b :=
      hclosed s (Ioo_subset_Icc_self hs)
    have fc3 : ContDiffOn ℝ ∞ (Function.uncurry Q) (univ ×ˢ Ioo a b) :=
      ((contDiff_snd.sub contDiff_const).contDiffOn.mul fIJ).add
        (contDiffOn_const.mul d5N)
    have hQs (s : ℝ) (hs : s ∈ Ioo a b) : ContDiff ℝ ∞ (fun y => Q y s) :=
      (contDiff_const.mul (eLS s hs)).add (contDiff_const.mul (hqs s hs))
    have cPx (y s : ℝ) (hs : s ∈ Ioo sigma t) : HasDerivAt (Q y) (V y s) s := by
      have hd : HasDerivAt (Q y)
          (1 * beta y s + (s - sigma) * deriv (beta y) s + lambda * deriv (q y) s) s :=
        (((hasDerivAt_id s).sub_const sigma).mul
          (k1f y s (hinner s hs)).hasDerivAt).add
            ((hqt y s (hinner s hs)).hasDerivAt.const_mul lambda)
      simpa only [one_mul] using hd
    have b0x (y s : ℝ) (hs : s ∈ Ioo a b) :
        am2 F c s (fun z => Q z s) y =
          (s - sigma) * am2 F c s (fun z => beta z s) y +
            lambda * am2 F c s (fun z => q z s) y := by
      have hba : ContDiff ℝ ∞ (ab4 F c s (fun z => beta z s)) :=
        (hvs s hs).mul (contDiff_infty_iff_deriv.mp (eLS s hs)).2
      have hqa : ContDiff ℝ ∞ (ab4 F c s (fun z => q z s)) :=
        (hvs s hs).mul (contDiff_infty_iff_deriv.mp (hqs s hs)).2
      have fO (z : ℝ) : ab4 F c s (fun w => Q w s) z =
          (s - sigma) * ab4 F c s (fun w => beta w s) z +
            lambda * ab4 F c s (fun w => q w s) z := by
        have hd : HasDerivAt (fun w => Q w s)
            ((s - sigma) * deriv (fun w => beta w s) z +
              lambda * deriv (fun w => q w s) z) z :=
          (((eLS s hs).differentiable (by simp) z).hasDerivAt.const_mul (s - sigma)).add
            (((hqs s hs).differentiable (by simp) z).hasDerivAt.const_mul lambda)
        rw [ab4, hd.deriv]
        dsimp only [ab4]
        ring
      have hd : HasDerivAt
          (fun z => (s - sigma) * ab4 F c s (fun w => beta w s) z +
            lambda * ab4 F c s (fun w => q w s) z)
          ((s - sigma) * deriv (ab4 F c s (fun w => beta w s)) y +
            lambda * deriv (ab4 F c s (fun w => q w s)) y) y :=
        ((hba.differentiable (by simp) y).hasDerivAt.const_mul (s - sigma)).add
          ((hqa.differentiable (by simp) y).hasDerivAt.const_mul lambda)
      change ab4 F c s
        (fun z => ab4 F c s (fun w => Q w s) z) y = _
      rw [show (fun z => ab4 F c s (fun w => Q w s) z) =
        (fun z => (s - sigma) * ab4 F c s (fun w => beta w s) z +
          lambda * ab4 F c s (fun w => q w s) z) from funext fO]
      rw [ab4, hd.deriv]
      dsimp only [am2, ab4]
      ring
    have acM := Poincare.acI.jqY
      (F := Q) (V := V) (w := fun y s => (oc F c s y)⁻¹)
      (B := fun _ _ => 0) (p := c9) (K := 0) (d := D) (R := lambda * R)
      (by unfold c9; positivity) oO.2 (by norm_num) hD
      (fc3.continuousOn.mono (fun z hz => ⟨hz.1, hclosed z.2 hz.2⟩))
      (fun s hs y => by
        have hb := h3i F c hc 1 (hclosed s hs) y
        have b9K := h3i F c hc 0 (hclosed s hs) y
        change beta (y + c9) s = beta y s at hb
        change q (y + c9) s = q y s at b9K
        dsimp only [Q]
        rw [hb, b9K])
      cPx
      (fun y s hs => (hvs s (hinner s hs)).differentiable (by simp) y)
      (fun y s hs => (contDiff_infty_iff_deriv.mp (hQs s (hinner s hs))).2.differentiable
        (by simp) y)
      (fun y s hs => by
        have hsn : 0 ≤ s - sigma := sub_nonneg.mpr hs.1.le
        have hsone : s - sigma ≤ 1 := by linarith only [hs.2, oO.1, tO]
        have hbm := mul_le_mul_of_nonneg_left (k1e y s (hinner s hs)) hsn
        have hqm := mul_le_mul_of_nonneg_left (gss y s (hinner s hs)) aaY
        have hcoef : 1 + (s - sigma) * C - 2 * lambda ≤ 0 := by
          dsimp only [lambda]
          nlinarith only [mul_le_mul_of_nonneg_right hsone hC, hC]
        have bl4 := mul_nonpos_of_nonpos_of_nonneg hcoef (aam y s)
        have a9Y := mul_nonneg hsn (alb y s)
        have dPc := mul_le_mul_of_nonneg_right hsone hC
        simp only [zero_mul, add_zero]
        change V y s ≤ am2 F c s (fun z => Q z s) y + D
        rw [b0x y s (hinner s hs)]
        dsimp only [V, D]
        nlinarith only [hbm, hqm, bl4, a9Y, dPc])
      (fun y => by
        dsimp only [Q]
        simp only [sub_self, zero_mul, zero_add]
        exact mul_le_mul_of_nonneg_left (kq sigma (hclosed sigma ⟨le_rfl, oO.2.le⟩) y)
          aaY)
    have h := acM x t ⟨oO.2.le, le_rfl⟩
    simp only [zero_mul, Real.exp_zero, mul_one] at h
    have hnon := mul_nonneg aaY (hq x t)
    change (t - sigma) * beta x t + lambda * q x t ≤ lambda * R + D * (t - sigma) at h
    linarith only [h, hnon]
  have ae3 : ∀ᶠ sigma in 𝓝[>] a,
      (t - sigma) * beta x t ≤ lambda * R + D * (t - sigma) := by
    filter_upwards [Ioo_mem_nhdsGT ht.1] with sigma oO
    exact bql sigma oO
  have hleft : Tendsto (fun sigma => (t - sigma) * beta x t) (𝓝[>] a)
      (𝓝 ((t - a) * beta x t)) :=
    (show Continuous (fun sigma : ℝ => (t - sigma) * beta x t) by fun_prop).continuousAt.tendsto
      |>.mono_left nhdsWithin_le_nhds
  have hright : Tendsto (fun sigma => lambda * R + D * (t - sigma)) (𝓝[>] a)
      (𝓝 (lambda * R + D * (t - a))) :=
    (show Continuous (fun sigma : ℝ => lambda * R + D * (t - sigma)) by
      fun_prop).continuousAt.tendsto |>.mono_left nhdsWithin_le_nhds
  have abE := le_of_tendsto_of_tendsto hleft hright ae3
  apply (le_div_iff₀ (sub_pos.mpr ht.1)).mpr
  nlinarith only [abE, mul_le_mul_of_nonneg_left tO hD]
theorem kYk [T2Space M]
    (F : bY n M (Icc a b)) (hcompact : Qt (univ : Set M))
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ c : ℝ → ℝ → M, aeE F c →
      (∀ s ∈ Ioo a b, ∀ y, abB F c s y ≤ R) →
      ∀ x t, t ∈ Ioo a b → t - a ≤ 1 →
        aiN F c 1 t x ≤ C0 / (t - a) := by
  obtain ⟨K, hK, af6, bFf, aZC⟩ := epA F hcompact
  let C := 14 * R + 10 * K + 1 + 4 * R ^ 3 + 2 * R * K * (7 * R + 6) +
    (K * (46 * R + 32)) ^ 2
  let D0 := 4 * R ^ 2 + aPK K K K * (2 * R + 1)
  have hC0 : 0 ≤ aPK K K K := by unfold aPK; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hD0 : 0 ≤ D0 := by dsimp only [D0]; positivity
  refine ⟨(1 + C) * R + (C + (1 + C) * D0), by positivity, ?_⟩
  intro c hc kq
  exact tOo F c hc hK hR af6 bFf aZC kq
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem tOd [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) (m : ℕ) (hm : 2 ≤ m)
    {rho K L : ℝ} (jD : 0 < rho) (bK3 : rho ≤ 1)
    (hK : 0 ≤ K) (hL : 1 ≤ L)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ)
    (a6x : ∀ i, i < m → rho ^ (i + 1) *
      (F.metric t).cV (c x t) (abb F c i t x) ≤ L)
    (hRm : ∀ d, d ≤ m →
      ∀ v : Fin (4 + d) → TangentSpace (𝓡 n) (c x t),
        (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) →
          |(F.connection t).aaC
            (F.connection t).wX d (c x t) v| ≤ K)
    (m5 : ∀ d, d ≤ m + 1 →
      ∀ v : Fin (2 + d) → TangentSpace (𝓡 n) (c x t),
        (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) →
          |(F.connection t).aaC
            (F.connection t).v9 d (c x t) v| ≤ K) :
    let D0 := (Nat.factorial (m + 3) : ℝ) * K * L ^ (m + 3) +
      (2 : ℝ) ^ (m + 1) * L ^ 2
    let D1 := (2 : ℝ) ^ (m + 2) * D0 * L +
      (cZA m : ℝ) * K * L ^ (m + 3)
    let T0 := (2 : ℝ) ^ (m + 1) * L ^ 3
    let C := 2 * K + 4 * D1 + T0 ^ 2
    0 ≤ C ∧
      rho ^ (2 * m + 4) *
          (deriv (fun s => aiN F c m s x) t -
            am2 F c t (aiN F c m t) x) ≤
        -(rho ^ (2 * m + 4) * aiN F c (m + 1) t x) +
          C * (rho ^ (2 * m + 2) * aiN F c m t x) + C := by
  classical
  let g := F.metric t
  let p := c x t
  let D := F.connection t
  let J := abb F c
  let V : ℕ → (y : ℝ) → TangentSpace (𝓡 n) (c y t) := fun i =>
    match i with
    | 0 => afv F c t
    | j + 1 => J j t
  let N := fun i => rho ^ (i + 1) * g.cV p (J i t x)
  let VN := fun i => rho ^ i * g.cV p (V i x)
  let w := N m
  let z := N (m + 1)
  let P := fun i => rho ^ (i + m + 1) * g.inner p (V i x) (J m t x)
  let c9n := rho ^ (m + 3) * g.inner p (J 0 t x) (J (m + 1) t x)
  let A := fun y => ajm F c t y + abB F c t y
  let Ar := fun r => rho ^ (r + 2) * ((ab4 F c t)^[r]) A x
  let coeff := fun r => ((m + 2).choose (r + 1) : ℝ)
  let Q := adf D (fun s => c x s)
    (fun s => J m s x) t - J (m + 2) t x
  let E := bfm F c D.wX
      (cfB m) t (J m t) x +
    bfm F c D.v9
      (cfC m) t (J m t) x
  let D0 := (Nat.factorial (m + 3) : ℝ) * K * L ^ (m + 3) +
    (2 : ℝ) ^ (m + 1) * L ^ 2
  let eLU := (cZA m : ℝ) * K * L ^ (m + 3)
  let D1 := (2 : ℝ) ^ (m + 2) * D0 * L + eLU
  let T0 := (2 : ℝ) ^ (m + 1) * L ^ 3
  let C := 2 * K + 4 * D1 + T0 ^ 2
  let C0 := D0 * L * (w + w ^ 2)
  have hN (i : ℕ) : 0 ≤ N i :=
    mul_nonneg (pow_nonneg jD.le _) (Real.sqrt_nonneg _)
  have hVN (i : ℕ) : 0 ≤ VN i :=
    mul_nonneg (pow_nonneg jD.le _) (Real.sqrt_nonneg _)
  have hw : 0 ≤ w := hN m
  have hz : 0 ≤ z := hN (m + 1)
  have hL0 : 0 ≤ L := le_trans zero_le_one hL
  have hD0 : 0 ≤ D0 := by dsimp only [D0]; positivity
  have hD1 : 0 ≤ D1 := by dsimp only [D1, eLU]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have h3I : D0 ≤ D0 * L := by
    nlinarith only [mul_nonneg hD0 (sub_nonneg.mpr hL)]
  have am5 : 0 ≤ w + w ^ 2 := add_nonneg hw (sq_nonneg w)
  have hC0 : 0 ≤ C0 := mul_nonneg (mul_nonneg hD0 hL0) am5
  have hunit : g.cV p (V 0 x) = 1 :=
    bxQ F c hc (Ioo_subset_Icc_self ht) x
  have gsu : VN 0 = 1 := by simp only [VN, pow_zero, one_mul, hunit]
  have jrj (i : ℕ) (hi : i ≤ m) : VN i ≤ L := by
    cases i with
    | zero => exact gsu.le.trans hL
    | succ i => exact a6x i (by omega)
  have hinner (Y Z : TangentSpace (𝓡 n) p) :
      |g.inner p Y Z| ≤ g.cV p Y * g.cV p Z := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have hn (W : TangentSpace (𝓡 n) p) : ‖W‖ = g.cV p W := by
      rw [norm_eq_sqrt_real_inner]
      rfl
    change |inner ℝ Y Z| ≤ _
    simpa only [hn] using abs_real_inner_le_norm Y Z
  have k1o (i : ℕ) : |P i| ≤ VN i * w := by
    calc
      _ = rho ^ (i + m + 1) * |g.inner p (V i x) (J m t x)| := by
        simp only [P, abs_mul, abs_pow, abs_of_pos jD]
      _ ≤ rho ^ (i + m + 1) * (g.cV p (V i x) * g.cV p (J m t x)) :=
        mul_le_mul_of_nonneg_left (hinner _ _) (pow_nonneg jD.le _)
      _ = VN i * w := by
        dsimp only [VN, w, N]
        rw [show i + m + 1 = i + (m + 1) by omega, pow_add]
        ring
  have hP0 : |P 0| ≤ w := by simpa only [gsu, one_mul] using k1o 0
  have hPm : |P (m + 1)| ≤ w ^ 2 := by
    simpa only [VN, V, N, w, ← pow_two] using k1o (m + 1)
  have h3J (i : ℕ) (hi : i < m) : |P (i + 1)| ≤ L * w :=
    (k1o (i + 1)).trans (mul_le_mul_of_nonneg_right (a6x i hi) hw)
  have k1p := tOc F c hc m hm
    jD bK3 hK hL ht x a6x m5
  have hnorm : (∀ r, r < m → |Ar r| ≤ D0) ∧ |Ar m| ≤ D0 * (1 + w) ∧
      |Ar (m + 1) - 2 * c9n| ≤ D0 * (1 + w) := by
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      simpa only [Ar, abs_mul, abs_pow, abs_of_pos jD] using k1p.1 r hr
    · simpa only [Ar, abs_mul, abs_pow, abs_of_pos jD] using k1p.2.1
    · have heq : Ar (m + 1) - 2 * c9n = rho ^ (m + 3) *
          (((ab4 F c t)^[m + 1]) A x -
            2 * g.inner p (J 0 t x) (J (m + 1) t x)) := by
        dsimp only [Ar, c9n]
        ring
      rw [heq, abs_mul, abs_pow, abs_of_pos jD]
      exact k1p.2.2
  have hrow (r : ℕ) (hr : r ≤ m) : |Ar r * P (m + 1 - r)| ≤ C0 := by
    by_cases hr0 : r = 0
    · subst r
      simp only [Nat.sub_zero]
      have hb := mul_le_mul (hnorm.1 0 (by omega)) hPm (abs_nonneg _) hD0
      rw [← abs_mul] at hb
      calc
        _ ≤ D0 * w ^ 2 := hb
        _ ≤ D0 * (w + w ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith only [hw]) hD0
        _ ≤ C0 := mul_le_mul_of_nonneg_right h3I am5
    · by_cases hrm : r = m
      · subst r
        rw [show m + 1 - m = 1 by omega]
        have hb := mul_le_mul hnorm.2.1 (h3J 0 (by omega))
          (abs_nonneg _) (mul_nonneg hD0 (by positivity))
        rw [← abs_mul] at hb
        exact hb.trans_eq (by dsimp only [C0]; ring)
      · have hrlt : r < m := by omega
        rw [show m + 1 - r = (m - r) + 1 by omega]
        have hb := mul_le_mul (hnorm.1 r hrlt) (h3J (m - r) (by omega))
          (abs_nonneg _) hD0
        rw [← abs_mul] at hb
        calc
          _ ≤ D0 * (L * w) := hb
          _ ≤ C0 := by
            have h := mul_nonneg (mul_nonneg hD0 hL0) (sq_nonneg w)
            dsimp only [C0]
            nlinarith only [h]
  have al5 (k : ℕ) :
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  have azZ : |P 0| ≤ (2 : ℝ) ^ m * L ^ 2 := by
    have aks := ojI F c hc (m - 1) ht x
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at aks
    change |g.inner p (J m t x) (V 0 x)| ≤
      ∑ i ∈ Finset.range m, (m.choose i : ℝ) *
        g.cV p (J i t x) * g.cV p (J (m - 1 - i) t x) at aks
    have hsym : g.inner p (V 0 x) (J m t x) = g.inner p (J m t x) (V 0 x) :=
      g.symm p _ _
    calc
      _ = rho ^ (m + 1) * |g.inner p (J m t x) (V 0 x)| := by
        simp only [P, zero_add, abs_mul, abs_pow, abs_of_pos jD, hsym]
      _ ≤ rho ^ (m + 1) *
          ∑ i ∈ Finset.range m, (m.choose i : ℝ) *
            g.cV p (J i t x) * g.cV p (J (m - 1 - i) t x) :=
        mul_le_mul_of_nonneg_left aks (pow_nonneg jD.le _)
      _ = ∑ i ∈ Finset.range m, (m.choose i : ℝ) * N i * N (m - 1 - i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have him := Finset.mem_range.mp hi
        dsimp only [N]
        rw [show m + 1 = (i + 1) + (m - 1 - i + 1) by omega, pow_add]
        ring
      _ ≤ ∑ i ∈ Finset.range m, (m.choose i : ℝ) * L ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have him := Finset.mem_range.mp hi
        have hprod := mul_le_mul (a6x i him) (a6x (m - 1 - i) (by omega))
          (hN (m - 1 - i)) hL0
        have h := mul_le_mul_of_nonneg_left hprod
          (Nat.cast_nonneg (m.choose i) : (0 : ℝ) ≤ _)
        simpa only [N, g, p, J, mul_assoc, pow_two] using h
      _ = (∑ i ∈ Finset.range m, (m.choose i : ℝ)) * L ^ 2 :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * L ^ 2 :=
        mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.le_succ m)) (fun i _ _ => Nat.cast_nonneg _))
          (sq_nonneg L)
      _ = (2 : ℝ) ^ m * L ^ 2 := by rw [al5]
  let lead := 2 * c9n * P 0
  have k1q : |c9n| ≤ L * z := by
    have hb : |c9n| ≤ N 0 * z := by
      calc
        _ = rho ^ (m + 3) * |g.inner p (J 0 t x) (J (m + 1) t x)| := by
          simp only [c9n, abs_mul, abs_pow, abs_of_pos jD]
        _ ≤ rho ^ (m + 3) *
            (g.cV p (J 0 t x) * g.cV p (J (m + 1) t x)) :=
          mul_le_mul_of_nonneg_left (hinner _ _) (pow_nonneg jD.le _)
        _ = N 0 * z := by
          dsimp only [N, z]
          rw [show m + 3 = (0 + 1) + (m + 1 + 1) by omega, pow_add]
          ring
    exact hb.trans (mul_le_mul_of_nonneg_right (a6x 0 (by omega)) hz)
  have hlead : |lead| ≤ T0 * z := by
    have h := mul_le_mul
      (mul_le_mul_of_nonneg_left k1q (by norm_num : (0 : ℝ) ≤ 2)) azZ
      (abs_nonneg (P 0)) (by positivity)
    calc
      |lead| = 2 * |c9n| * |P 0| := by
        simp only [lead, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * (L * z) * ((2 : ℝ) ^ m * L ^ 2) := h
      _ = T0 * z := by dsimp only [T0]; rw [pow_succ]; ring
  have awd : |Ar (m + 1) * P 0 - lead| ≤ C0 := by
    rw [show Ar (m + 1) * P 0 - lead = (Ar (m + 1) - 2 * c9n) * P 0 by
      dsimp only [lead]
      ring]
    rw [abs_mul]
    calc
      _ ≤ (D0 * (1 + w)) * w :=
        mul_le_mul hnorm.2.2 hP0 (abs_nonneg _) (mul_nonneg hD0 (by positivity))
      _ = D0 * (w + w ^ 2) := by ring
      _ ≤ C0 := mul_le_mul_of_nonneg_right h3I am5
  have htop : |Ar (m + 1) * P 0| ≤ C0 + T0 * z := by
    calc
      _ = |(Ar (m + 1) * P 0 - lead) + lead| := by congr 1; ring
      _ ≤ |Ar (m + 1) * P 0 - lead| + |lead| := abs_add_le _ _
      _ ≤ C0 + T0 * z := add_le_add awd hlead
  have hcoeff (r : ℕ) : 0 ≤ coeff r := Nat.cast_nonneg _
  have h3M : coeff (m + 1) = 1 := by
    simp only [coeff, Nat.add_assoc, Nat.choose_self, Nat.cast_one]
  have k1r : (∑ r ∈ Finset.range (m + 2), coeff r) ≤ (2 : ℝ) ^ (m + 2) := by
    have h := al5 (m + 2)
    rw [Finset.sum_range_succ'] at h
    change (∑ r ∈ Finset.range (m + 2), coeff r) +
      ((m + 2).choose 0 : ℝ) = (2 : ℝ) ^ (m + 2) at h
    have hnon := (Nat.cast_nonneg ((m + 2).choose 0) : (0 : ℝ) ≤ _)
    linarith only [h, hnon]
  have k1s : (∑ r ∈ Finset.range (m + 1), coeff r) + 1 ≤
      (2 : ℝ) ^ (m + 2) := by
    rwa [Finset.sum_range_succ, h3M] at k1r
  have k1t : |∑ r ∈ Finset.range (m + 1), coeff r * Ar r * P (m + 1 - r)| ≤
      (∑ r ∈ Finset.range (m + 1), coeff r) * C0 := by
    calc
      _ ≤ ∑ r ∈ Finset.range (m + 1), |coeff r * Ar r * P (m + 1 - r)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Finset.range (m + 1), coeff r * C0 := by
        apply Finset.sum_le_sum
        intro r hr
        have h := mul_le_mul_of_nonneg_left (hrow r (by
          have := Finset.mem_range.mp hr
          omega)) (hcoeff r)
        simpa only [abs_mul, abs_of_nonneg (hcoeff r), mul_assoc] using h
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hsplit : (∑ r ∈ Finset.range (m + 2), coeff r * Ar r * P (m + 1 - r)) =
      (∑ r ∈ Finset.range (m + 1), coeff r * Ar r * P (m + 1 - r)) +
        Ar (m + 1) * P 0 := by
    rw [Finset.sum_range_succ, h3M, one_mul, Nat.sub_self]
  have hsum : |∑ r ∈ Finset.range (m + 2), coeff r * Ar r * P (m + 1 - r)| ≤
      (2 : ℝ) ^ (m + 2) * C0 + T0 * z := by
    rw [hsplit]
    calc
      _ ≤ |∑ r ∈ Finset.range (m + 1), coeff r * Ar r * P (m + 1 - r)| +
          |Ar (m + 1) * P 0| := abs_add_le _ _
      _ ≤ (∑ r ∈ Finset.range (m + 1), coeff r) * C0 + (C0 + T0 * z) :=
        add_le_add k1t htop
      _ = ((∑ r ∈ Finset.range (m + 1), coeff r) + 1) * C0 + T0 * z := by ring
      _ ≤ (2 : ℝ) ^ (m + 2) * C0 + T0 * z :=
        add_le_add (mul_le_mul_of_nonneg_right k1s hC0) le_rfl
  have hE : rho ^ (2 * m + 4) * |E| ≤ eLU * (1 + w) * w := by
    let Cb := K * L ^ (m + 3) * (1 + w) * w
    have hpow : 1 ≤ L ^ (m + 3) := by
      simpa only [pow_zero] using pow_le_pow_right₀ hL (Nat.zero_le (m + 3))
    have hCb : 0 ≤ Cb := by dsimp only [Cb]; positivity
    have hprod {k : ℕ} (s : Finset (Fin k)) (f : Fin k → ℕ)
        (aiL : ∑ i ∈ s, f i ≤ m + 1) (hcard : s.card ≤ m + 3) :
        ∏ i ∈ s, VN (f i) ≤ L ^ (m + 3) * (1 + w) := by
      by_cases hex : ∃ i ∈ s, f i = m + 1
      · obtain ⟨i, hi, hfi⟩ := hex
        have hsum := Finset.sum_erase_add s f hi
        have hzero (j : Fin k) (hj : j ∈ s.erase i) : f j = 0 := by
          have hle := Finset.single_le_sum (fun r _ => Nat.zero_le (f r)) hj
          omega
        have hrest : ∏ j ∈ s.erase i, VN (f j) = 1 := by
          apply Finset.prod_eq_one
          intro j hj
          rw [hzero j hj, gsu]
        rw [← Finset.prod_erase_mul s (fun j => VN (f j)) hi, hrest, one_mul, hfi]
        change w ≤ _
        nlinarith only [hpow, hw]
      · have cQ (i : Fin k) (hi : i ∈ s) : f i ≤ m := by
          have hle := Finset.single_le_sum (fun r _ => Nat.zero_le (f r)) hi
          have hne : f i ≠ m + 1 := fun h => hex ⟨i, hi, h⟩
          omega
        have hp := Finset.prod_le_prod (fun i _ => hVN (f i))
          (fun i hi => jrj (f i) (cQ i hi))
        have hp' := (hp.trans_eq (Finset.prod_const L)).trans (pow_le_pow_right₀ hL hcard)
        nlinarith only [hp', hpow, hw]
    have hterm {k : ℕ} (T : r6 n M k)
        (hT : vX T) (B : aMr k)
        (aiL : B.weight = m + 1) (hrank : k + B.order ≤ m + 4)
        (hbound : ∀ v : Fin (k + B.order) → TangentSpace (𝓡 n) (c x t),
          (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) →
            |D.aaC T B.order (c x t) v| ≤ K) :
        rho ^ (2 * m + 4) * |bmu F c T B t (J m t) x| ≤ Cb := by
      have hiter (d : ℕ) : vX (D.aaC T d) := by
        induction d with
        | zero => exact hT
        | succ d ih => exact M04.aBA D ih
      let vec := fun i => if i = B.test then J m t x else V (B.jet i) x
      have hb := bz6 (F.metric t)
        (D.aaC T B.order) (hiter _) (c x t) hbound vec
      have hp := hprod (Finset.univ.erase B.test) B.jet
        ((Nat.le_add_left _ _).trans_eq aiL)
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin]; omega)
      have heq : (∏ i, g.cV p (vec i)) =
          (∏ i ∈ Finset.univ.erase B.test, g.cV p (V (B.jet i) x)) *
            g.cV p (J m t x) := by
        rw [← Finset.prod_erase_mul Finset.univ
          (fun i => g.cV p (vec i)) (Finset.mem_univ B.test)]
        have hmark : g.cV p (vec B.test) = g.cV p (J m t x) := by
          simp only [vec, if_true]
        rw [hmark]
        congr 1
        apply Finset.prod_congr rfl
        intro i hi
        simp only [vec, (Finset.mem_erase.mp hi).1, if_false]
      have heval : bmu F c T B t (J m t) x =
          D.aaC T B.order (c x t) vec := by
        have aWX : (fun i : Fin (k + B.order) =>
            if i = B.test then J m t x else
              match B.jet i with
              | 0 => afv F c t x
              | j + 1 => J j t x) = vec := by
          funext i
          dsimp only [vec]
          split_ifs
          · rfl
          · cases hidx : B.jet i <;> rfl
        exact congrArg (D.aaC T B.order (c x t)) aWX
      rw [← heval] at hb
      change |bmu F c T B t (J m t) x| ≤
        K * ∏ i, g.cV p (vec i) at hb
      rw [heq] at hb
      have fGC : (∏ i ∈ Finset.univ.erase B.test, VN (B.jet i)) =
          rho ^ (∑ i ∈ Finset.univ.erase B.test, B.jet i) *
            ∏ i ∈ Finset.univ.erase B.test, g.cV p (V (B.jet i) x) := by
        dsimp only [VN]
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have fIL : B.order + ∑ i ∈ Finset.univ.erase B.test, B.jet i = m + 1 := aiL
      calc
        _ ≤ rho ^ (2 * m + 4) * (K *
            ((∏ i ∈ Finset.univ.erase B.test, g.cV p (V (B.jet i) x)) *
              g.cV p (J m t x))) :=
          mul_le_mul_of_nonneg_left hb (pow_nonneg jD.le _)
        _ = rho ^ (B.order + 2) *
            (K * (∏ i ∈ Finset.univ.erase B.test, VN (B.jet i)) * w) := by
          rw [fGC]
          dsimp only [w, N]
          rw [show 2 * m + 4 = (B.order + 2) +
            (∑ i ∈ Finset.univ.erase B.test, B.jet i) + (m + 1) by omega,
            pow_add, pow_add]
          ring
        _ ≤ 1 * (K * (∏ i ∈ Finset.univ.erase B.test, VN (B.jet i)) * w) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ jD.le bK3)
            (mul_nonneg (mul_nonneg hK (Finset.prod_nonneg (fun i _ => hVN _))) hw)
        _ = K * (∏ i ∈ Finset.univ.erase B.test, VN (B.jet i)) * w := one_mul _
        _ ≤ K * (L ^ (m + 3) * (1 + w)) * w :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hK) hw
        _ = Cb := by dsimp only [Cb]; ring
    have hlist {k : ℕ} (T : r6 n M k)
        (R : List (Int × aMr k))
        (hR : ∀ e ∈ R, rho ^ (2 * m + 4) * |bmu F c T e.2 t (J m t) x| ≤ Cb) :
        rho ^ (2 * m + 4) * |bfm F c T R t (J m t) x| ≤
          (aLh R : ℝ) * Cb := by
      induction R with
      | nil => simp [bfm, aLh]
      | cons e R ih =>
        have hp := ih (fun r hr => hR r (List.mem_cons_of_mem e hr))
        have he := mul_le_mul_of_nonneg_left (hR e List.mem_cons_self) (abs_nonneg (e.1 : ℝ))
        have hcast : |(e.1 : ℝ)| = (e.1.natAbs : ℝ) := by
          simp only [Nat.cast_natAbs, Int.cast_abs]
        have he' : rho ^ (2 * m + 4) *
            |(e.1 : ℝ) * bmu F c T e.2 t (J m t) x| ≤
              (e.1.natAbs : ℝ) * Cb := by
          calc
            _ = |(e.1 : ℝ)| * (rho ^ (2 * m + 4) *
                |bmu F c T e.2 t (J m t) x|) := by rw [abs_mul]; ring
            _ ≤ _ := by simpa only [hcast] using he
        change rho ^ (2 * m + 4) * |(e.1 : ℝ) * bmu F c T e.2 t (J m t) x +
          bfm F c T R t (J m t) x| ≤ _
        calc
          _ ≤ rho ^ (2 * m + 4) * (|(e.1 : ℝ) * bmu F c T e.2 t (J m t) x| +
              |bfm F c T R t (J m t) x|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg jD.le _)
          _ = rho ^ (2 * m + 4) * |(e.1 : ℝ) * bmu F c T e.2 t (J m t) x| +
              rho ^ (2 * m + 4) * |bfm F c T R t (J m t) x| := mul_add _ _ _
          _ ≤ (e.1.natAbs : ℝ) * Cb + (aLh R : ℝ) * Cb :=
            add_le_add he' hp
          _ = _ := by simp only [aLh, List.map_cons,
            List.sum_cons, Nat.cast_add, add_mul]
    have hs := ojH m
    have hr := hlist D.wX (cfB m) (by
      intro e he
      exact hterm _ (M04.isSmoothCovariantTensor_riemannEvaluation D) e.2 (hs.1 e he).1
        (by have := (hs.1 e he).2; omega) (hRm e.2.order (hs.1 e he).2))
    have hi := hlist D.v9 (cfC m) (by
      intro e he
      exact hterm _ (M04.isSmoothCovariantTensor_ricciEvaluation D) e.2 (hs.2.1 e he).1
        (by have := (hs.2.1 e he).2; omega) (m5 e.2.order (hs.2.1 e he).2))
    have kPE : (aLh (cfB m) : ℝ) +
        (aLh (cfC m) : ℝ) ≤
          (cZA m : ℝ) := by exact_mod_cast hs.2.2
    calc
      _ ≤ rho ^ (2 * m + 4) *
          (|bfm F c D.wX
            (cfB m) t (J m t) x| +
            |bfm F c D.v9
              (cfC m) t (J m t) x|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg jD.le _)
      _ = _ := mul_add _ _ _
      _ ≤ (aLh (cfB m) : ℝ) * Cb +
          (aLh (cfC m) : ℝ) * Cb := add_le_add hr hi
      _ ≤ (cZA m : ℝ) * Cb := by
        simpa only [add_mul] using mul_le_mul_of_nonneg_right kPE hCb
      _ = eLU * (1 + w) * w := by dsimp only [Cb, eLU]; ring
  have hrep := ojP F c hc m m ht x
  have tOe : rho ^ (2 * m + 4) * g.inner p Q (J m t x) =
      (∑ r ∈ Finset.range (m + 2), coeff r * Ar r * P (m + 1 - r)) +
        rho ^ (2 * m + 4) * E := by
    change g.inner p Q (J m t x) =
      (∑ r ∈ Finset.range (m + 2), coeff r *
        (((ab4 F c t)^[r]) A x) * g.inner p (V (m + 1 - r) x) (J m t x)) + E at hrep
    rw [hrep, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    have bxh : r ≤ m + 1 := by have := Finset.mem_range.mp hr; omega
    dsimp only [Ar, P]
    rw [show 2 * m + 4 = (r + 2) + (m + 1 - r + m + 1) by omega, pow_add]
    ring
  have hpair : |rho ^ (2 * m + 4) * g.inner p Q (J m t x)| ≤
      T0 * z + D1 * (w + w ^ 2) := by
    rw [tOe]
    have hE' : |rho ^ (2 * m + 4) * E| ≤ eLU * (1 + w) * w := by
      simpa only [abs_mul, abs_pow, abs_of_pos jD] using hE
    exact ((abs_add_le _ _).trans (add_le_add hsum hE')).trans_eq (by
      dsimp only [D1, C0]
      ring)
  have hw2 : w ^ 2 = rho ^ (2 * m + 2) * aiN F c m t x := by
    have hn : (g.cV p (J m t x)) ^ 2 = aiN F c m t x :=
      Real.sq_sqrt ((g.toRiemannianMetric.toCore p).re_inner_nonneg (J m t x))
    dsimp only [w, N]
    rw [mul_pow, hn, ← pow_mul, show (m + 1) * 2 = 2 * m + 2 by omega]
  have hz2 : z ^ 2 = rho ^ (2 * m + 4) * aiN F c (m + 1) t x := by
    have hn : (g.cV p (J (m + 1) t x)) ^ 2 =
        aiN F c (m + 1) t x :=
      Real.sq_sqrt ((g.toRiemannianMetric.toCore p).re_inner_nonneg (J (m + 1) t x))
    dsimp only [z, N]
    rw [mul_pow, hn, ← pow_mul, show (m + 1 + 1) * 2 = 2 * m + 4 by omega]
  have k1u : ∀ v : Fin 2 → TangentSpace (𝓡 n) p,
      (∀ i, g.cV p (v i) ≤ 1) → |D.v9 p v| ≤ K :=
    m5 0 (by omega)
  have hr := bz6 g D.v9
    (M04.isSmoothCovariantTensor_ricciEvaluation D) p k1u ![J m t x, J m t x]
  have jrk : |D.e4 p (J m t x) (J m t x)| ≤ K * (g.cV p (J m t x)) ^ 2 := by
    simpa only [aO.v9, Fin.prod_univ_succ,
      Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one,
      mul_one, pow_two] using hr
  have hr' : |rho ^ (2 * m + 4) * D.e4 p (J m t x) (J m t x)| ≤ K * w ^ 2 := by
    calc
      _ = rho ^ (2 * m + 4) * |D.e4 p (J m t x) (J m t x)| := by
        simp only [abs_mul, abs_pow, abs_of_pos jD]
      _ ≤ rho ^ (2 * m + 4) * (K * (g.cV p (J m t x)) ^ 2) :=
        mul_le_mul_of_nonneg_left jrk (pow_nonneg jD.le _)
      _ = rho ^ 2 * (K * w ^ 2) := by
        dsimp only [w, N]
        rw [mul_pow, ← pow_mul,
          show 2 * m + 4 = 2 + (m + 1) * 2 by omega, pow_add]
        ring
      _ ≤ 1 * (K * w ^ 2) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ jD.le bK3) (mul_nonneg hK (sq_nonneg w))
      _ = _ := one_mul _
  have hdiff := k0L F c hc m ht x
  have tOf : rho ^ (2 * m + 4) *
      (deriv (fun s => aiN F c m s x) t -
        am2 F c t (aiN F c m t) x) =
      -2 * z ^ 2 - 2 * (rho ^ (2 * m + 4) * D.e4 p (J m t x) (J m t x)) +
        2 * (rho ^ (2 * m + 4) * g.inner p Q (J m t x)) := by
    rw [hdiff, hz2]
    change rho ^ (2 * m + 4) *
      (-2 * aiN F c (m + 1) t x - 2 * D.e4 p (J m t x) (J m t x) +
        2 * g.inner p Q (J m t x)) = _
    ring
  change 0 ≤ C ∧ _
  refine ⟨hC, ?_⟩
  rw [← hw2, ← hz2]
  have z8 : rho ^ (2 * m + 4) *
      (deriv (fun s => aiN F c m s x) t -
        am2 F c t (aiN F c m t) x) ≤
      -z ^ 2 + (2 * K + 3 * D1) * w ^ 2 + D1 + T0 ^ 2 := by
    nlinarith only [tOf, (abs_le.mp hr').1, (abs_le.mp hpair).2,
      sq_nonneg (z - T0), mul_nonneg hD1 (sq_nonneg (w - 1))]
  nlinarith only [z8, hK, hD1, sq_nonneg T0,
    mul_nonneg (add_nonneg hD1 (sq_nonneg T0)) (sq_nonneg w)]
end PoincareMT
end
section
open Set MeasureTheory
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem ogE (F : bY n M (Icc a b))
    {e : M → W} (he : Qn (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) {ρ : W → M}
    (hρ : Qe 𝓘(ℝ, W) (𝓡 n) ∞ ρ U)
    {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (hTb : a + T < b)
    {q : ℝ → ℝ → W}
    (hper : ∀ t ∈ Icc 0 T, Function.Periodic (q t) L)
    (oD : ∀ t ∈ Icc 0 T, Qj ℝ ∞ (q t))
    (qO : ∀ k : ℕ, Qh
      (fun z : ℝ × ℝ => iteratedDeriv k (q z.1) z.2) (Icc 0 T ×ˢ univ))
    (anG : ∀ t ∈ Icc 0 T, ∀ x, q t x ∈ U ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (q t x) (deriv (q t) x) ≠ 0)
    (htime : ∀ t ∈ Ioo 0 T, ∀ x, Qo (fun r => q r x)
      (awC F ρ (a + t) (q t x) (deriv (q t) x) •
          iteratedDeriv 2 (q t) x +
        aHn F e ρ (a + t) (q t x) (deriv (q t) x)) t) :
    Qu ℝ ∞ (Function.uncurry q) (Icc 0 T ×ˢ univ) := by
  let S : Set (ℝ × ℝ) := Icc 0 T ×ˢ univ
  let R (t x : ℝ) : W :=
    awC F ρ (a + t) (q t x) (deriv (q t) x) •
      iteratedDeriv 2 (q t) x +
        aHn F e ρ (a + t) (q t x) (deriv (q t) x)
  have hqc : Qh (Function.uncurry q) S := by
    simpa only [iteratedDeriv_zero, Function.uncurry_def, S] using qO 0
  have c81 : Qh (fun z : ℝ × ℝ => deriv (q z.1) z.2) S := by
    simpa only [iteratedDeriv_one, S] using qO 1
  have u7 : Qh (fun z : ℝ × ℝ =>
      ((a + z.1, q z.1 z.2), deriv (q z.1) z.2)) S :=
    ((continuousOn_const.add continuousOn_fst).prodMk hqc).prodMk c81
  have hmap : MapsTo (fun z : ℝ × ℝ =>
      ((a + z.1, q z.1 z.2), deriv (q z.1) z.2)) S
      {z : (ℝ × W) × W | z.1.1 ∈ Icc a b ∧ z.1.2 ∈ U ∧
        mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2 ≠ 0} := by
    intro z hz
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, anG z.1 hz.1 z.2⟩
  obtain ⟨hA, hB, _⟩ := d5k F he hU hρ
  have hAc := hA.continuousOn.comp (s := S) u7 hmap
  have hBc := hB.continuousOn.comp (s := S) u7 hmap
  have hRc : Qh (Function.uncurry R) S := (hAc.smul (qO 2)).add hBc
  have anz : ∀ t ∈ Icc 0 T, ∀ x,
      q t x = q 0 x + ∫ r in 0..t, R r x := by
    intro t ht x
    have hm : MapsTo (fun r : ℝ => (r, x)) (Icc 0 t) S :=
      fun r hr => ⟨⟨hr.1, hr.2.trans ht.2⟩, mem_univ _⟩
    have sO : Qh (fun r : ℝ => (r, x)) (Icc 0 t) :=
      (continuous_id.prodMk continuous_const).continuousOn
    have kZI := hqc.comp (s := Icc 0 t) sO hm
    have hZG := hRc.comp (s := Icc 0 t) sO hm
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 kZI
      (fun r hr => htime r ⟨hr.1, hr.2.trans_le ht.2⟩ x)
      (ContinuousOn.intervalIntegrable_of_Icc ht.1 hZG)
    rw [hi]
    dsimp only [Function.comp_def, Function.uncurry_def]
    abel
  let j : ℝ × ℝ → W × W := fun z => (q z.1 z.2, deriv (q z.1) z.2)
  let K := j '' (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) L)
  have hjc : Qh j S := hqc.prodMk c81
  have hK : Qt K :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (hjc.mono (prod_mono_right (subset_univ _)))
  have hKsub : K ⊆ {z : W × W |
      z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0} := by
    rintro z ⟨p, hp, rfl⟩
    exact anG p.1 hp.1 p.2
  have b5h (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) : j (t, x) ∈ K := by
    have kZJ : Function.Periodic (deriv (q t)) L := by
      intro y
      have heq : (fun z => q t (z + L)) = q t := funext (hper t ht)
      rw [← deriv_comp_add_const, heq]
    have kZK : Function.Periodic (fun y => j (t, y)) L := by
      intro y
      exact Prod.ext (hper t ht y) (kZJ y)
    obtain ⟨y, hy, hxy⟩ := kZK.exists_mem_Ico₀ hL x
    exact ⟨(t, y), ⟨ht, hy.1, hy.2.le⟩, hxy.symm⟩
  apply tI7
    hT oD qO anz
  intro m
  obtain ⟨C, hC, _hCc, O, _hO, hKO, _hOU, heq⟩ :=
    kZL F he hU hρ hK hKsub m hT.le
      (show T < b - a by linarith)
  let p : (ℝ × (W × (W × W))) → ℝ × (W × W) :=
    fun z => (z.1, (z.2.1, z.2.2.1))
  refine ⟨fun z => (1 - (C (p z)).1) • z.2.2.2 + (C (p z)).2, ?_, ?_⟩
  · have hp : ContDiff ℝ m p := by fun_prop
    have hCp := hC.comp hp
    exact ((contDiff_const.sub hCp.fst).smul contDiff_snd.snd.snd).add hCp.snd
  · intro t ht x
    have aLJ := heq (t, j (t, x)) (hKO ⟨ht, b5h t ht x⟩) ht.1
    change R t x = (1 - (C (t, j (t, x))).1) • iteratedDeriv 2 (q t) x +
      (C (t, j (t, x))).2
    rw [aLJ]
    simp only [sub_sub_cancel, R, j]
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
open Set PoincareMT.amv
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b L : ℝ} [Fact (0 < L)]
local notation "W" => EuclideanSpace ℝ ι
local notation "S" => State ((ℤ × Fin 2) × ι)
theorem tI6 (F : bY n M (Icc a b))
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U)
    {K : Set (W × W)} (hK : IsCompact K)
    (hsub : K ⊆ {z : W × W | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0})
    (k : ℕ) {tau : ℝ} (kB : 0 ≤ tau) (cPP : tau < b - a) :
    let jet := fun (u : S) (x : AddCircle L) =>
      (WithLp.toLp 2 (akB (L := L) 1 0 (by omega) u x),
        WithLp.toLp 2 (akB (L := L) 1 1 (by omega) u x))
    ∃ O : Set (ℝ × (W × W)), IsOpen O ∧ Icc 0 tau ×ˢ K ⊆ O ∧
      O ⊆ Iio (b - a) ×ˢ
        {z : W × W | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0} ∧
      ∃ (G : ℝ × S → lp (fun _ : ℤ => ℂ) 2) (Q : ℝ × S → S),
        ContDiff ℝ k G ∧ ContDiff ℝ k Q ∧
        ∀ t u x, (t, jet u x) ∈ O → 0 ≤ t →
          aAw (L := L) 0 0 (by omega) (G (t, u)) x =
            ((1 - awC F ρ (a + t) (jet u x).1 (jet u x).2 : ℝ) : ℂ) ∧
          ∀ i, aAw (L := L) 0 0 (by omega)
              (aDm.symm (aC4 ℝ (Q (t, u)) i)) x =
            (aHn F e ρ (a + t) (jet u x).1 (jet u x).2 i : ℂ) := by
  classical
  dsimp only
  obtain ⟨C, hC, _hCc, O, hO, hKO, hOU, heq⟩ :=
    kZL F he hU hρ hK hsub (k + 1) kB cPP
  let J := Fin 2 × ι
  let E : W ≃L[ℝ] (ι → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)
  let R (j : Fin 2) : (J → ℝ) →L[ℝ] W := E.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (j, i)))
  let D : (ℝ × (J → ℝ)) →L[ℝ] ℝ × (W × W) :=
    (ContinuousLinearMap.fst ℝ ℝ (J → ℝ)).prod
      (((R 0).prod (R 1)).comp (ContinuousLinearMap.snd ℝ ℝ (J → ℝ)))
  have hCD := hC.comp D.contDiff
  let f : ℝ × (J → ℝ) → ℝ := fun z => (C (D z)).1
  let g : ℝ × (J → ℝ) → (ι → ℝ) := fun z => E (C (D z)).2
  obtain ⟨G, hG, dzj⟩ :=
    kZp (L := L) k f hCD.fst
  obtain ⟨Q, hQ, kZN⟩ :=
    ohA (L := L) k g (E.contDiff.comp hCD.snd)
  refine ⟨O, hO, hKO, hOU, G, Q, hG, hQ, ?_⟩
  intro t u x hx ht
  constructor
  · rw [dzj]
    change ((C (t, (WithLp.toLp 2 (akB (L := L) 1 0 (by omega) u x),
      WithLp.toLp 2 (akB (L := L) 1 1 (by omega) u x)))).1 : ℂ) = _
    rw [heq _ hx ht]
  · intro i
    rw [kZN]
    change ((C (t, (WithLp.toLp 2 (akB (L := L) 1 0 (by omega) u x),
      WithLp.toLp 2 (akB (L := L) 1 1 (by omega) u x)))).2 i : ℂ) = _
    rw [heq _ hx ht]
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
open Set PoincareMT.amv
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b L : ℝ} [Fact (0 < L)]
local notation "W" => EuclideanSpace ℝ ι
local notation "S" => State ((ℤ × Fin 2) × ι)
theorem tI5 (F : bY n M (Icc a b))
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U)
    {K : Set (W × W)} (hK : IsCompact K)
    (hsub : K ⊆ {z : W × W | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0})
    {tau : ℝ} (kB : 0 ≤ tau) (cPP : tau < b - a) :
    let jet := fun (u : S) (x : AddCircle L) =>
      (WithLp.toLp 2 (akB (L := L) 1 0 (by omega) u x),
        WithLp.toLp 2 (akB (L := L) 1 1 (by omega) u x))
    ∃ O : Set (ℝ × (W × W)), IsOpen O ∧ Icc 0 tau ×ˢ K ⊆ O ∧
      O ⊆ Iio (b - a) ×ˢ
        {z : W × W | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0} ∧
      ∃ (G : ℝ × S → lp (fun _ : ℤ => ℂ) 2) (Q : ℝ × S → S),
        ContDiff ℝ 1 G ∧ ContDiff ℝ 1 Q ∧
        (∀ t u x, (t, jet u x) ∈ O → 0 ≤ t →
          aAw (L := L) 0 0 (by omega) (G (t, u)) x =
            ((1 - awC F ρ (a + t) (jet u x).1 (jet u x).2 : ℝ) : ℂ) ∧
          ∀ i, aAw (L := L) 0 0 (by omega)
              (aDm.symm (aC4 ℝ (Q (t, u)) i)) x =
            (aHn F e ρ (a + t) (jet u x).1 (jet u x).2 i : ℂ)) ∧
        ∀ R : ℝ, 0 ≤ R → ∃ KG KQ : NNReal, ∀ t u v, ‖u‖ ≤ R → ‖v‖ ≤ R →
          ‖G (t, u) - G (t, v)‖ ≤ KG * ‖u - v‖ ∧
          ‖Q (t, u) - Q (t, v)‖ ≤ KQ * ‖u - v‖ := by
  classical
  dsimp only
  obtain ⟨C, hC, hCc, O, hO, hKO, hOU, heq⟩ :=
    kZL F he hU hρ hK hsub 2 kB cPP
  let J := Fin 2 × ι
  let E : W ≃L[ℝ] (ι → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)
  let R (j : Fin 2) : (J → ℝ) →L[ℝ] W := E.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (j, i)))
  let D : (ℝ × (J → ℝ)) →L[ℝ] ℝ × (W × W) :=
    (ContinuousLinearMap.fst ℝ ℝ (J → ℝ)).prod
      (((R 0).prod (R 1)).comp (ContinuousLinearMap.snd ℝ ℝ (J → ℝ)))
  have eLD : Function.Injective D := by
    intro p q hpq
    apply Prod.ext
    · exact congrArg (fun z : ℝ × (W × W) => z.1) hpq
    · funext j
      rcases j with ⟨j, i⟩
      fin_cases j
      · exact congrArg (fun z : ℝ × (W × W) => z.2.1 i) hpq
      · exact congrArg (fun z : ℝ × (W × W) => z.2.2 i) hpq
  have hDc : Topology.IsClosedEmbedding D :=
    LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr eLD)
  have hCD := hC.comp D.contDiff
  have oh2 := hCc.comp_isClosedEmbedding hDc
  let f : ℝ × (J → ℝ) → ℝ := fun z => (C (D z)).1
  let g : ℝ × (J → ℝ) → (ι → ℝ) := fun z => E (C (D z)).2
  have hf := hCD.fst
  have hg := E.contDiff.comp hCD.snd
  have hfc := oh2.comp_left (g := (Prod.fst : ℝ × W → ℝ)) rfl
  have hgc := oh2.comp_left (g := fun z : ℝ × W => E z.2) (map_zero E)
  obtain ⟨G, hG, dzj, tJi⟩ := tIp (L := L) f hf hfc
  obtain ⟨Q, hQ, kZN, tJj⟩ := tIq (L := L) g hg hgc
  refine ⟨O, hO, hKO, hOU, G, Q, hG, hQ, ?_, ?_⟩
  · intro t u x hx ht
    constructor
    · rw [dzj]
      change ((C (t, (WithLp.toLp 2 (akB (L := L) 1 0 (by omega) u x),
        WithLp.toLp 2 (akB (L := L) 1 1 (by omega) u x)))).1 : ℂ) = _
      rw [heq _ hx ht]
    · intro i
      rw [kZN]
      change ((C (t, (WithLp.toLp 2 (akB (L := L) 1 0 (by omega) u x),
        WithLp.toLp 2 (akB (L := L) 1 1 (by omega) u x)))).2 i : ℂ) = _
      rw [heq _ hx ht]
  · intro R hR
    obtain ⟨KG, hKG⟩ := tJi R hR
    obtain ⟨KQ, hKQ⟩ := tJj R hR
    exact ⟨KG, KQ, fun t u v hu hv => ⟨hKG t u v hu hv, hKQ t u v hu hv⟩⟩
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem oe2 (F : bY n M (Icc a b))
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    {L T : ℝ} (hT : 0 < T) (hTb : a + T ≤ b) {q : ℝ → ℝ → W}
    (hq : ContDiffOn ℝ ∞ (Function.uncurry q) (Icc 0 T ×ˢ univ))
    (hper : ∀ t ∈ Icc 0 T, Function.Periodic (q t) L)
    (anG : ∀ t ∈ Icc 0 T, ∀ y, q t y ∈ U ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (q t y) (deriv (q t) y) ≠ 0)
    (nT : ∀ t ∈ Icc 0 T, ∀ y, q t y = e (ρ (q t y)))
    (htime : ∀ t ∈ Ioo 0 T, ∀ y, HasDerivAt (fun s => q s y)
      (awC F ρ (a + t) (q t y) (deriv (q t) y) •
          deriv (deriv (q t)) y +
        aHn F e ρ (a + t) (q t y) (deriv (q t) y)) t)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (a6u : ∀ x, 0 < deriv σ x)
    (fHP : ∀ x, σ (x + c9) = σ x + L)
    {δ : ℝ} (hδ : 0 < δ) (hδT : δ < T) {ψ : ℝ → ℝ → ℝ}
    (aV4 : ∀ y, ψ 0 y = y)
    (eLf : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Icc 0 δ ×ˢ univ))
    (tIT : ∀ t ∈ Icc 0 δ, ∀ y, ψ t (y + L) = ψ t y + L)
    (tIU : ∀ t ∈ Icc 0 δ, ∀ y, 0 < deriv (ψ t) y)
    (fHO : ∀ t ∈ Icc 0 δ, ∀ y, HasDerivWithinAt (fun s => ψ s y)
      (deriv (fun z => awC F ρ (a + t)
        (q t z) (deriv (q t) z)) (ψ t y) / 2) (Icc 0 δ) t) :
    let c := fun x t => ρ (q (t - a) (ψ (t - a) (σ x)))
    bxP F c (Icc a (a + δ)) ∧
      (∀ x, c x a = ρ (q 0 (σ x))) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞
        (fun z : ℝ × ℝ => c z.1 z.2) (univ ×ˢ Icc a (a + δ)) := by
  let label := fun x t => ψ (t - a) (σ x)
  let r := fun t x => q (t - a) (label x t)
  let c := fun x t => ρ (r t x)
  let p := fun t y => q (t - a) y
  let Q := fun y t => ρ (p t y)
  have hδb : a + δ ≤ b := by linarith
  have hshift {t : ℝ} (ht : t ∈ Icc a (a + δ)) : t - a ∈ Icc 0 δ := by
    constructor <;> linarith [ht.1, ht.2]
  have hinc : Icc 0 δ ⊆ Icc 0 T := fun _ ht => ⟨ht.1, ht.2.trans hδT.le⟩
  have d5q (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (q t) :=
    contDiffOn_univ.mp (hq.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ _ => ⟨ht, mem_univ _⟩))
  have fc2 (t : ℝ) (ht : t ∈ Icc 0 δ) : ContDiff ℝ ∞ (ψ t) :=
    contDiffOn_univ.mp (eLf.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ _ => ⟨ht, mem_univ _⟩))
  have ohT (t : ℝ) (ht : t ∈ Icc a (a + δ)) :
      ContDiff ℝ ∞ (fun x => label x t) := (fc2 _ (hshift ht)).comp hσ
  have tIV (t : ℝ) (ht : t ∈ Icc a (a + δ)) (x : ℝ) :
      HasDerivAt (fun y => label y t) (deriv (ψ (t - a)) (σ x) * deriv σ x) x :=
    ((fc2 _ (hshift ht)).differentiable (by simp) (σ x)).hasDerivAt.comp x
      ((hσ.differentiable (by simp) x).hasDerivAt)
  have ohU (t : ℝ) (ht : t ∈ Icc a (a + δ)) (x : ℝ) :
      0 < deriv (fun y => label y t) x := by
    rw [(tIV t ht x).deriv]
    exact mul_pos (tIU _ (hshift ht) _) (a6u x)
  have epP (t : ℝ) (ht : t ∈ Icc a (a + δ)) (x : ℝ) :
      deriv (r t) x = deriv (fun y => label y t) x • deriv (q (t - a)) (label x t) :=
    (((d5q _ (hinc (hshift ht))).differentiable (by simp) (label x t)).hasDerivAt.scomp
      x ((ohT t ht).differentiable (by simp) x).hasDerivAt).deriv
  have tIW : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => label z.2 z.1)
      (Icc a (a + δ) ×ˢ univ) :=
    eLf.comp ((contDiffOn_fst.sub contDiffOn_const).prodMk
      (hσ.contDiffOn.comp contDiffOn_snd (fun _ _ => mem_univ _)))
      (fun z hz => ⟨hshift hz.1, mem_univ _⟩)
  have hr : ContDiffOn ℝ ∞ (Function.uncurry r) (Icc a (a + δ) ×ˢ univ) :=
    hq.comp ((contDiffOn_fst.sub contDiffOn_const).prodMk tIW)
      (fun z hz => ⟨hinc (hshift hz.1), mem_univ _⟩)
  have fIo (t : ℝ) (ht : t ∈ Icc a (a + δ)) (x : ℝ) :
      r t x ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r t x) (deriv (r t) x) ≠ 0 := by
    refine ⟨(anG _ (hinc (hshift ht)) _).1, ?_⟩
    rw [epP t ht x, map_smul]
    exact smul_ne_zero (ohU t ht x).ne' (anG _ (hinc (hshift ht)) _).2
  have jqi (t : ℝ) (ht : t ∈ Icc a (a + δ)) (x : ℝ) :
      r t x = e (ρ (r t x)) := nT _ (hinc (hshift ht)) _
  obtain ⟨cPV, jqj, tIX, hcX, hcH⟩ :=
    ohV F he hU heU hρ hρe (by linarith : a < a + δ)
      hδb hr fIo jqi
  have hp : ContDiffOn ℝ ∞ (Function.uncurry p) (Icc a (a + T) ×ˢ univ) :=
    hq.comp ((contDiffOn_fst.sub contDiffOn_const).prodMk contDiffOn_snd)
      (by intro z hz; exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, mem_univ _⟩)
  have tIY (t : ℝ) (ht : t ∈ Icc a (a + T)) (y : ℝ) :
      p t y ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (p t y) (deriv (p t) y) ≠ 0 :=
    anG _ ⟨by linarith [ht.1], by linarith [ht.2]⟩ y
  have kZD (t : ℝ) (ht : t ∈ Icc a (a + T)) (y : ℝ) :
      p t y = e (ρ (p t y)) := nT _ ⟨by linarith [ht.1], by linarith [ht.2]⟩ y
  obtain ⟨fc3, b0x, tIZ, _hQX, _hQH⟩ :=
    ohV F he hU heU hρ hρe (by linarith only [hT] : a < a + T)
      hTb hp tIY kZD
  have bVO (t : ℝ) (ht : t ∈ Ioo a (a + δ)) (x : ℝ) :
      jV (n := n) (fun s => c x s) t = adK F c t x := by
    have htδ : t - a ∈ Ioo 0 δ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htT : t - a ∈ Ioo 0 T := ⟨htδ.1, htδ.2.trans hδT⟩
    have htQ : t ∈ Ioo a (a + T) := ⟨ht.1, by linarith [ht.2]⟩
    have tI0 : t - a ∈ Icc 0 δ := ⟨htδ.1.le, htδ.2.le⟩
    have kZE : t - a ∈ Icc 0 T := ⟨htT.1.le, htT.2.le⟩
    have kZF : t ∈ Icc a (a + T) := ⟨htQ.1.le, htQ.2.le⟩
    have htc : t ∈ Icc a (a + δ) := ⟨ht.1.le, ht.2.le⟩
    have aar : a + (t - a) = t := by ring
    have ohW (y : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 n)
        (fun z : ℝ × ℝ => Q z.1 z.2) (y, t) :=
      (fc3.contMDiffAt (prod_mem_nhds (univ_mem) (Icc_mem_nhds htQ.1 htQ.2))).mdifferentiableAt
        (by simp)
    have cPx (y : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) (fun s => Q y s) t :=
      (ohW y).comp t (((show ContDiff ℝ ∞ (fun s : ℝ => (y, s)) from
        contDiff_const.prodMk contDiff_id).contMDiff t).mdifferentiableAt (by simp))
    have ohX : (fun y => e (Q y t)) = q (t - a) :=
      funext fun y => (nT _ kZE y).symm
    have kZG (y : ℝ) : (fun s => e (Q y s)) =ᶠ[𝓝 t] (fun s => q (s - a) y) := by
      filter_upwards [isOpen_Ioo.mem_nhds htQ] with s hs
      exact (nT _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ y).symm
    have tI1 (y : ℝ) : deriv (fun s => e (Q y s)) t =
        awC F ρ t (e (Q y t)) (deriv (fun z => e (Q z t)) y) •
            deriv (deriv (fun z => e (Q z t))) y +
          aHn F e ρ t (e (Q y t)) (deriv (fun z => e (Q z t)) y) := by
      rw [(kZG y).deriv_eq, ohX, congrFun ohX y]
      simpa only [Function.comp_def, id_eq, one_smul, aar] using
        ((htime _ htT y).scomp t ((hasDerivAt_id t).sub_const a)).deriv
    have hgauge := tI2 F he hU heU hρ hρe Q
      ((b0x t kZF).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
      (cPx (label x t)) (tI1 (label x t))
    have agN := ohY F hU hρ t
      ((d5q _ kZE).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
      (anG _ kZE) (label x t)
    change deriv (fun z => awC F ρ t
      (q (t - a) z) (deriv (q (t - a)) z)) (label x t) / 2 =
        -(deriv (oc F Q t) (label x t) / oc F Q t (label x t) ^ 3)
      at agN
    have azn : HasDerivAt (label x)
        (-(deriv (oc F Q t) (label x t) / oc F Q t (label x t) ^ 3)) t := by
      have hd : HasDerivAt (label x)
          (deriv (fun z => awC F ρ t
            (q (t - a) z) (deriv (q (t - a)) z)) (label x t) / 2) t := by
        simpa only [Function.comp_def, id_eq, mul_one, aar] using
          ((fHO _ tI0 (σ x)).hasDerivAt
            (Icc_mem_nhds htδ.1 htδ.2)).comp t ((hasDerivAt_id t).sub_const a)
      rw [agN] at hd
      exact hd
    have tI3 : MDifferentiableAt ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 n)
        (fun z : ℝ × ℝ => Q z.1 z.2) (label x t, t) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact ohW (label x t)
    exact tFk F Q label tI3
      ((b0x t kZF).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
      (tIZ t kZF) ((ohT t htc).differentiable (by simp))
      (ohU t htc) hgauge azn
  have jqk := cPV.mono (Set.prod_mono Subset.rfl interior_subset)
  refine ⟨⟨?_, jqk⟩, ?_, cPV⟩
  · refine ⟨?_, ?_, ?_, jqk.of_le (by simp), tIX,
      cPV.continuousOn, hcX, hcH, ?_⟩
    · exact fun _ ht => ⟨ht.1, ht.2.trans hδb⟩
    · intro t ht x
      change ρ (q (t - a) (ψ (t - a) (σ (x + c9)))) =
        ρ (q (t - a) (ψ (t - a) (σ x)))
      rw [fHP, tIT _ (hshift ht), hper _ (hinc (hshift ht))]
    · exact fun t ht => (jqj t ht).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
    · simpa only [interior_Icc] using bVO
  · intro x
    change ρ (q (a - a) (ψ (a - a) (σ x))) = _
    rw [sub_self, aV4]
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.u9
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [T2Space M] {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem tEm
    (F : bY n M (Icc a b)) (hab : a < b)
    (hcompact : IsCompact (univ : Set M)) {e : M → W}
    (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {K R J m0 V0 : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) (hJ : 0 ≤ J)
    (af6 : awg F K K K) (hm0 : 0 < m0) (hmV : m0 ≤ V0) :
    ∃ A B C : ℝ, (0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C) ∧
      ∀ (c : ℝ → ℝ → M) (_hc : aeE F c) (v0 : ℝ), v0 ∈ Icc m0 V0 →
      (∀ x, oc F c a x = v0) →
      (∀ t ∈ Ioo a b, ∀ x, abB F c t x ≤ R) →
      (∀ t ∈ Ioo a b, ∀ x,
        (F.metric t).cV (c x t) (abb F c 1 t x) ≤
          J / Real.sqrt (t - a)) →
      let H : ℝ → ℝ → W := fun t x =>
        mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (adK F c t x)
      let η : ℝ → ℝ → ℝ := fun t x => (oc F c t x ^ 2)⁻¹ - (v0 ^ 2)⁻¹
      let G : ℝ → ℝ → W := fun t x =>
        (deriv (fun r => H r x) t - (oc F c t x ^ 2)⁻¹ • iteratedDeriv 2 (H t) x) -
          deriv (η t) x • deriv (H t) x
      ∀ t ∈ Ioo a b, ∀ x,
        HasDerivAt (fun y => η t y • deriv (H t) y)
          (deriv (η t) x • deriv (H t) x + η t x • iteratedDeriv 2 (H t) x) x ∧
        deriv (fun r => H r x) t - (v0 ^ 2)⁻¹ • iteratedDeriv 2 (H t) x =
          (deriv (η t) x • deriv (H t) x + η t x • iteratedDeriv 2 (H t) x) + G t x ∧
        ‖η t x • deriv (H t) x‖ ≤ A * Real.sqrt (t - a) ∧
        ‖G t x‖ ≤ B + C / Real.sqrt (t - a) := by
  obtain ⟨E1, E2, E3, ⟨hE1, hE2, hE3⟩, hE⟩ :=
    epv F hcompact he
  let δ := b - a
  let S := Real.sqrt δ
  let κ := Real.sqrt R
  let D0 := K + R
  let m := m0 * Real.exp (-D0 * δ)
  let V := V0 * Real.exp (D0 * δ)
  let α := K + 2 * K * κ
  let β := 4 * κ * J
  let D := V ^ 2 * (α * S + β)
  let Z := E1 * J + E2 * κ * S
  let P := V * Z
  let N := 2 * V * D0 / m ^ 3
  let N1 := 2 * D / m ^ 3
  let R0 := E1 * (2 * κ ^ 3 + 5 * K * κ + 4 * K) + E3 * κ + D * Z / m ^ 2
  let R1 := 2 * J * (E1 * κ + E2)
  have hδ : 0 < δ := sub_pos.mpr hab
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hκ : 0 ≤ κ := Real.sqrt_nonneg _
  have hD0 : 0 ≤ D0 := add_nonneg hK hR
  have hm : 0 < m := mul_pos hm0 (Real.exp_pos _)
  have hV : 0 < V := mul_pos (hm0.trans_le hmV) (Real.exp_pos _)
  have hα : 0 ≤ α := by dsimp only [α]; positivity
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hP : 0 ≤ P := mul_nonneg hV.le hZ
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hN1 : 0 ≤ N1 := by dsimp only [N1]; positivity
  have hR0 : 0 ≤ R0 := by dsimp only [R0]; positivity
  have hR1 : 0 ≤ R1 := by dsimp only [R1]; positivity
  refine ⟨N * P, R0 + N1 * P, R1, ⟨mul_nonneg hN hP,
    add_nonneg hR0 (mul_nonneg hN1 hP), hR1⟩, ?_⟩
  intro c hc v0 hv0 awR bdD cr2
  dsimp only
  let H : ℝ → ℝ → W := fun r y =>
    mfderiv (𝓡 n) 𝓘(ℝ, W) e (c y r) (adK F c r y)
  let η : ℝ → ℝ → ℝ := fun r y => (oc F c r y ^ 2)⁻¹ - (v0 ^ 2)⁻¹
  let m' := v0 * Real.exp (-D0 * δ)
  let V' := v0 * Real.exp (D0 * δ)
  have epG : 0 < v0 := hm0.trans_le hv0.1
  have hm' : 0 < m' := mul_pos epG (Real.exp_pos _)
  have hV' : 0 < V' := mul_pos epG (Real.exp_pos _)
  have hmm' : m ≤ m' := mul_le_mul_of_nonneg_right hv0.1 (Real.exp_pos _).le
  have hV'V : V' ≤ V := mul_le_mul_of_nonneg_right hv0.2 (Real.exp_pos _).le
  intro t ht x
  let τ := t - a
  let σ := Real.sqrt τ
  let v := oc F c t x
  let k := ah2 F c t x
  let u := (F.metric t).cV (c x t) (abb F c 1 t x)
  have bdF := Ioo_subset_Icc_self ht
  have hτ : 0 < τ := sub_pos.mpr ht.1
  have hτδ : τ ≤ δ := sub_le_sub_right ht.2.le a
  have hσ : 0 < σ := Real.sqrt_pos.mpr hτ
  have hσS : σ ≤ S := Real.sqrt_le_sqrt hτδ
  have jkn : σ ^ 2 = τ := Real.sq_sqrt hτ.le
  have tFH : τ ≤ S * σ := by
    nlinarith only [mul_le_mul_of_nonneg_right hσS hσ.le, jkn]
  have hv : 0 < v := aDl F c hc bdF x
  have hk0 : 0 ≤ k := bIe F c t x
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hk : k ≤ κ := by
    nlinarith only [bLo F c t x, bdD t ht x, Real.sq_sqrt hR, hκ]
  have hu : u ≤ J / σ := cr2 t ht x
  have oM := dy5 F c hc af6 x (fun r hr => bdD r hr x)
    ⟨le_rfl, hab.le⟩ bdF ht.1.le
  rw [awR] at oM
  change v0 * Real.exp (-D0 * τ) ≤ v ∧ v ≤ v0 * Real.exp (D0 * τ) at oM
  have hDτ : D0 * τ ≤ D0 * δ := mul_le_mul_of_nonneg_left hτδ hD0
  have hvm : m ≤ v := calc
    m ≤ m' := hmm'
    _ ≤ v0 * Real.exp (-D0 * τ) := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith only [hDτ])) epG.le
    _ ≤ v := oM.1
  have hvV : v ≤ V := calc
    v ≤ v0 * Real.exp (D0 * τ) := oM.2
    _ ≤ V' := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hDτ) epG.le
    _ ≤ V := hV'V
  have hQ : α * τ + β * σ ≤ (α * S + β) * σ := by
    nlinarith only [mul_le_mul_of_nonneg_left tFH hα]
  have hvx : |deriv (oc F c t) x| ≤ D * σ := by
    have hb := gq9 F c hc hK hR hJ epG
      af6 awR bdD cr2 bdF x
    change |deriv (oc F c t) x| ≤ V' ^ 2 * (α * τ + β * σ) at hb
    calc
      _ ≤ V' ^ 2 * (α * τ + β * σ) := hb
      _ ≤ V ^ 2 * ((α * S + β) * σ) := mul_le_mul
        (pow_le_pow_left₀ hV'.le hV'V 2) hQ (by positivity) (sq_nonneg _)
      _ = D * σ := by dsimp only [D]; ring
  have hη : |η t x| ≤ N * τ := by
    have hb := (tEy F c hc hK hR hJ epG
      af6 awR bdD cr2 bdF x).2.1
    change |η t x| ≤ (2 * V' * D0 / m' ^ 3) * τ at hb
    apply hb.trans
    apply mul_le_mul_of_nonneg_right _ hτ.le
    calc
      2 * V' * D0 / m' ^ 3 ≤ 2 * V * D0 / m' ^ 3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hV'V (by norm_num)) hD0) (by positivity)
      _ ≤ N := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hm.le hmm' 3)
  have hl3 := ofG F c hc v0 bdF x
  change HasDerivAt (η t) (-2 * deriv (oc F c t) x / v ^ 3) x at hl3
  have hηx : |deriv (η t) x| ≤ N1 * σ := by
    rw [hl3.deriv, abs_div, abs_mul, abs_pow, abs_of_pos hv]
    norm_num only [abs_neg]
    calc
      2 * |deriv (oc F c t) x| / v ^ 3 ≤ 2 * (D * σ) / v ^ 3 := by
        gcongr
      _ ≤ 2 * (D * σ) / m ^ 3 := div_le_div_of_nonneg_left
        (by positivity) (by positivity) (pow_le_pow_left₀ hm.le hvm 3)
      _ = N1 * σ := by dsimp only [N1]; ring
  have hb := kXV F c hc he hK hK hK af6
    ht x hE1 hE2 hE3
    (fun Y => (hE t bdF (c x t) Y 0 0).1)
    (fun Y Z => (hE t bdF (c x t) Y Z 0).2.1)
    (fun Y Z U => (hE t bdF (c x t) Y Z U).2.2)
  change ‖deriv (H t) x‖ ≤ v * (E1 * u + E2 * k) ∧
    ‖deriv (fun r => H r x) t - (v ^ 2)⁻¹ • iteratedDeriv 2 (H t) x‖ ≤
      E1 * (2 * k ^ 3 + (K + 4 * K) * k + 4 * K + 2 * k * u) +
        (|deriv (oc F c t) x| / v ^ 2) * (E1 * u + E2 * k) +
        2 * E2 * u + E3 * k at hb
  have hku : E1 * u + E2 * k ≤ Z / σ := calc
    _ ≤ E1 * (J / σ) + E2 * κ := add_le_add
      (mul_le_mul_of_nonneg_left hu hE1) (mul_le_mul_of_nonneg_left hk hE2)
    _ = (E1 * J + E2 * κ * σ) / σ := by field_simp
    _ ≤ Z / σ := div_le_div_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hσS (mul_nonneg hE2 hκ))) hσ.le
  have hhx : ‖deriv (H t) x‖ ≤ P / σ := calc
    _ ≤ v * (E1 * u + E2 * k) := hb.1
    _ ≤ v * (Z / σ) := mul_le_mul_of_nonneg_left hku hv.le
    _ ≤ V * (Z / σ) := mul_le_mul_of_nonneg_right hvV (by positivity)
    _ = P / σ := by dsimp only [P]; ring
  have bFa : (|deriv (oc F c t) x| / v ^ 2) * (E1 * u + E2 * k) ≤
      D * Z / m ^ 2 := by
    have hfrac : |deriv (oc F c t) x| / v ^ 2 ≤ D * σ / m ^ 2 :=
      (div_le_div_of_nonneg_right hvx (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hm.le hvm 2))
    calc
      _ ≤ (D * σ / m ^ 2) * (Z / σ) := mul_le_mul hfrac hku (by positivity) (by positivity)
      _ = D * Z / m ^ 2 := by field_simp
  have hrest : E1 * (2 * k ^ 3 + (K + 4 * K) * k + 4 * K + 2 * k * u) +
      2 * E2 * u + E3 * k ≤
      E1 * (2 * κ ^ 3 + 5 * K * κ + 4 * K) + E3 * κ + R1 / σ := by
    calc
      _ ≤ E1 * (2 * κ ^ 3 + (K + 4 * K) * κ + 4 * K + 2 * κ * (J / σ)) +
          2 * E2 * (J / σ) + E3 * κ := by gcongr
      _ = _ := by dsimp only [R1]; ring
  have awd : ‖deriv (fun r => H r x) t - (v ^ 2)⁻¹ • iteratedDeriv 2 (H t) x‖ ≤
      R0 + R1 / σ := by
    dsimp only [R0]
    linarith only [hb.2, hrest, bFa]
  have cQ : ‖η t x • deriv (H t) x‖ ≤ N * P * σ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (N * τ) * (P / σ) := mul_le_mul hη hhx (norm_nonneg _) (by positivity)
      _ = N * P * σ := by rw [← jkn]; field_simp
  have mD : ‖deriv (η t) x • deriv (H t) x‖ ≤ N1 * P := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (N1 * σ) * (P / σ) := mul_le_mul hηx hhx (norm_nonneg _) (by positivity)
      _ = N1 * P := by field_simp
  have oD : ContDiff ℝ ∞ (H t) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    have aox := (hWk F c hab hc he).2.2
    exact (aox.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      ⟨mem_univ y, ht⟩)).comp y (contDiffAt_id.prodMk contDiffAt_const)
  have hxx : HasDerivAt (deriv (H t)) (iteratedDeriv 2 (H t) x) x := by
    have hd := ((contDiff_infty_iff_deriv.mp oD).2.differentiable (by simp) x).hasDerivAt
    simpa only [show (2 : ℕ) = 1 + 1 from rfl,
      iteratedDeriv_succ, iteratedDeriv_zero] using! hd
  refine ⟨?_, ?_, cQ, ?_⟩
  · simpa only [add_comm] using hl3.differentiableAt.hasDerivAt.fun_smul hxx
  · change deriv (fun r => H r x) t - (v0 ^ 2)⁻¹ • iteratedDeriv 2 (H t) x =
      (deriv (η t) x • deriv (H t) x + η t x • iteratedDeriv 2 (H t) x) +
        ((deriv (fun r => H r x) t - (v ^ 2)⁻¹ • iteratedDeriv 2 (H t) x) -
          deriv (η t) x • deriv (H t) x)
    dsimp only [η, v]
    rw [sub_smul]
    abel
  · exact (norm_sub_le _ _).trans ((add_le_add awd mD).trans_eq (by ring))
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory AddCircle
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem gq4 (F : bY n M (Icc a b))
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    {t : ℝ} (ht : t ∈ Icc a b) :
    let Ω : Set (W × W) := {z | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0}
    let α := fun z : W × W => awC F ρ t z.1 z.2
    let β := fun z : W × W => aHn F e ρ t z.1 z.2
    let lam : W × W → W →L[ℝ] ℝ := fun z => (1 / 2 : ℝ) •
      (fderiv ℝ α z).comp (ContinuousLinearMap.inr ℝ W W)
    let η := fun z : W × W => fderiv ℝ α z (z.2, 0) / 2
    let C : W × W → W →L[ℝ] W :=
      fun z => α z • ContinuousLinearMap.id ℝ W + (lam z).smulRight z.2
    let d : W × W → W := fun z => β z + η z • z.2
    ContinuousOn lam Ω ∧ ContinuousOn η Ω ∧ ContinuousOn C Ω ∧ ContinuousOn d Ω ∧
      ∀ (f : ℝ → W), ContDiff ℝ 2 f →
        (∀ y, (f y, deriv f y) ∈ Ω) → (∀ y, f y = e (ρ (f y))) →
        ∀ x : ℝ,
          deriv (fun y => α (f y, deriv f y)) x / 2 =
            lam (f x, deriv f x) (deriv (deriv f) x) + η (f x, deriv f x) ∧
          mfderiv (𝓡 n) 𝓘(ℝ, W) e (ρ (f x))
              (adK F (fun y (_ : ℝ) => ρ (f y)) t x) =
            C (f x, deriv f x) (deriv (deriv f) x) + d (f x, deriv f x) := by
  dsimp only
  let Ω : Set (W × W) := {z | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0}
  let α := fun z : W × W => awC F ρ t z.1 z.2
  let β := fun z : W × W => aHn F e ρ t z.1 z.2
  let lam : W × W → W →L[ℝ] ℝ := fun z => (1 / 2 : ℝ) •
    (fderiv ℝ α z).comp (ContinuousLinearMap.inr ℝ W W)
  let η := fun z : W × W => fderiv ℝ α z (z.2, 0) / 2
  let C : W × W → W →L[ℝ] W :=
    fun z => α z • ContinuousLinearMap.id ℝ W + (lam z).smulRight z.2
  let d : W × W → W := fun z => β z + η z • z.2
  have hΩ : IsOpen Ω := fcN F hU hρ
  obtain ⟨hα0, hβ0, _⟩ := d5k F he hU hρ
  have u7 : ContDiff ℝ ∞ (fun z : W × W => ((t, z.1), z.2)) := by fun_prop
  have tEK := hα0.comp (s := Ω) u7.contDiffOn (fun _ hz => ⟨ht, hz⟩)
  have hα : ContDiffOn ℝ ∞ α Ω := tEK
  have tEL := hβ0.comp (s := Ω) u7.contDiffOn (fun _ hz => ⟨ht, hz⟩)
  have hβ : ContDiffOn ℝ ∞ β Ω := tEL
  have hD : ContinuousOn (fderiv ℝ α) Ω := hα.continuousOn_fderiv_of_isOpen hΩ (by simp)
  have kF : ContinuousOn (fun _ : W × W => (1 / 2 : ℝ)) Ω := continuousOn_const
  have hinr : ContinuousOn (fun _ : W × W => ContinuousLinearMap.inr ℝ W W) Ω :=
    continuousOn_const
  have cPU : ContinuousOn lam Ω := kF.smul (hD.clm_comp hinr)
  have hη : ContinuousOn η Ω :=
    (hD.clm_apply (continuousOn_snd.prodMk continuousOn_const)).div_const 2
  have hC : ContinuousOn C Ω :=
    (hα.continuousOn.smul continuousOn_const).add
      (((ContinuousLinearMap.smulRightL ℝ W W).continuous.comp_continuousOn cPU).clm_apply
        continuousOn_snd)
  have hd : ContinuousOn d Ω := hβ.continuousOn.add (hη.smul continuousOn_snd)
  refine ⟨cPU, hη, hC, hd, ?_⟩
  intro f hf anG nT x
  have hf1 : ContDiff ℝ 1 (deriv f) := hf.deriv' (n := 1)
  have hpair := ((hf.differentiable (by norm_num) x).hasDerivAt).prodMk
    (hf1.differentiable (by norm_num) x).hasDerivAt
  have hchain := ((hα.contDiffAt (hΩ.mem_nhds (anG x))).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt x hpair
  have hder : deriv (fun y => α (f y, deriv f y)) x =
      fderiv ℝ α (f x, deriv f x) (deriv f x, deriv (deriv f) x) := by
    simpa only [Function.comp_def] using hchain.deriv
  have hsplit : fderiv ℝ α (f x, deriv f x) (deriv f x, deriv (deriv f) x) =
      fderiv ℝ α (f x, deriv f x) (deriv f x, 0) +
        fderiv ℝ α (f x, deriv f x) (0, deriv (deriv f) x) := by
    rw [← map_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  have agN : deriv (fun y => α (f y, deriv f y)) x / 2 =
      lam (f x, deriv f x) (deriv (deriv f) x) + η (f x, deriv f x) := by
    rw [hder, hsplit]
    dsimp only [lam, η]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, smul_eq_mul]
    ring
  refine ⟨agN, ?_⟩
  have kq := kXZ F he hU heU hρ hρe t hf anG nT x
  change (mfderiv (𝓡 n) 𝓘(ℝ, W) e (ρ (f x))
      (adK F (fun y (_ : ℝ) => ρ (f y)) t x) : W) =
    α (f x, deriv f x) • deriv (deriv f) x + β (f x, deriv f x) +
      (deriv (fun y => α (f y, deriv f y)) x / 2) • deriv f x at kq
  change (mfderiv (𝓡 n) 𝓘(ℝ, W) e (ρ (f x))
      (adK F (fun y (_ : ℝ) => ρ (f y)) t x) : W) =
    C (f x, deriv f x) (deriv (deriv f) x) + d (f x, deriv f x)
  rw [kq, agN]
  dsimp only [C, d]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, add_smul]
  abel
theorem tEM
    (F : bY n M (Icc a b))
    {e : M → W} (he : Qn (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : Qe 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    {t L : ℝ} (ht : t ∈ Icc a b) [Fact (0 < L)]
    (q p r : ℕ → C(Ql L, W)) (q0 p0 : C(Ql L, W))
    (cG7 : ∀ j (x : ℝ), Qo (fun y : ℝ => q j (y : Ql L))
      (p j (x : Ql L)) x)
    (grs : ∀ j (x : ℝ), Qo (fun y : ℝ => p j (y : Ql L))
      (r j (x : Ql L)) x)
    (anG : ∀ j z, q j z ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (q j z) (p j z) ≠ 0)
    (nT : ∀ j z, q j z = e (ρ (q j z)))
    (c8Z : ∀ z, q0 z ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (q0 z) (p0 z) ≠ 0)
    (hq : Tendsto q atTop (𝓝 q0)) (hp : Tendsto p atTop (𝓝 p0))
    (hr : CauchySeq (fun j => ContinuousMap.toLp 2 haarAddCircle ℝ (r j))) :
    ∃ (H : ℕ → C(Ql L, W)) (w : ℕ → C(Ql L, ℝ)),
      (∀ j (x : ℝ), H j (x : Ql L) =
        mfderiv (𝓡 n) 𝓘(ℝ, W) e (ρ (q j (x : Ql L)))
          (adK F (fun y (_ : ℝ) => ρ (q j (y : Ql L))) t x)) ∧
      (∀ j (x : ℝ), w j (x : Ql L) =
        deriv (fun y : ℝ => awC F ρ t
          (q j (y : Ql L)) (deriv (fun z : ℝ => q j (z : Ql L)) y)) x / 2) ∧
      CauchySeq (fun j => ContinuousMap.toLp 2 haarAddCircle ℝ (H j)) ∧
      CauchySeq (fun j => ContinuousMap.toLp 2 haarAddCircle ℝ (w j)) := by
  classical
  let Ω : Set (W × W) := {z | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0}
  let α := fun z : W × W => awC F ρ t z.1 z.2
  let β := fun z : W × W => aHn F e ρ t z.1 z.2
  let lam : W × W → W →L[ℝ] ℝ := fun z => (1 / 2 : ℝ) •
    (fderiv ℝ α z).comp (ContinuousLinearMap.inr ℝ W W)
  let η := fun z : W × W => fderiv ℝ α z (z.2, 0) / 2
  let C : W × W → W →L[ℝ] W :=
    fun z => α z • ContinuousLinearMap.id ℝ W + (lam z).smulRight z.2
  let d : W × W → W := fun z => β z + η z • z.2
  obtain ⟨cPU, hη, hC, hd, oA⟩ :=
    gq4 F he hU heU hρ hρe ht
  let LC : C(Ω, W →L[ℝ] W) := ⟨fun z => C z, continuousOn_iff_continuous_domRestrict.mp hC⟩
  let Ld : C(Ω, W) := ⟨fun z => d z, continuousOn_iff_continuous_domRestrict.mp hd⟩
  let fHU : C(Ω, W →L[ℝ] ℝ) := ⟨fun z => lam z, continuousOn_iff_continuous_domRestrict.mp cPU⟩
  let Lη : C(Ω, ℝ) := ⟨fun z => η z, continuousOn_iff_continuous_domRestrict.mp hη⟩
  let J (j : ℕ) : C(Ql L, Ω) :=
    ⟨fun z => ⟨(q j z, p j z), anG j z⟩,
      ((q j).continuous.prodMk (p j).continuous).subtype_mk _⟩
  let J0 : C(Ql L, Ω) :=
    ⟨fun z => ⟨(q0 z, p0 z), c8Z z⟩,
      (q0.continuous.prodMk p0.continuous).subtype_mk _⟩
  let inc : C(Ω, W × W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hJ : Tendsto J atTop (𝓝 J0) := by
    apply (inc.isEmbedding_postcomp Topology.IsEmbedding.subtypeVal).tendsto_nhds_iff.mpr
    change Tendsto (fun j => (q j).prodMk (p j)) atTop (𝓝 (q0.prodMk p0))
    apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    have hprod := (ContinuousMap.tendsto_iff_tendstoUniformly.mp hq).prodMk
      (ContinuousMap.tendsto_iff_tendstoUniformly.mp hp)
    exact fun u hu => (hprod u hu).diag_of_prod
  have hLC := (LC.continuous_postcomp.tendsto J0).comp hJ
  have hLd := (Ld.continuous_postcomp.tendsto J0).comp hJ
  have tEN := (fHU.continuous_postcomp.tendsto J0).comp hJ
  have hLη := (Lη.continuous_postcomp.tendsto J0).comp hJ
  let H (j : ℕ) : C(Ql L, W) :=
    ⟨fun z => LC (J j z) (r j z) + Ld (J j z),
      (((LC.comp (J j)).continuous).clm_apply (r j).continuous).add
        (Ld.comp (J j)).continuous⟩
  let w (j : ℕ) : C(Ql L, ℝ) :=
    ⟨fun z => fHU (J j z) (r j z) + Lη (J j z),
      (((fHU.comp (J j)).continuous).clm_apply (r j).continuous).add
        (Lη.comp (J j)).continuous⟩
  have epx (j : ℕ) : deriv (fun y : ℝ => q j (y : Ql L)) =
      fun y : ℝ => p j (y : Ql L) := funext fun x => (cG7 j x).deriv
  have fHW (j : ℕ) : deriv (fun y : ℝ => p j (y : Ql L)) =
      fun y : ℝ => r j (y : Ql L) := funext fun x => (grs j x).deriv
  have hc2 (j : ℕ) : Qj ℝ 2 (fun y : ℝ => q j (y : Ql L)) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x => (cG7 j x).differentiableAt, by simp, ?_⟩
    rw [epx j, contDiff_one_iff_deriv]
    refine ⟨fun x => (grs j x).differentiableAt, ?_⟩
    rw [fHW j]
    exact (r j).continuous.comp (AddCircle.continuous_mk' L)
  have ad5 (j : ℕ) (x : ℝ) := oA
    (fun y : ℝ => q j (y : Ql L)) (hc2 j)
    (by
      intro y
      change q j (y : AddCircle L) ∈ U ∧
        mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (q j (y : Ql L))
          (deriv (fun z : ℝ => q j (z : Ql L)) y) ≠ 0
      rw [epx j]
      exact anG j (y : Ql L))
    (fun y => nT j (y : Ql L)) x
  refine ⟨H, w, ?_, ?_, ?_, ?_⟩
  · intro j x
    change C (q j (x : AddCircle L), p j (x : AddCircle L))
      (r j (x : Ql L)) + d (q j (x : Ql L), p j (x : Ql L)) = _
    simpa only [epx j, fHW j] using! (ad5 j x).2.symm
  · intro j x
    change lam (q j (x : AddCircle L), p j (x : AddCircle L))
      (r j (x : Ql L)) + η (q j (x : Ql L), p j (x : Ql L)) = _
    simpa only [epx j, fHW j] using (ad5 j x).1.symm
  all_goals
    obtain ⟨R0, hR0⟩ := cauchySeq_tendsto_of_complete hr
  · obtain ⟨MW, _hMWnorm, hMW⟩ := jpw
      (haarAddCircle : Measure (Ql L))
      (ContinuousLinearMap.id ℝ (W →L[ℝ] W))
    have hprod : Qc (fun z : C(Ql L, W →L[ℝ] W) × Lp W 2 haarAddCircle =>
        MW z.1 z.2) := (MW.continuous.comp continuous_fst).clm_apply continuous_snd
    have hlim := ((hprod.tendsto (LC.comp J0, R0)).comp (hLC.prodMk_nhds hR0)).add
      (((ContinuousMap.toLp 2 haarAddCircle ℝ).continuous.tendsto (Ld.comp J0)).comp hLd)
    have heq (j : ℕ) : MW (LC.comp (J j)) (ContinuousMap.toLp 2 haarAddCircle ℝ (r j)) +
        ContinuousMap.toLp 2 haarAddCircle ℝ (Ld.comp (J j)) =
          ContinuousMap.toLp 2 haarAddCircle ℝ (H j) := by
      apply Lp.ext
      filter_upwards [hMW (LC.comp (J j)) (ContinuousMap.toLp 2 haarAddCircle ℝ (r j)),
        ContinuousMap.coeFn_toLp (p := 2) haarAddCircle (𝕜 := ℝ) (r j),
        ContinuousMap.coeFn_toLp (p := 2) haarAddCircle (𝕜 := ℝ) (Ld.comp (J j)),
        ContinuousMap.coeFn_toLp (p := 2) haarAddCircle (𝕜 := ℝ) (H j),
        Lp.coeFn_add (MW (LC.comp (J j)) (ContinuousMap.toLp 2 haarAddCircle ℝ (r j)))
          (ContinuousMap.toLp 2 haarAddCircle ℝ (Ld.comp (J j)))]
          with z hM hrz hdz hHz hout
      rw [hout, Pi.add_apply, hM, hrz, hdz, hHz]
      rfl
    simpa only [Function.comp_def, heq] using hlim.cauchySeq
  · obtain ⟨MR, _hMRnorm, hMR⟩ := jpw
      (haarAddCircle : Measure (Ql L))
      (ContinuousLinearMap.id ℝ (W →L[ℝ] ℝ))
    have hprod : Qc (fun z : C(Ql L, W →L[ℝ] ℝ) × Lp W 2 haarAddCircle =>
        MR z.1 z.2) := (MR.continuous.comp continuous_fst).clm_apply continuous_snd
    have hlim := ((hprod.tendsto (fHU.comp J0, R0)).comp (tEN.prodMk_nhds hR0)).add
      (((ContinuousMap.toLp 2 haarAddCircle ℝ).continuous.tendsto (Lη.comp J0)).comp hLη)
    have heq (j : ℕ) : MR (fHU.comp (J j)) (ContinuousMap.toLp 2 haarAddCircle ℝ (r j)) +
        ContinuousMap.toLp 2 haarAddCircle ℝ (Lη.comp (J j)) =
          ContinuousMap.toLp 2 haarAddCircle ℝ (w j) := by
      apply Lp.ext
      filter_upwards [hMR (fHU.comp (J j)) (ContinuousMap.toLp 2 haarAddCircle ℝ (r j)),
        ContinuousMap.coeFn_toLp (p := 2) haarAddCircle (𝕜 := ℝ) (r j),
        ContinuousMap.coeFn_toLp (p := 2) haarAddCircle (𝕜 := ℝ) (Lη.comp (J j)),
        ContinuousMap.coeFn_toLp (p := 2) haarAddCircle (𝕜 := ℝ) (w j),
        Lp.coeFn_add (MR (fHU.comp (J j)) (ContinuousMap.toLp 2 haarAddCircle ℝ (r j)))
          (ContinuousMap.toLp 2 haarAddCircle ℝ (Lη.comp (J j)))]
          with z hM hrz hdz hwz hout
      rw [hout, Pi.add_apply, hM, hrz, hdz, hwz]
      rfl
    simpa only [Function.comp_def, heq] using hlim.cauchySeq
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b T : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem tM5 (P : oY.ac5 F circumference)
    (hlocal : b46 P.flow) (c : ℝ → ℝ → P.charts.Point)
    (hc : akG P.flow c (Icc a T))
    {epsilon t : ℝ} (hepsilon : 0 < epsilon) (ht : t ∈ Ioo a T)
    (hu : ∀ x, aoD P c t x ≠ 0) :
    Qj ℝ 2 (bml P c epsilon t) := by
  let := P.charts.chartedSpace
  exact ((jq3 P.flow c hc hlocal ht).2.2 epsilon hepsilon).div
    (k0A P hlocal c hc ht) hu
theorem ojz (P : oY.ac5 F circumference)
    (hlocal : b46 P.flow) (c : ℝ → ℝ → P.charts.Point)
    (hc : akG P.flow c (Icc a T)) (hT : a < T)
    (epsilon : ℝ) {t : ℝ} (ht : t ∈ Icc a T) :
    Function.Periodic (bml P c epsilon t) c9 := by
  let := P.charts.chartedSpace
  intro x
  simp only [bml, tM7 P.flow c hc hlocal hT epsilon ht x,
    jq2 P c hc ht x]
theorem ojA (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) {K0 K1 K2 : ℝ}
    (hE : dlE P.flow c T K0 K1 K2) (hS : kWj P c T K2)
    {epsilon t : ℝ} (hepsilon : 0 < epsilon) (ht : t ∈ Ioo a T) (x : ℝ)
    (hu : aoD P c t x ≠ 0) :
    Qi ℝ (fun s => bml P c epsilon s x) t :=
  (hE.kWh epsilon hepsilon t ht x).div
    (hS.evolution t ht x).differentiableAt hu
end PoincareMT.u9
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {N : Type*} [Qb N] [Qw N] [BorelSpace N]
  [T3Space N] [Qd (Qa ℝ (Fin 2)) N]
  [Qg (𝓡 2) ∞ N] [CompactSpace N] [Nonempty N]
theorem zex
    (g : RiemannianMetric 2 N) (h : ℕ → RiemannianMetric 2 N)
    (hunit : ∀ x, g.abj.aF x = 1)
    (j3N : ∀ x, (h 0).abj.aF x < 1)
    (aeW : ∀ k, (h 0).e6.real univ ≤ (h k).e6.real univ)
    (abE : Tendsto (fun k => (h k).e6.real univ) atTop
      (𝓝 (g.e6.real univ))) : False := by
  have hstrict := g.abj.zfm
    (h 0).abj hunit j3N
  have hle := le_of_tendsto_of_tendsto tendsto_const_nhds abE
    (Filter.Eventually.of_forall aeW)
  exact hstrict.not_ge hle
end PoincareMT.RiemannianMetric
end
end
