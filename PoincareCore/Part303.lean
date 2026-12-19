/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part295
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
open ahp
private theorem zNL (S : Set E3) (I : Set Real) :
    (⋃ z ∈ I, Saddle.slice {x | Saddle.toE3 x z ∈ S} z) = S ∩ {y | y 2 ∈ I} := by
  have jU (y : E3) : Saddle.toE3 (Saddle.toE2 y) (y 2) = y := by
    ext i
    fin_cases i <;> rfl
  ext y
  simp only [mem_iUnion, Saddle.slice, mem_ofPred_eq, mem_inter_iff]
  constructor
  · rintro ⟨z, hz, hy, heq⟩
    subst z
    exact ⟨jU y ▸ hy, hz⟩
  · rintro ⟨hy, hz⟩
    exact ⟨y 2, hz, jU y ▸ hy, rfl⟩
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
theorem qwY (data : ayn M P p e) :
    IsCompact data.toalJ.aqh := by
  unfold alJ.aqh alJ.B
  rw [zNL]
  apply ((isCompact_sphere (0 : E3) 1).image
    data.toalJ.aa7.contMDiff.continuous).image
      data.toalJ.flatten.contMDiff.continuous |>.inter_right
  exact isClosed_Icc.preimage (EuclideanSpace.proj 2).continuous
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
structure eYr
    {f : S2 → E3} {M : ama f} {g : S2 → E3}
    {P : amr (M.v : E3) (fun q => M.D (f q)) g}
    {p : S2} {e : OpenPartialHomeomorph E2 S2}
    (d : alJ M P p e) where
  width : Real
  cUn : Real
  j6h : Real
  eYw : Fin 2 → Real
  eYx : Fin 2 → Real
  iHJ : (Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2)
  support : Set E3
  j6i : Set E3
  anr : 0 < width
  zBk : 0 < cUn
  j5Z : cUn < width
  zBl : cUn < j6h
  zBm : d.r < j6h
  iHw : d.delta < cUn
  zBn : ∀ i, d.a i < d.b i
  source_eq : ∀ i,
    (d.strips i).source = Ioo (d.a i - width) (d.b i + width) ×ˢ Ioo (-width) width
  smooth : ∀ i,
    ContMDiffOn 𝓘(Real, Real × Real) (𝓡 2) ∞ (d.strips i) (d.strips i).source
  bru : ∀ i,
    ContMDiffOn (𝓡 2) 𝓘(Real, Real × Real) ∞ (d.strips i).symm (d.strips i).target
  height : ∀ i z, z ∈ (d.strips i).source →
    inner Real (M.v : E3) (g (d.strips i z)) = inner Real (M.v : E3) (g p) + z.2
  disjoint : Pairwise (fun i j => Disjoint (d.strips i).target (d.strips j).target)
  rE_in_core : (fun q => inner Real (M.v : E3) (g q)) ⁻¹'
    Icc (inner Real (M.v : E3) (g p) - cUn)
      (inner Real (M.v : E3) (g p) + cUn) ⊆ interior P.core
  rE_cover : (fun q => inner Real (M.v : E3) (g q)) ⁻¹'
    Icc (inner Real (M.v : E3) (g p) - cUn)
      (inner Real (M.v : E3) (g p) + cUn) ⊆ e '' aiU d.r ∪
    ⋃ i, d.strips i '' (Icc (d.a i) (d.b i) ×ˢ Icc (-cUn) cUn)
  qqV : ∀ i,
    d.a i < eYw i ∧ eYw i < eYx i ∧ eYx i < d.b i
  zBp : (⋃ i, d.strips i ''
    (Icc (eYw i) (eYx i) ×ˢ ({0} : Set Real))) =
    {q | inner Real (M.v : E3) (g q) = inner Real (M.v : E3) (g p)} \ e '' aiU d.r
  zBq : ∀ i, range (fun j : Fin 2 × Fin 2 => e (contact d.r j)) ∩
    (d.strips i '' (Icc (eYw i) (eYx i) ×ˢ ({0} : Set Real))) =
    {d.strips i (eYw i, 0), d.strips i (eYx i, 0)}
  zBr :
    (∀ i j : Fin 2 × Fin 2, e (contact d.r i) ∈ connectedComponentIn
      ({q | inner Real (M.v : E3) (g q) = inner Real (M.v : E3) (g p)} \
        e '' aiU d.r) (e (contact d.r j)) ↔ i.1 = j.1) ∨
    (∀ i j : Fin 2 × Fin 2, e (contact d.r i) ∈ connectedComponentIn
      ({q | inner Real (M.v : E3) (g q) = inner Real (M.v : E3) (g p)} \
        e '' aiU d.r) (e (contact d.r j)) ↔ i.2 = j.2)
  f3e : IsCompact support
  zBs : support ⊆
    {x | |inner Real (M.v : E3) x - inner Real (M.v : E3) (g p)| ≤ j6h}
  zBt : IsOpen j6i
  aCc_fixedNeighborhood : g p ∈ j6i
  zBv : EqOn d.D id j6i
  mra : ∀ x ∉ support, d.D x = x
  qqW : ∀ x,
    inner Real (M.v : E3) x = inner Real (M.v : E3) (g p) → d.D x = x
  flattening : ∀ i t, t ∈ Icc (-cUn) cUn → ∀ s ∈ Icc (d.a i) (d.b i),
    d.D (g (d.strips i (s, t))) = g (d.strips i (s, 0)) + t • (M.v : E3)
  qqX : ∀ k,
    d.strips k.1 (bng eYw eYx k, 0) =
      e (contact d.r (iHJ k))
  zBw : ∀ i, d.blB i 0 = eYw i ∧ d.blC i 0 = eYx i
  zBx : ∀ t ∈ Icc (-d.delta) d.delta,
    (∀ i, ContinuousAt (d.blB i) t ∧ ContinuousAt (d.blC i) t ∧
      d.a i < d.blB i t ∧ d.blB i t < d.blC i t ∧
      d.blC i t < d.b i ∧
      (Icc (d.blB i t) (d.blC i t) ×ˢ ({t} : Set Real) ⊆ (d.strips i).source) ∧
      d.strips i (d.blB i t, t) = e (bbf d.r t (iHJ (i, 0))) ∧
      d.strips i (d.blC i t, t) = e (bbf d.r t (iHJ (i, 1))) ∧
      (∀ s ∈ Icc (d.a i) (d.b i),
        d.strips i (s, t) ∉ e '' aiU d.r ↔
          s ∈ Icc (d.blB i t) (d.blC i t))) ∧
    ({q | inner Real (M.v : E3) (g q) = inner Real (M.v : E3) (g p) + t} \
      e '' aiU d.r) =
      ⋃ i, d.strips i '' (Icc (d.blB i t) (d.blC i t) ×ˢ ({t} : Set Real))
end Poincare.Manifold.kG.akl.Terminal
end
end
