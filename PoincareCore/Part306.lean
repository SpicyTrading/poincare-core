/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part295
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private theorem zzE
    (F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞) (v : E3)
    (hF : ∀ y, F y 2 = inner Real v y) (k : S2 → E3) (z : Real) :
    (fun x => Saddle.toE3 x z) '' {x | Saddle.toE3 x z ∈ F '' range k} =
      (F ∘ k) '' {q | inner Real v (k q) = z} := by
  apply Subset.antisymm
  · rintro _ ⟨x, ⟨_, ⟨q, rfl⟩, heq⟩, rfl⟩
    refine ⟨q, ?_, heq⟩
    exact (hF (k q)).symm.trans (congrArg (fun y : E3 => y 2) heq)
  · rintro _ ⟨q, hq, rfl⟩
    have hh : F (k q) 2 = z := (hF (k q)).trans hq
    have heq : Saddle.toE3 (Saddle.toE2 (F (k q))) z = F (k q) := by
      ext i
      fin_cases i <;> simp [Saddle.toE2, Saddle.toE3, hh]
    refine ⟨Saddle.toE2 (F (k q)), ?_, heq⟩
    change Saddle.toE3 (Saddle.toE2 (F (k q))) z ∈ F '' range k
    rw [heq]
    exact mem_image_of_mem F (mem_range_self q)
private theorem qqa
    (F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞) (v : E3)
    (hF : ∀ y, F y 2 = inner Real v y) (k : S2 → E3)
    (hk : Topology.IsEmbedding k) (z : Real) :
    IsPreconnected {x | Saddle.toE3 x z ∈ F '' range k} ↔
      IsPreconnected {q | inner Real v (k q) = z} := by
  have hleft : Function.LeftInverse Saddle.toE2 (fun x => Saddle.toE3 x z) := by
    intro x
    ext i
    fin_cases i <;> rfl
  have adH : Topology.IsEmbedding (fun x => Saddle.toE3 x z) :=
    hleft.isEmbedding (by unfold Saddle.toE2; fun_prop)
      (by unfold Saddle.toE3; fun_prop)
  have heq := adH.isInducing.isPreconnected_image
    (s := {x | Saddle.toE3 x z ∈ F '' range k})
  rw [zzE F v hF k z] at heq
  exact heq.symm.trans (F.toHomeomorph.isEmbedding.comp hk).isInducing.isPreconnected_image
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
private theorem cDg (d : alJ M P p e) (y : E3) :
    d.flatten y 2 = inner Real (M.v : E3) y :=
  (d.bjF (d.D y)).trans (d.brz y)
theorem zzF
    (hg : g ∈ M.tree.leaves) (d : alJ M P p e) (z : Real) :
    IsPreconnected (d.A z) ↔
      IsPreconnected {q : S2 | inner Real (M.v : E3) (g q) = z} :=
  qqa d.flatten M.v (cDg d) g
    (M.tree.bhS hg).isEmbedding z
theorem zzG
    (d : alJ M P p e) (z : Real) :
    IsPreconnected (d.B z) ↔
      IsPreconnected {q : S2 | inner Real (M.v : E3) (d.aa7 q) = z} := by
  have hr : range (fun q : S2 => d.aa7 q) =
      d.aa7 '' sphere (0 : E3) 1 := (image_eq_range _ _).symm
  simpa only [hr, alJ.B] using qqa d.flatten M.v
    (cDg d) (fun q : S2 => d.aa7 q)
    (d.aa7.toHomeomorph.isEmbedding.comp Topology.IsEmbedding.subtypeVal) z
end Poincare.Manifold.kG.akl.Terminal
end
end
