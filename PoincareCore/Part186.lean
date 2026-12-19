/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part180
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
noncomputable section
open Set Metric TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
open Poincare.Geometry.Manifold.ahV
open Poincare.Geometry.Manifold
private abbrev E1 := EuclideanSpace Real (Fin 1)
private abbrev S1 := sphere (0 : EuclideanSpace Real (Fin 2)) 1
private abbrev S2 := sphere (0 : EuclideanSpace Real (Fin 3)) 1
private instance : Fact (Module.finrank Real (EuclideanSpace Real (Fin 2)) = 1 + 1) :=
  ⟨by simp⟩
theorem f3c
    {h : S2 → Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    (c : Real) (hc : ∀ p, h p = c → mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0)
    (p : S2) (hp : h p = c) :
    ∃ γ : S1 → S2, ContMDiff (𝓡 1) (𝓡 2) ∞ γ ∧ Function.Injective γ ∧
      (∀ x, Function.Injective (mfderiv (𝓡 1) (𝓡 2) γ x)) ∧
      range γ = connectedComponentIn (h ⁻¹' {c}) p := by
  let U : Opens S2 := ⟨{q | mfderiv (𝓡 2) 𝓘(Real, Real) h q ≠ 0},
    (Poincare.Geometry.Manifold.jec
      (hh.of_le (by simp))).isOpen_compl⟩
  have hreg : ∀ q ∈ U, mfderiv (𝓡 2) 𝓘(Real, Real) h q ≠ 0 := fun _ hq => hq
  have kL : h ⁻¹' {c} ⊆ (U : Set S2) := fun q hq => hc q hq
  let := ahu hh U hreg 1 c
  let := alx hh U hreg 1 c
  let pL : akZ h U c := ⟨⟨p, hc p hp⟩, hp⟩
  let C := Poincare.atD E1 pL
  obtain ⟨e⟩ := qtP hh U hreg c kL pL
  let j : S1 → akZ h U c := fun x => (e x : akZ h U c)
  have j69 : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ j := by
    intro x
    exact (e.isLocalDiffeomorph x).comp (𝓡 1) (akZ h U c)
      (Poincare.auM (𝓡 1) C (e x))
  have hj := j69.contMDiff
  let γ : S1 → S2 := aai h U c ∘ j
  have hγ : ContMDiff (𝓡 1) (𝓡 2) ∞ γ :=
    (aTb hh U hreg 1 c).comp hj
  have hinj : Function.Injective γ :=
    (bHy h U c).injective.comp
      (Subtype.val_injective.comp e.injective)
  have hder (x : S1) : Function.Injective (mfderiv (𝓡 1) (𝓡 2) γ x) := by
    rw [show γ = aai h U c ∘ j from rfl,
      mfderiv_comp x
        ((aTb hh U hreg 1 c (j x)).mdifferentiableAt (by simp))
        ((hj x).mdifferentiableAt (by simp))]
    exact (eGW hh U hreg 1 c (j x)).comp
      ((j69 x).mfderivToContinuousLinearEquiv (by simp)).injective
  refine ⟨γ, hγ, hinj, hder, ?_⟩
  change range γ = connectedComponentIn (h ⁻¹' {c}) (aai h U c pL)
  rw [← qtQ U c kL pL]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨j x, (e x).property, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx⟩ := e.surjective ⟨z, hz⟩
    exact ⟨x, congrArg (fun w : C => aai h U c w) hx⟩
end Poincare.Manifold.kG
end
end
