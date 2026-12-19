/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part237
import PoincareCore.Part238
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
namespace Reverse
theorem iJt (g : E2 → E3) (hgi : Injective g) :
    g '' ball (0 : E2) 1 = (g '' closedBall 0 1) \ (g '' sphere 0 1) := by
  rw [← image_sdiff hgi]
  congr 1
  ext x
  simp only [mem_ball_zero_iff, mem_sdiff, mem_closedBall_zero_iff,
    mem_sphere_zero_iff_norm]
  exact lt_iff_le_and_ne
theorem mwP
    (g : E2 → E3) {v : E3} (γ : S1 → Hemisphere.Plane v) (b s : Real)
    {η : Real} (hη : 0 < η)
    (ad6 : ∀ q : S1, ∀ ρ : Real, |ρ - 1| < η →
      g (ρ • (q : E2)) = (b + s * brB ρ) • v + (γ q : E3)) :
    g '' sphere (0 : E2) 1 = range (fun q : S1 => b • v + (γ q : E3)) := by
  have hq (q : S1) : g q = b • v + (γ q : E3) := by
    simpa only [one_smul, zT0, mul_zero, add_zero] using
      ad6 q 1 (by simpa using hη)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, (hq ⟨x, hx⟩).symm⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q, q.property, hq q⟩
end Reverse
namespace aAp
variable {f : S2 → E3} {v : E3} {c R : Real} (S : aAp f v c R)
theorem zT7
    (g : E2 → E3) (hgi : Injective g)
    (lP : g '' closedBall (0 : E2) 1 = S.aKt '' closedBall 0 1)
    {η : Real} (hη : 0 < η)
    (ad6 : ∀ q : S1, ∀ ρ : Real, |ρ - 1| < η →
      g (ρ • (q : E2)) =
        (c - S.a + S.s * Reverse.brB ρ) • v + (S.γ q : E3)) :
    g '' ball (0 : E2) 1 = S.aKt '' ball (0 : E2) 1 := by
  rw [Reverse.iJt g hgi,
    Reverse.iJt S.aKt S.iH3, lP,
    S.zTW,
    Reverse.mwP g S.γ (c - S.a) S.s hη ad6]
theorem zT8
    (g : E2 → E3) (hgi : Injective g)
    (lP : g '' closedBall (0 : E2) 1 = S.aKs '' closedBall 0 1)
    {η : Real} (hη : 0 < η)
    (ad6 : ∀ q : S1, ∀ ρ : Real, |ρ - 1| < η →
      g (ρ • (q : E2)) =
        (c + S.a + (-S.s) * Reverse.brB ρ) • v + (S.γ q : E3)) :
    g '' ball (0 : E2) 1 = S.aKs '' ball (0 : E2) 1 := by
  rw [Reverse.iJt g hgi,
    Reverse.iJt S.aKs S.iH4, lP,
    S.zTX,
    Reverse.mwP g S.γ (c + S.a) (-S.s) hη ad6]
end aAp
end Poincare.Manifold.kG
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.adw
open Poincare.Geometry.Euclidean
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {v : E3} {g : S2 → E3} {B : Set Real}
def a0a (D : adw v g B) :
    adw v (arS D.avY ∘ g) (Neg.neg '' B) := {
  D.reflected with
  gN5 := by
    intro x hx
    change inner Real v (arS D.avY (D.parametrization x)) ∉ Neg.neg '' B
    rw [aWU]
    rintro ⟨b, hb, heq⟩
    exact D.gN5 x hx (neg_injective heq ▸ hb) }
@[simp] theorem afuM (D : adw v g B) :
    D.a0a.chart = D.chart := rfl
@[simp] theorem zDO (D : adw v g B) :
    D.a0a.center = -D.center := rfl
@[simp] theorem zDP (D : adw v g B) :
    D.a0a.scale = -D.scale := rfl
@[simp] theorem afuN (D : adw v g B) (x : E2) :
    D.a0a.parametrization x = arS D.avY (D.parametrization x) := rfl
theorem qrR (D : adw v g B) (q : S2) :
    (inner Real v ((arS D.avY ∘ g) q) - D.a0a.center) /
      D.a0a.scale = (inner Real v (g q) - D.center) / D.scale := by
  simp only [comp_apply, aWU, zDO,
    zDP]
  ring
theorem zDQ (D E : adw v g B)
    (lC : D.chart = E.chart) (hcenter : D.center = E.center)
    (jg : D.scale = E.scale) (adH : D.aBK = E.aBK)
    (u7 : D.parametrization = E.parametrization) : D = E := by
  cases D
  cases E
  rw [adw.mk.injEq]
  exact ⟨lC, hcenter, jg, adH, u7⟩
theorem fq7 (hv : ‖v‖ = 1) :
    Injective (show adw v g B →
      adw v (arS hv ∘ g) (Neg.neg '' B) from
      fun D => D.a0a) := by
  intro D E h
  apply zDQ D E
  · exact congrArg (fun A : adw v (arS hv ∘ g)
      (Neg.neg '' B) => A.chart) h
  · exact neg_injective (congrArg adw.center h)
  · exact neg_injective (congrArg adw.scale h)
  · exact congrArg (fun A : adw v (arS hv ∘ g)
      (Neg.neg '' B) => A.aBK) h
  · funext x
    apply (arS hv).injective
    exact congrArg (fun A => A.parametrization x) h
end Poincare.Manifold.kG.adw
end
end
