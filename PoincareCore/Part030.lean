/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part024
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
def horizontal (p : E3) : E2 := WithLp.toLp 2 ![p 0, p 1]
theorem j7k : ContDiff Real ∞ horizontal := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · change ContDiff Real ∞ (fun p : E3 => p 0)
    fun_prop
  · change ContDiff Real ∞ (fun p : E3 => p 1)
    fun_prop
@[simp] theorem afu7 (x y z : Real) :
    horizontal (vector x y z) = WithLp.toLp 2 ![x, y] := rfl
def zJ0 (b : E2 → Real) (hb : ContDiff Real ∞ b) :
    Diffeomorph 𝓘(Real, E2 × Real) (𝓡 3) (E2 × Real) E3 ∞ where
  toFun p := vector (p.1 0) (p.1 1) (p.2 + b p.1)
  invFun p := (horizontal p, p 2 - b (horizontal p))
  left_inv p := by
    have hq : horizontal (vector (p.1 0) (p.1 1) (p.2 + b p.1)) = p.1 := by
      ext i
      fin_cases i <;> rfl
    apply Prod.ext
    · exact hq
    · simp only [cKR, hq, add_sub_cancel_right]
  right_inv p := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · change p 2 - b (horizontal p) + b (horizontal p) = p 2
      ring
  contMDiff_toFun := by
    apply ContDiff.contMDiff
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · change ContDiff Real ∞ (fun p : E2 × Real => p.1 0)
      fun_prop
    · change ContDiff Real ∞ (fun p : E2 × Real => p.1 1)
      fun_prop
    · change ContDiff Real ∞ (fun p : E2 × Real => p.2 + b p.1)
      exact contDiff_snd.add (hb.comp contDiff_fst)
  contMDiff_invFun := (j7k.prodMk
    ((EuclideanSpace.proj (𝕜 := Real) (2 : Fin 3)).contDiff.sub
      (hb.comp j7k))).contMDiff
def mtR (q : E2) : Real := -Real.sqrt (1 - ‖q‖^2) - (q 0)^2
end Poincare.Manifold.kG.Saddle
end
end
