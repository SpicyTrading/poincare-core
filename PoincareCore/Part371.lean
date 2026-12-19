/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.UniformSpace.Cauchy
import PoincareCore.Part368
import PoincareCore.Part369
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => AddCircle
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ContDiffOn
local notation:max "Qe" => ContMDiffOn
local notation:max "Qf" => ChartedSpace
local notation:max "Qg" => ContDiff
local notation:max "Qh" => ContinuousOn
local notation:max "Qi" => IsManifold
local notation:max "Qj" => Continuous
local notation:max "Qk" => NormedAddCommGroup
local notation:max "Ql" => ContMDiff
local notation:max "Qm" => HasDerivAt
local notation:max "Qn" => IsCompact
local notation:max "Qo" => TangentSpace
local notation:max "Qp" => OpenPartialHomeomorph
local notation:max "Qq" => NormedSpace
local notation:max "Qr" => TangentBundle
local notation:max "Qs" => ConnectedSpace
local notation:max "Qt" => ContDiffAt
local notation:max "Qu" => HasFDerivAt
local notation:max "Qv" => MeasurableSpace
local notation:max "Qw" => HasCompactSupport
local notation:max "Qx" => DifferentiableAt
local notation:max "Qy" => ContMDiffAt
local notation:max "Qz" => AbsolutelyContinuousOnInterval
local notation:max "Ja" => IntervalIntegrable
local notation:max "Jb" => BorelSpace
local notation:max "Jc" => HasDerivWithinAt
local notation:max "Jd" => LipschitzOnWith
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.a2u.borel PoincareMT.a2u.smooth PoincareMT.a2u.charts PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.a2u.measurable PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
theorem srE :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [Qc M] [Qv M] [Jb M]
        [T3Space M] [Qf (Qa ℝ (Fin 0)) M]
        [Qi (𝓡 0) ∞ M]
        (g : RiemannianMetric 0 M) (D : aO g),
        mC g →
        (∀ (x : M) (v w : Qo (𝓡 0) x),
          -1 ≤ D.oH x v w) →
        ∀ p : M,
          (∫ x in g.ball p 1, D.aF x ∂g.e6) ≤ C := by
  refine ⟨1, by norm_num, ?_⟩
  intro M _ _ _ _ _ _ g D _ _ p
  have hscalar : ∀ x : M, D.aF x = 0 := by
    intro x
    have hdim : Module.finrank ℝ (Qo (𝓡 0) x) = 0 := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0
      simp
    have hcard : Fintype.card (Fin (Module.finrank ℝ (Qo (𝓡 0) x))) = 0 := by
      rw [Fintype.card_fin, hdim]
    letI : IsEmpty (Fin (Module.finrank ℝ (Qo (𝓡 0) x))) :=
      Fintype.card_eq_zero_iff.mp hcard
    unfold aO.aF
    exact Fintype.sum_empty _
  simp only [hscalar, integral_zero]
  norm_num
theorem srF :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [Qc M] [Qv M] [Jb M]
        [T3Space M] [Qf (Qa ℝ (Fin 1)) M]
        [Qi (𝓡 1) ∞ M]
        (g : RiemannianMetric 1 M) (D : aO g),
        mC g →
        (∀ (x : M) (v w : Qo (𝓡 1) x),
          -1 ≤ D.oH x v w) →
        ∀ p : M,
          (∫ x in g.ball p 1, D.aF x ∂g.e6) ≤ C := by
  refine ⟨1, by norm_num, ?_⟩
  intro M _ _ _ _ _ _ g D _ _ p
  have hscalar : ∀ x : M, D.aF x = 0 := by
    intro x
    have hdim : Module.finrank ℝ (Qo (𝓡 1) x) = 1 := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1
      simp
    have hidx (i : Fin (Module.finrank ℝ (Qo (𝓡 1) x))) : i.val = 0 := by
      have hi : i.val < 1 := by simpa [hdim] using i.isLt
      omega
    unfold aO.aF
    simp only [aO.e4]
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have hij : i = j := Fin.ext (by simp [hidx i, hidx j])
    simpa [hij] using D.cec x (g.orthonormalBasis x i)
      (g.orthonormalBasis x i) (g.orthonormalBasis x i)
  simp only [hscalar, integral_zero]
  norm_num
theorem srG (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [Qc M] [Qv M] [Jb M]
        [T3Space M] [Qf (Qa ℝ (Fin n)) M]
        [Qi (𝓡 n) ∞ M]
        (g : RiemannianMetric n M) (D : aO g),
        mC g →
        (∀ (x : M) (v w : Qo (𝓡 n) x), -1 ≤ D.oH x v w) →
        ∀ p : M, (∫ x in g.ball p 1, D.aF x ∂g.e6) ≤ C := by
  cases n with
  | zero =>
      simpa using srE
  | succ n =>
      cases n with
      | zero =>
          simpa using srF
      | succ n =>
          cases n with
          | zero => exact srH
          | succ n =>
              cases n with
              | zero => exact nMy
              | succ n =>
                  exact srI _ (by omega)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {n d : ℕ} {M : Type*} [Qc M]
  [Qf (Qa ℝ (Fin n)) M]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Z" => EuclideanSpace ℝ (Fin (d + 3))
def h8l (e : M → E) (f : aW → M)
    (aie ajd : ℝ → ℝ) (p : aW) : Z :=
  EuclideanSpace.finAddEquivProd.symm
    (e (f p), !₂[aie (p 0), ajd (p 0), p 1])
theorem uu4 {e : M → E}
    (he : Ql (𝓡 n) (𝓡 d) ∞ e) {f : aW → M}
    (hf : Qe (𝓡 2) (𝓡 n) 1 f pJ)
    {aie ajd : ℝ → ℝ} (bb1 : Qg ℝ 1 aie)
    (bCk : Qg ℝ 1 ajd) :
    Qd ℝ 1 (h8l e f aie ajd) pJ := by
  have auN : Qd ℝ 1 (e ∘ f) pJ :=
    ((he.of_le (by simp)).comp_contMDiffOn hf).contDiffOn
  have ae0 : Qg ℝ 1 (fun p : aW =>
      (!₂[aie (p 0), ajd (p 0), p 1] : Qa ℝ (Fin 3))) := by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · change ContDiff ℝ 1 (fun p : aW => aie (p 0))
      fun_prop
    · change ContDiff ℝ 1 (fun p : aW => ajd (p 0))
      fun_prop
    · change ContDiff ℝ 1 (fun p : aW => p 1)
      fun_prop
  exact EuclideanSpace.finAddEquivProd.symm.contDiff.comp_contDiffOn
    (auN.prodMk ae0.contDiffOn)
def h8m (e : M → E) (c0 c1 : ℝ → ℝ → M)
    (w : ℝ × Z) : E :=
  let q := (EuclideanSpace.finAddEquivProd : Z ≃L[ℝ] E × Qa ℝ (Fin 3)) w.2
  q.1 + (1 - q.2 2) • (e (c0 w.1 (q.2 0)) - e (c0 0 (q.2 0))) +
    q.2 2 • (e (c1 w.1 (q.2 1)) - e (c1 0 (q.2 1)))
omit [Qc M] in
theorem oAX (e : M → E) (c0 c1 : ℝ → ℝ → M)
    (f : aW → M) (aie ajd : ℝ → ℝ) (s : ℝ) (p : aW) :
    h8m e c0 c1 (s, h8l e f aie ajd p) =
      e (f p) + (1 - p 1) • (e (c0 s (aie (p 0))) - e (c0 0 (aie (p 0)))) +
        p 1 • (e (c1 s (ajd (p 0))) - e (c1 0 (ajd (p 0)))) := by
  simp [h8m, h8l]
theorem uu5 {e : M → E}
    (he : Ql (𝓡 n) (𝓡 d) ∞ e) {T : Set ℝ} (hzero : (0 : ℝ) ∈ T)
    (c0 c1 : ℝ → ℝ → M)
    (hc0 : Qe 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ (Function.uncurry c0) (T ×ˢ univ))
    (hc1 : Qe 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ (Function.uncurry c1) (T ×ˢ univ)) :
    Qd ℝ ∞ (h8m e c0 c1) (T ×ˢ univ) := by
  let D : Z ≃L[ℝ] E × Qa ℝ (Fin 3) := EuclideanSpace.finAddEquivProd
  have hbase : ContDiff ℝ ∞ (fun w : ℝ × Z => (D w.2).1) := by fun_prop
  have jU (i : Fin 3) : ContDiff ℝ ∞ (fun w : ℝ × Z => (D w.2).2 i) := by fun_prop
  have hpair (i : Fin 3) := (contDiff_fst.prodMk (jU i)).contMDiff
  have oA3 (i : Fin 3) := ((contDiff_const (c := (0 : ℝ))).prodMk (jU i)).contMDiff
  have hmaps (i : Fin 3) : MapsTo (fun w : ℝ × Z => (w.1, (D w.2).2 i))
      (T ×ˢ univ) (T ×ˢ univ) := fun _ hw => ⟨hw.1, mem_univ _⟩
  have oA4 (i : Fin 3) : MapsTo (fun w : ℝ × Z => ((0 : ℝ), (D w.2).2 i))
      (T ×ˢ univ) (T ×ˢ univ) := fun _ _ => ⟨hzero, mem_univ _⟩
  have h00 := (he.comp_contMDiffOn (hc0.comp (hpair 0).contMDiffOn (hmaps 0))).contDiffOn
  have h01 := (he.comp_contMDiffOn (hc0.comp (oA3 0).contMDiffOn (oA4 0))).contDiffOn
  have h10 := (he.comp_contMDiffOn (hc1.comp (hpair 1).contMDiffOn (hmaps 1))).contDiffOn
  have h11 := (he.comp_contMDiffOn (hc1.comp (oA3 1).contMDiffOn (oA4 1))).contDiffOn
  exact (hbase.contDiffOn.add
    ((contDiffOn_const.sub (jU 2).contDiffOn).smul (h00.sub h01))).add
      ((jU 2).contDiffOn.smul (h10.sub h11))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter
open scoped Topology ContDiff InnerProductSpace
namespace PoincareMT
theorem ur3 {n : ℕ}
    {c : ℝ → Qa ℝ (Fin (n + 1))}
    (hc : Qg ℝ 1 c) (l7 : deriv c 0 ≠ 0)
    {U : Set (Qa ℝ (Fin (n + 1)))} (hU : IsOpen U) (hcU : c 0 ∈ U) :
    ∃ H : Qp (Qa ℝ (Fin (n + 1)))
        (Qa ℝ (Fin (n + 1))),
      0 ∈ H.source ∧ H.target ⊆ U ∧ H 0 = c 0 ∧
      Qd ℝ 1 H H.source ∧ Qd ℝ 1 H.symm H.target ∧
      ∀ t : ℝ, H (EuclideanSpace.single 0 t) = c t := by
  let E := Qa ℝ (Fin (n + 1))
  obtain ⟨B, hB0, -⟩ := k7k (innerSL ℝ (E := E))
    (deriv c 0) (real_inner_self_pos.mpr l7)
  let X : E →L[ℝ] ℝ := EuclideanSpace.proj 0
  let axis : E := EuclideanSpace.single 0 1
  let J : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - X.smulRight axis
  let F : E → E := fun z => c (X z) + B (J z)
  have hX (t : ℝ) : X (EuclideanSpace.single 0 t) = t := by
    change (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin (n + 1))) 0 = t
    simp
  have fJ9 (t : ℝ) : J (EuclideanSpace.single 0 t) = 0 := by
    change EuclideanSpace.single 0 t - X (EuclideanSpace.single 0 t) • axis = 0
    rw [hX]
    ext i
    change (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin (n + 1))) i -
      t * (EuclideanSpace.single 0 1 : Qa ℝ (Fin (n + 1))) i = 0
    by_cases hi : i = 0 <;> simp [hi]
  have mJ (t : ℝ) : F (EuclideanSpace.single 0 t) = c t := by
    simp only [F, hX, fJ9, map_zero, add_zero]
  have hF : Qg ℝ 1 F :=
    (hc.comp X.contDiff).add (B.contDiff.comp J.contDiff)
  have hF0 : F 0 = c 0 := by simp [F]
  have hD : Qu F (B : E →L[ℝ] E) 0 := by
    have hcD := ((hc.differentiable one_ne_zero) 0).hasDerivAt
    have hdc : Qu (fun z : E => c (X z)) (X.smulRight (deriv c 0)) 0 := by
      convert! hcD.hasFDerivAt.comp (0 : E) X.hasFDerivAt using 1
    have hdF := hdc.add (B.toContinuousLinearMap.hasFDerivAt.comp (0 : E) J.hasFDerivAt)
    convert! hdF using 1
    apply ContinuousLinearMap.ext
    intro z
    change B z = X z • deriv c 0 + B (z - X z • axis)
    rw [map_sub, map_smul, hB0]
    abel
  let H0 := hF.contDiffAt.toOpenPartialHomeomorph F hD one_ne_zero
  have h0H : (0 : E) ∈ H0.source :=
    hF.contDiffAt.mem_toOpenPartialHomeomorph_source hD one_ne_zero
  have hi : Qt ℝ 1 H0.symm (F 0) :=
    hF.contDiffAt.to_localInverse hD one_ne_zero
  obtain ⟨V0, hV0, hVi⟩ := hi.contDiffOn le_rfl (by simp)
  obtain ⟨V, hVV, hV, hFV⟩ := mem_nhds_iff.mp
    (inter_mem hV0 (hU.mem_nhds (hF0.symm ▸ hcU)))
  let H := (H0.symm.restrOpen V hV).symm
  have hFt : F 0 ∈ H.target := ⟨H0.map_source h0H, hFV⟩
  have hzero : H.symm (F 0) = 0 := H0.left_inv h0H
  refine ⟨H, ?_, fun y hy => (hVV hy.2).2, hF0, hF.contDiffOn,
    hVi.mono (fun y hy => (hVV hy.2).1), mJ⟩
  simpa only [hzero] using H.map_target hFt
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Function
open scoped Topology ContDiff
namespace PoincareMT
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
theorem usg
    {c : ℝ → E} {I : Set ℝ} (hI : IsOpen I) (h0 : 0 ∈ I)
    (hc : Qd ℝ ∞ c I)
    {U : Set E} (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : Qd ℝ ∞ G U) (hcU : MapsTo c I U)
    (hpos : ∀ t ∈ I, 0 < G (c t) (deriv c t) (deriv c t)) :
    ∃ F : E → E, ∃ B : E ≃L[ℝ] E,
      Qd ℝ ∞ F {z : E | z 0 ∈ I} ∧
      Qu F (B : E →L[ℝ] E) 0 ∧
      (∀ t : ℝ, F (EuclideanSpace.single 0 t) = c t) ∧
      (∀ t ∈ I, fderiv ℝ F (EuclideanSpace.single 0 t)
        (EuclideanSpace.single 0 1) = deriv c t) ∧
      ∀ t ∈ I, ∀ z : E, z 0 = 0 →
        G (c t) (deriv c t) (fderiv ℝ F (EuclideanSpace.single 0 t) z) = 0 := by
  obtain ⟨B, hB0, hB⟩ := k7k
    (G (c 0)) (deriv c 0) (hpos 0 h0)
  let X : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (n + 1) => ℝ) 0
  let e : E := EuclideanSpace.single 0 1
  let J : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - X.smulRight e
  let v := deriv c
  let d : ℝ → ℝ := fun t => G (c t) (v t) (v t)
  let N : ℝ → E →L[ℝ] E := fun t => (B : E →L[ℝ] E) -
    ((G (c t) (v t)).comp (B : E →L[ℝ] E)).smulRight ((d t)⁻¹ • v t)
  let F : E → E := fun z => c (X z) + N (X z) (J z)
  have hX (z : E) : X z = z 0 := rfl
  have he : X e = 1 := by simp [X, e]
  have hJ (z : E) : J z = z - z 0 • e := rfl
  have hJ0 (z : E) : X (J z) = 0 := by
    rw [hJ, map_sub, map_smul, he, smul_eq_mul, mul_one, hX, sub_self]
  have hJe (t : ℝ) : J (EuclideanSpace.single 0 t) = 0 := by
    rw [hJ]
    ext i
    by_cases hi : i = 0 <;> simp [e, hi]
  have hv : ContDiffOn ℝ ∞ v I := hc.deriv_of_isOpen hI (by simp)
  have hGc : Qd ℝ ∞ (fun t => G (c t)) I := hG.comp hc hcU
  have hGv : Qd ℝ ∞ (fun t => G (c t) (v t)) I := hGc.clm_apply hv
  have hd : Qd ℝ ∞ d I := hGv.clm_apply hv
  have hd0 : ∀ t ∈ I, d t ≠ 0 := fun t ht => (hpos t ht).ne'
  have hN : Qd ℝ ∞ N I := by
    exact contDiffOn_const.sub
      ((hGv.clm_comp contDiffOn_const).smulRight ((hd.inv hd0).smul hv))
  have hF : Qd ℝ ∞ F {z : E | z 0 ∈ I} :=
    (hc.comp X.contDiff.contDiffOn (fun _ hz => hz)).add
      ((hN.comp X.contDiff.contDiffOn (fun _ hz => hz)).clm_apply J.contDiff.contDiffOn)
  have mJ (t : ℝ) : F (EuclideanSpace.single 0 t) = c t := by
    simp [F, hX, hJe]
  have hFD (t : ℝ) (ht : t ∈ I) : Qu F
      (X.smulRight (v t) + (N t).comp J) (EuclideanSpace.single 0 t) := by
    have hcD := ((hc.contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
    have ush := (hN.contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)
    have hct : Qu (fun z : E => c (X z)) (X.smulRight (v t))
        (EuclideanSpace.single 0 t) := by
      convert! hcD.hasFDerivAt.comp (EuclideanSpace.single 0 t) X.hasFDerivAt using 1
    have hNt := ush.hasFDerivAt.comp (EuclideanSpace.single 0 t) X.hasFDerivAt
    have hx : X (EuclideanSpace.single 0 t) = t := by simp [X]
    have hh := hNt.clm_apply J.hasFDerivAt
    rw [hJe] at hh
    convert! hct.add hh using 1
    simp [hx]
  have hnormal (t : ℝ) (ht : t ∈ I) (z : E) : G (c t) (v t) (N t z) = 0 := by
    change G (c t) (v t) (B z - G (c t) (v t) (B z) • ((d t)⁻¹ • v t)) = 0
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    change G (c t) (v t) (B z) - G (c t) (v t) (B z) * ((d t)⁻¹ * d t) = 0
    rw [inv_mul_cancel₀ (hd0 t ht), mul_one, sub_self]
  have hbase : X.smulRight (v 0) + (N 0).comp J = (B : E →L[ℝ] E) := by
    apply ContinuousLinearMap.ext
    intro z
    have hz : G (c 0) (v 0) (B (J z)) = 0 := by
      rw [hB]
      change _ * X (J z) = 0
      rw [hJ0, mul_zero]
    change X z • v 0 + (B (J z) - G (c 0) (v 0) (B (J z)) •
      ((d 0)⁻¹ • v 0)) = B z
    rw [hz, zero_smul, sub_zero, hJ, map_sub, map_smul, hB0]
    change z 0 • v 0 + (B z - z 0 • v 0) = B z
    abel
  refine ⟨F, B, hF, ?_, mJ, ?_, ?_⟩
  · have hz : (EuclideanSpace.single 0 0 : E) = 0 := by ext i; simp
    simpa only [hbase, hz] using hFD 0 h0
  · intro t ht
    rw [(hFD t ht).fderiv]
    change X e • v t + N t (J e) = v t
    rw [he, hJe 1, map_zero, one_smul, add_zero]
  · intro t ht z hz
    rw [(hFD t ht).fderiv]
    change G (c t) (v t) (X z • v t + N t (J z)) = 0
    rw [hX, hz, zero_smul, zero_add]
    exact hnormal t ht (J z)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak
def aWo (s : ℝ) (i : Fin 2) : ℝ := if i = 0 then s else s⁻¹
def aIg (s : ℝ) (hs : s ≠ 0) : aW ≃L[ℝ] aW :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun p => (EuclideanSpace.equiv (Fin 2) ℝ).symm
      (fun i => aWo s i * p i)
    invFun := fun p => (EuclideanSpace.equiv (Fin 2) ℝ).symm
      (fun i => (aWo s i)⁻¹ * p i)
    map_add' := by intros; ext i; simp [mul_add]
    map_smul' := by intros; ext i; simp [mul_left_comm]
    left_inv := by
      intro p
      ext i
      change (aWo s i)⁻¹ * (aWo s i * p i) = p i
      simp only [aWo]
      split_ifs <;> simp [hs]
    right_inv := by
      intro p
      ext i
      change aWo s i * ((aWo s i)⁻¹ * p i) = p i
      simp only [aWo]
      split_ifs <;> simp [hs] }
theorem jvu (s : ℝ) (hs : s ≠ 0) (p : aW) (i : Fin 2) :
    aIg s hs p i = aWo s i * p i := rfl
theorem unV (s : ℝ) (hs : s ≠ 0) (p : aW) (i : Fin 2) :
    (aIg s hs).symm p i = (aWo s i)⁻¹ * p i := rfl
theorem h7I (s : ℝ) (hs : s ≠ 0) (i : Fin 2) :
    aIg s hs (EuclideanSpace.single i 1) =
      aWo s i • EuclideanSpace.single i 1 := by
  ext j
  by_cases hij : i = j
  · subst j; simp [jvu]
  · simp [jvu, Ne.symm hij]
theorem oAr (s : ℝ) (hs : s ≠ 0) :
    LinearMap.det (aIg s hs).toLinearMap = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  rw [Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, jvu, aWo, hs]
theorem oye (s : ℝ) (hs : s ≠ 0) :
    MeasurePreserving (aIg s hs) volume volume := by
  refine ⟨(aIg s hs).continuous.measurable, ?_⟩
  have hd : LinearMap.det (aIg s hs).toLinearMap ≠ 0 := by
    rw [oAr]; exact one_ne_zero
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure aW) hd
  simp only [oAr, inv_one, abs_one, ENNReal.ofReal_one, one_smul] at h
  exact h
theorem k9f (s : ℝ) (hs : s ≠ 0)
    (O : Set aW) :
    MeasurePreserving (aIg s hs)
      (volume.restrict ((aIg s hs) ⁻¹' O)) (volume.restrict O) :=
  (oye s hs).restrict_preimage_emb
    (aIg s hs).toHomeomorph.measurableEmbedding O
theorem k9g
    {E : Type*} [Qk E] [Qq ℝ E] [CompleteSpace E]
    (s : ℝ) (hs : s ≠ 0) (O : Set aW) (f : aW → E) :
    (∫ p in (aIg s hs) ⁻¹' O, f (aIg s hs p)) = ∫ p in O, f p :=
  (k9f s hs O).integral_comp
    (aIg s hs).toHomeomorph.measurableEmbedding f
theorem oAs
    {E : Type*} [Qk E] [Qq ℝ E]
    (s : ℝ) (hs : s ≠ 0) {f : aW → E} (hf : Differentiable ℝ f)
    (p : aW) (i : Fin 2) :
    fderiv ℝ (f ∘ aIg s hs) p (EuclideanSpace.single i 1) =
      aWo s i •
        fderiv ℝ f (aIg s hs p) (EuclideanSpace.single i 1) := by
  rw [fderiv_comp p (hf _) (aIg s hs).differentiableAt,
    ContinuousLinearMap.comp_apply, (aIg s hs).fderiv]
  change fderiv ℝ f (aIg s hs p)
    (aIg s hs (EuclideanSpace.single i 1)) = _
  rw [h7I, map_smul]
theorem oyf {O : Set aW} {u V : aW → ℝ}
    {i : Fin 2} (hw : aaK i V u O) (s : ℝ) (hs : s ≠ 0) :
    aaK i
      (fun p => aWo s i * V (aIg s hs p))
      (u ∘ aIg s hs) ((aIg s hs) ⁻¹' O) := by
  intro phi hp hc hsupport
  let D := aIg s hs
  let psi := phi ∘ D.symm
  have hpc : Qg ℝ ∞ psi := hp.comp D.symm.contDiff
  have hps : tsupport psi ⊆ O := by
    change tsupport (phi ∘ D.toHomeomorph.symm) ⊆ O
    rw [tsupport_comp_eq_preimage]
    intro p h
    have hpD := hsupport h
    change D (D.symm p) ∈ O at hpD
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hpD
  have hcomp : psi ∘ D = phi := by funext p; simp [psi]
  have hd (p : aW) :
      aWo s i * fderiv ℝ psi (D p) (EuclideanSpace.single i 1) =
        fderiv ℝ phi p (EuclideanSpace.single i 1) := by
    have h := oAs s hs (hpc.differentiable (by simp)) p i
    rw [hcomp] at h
    exact h.symm
  have hleft :
      (∫ p in D ⁻¹' O, u (D p) * fderiv ℝ phi p (EuclideanSpace.single i 1)) =
        aWo s i * ∫ p in O, u p * fderiv ℝ psi p (EuclideanSpace.single i 1) := by
    simp_rw [← hd]
    simp_rw [show ∀ p, u (D p) *
      (aWo s i * fderiv ℝ psi (D p) (EuclideanSpace.single i 1)) =
        aWo s i * (u (D p) * fderiv ℝ psi (D p) (EuclideanSpace.single i 1))
      from fun p => by ring]
    rw [integral_const_mul]
    exact congrArg (fun z : ℝ => aWo s i * z)
      (k9g s hs O
        (fun p => u p * fderiv ℝ psi p (EuclideanSpace.single i 1)))
  have hright :
      (∫ p in D ⁻¹' O, (aWo s i * V (D p)) * phi p) =
        aWo s i * ∫ p in O, V p * psi p := by
    calc
      _ = ∫ p in D ⁻¹' O, aWo s i * (V (D p) * psi (D p)) := by
        apply integral_congr_ae
        filter_upwards [] with p
        have hpp : psi (D p) = phi p := congrFun hcomp p
        rw [hpp]
        ring
      _ = _ := by
        rw [integral_const_mul]
        exact congrArg (fun z : ℝ => aWo s i * z)
          (k9g s hs O (fun p => V p * psi p))
  change (∫ p in D ⁻¹' O, u (D p) * fderiv ℝ phi p (EuclideanSpace.single i 1)) = _
  rw [hleft, hright, hw psi hpc (hc.comp_homeomorph D.symm.toHomeomorph) hps, mul_neg]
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
local notation "mu" => volume.restrict S
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem utd
    {I : Type*} (u : I → aW → ℝ) (V : I → Fin 2 → aW → ℝ)
    (b : I → ℝ → ℝ) (hV : ∀ j i, MemLp (V j i) 2 mu) (hb : ∀ j, Monotone (b j))
    (eNc : ∀ j, ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∀ s : ℝ, phi (g8 0 s) = 0) →
      (∀ s : ℝ, phi (g8 c9 s) = 0) →
      (∫ p in S, phi p * V j 0 p) + (∫ p in S, fderiv ℝ phi p e0 * u j p) = 0)
    (csY : ∀ j, ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∀ x : ℝ, phi (g8 x 1) = 0) →
      (∫ p in S, phi p * V j 1 p) + (∫ p in S, fderiv ℝ phi p e1 * u j p) =
        -(∫ x in Icc (0 : ℝ) c9, phi (g8 x 0) * b j x))
    {E : ℝ} (hE : ∀ j, (∫ p in S, (V j 0 p) ^ 2) + ∫ p in S, (V j 1 p) ^ 2 ≤ E)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) c9) : EquicontinuousAt b x := by
  let R : ℝ := min (min x (c9 - x)) 1 / 2
  have cQ : 0 < min (min x (c9 - x)) 1 :=
    lt_min (lt_min hx.1 (sub_pos.mpr hx.2)) zero_lt_one
  have hR : 0 < R := half_pos cQ
  have hRx : R < x := (half_lt_self cQ).trans_le
    ((min_le_left _ _).trans (min_le_left _ _))
  have hRP : x + R < c9 := by
    have hh := (half_lt_self cQ).trans_le
      ((min_le_left _ _).trans (min_le_right _ _))
    dsimp only [R]
    linarith
  have hR1 : R < 1 := (half_lt_self cQ).trans_le (min_le_right _ _)
  let C : ℝ := 2 * ((∫ p, (fderiv ℝ (bg6 0 1) p e0) ^ 2) +
    ∫ p, (fderiv ℝ (bg6 0 1) p e1) ^ 2)
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (by norm_num) (add_nonneg (integral_nonneg (fun _ => sq_nonneg _))
      (integral_nonneg (fun _ => sq_nonneg _)))
  apply Metric.equicontinuousAt_iff.mpr
  intro eps oQ
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (C * E / eps ^ 2))
  have aF8 : 0 < N := by
    have hh : (0 : ℝ) < N := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hN)
    exact_mod_cast hh
  have d6D : C * E / N < eps ^ 2 := by
    apply (div_lt_iff₀ (by exact_mod_cast aF8 : (0 : ℝ) < N)).mpr
    have hh := (div_lt_iff₀ (sq_pos_of_pos oQ)).mp ((le_max_right _ _).trans_lt hN)
    nlinarith
  let d := bAg R N / 2
  have hd : 0 < d := half_pos (dmF hR N)
  refine ⟨d, hd, ?_⟩
  intro y hy j
  have o8 := ute (u j) (V j) (b j)
    (hV j) (hb j) (eNc j) (csY j) hR hRx hRP hR1 aF8
  have dMB : (b j (x + d) - b j (x - d)) ^ 2 < eps ^ 2 := by
    have hbound := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hE j) hC) (Nat.cast_nonneg N)
    exact (o8.trans hbound).trans_lt d6D
  have hspan : b j (x + d) - b j (x - d) < eps := by nlinarith
  have hy' := abs_lt.mp (show |y - x| < d from hy)
  have hlx := hb j (show x - d ≤ x by linarith)
  have hxu := hb j (show x ≤ x + d by linarith)
  have hly := hb j (show x - d ≤ y by linarith)
  have hyu := hb j (show y ≤ x + d by linarith)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
theorem utg
    (u : aW → ℝ) (V : Fin 2 → aW → ℝ) (b : ℝ → ℝ)
    (hV : ∀ i, MemLp (V i) 2 mu) (hb : Monotone b)
    (eNc : ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∀ s : ℝ, phi (g8 0 s) = 0) →
      (∀ s : ℝ, phi (g8 c9 s) = 0) →
      (∫ p in S, phi p * V 0 p) + (∫ p in S, fderiv ℝ phi p e0 * u p) = 0)
    (csY : ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∀ x : ℝ, phi (g8 x 1) = 0) →
      (∫ p in S, phi p * V 1 p) + (∫ p in S, fderiv ℝ phi p e1 * u p) =
        -(∫ x in Icc (0 : ℝ) c9, phi (g8 x 0) * b x)) :
    Qh b (Ioo (0 : ℝ) c9) := by
  intro x hx
  have heq := utd
    (I := Unit) (fun _ => u) (fun _ => V) (fun _ => b) (fun _ => hV) (fun _ => hb)
    (fun _ => eNc) (fun _ => csY) (fun _ => le_rfl) hx
  exact (heq.continuousAt ()).continuousWithinAt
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
local notation "mu" => volume.restrict S
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem uub
    (u : aW → ℝ) (V : Fin 2 → aW → ℝ) (b : ℝ → ℝ) (D : ℝ)
    (ajN : ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∀ s ∈ Icc (0 : ℝ) 1, phi (g8 c9 s) = phi (g8 0 s)) →
      (∫ p in S, phi p * V 0 p) + (∫ p in S, fderiv ℝ phi p e0 * u p) =
        D * ∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s))
    (csY : ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∀ x : ℝ, phi (g8 x 1) = 0) →
      (∫ p in S, phi p * V 1 p) + (∫ p in S, fderiv ℝ phi p e1 * u p) =
        -(∫ x in Icc (0 : ℝ) c9, phi (g8 x 0) * b x))
    (eta : aW → ℝ) (jh : Qg ℝ ∞ eta)
    (p8 : ∀ s ∈ Icc (0 : ℝ) 1,
      fderiv ℝ eta (g8 c9 s) e1 = fderiv ℝ eta (g8 0 s) e1)
    (htop : ∀ x : ℝ, fderiv ℝ eta (g8 x 1) e0 = 0)
    (hzero : eta (g8 c9 0) = 1)
    (hone : eta (g8 c9 1) = 0) :
    D - (∫ x in Icc (0 : ℝ) c9, fderiv ℝ eta (g8 x 0) e0 * b x) =
      (∫ p in S, fderiv ℝ eta p e0 * V 1 p) -
        ∫ p in S, fderiv ℝ eta p e1 * V 0 p := by
  let d : Fin 2 → aW → ℝ := fun i p =>
    fderiv ℝ eta p (EuclideanSpace.single i 1)
  have hd (i : Fin 2) : Qg ℝ 1 (d i) :=
    (jh.fderiv_right (m := 1) (by norm_cast : (1 : ℕ∞ω) + 1 ≤ ∞)).clm_apply
      contDiff_const
  have hfd (p : aW) : Qx ℝ (fderiv ℝ eta) p :=
    ((jh.contDiffAt).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hswap (p : aW) : fderiv ℝ (d 1) p e0 = fderiv ℝ (d 0) p e1 := by
    have hsymm := (jh.contDiffAt (x := p)).isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr le_top) e0 e1
    change fderiv ℝ (fderiv ℝ eta) p e0 e1 =
      fderiv ℝ (fderiv ℝ eta) p e1 e0 at hsymm
    dsimp only [d]
    rw [fderiv_clm_apply (hfd p) (differentiableAt_const e1),
      fderiv_clm_apply (hfd p) (differentiableAt_const e0)]
    simpa using hsymm
  have hpoint : (fun s : ℝ => g8 c9 s) =
      (fun s : ℝ => c9 • e0 + s • e1) := by
    ext s i
    fin_cases i <;> simp [g8]
  have h8b (s : ℝ) : Qm (fun s : ℝ => g8 c9 s) e1 s := by
    rw [hpoint]
    simpa using ((hasDerivAt_id s).smul_const e1).const_add (c9 • e0)
  have lai : Qj (fun s : ℝ => g8 c9 s) := by
    rw [hpoint]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have kH : (∫ s in Icc (0 : ℝ) 1, d 1 (g8 c9 s)) = -1 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => (jh.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
        (h8b s)) (((hd 1).continuous.comp lai).intervalIntegrable 0 1)
    simpa only [Function.comp_apply, hzero, hone, zero_sub, d] using hh
  have h0 := ajN (d 1) (hd 1) p8
  have h1 := csY (d 0) (hd 0) htop
  rw [kH, mul_neg_one] at h0
  simp only [hswap] at h0
  change D - (∫ x in Icc (0 : ℝ) c9, d 0 (g8 x 0) * b x) =
    (∫ p in S, d 0 p * V 1 p) - ∫ p in S, d 1 p * V 0 p
  linarith
theorem usP
    (u : aW → ℝ) (V : Fin 2 → aW → ℝ) (b : ℝ → ℝ) (D : ℝ)
    (hV : ∀ i, MemLp (V i) 2 mu)
    (ajN : ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∀ s ∈ Icc (0 : ℝ) 1, phi (g8 c9 s) = phi (g8 0 s)) →
      (∫ p in S, phi p * V 0 p) + (∫ p in S, fderiv ℝ phi p e0 * u p) =
        D * ∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s))
    (csY : ∀ phi : aW → ℝ, Qg ℝ 1 phi →
      (∀ x : ℝ, phi (g8 x 1) = 0) →
      (∫ p in S, phi p * V 1 p) + (∫ p in S, fderiv ℝ phi p e1 * u p) =
        -(∫ x in Icc (0 : ℝ) c9, phi (g8 x 0) * b x))
    (eta : aW → ℝ) (jh : Qg ℝ ∞ eta)
    (p8 : ∀ s ∈ Icc (0 : ℝ) 1,
      fderiv ℝ eta (g8 c9 s) e1 = fderiv ℝ eta (g8 0 s) e1)
    (htop : ∀ x : ℝ, fderiv ℝ eta (g8 x 1) e0 = 0)
    (hzero : eta (g8 c9 0) = 1)
    (hone : eta (g8 c9 1) = 0) :
    (D - ∫ x in Icc (0 : ℝ) c9,
      fderiv ℝ eta (g8 x 0) e0 * b x) ^ 2 ≤
      2 * ((∫ p in S, (fderiv ℝ eta p e0) ^ 2) +
        ∫ p in S, (fderiv ℝ eta p e1) ^ 2) *
        ((∫ p in S, (V 0 p) ^ 2) + ∫ p in S, (V 1 p) ^ 2) := by
  have hd (i : Fin 2) : MemLp (fun p =>
      fderiv ℝ eta p (EuclideanSpace.single i 1)) 2 mu := by
    have hc : Qj (fun p => fderiv ℝ eta p (EuclideanSpace.single i 1)) :=
      (jh.continuous_fderiv (by simp)).clm_apply continuous_const
    apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
    exact (hc.pow 2).continuousOn.integrableOn_compact
      aR3 |>.mono_set interior_subset
  rw [uub u V b D ajN csY eta jh
    p8 htop hzero hone]
  have h0 := agK.dPO (hd 1) (hV 0)
  have h1 := agK.dPO (hd 0) (hV 1)
  have hn (f : aW → ℝ) : 0 ≤ ∫ p in S, f p ^ 2 :=
    integral_nonneg (fun p => sq_nonneg _)
  nlinarith [sq_nonneg ((∫ p in S, fderiv ℝ eta p e1 * V 0 p) +
    ∫ p in S, fderiv ℝ eta p e0 * V 1 p),
    mul_nonneg (hn (fun p => fderiv ℝ eta p e0)) (hn (V 0)),
    mul_nonneg (hn (fun p => fderiv ℝ eta p e1)) (hn (V 1))]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal ContDiff
open Poincare.Analysis.Sobolev.Weak
open Poincare.Analysis.Sobolev.eM0
open Poincare.Analysis.Sobolev.aPG
namespace PoincareMT
private theorem oAE {a : aW → ℝ}
    (ha : Integrable a (volume.restrict (acT 2))) :
    Tendsto (fun n => ∫ p in acT 2, aZK n p * a p) atTop
      (𝓝 (∫ p in acT 2, a p)) := by
  apply tendsto_integral_of_dominated_convergence (fun p => ‖a p‖)
  · intro n
    exact ((d6E n).continuous.aestronglyMeasurable.restrict).mul
      ha.aestronglyMeasurable
  · exact ha.norm
  · intro n
    exact Eventually.of_forall fun p => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (jvW n p) (norm_nonneg _))
        |>.trans_eq (one_mul _)
  · filter_upwards [ae_restrict_mem ayw.measurableSet] with p hp
    simpa using (jvX hp).mul_const (a p)
theorem ut5 {u v phi : aW → ℝ} (i : Fin 2)
    (hu : Qj u)
    (hzero : ∀ p : aW, p 0 = 0 → u p = 0)
    (bVV : MemLp u 2 (volume.restrict (acT 2)))
    (cYm : MemLp v 2 (volume.restrict (acT 2)))
    (hw : aaK i v u (acT 2))
    (hp : Qg ℝ ∞ phi) (hc : Qw phi) :
    (∫ p in acT 2, u p * fderiv ℝ phi p (EuclideanSpace.single i 1)) =
      -(∫ p in acT 2, v p * phi p) := by
  let azE : aW → ℝ := fun p => fderiv ℝ phi p (EuclideanSpace.single i 1)
  have hdc : Continuous azE := (hp.continuous_fderiv (by simp)).clm_apply continuous_const
  have feI : Qw azE := hc.fderiv_apply (𝕜 := ℝ) _
  have hIu : Integrable (fun p => u p * azE p) (volume.restrict (acT 2)) :=
    bVV.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      |>.integrable_smul_right_of_hasCompactSupport hdc feI
  have hIv : Integrable (fun p => v p * phi p) (volume.restrict (acT 2)) :=
    cYm.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      |>.integrable_smul_right_of_hasCompactSupport hp.continuous hc
  have zL : Tendsto (fun n => ∫ p in acT 2,
      u p * phi p * fderiv ℝ (aZK n) p (EuclideanSpace.single i 1))
      atTop (𝓝 0) := by
    by_cases hi : i = 0
    · subst i
      exact us1 (hu.mul hp.continuous) hc.mul_left
        (fun p hp0 => by rw [hzero p hp0, zero_mul])
    · simpa only [jvY _ _ hi, mul_zero, integral_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have heq (n : ℕ) :
      (∫ p in acT 2, aZK n p * (u p * azE p)) +
        (∫ p in acT 2,
          u p * phi p * fderiv ℝ (aZK n) p (EuclideanSpace.single i 1)) =
        -(∫ p in acT 2, aZK n p * (v p * phi p)) := by
    have hleft : Integrable (fun p => aZK n p * (u p * azE p))
        (volume.restrict (acT 2)) := by
      convert bVV.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        |>.integrable_smul_right_of_hasCompactSupport
          ((d6E n).continuous.mul hdc) feI.mul_left using 1
      ext p
      simp only [smul_eq_mul, Pi.mul_apply]
      ring
    have ut7 : Integrable (fun p =>
        u p * phi p * fderiv ℝ (aZK n) p (EuclideanSpace.single i 1))
        (volume.restrict (acT 2)) := by
      convert bVV.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        |>.integrable_smul_right_of_hasCompactSupport
          (hp.continuous.mul (((d6E n).continuous_fderiv (by simp)).clm_apply
            (continuous_const (y := EuclideanSpace.single i 1))))
          hc.mul_right using 1
      ext p
      simp only [smul_eq_mul, Pi.mul_apply]
      ring
    have hprod (p : aW) :
        fderiv ℝ (fun q => aZK n q * phi q) p (EuclideanSpace.single i 1) =
          aZK n p * azE p +
            phi p * fderiv ℝ (aZK n) p (EuclideanSpace.single i 1) := by
      have hd := (((d6E n).differentiable (by simp) p).hasFDerivAt.mul
        (hp.differentiable (by simp) p).hasFDerivAt).fderiv
      simpa [azE, Pi.mul_def] using
        congrArg (fun L : aW →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hd
    rw [← integral_add hleft ut7]
    calc
      _ = ∫ p in acT 2, u p * fderiv ℝ
          (fun q => aZK n q * phi q) p (EuclideanSpace.single i 1) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun p => by dsimp only; rw [hprod]; ring
      _ = _ := hw _ ((d6E n).mul hp) hc.mul_left
        (tsupport_mul_subset_left.trans (jvZ n))
      _ = _ := by
        congr 1
        apply integral_congr_ae
        exact Eventually.of_forall fun p => by ring
  have hh := (oAE hIu).add zL
  simpa only [add_zero] using tendsto_nhds_unique hh
    ((oAE hIv).neg.congr'
      (Eventually.of_forall fun n => (heq n).symm))
theorem ut8 {u v : aW → ℝ} (i : Fin 2)
    (hu : Qj u)
    (hzero : ∀ p : aW, p 0 = 0 → u p = 0)
    (bVV : MemLp u 2 (volume.restrict (acT 2)))
    (cYm : MemLp v 2 (volume.restrict (acT 2)))
    (hw : aaK i v u (acT 2)) :
    aaK i ((acT 2).indicator v)
      ((acT 2).indicator u) univ := by
  intro phi hp hc _
  simp only [Measure.restrict_univ]
  have hpair (f q : aW → ℝ) :
      (∫ p, (acT 2).indicator f p * q p) =
        ∫ p in acT 2, f p * q p := by
    rw [← integral_indicator ayw.measurableSet]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by
      by_cases hh : p ∈ acT 2 <;> simp [hh]
  rw [hpair, hpair]
  exact ut5 i hu hzero bVV cYm hw hp hc
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter
open scoped Topology ContDiff InnerProductSpace
namespace PoincareMT
theorem ueQ {n : ℕ}
    {c : ℝ → Qa ℝ (Fin (n + 1))}
    (hc : Qg ℝ 2 c) (l7 : deriv c 0 ≠ 0)
    {U : Set (Qa ℝ (Fin (n + 1)))} (hU : IsOpen U) (hcU : c 0 ∈ U) :
    ∃ H : Qp (Qa ℝ (Fin (n + 1)))
        (Qa ℝ (Fin (n + 1))),
      0 ∈ H.source ∧ H.target ⊆ U ∧ H 0 = c 0 ∧
      Qd ℝ 2 H H.source ∧ Qd ℝ 2 H.symm H.target ∧
      ∀ t : ℝ, H (EuclideanSpace.single 0 t) = c t := by
  let E := Qa ℝ (Fin (n + 1))
  obtain ⟨B, hB0, -⟩ := k7k (innerSL ℝ (E := E))
    (deriv c 0) (real_inner_self_pos.mpr l7)
  let X : E →L[ℝ] ℝ := EuclideanSpace.proj 0
  let axis : E := EuclideanSpace.single 0 1
  let J : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - X.smulRight axis
  let F : E → E := fun z => c (X z) + B (J z)
  have hX (t : ℝ) : X (EuclideanSpace.single 0 t) = t := by
    change (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin (n + 1))) 0 = t
    simp
  have fJ9 (t : ℝ) : J (EuclideanSpace.single 0 t) = 0 := by
    change EuclideanSpace.single 0 t - X (EuclideanSpace.single 0 t) • axis = 0
    rw [hX]
    ext i
    change (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin (n + 1))) i -
      t * (EuclideanSpace.single 0 1 : Qa ℝ (Fin (n + 1))) i = 0
    by_cases hi : i = 0 <;> simp [hi]
  have mJ (t : ℝ) : F (EuclideanSpace.single 0 t) = c t := by
    simp only [F, hX, fJ9, map_zero, add_zero]
  have hF : Qg ℝ 2 F :=
    (hc.comp X.contDiff).add (B.contDiff.comp J.contDiff)
  have hF0 : F 0 = c 0 := by simp [F]
  have hD : Qu F (B : E →L[ℝ] E) 0 := by
    have hcD := ((hc.differentiable (by norm_num)) 0).hasDerivAt
    have hdc : Qu (fun z : E => c (X z)) (X.smulRight (deriv c 0)) 0 := by
      convert! hcD.hasFDerivAt.comp (0 : E) X.hasFDerivAt using 1
    have hdF := hdc.add (B.toContinuousLinearMap.hasFDerivAt.comp (0 : E) J.hasFDerivAt)
    convert! hdF using 1
    apply ContinuousLinearMap.ext
    intro z
    change B z = X z • deriv c 0 + B (z - X z • axis)
    rw [map_sub, map_smul, hB0]
    abel
  let H0 := hF.contDiffAt.toOpenPartialHomeomorph F hD (by norm_num)
  have h0H : (0 : E) ∈ H0.source :=
    hF.contDiffAt.mem_toOpenPartialHomeomorph_source hD (by norm_num)
  have hi : Qt ℝ 2 H0.symm (F 0) :=
    hF.contDiffAt.to_localInverse hD (by norm_num)
  obtain ⟨V0, hV0, hVi⟩ := hi.contDiffOn le_rfl (by simp)
  obtain ⟨V, hVV, hV, hFV⟩ := mem_nhds_iff.mp
    (inter_mem hV0 (hU.mem_nhds (hF0.symm ▸ hcU)))
  let H := (H0.symm.restrOpen V hV).symm
  have hFt : F 0 ∈ H.target := ⟨H0.map_source h0H, hFV⟩
  have hzero : H.symm (F 0) = 0 := H0.left_inv h0H
  refine ⟨H, ?_, fun y hy => (hVV hy.2).2, hF0, hF.contDiffOn,
    hVi.mono (fun y hy => (hVV hy.2).1), mJ⟩
  simpa only [hzero] using H.map_target hFt
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Metric Topology
open scoped ContDiff
namespace PoincareMT
open Proofs.lT Poincare.Analysis.Sobolev.Weak
theorem upZ
    {u : aW → ℝ} {q : aW → aW} {k : ℝ} (hk : k ≠ 0)
    (hu : Qj u) (hq : Qj q)
    (zW : ∀ p, q p = lO (k * u p)) (a : aW) :
    ∃ (V : Set aW) (F : aW → ℝ),
      IsOpen V ∧ q a ∈ V ∧ Qd ℝ 1 F V ∧ u =ᶠ[𝓝 a] F ∘ q := by
  have hnorm (p : aW) : ‖q p‖ = 1 := by rw [zW, amC]
  have hzero : q a ≠ 0 := by
    intro h
    have hh := hnorm a
    rw [h, norm_zero] at hh
    norm_num at hh
  obtain ⟨theta, lX, aA8⟩ := g8p hzero
  have hangle (p : aW) : lO (theta (q p)) = lO (k * u p) := by
    have h := aA8 (q p)
    rw [hnorm, one_smul] at h
    exact h.trans (zW p)
  have hexp (p : aW) : Circle.exp (theta (q p)) = Circle.exp (k * u p) := by
    rw [← c7A, ← c7A]
    congr 1
    exact Subtype.ext (hangle p)
  let F := fun z => (theta z - theta (q a)) / k + u a
  have hFa : F (q a) = u a := by simp only [F, sub_self, zero_div, zero_add]
  have hF : Qt ℝ 1 F (q a) :=
    ((lX.sub contDiffAt_const).div_const k).add contDiffAt_const
  obtain ⟨V0, hV0, hF0⟩ := hF.contDiffOn le_rfl (by simp)
  obtain ⟨V, hVV, hV, haV⟩ := _root_.mem_nhds_iff.mp hV0
  have hFk (z : aW) : k * F z = theta z - theta (q a) + k * u a := by
    dsimp only [F]
    field_simp
  have hFeq (p : aW) : Circle.exp (k * F (q p)) = Circle.exp (k * u p) := by
    rw [hFk, Circle.exp_add, Circle.exp_sub, hexp p, hexp a]
    exact div_mul_cancel _ _
  obtain ⟨I, hI, haI, hinj⟩ :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.isLocallyInjective (k * u a)
  have hleft : ∀ᶠ p in 𝓝 a, k * u p ∈ I :=
    (continuous_const.mul hu).continuousAt.preimage_mem_nhds (hI.mem_nhds haI)
  have hright : ∀ᶠ p in 𝓝 a, k * F (q p) ∈ I := by
    have hcont : ContinuousAt (fun p => k * F (q p)) a :=
      continuousAt_const.mul (hF.continuousAt.comp hq.continuousAt)
    apply hcont.preimage_mem_nhds
    rw [hFa]
    exact hI.mem_nhds haI
  refine ⟨V, F, hV, haV, hF0.mono hVV, ?_⟩
  filter_upwards [hleft, hright] with p hp hFp
  exact (mul_left_cancel₀ hk) (hinj hp hFp (hFeq p).symm)
theorem up0
    {O : Set aW} (hO : IsOpen O)
    {u : aW → ℝ} {q : aW → aW}
    {Z : Fin 2 → aW → aW} {k : ℝ} (hk : k ≠ 0)
    (hu : Qj u) (hq : Qj q)
    (hZ : ∀ i, MemLp (Z i) 2 (volume.restrict O))
    (hw : ∀ i j, aaK i (fun p => Z i p j) (fun p => q p j) O)
    (zW : ∀ p, q p = lO (k * u p)) {a : aW} (ha : a ∈ O) :
    ∃ r : ℝ, 0 < r ∧ closedBall a r ⊆ O ∧ awB 2 u (ball a r) := by
  obtain ⟨V, F, hV, haV, hF, heq⟩ := upZ hk hu hq zW a
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (hO.mem_nhds ha)
      (hq.continuousAt.preimage_mem_nhds (hV.mem_nhds haV))) heq)
  have cQ : closedBall a (R / 2) ⊆ ball a R := closedBall_subset_ball (half_lt_self hR)
  have hSO : closedBall a (R / 2) ⊆ O := fun p hp => (hball (cQ hp)).1.1
  have hSV : MapsTo q (closedBall a (R / 2)) V := fun p hp => (hball (cQ hp)).1.2
  have hseq : EqOn u (F ∘ q) (closedBall a (R / 2)) := fun p hp => (hball (cQ hp)).2
  let K := q '' closedBall a (R / 2)
  have hK : Qn K := (isCompact_closedBall a (R / 2)).image hq
  have hKV : K ⊆ V := by rintro _ ⟨p, hp, rfl⟩; exact hSV hp
  have hsub : ball a (R / 2) ⊆ O := ball_subset_closedBall.trans hSO
  have kF : R / 4 < R / 2 := by linarith
  have hlocal := k9h (show 0 < R / 4 by positivity) kF
    hq.continuousOn
    (fun i => (hZ i).mono_measure (Measure.restrict_mono hsub le_rfl))
    (fun i j => (hw i j).restrict isOpen_ball hsub) hV hK hKV
    (fun p hp => mem_image_of_mem q hp) hF
  have hinner : ball a (R / 4) ⊆ closedBall a (R / 2) :=
    (ball_subset_ball kF.le).trans ball_subset_closedBall
  have hAE : (F ∘ q) =ᵐ[volume.restrict (ball a (R / 4))] u := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
    exact (hseq (hinner hp)).symm
  refine ⟨R / 4, by positivity,
    (closedBall_subset_closedBall kF.le).trans hSO, hlocal.1.ae_eq hAE, ?_⟩
  intro i
  obtain ⟨Wi, hWi, up1⟩ := hlocal.2 i
  exact ⟨Wi, hWi, bWv hAE EventuallyEq.rfl up1⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT
open Proofs.lT
variable {n : ℕ} {M : Type*} [Qc M]
  [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
theorem uhR (g : RiemannianMetric n M)
    (H : ℝ × (M × M) → M) (gamma : ℝ → M)
    (kN : Ql 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma)
    (p8 : Function.Periodic gamma c9)
    (h0 : ∀ x, H (0, gamma 0, gamma x) = gamma 0)
    {B P : ℝ}
    (hF : Ql (𝓡 2) (𝓡 n) 1 (bIq H (gamma 0) gamma))
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
      Qy (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) 1 H
        (s, gamma 0, gamma t))
    (oM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
      g.cV (H (s, gamma 0, gamma t))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun u => H (u, gamma 0, gamma t)) s 1) =
          (g.edist (gamma 0) (gamma t)).toReal)
    (hlast : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ∀ v : Qo (𝓡 n) (gamma t),
      g.cV (H (s, gamma 0, gamma t))
        (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) H
          (s, gamma 0, gamma t) (0, 0, v)) ≤ B * g.cV (gamma t) v)
    (aDT : ∀ r ∈ Icc (0 : ℝ) 1, |deriv ay0 r| ≤ P) :
    (∫ z in n7, agl g (bIq H (gamma 0) gamma) z) ≤
      (P ^ 2 / 2 * c9 ^ 2 + 2 * B ^ 2) *
        ∫ t in Icc (0 : ℝ) c9,
          (g.cV (gamma t) (jV gamma t)) ^ 2 := by
  let F := bIq H (gamma 0) gamma
  let speed : ℝ → ℝ := fun t => g.cV (gamma t) (jV gamma t)
  let E : ℝ := ∫ t in Icc (0 : ℝ) c9, speed t ^ 2
  let S : Set (ℝ × ℝ) := Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi
  let q : ℝ → ℝ := fun t => P ^ 2 / 2 * c9 * E + 2 * B ^ 2 * speed t ^ 2
  have ovW : Qj speed := M04.bR2 g kN
  have hq : Qj q := continuous_const.add
    (continuous_const.mul (ovW.pow 2))
  have hK : Qn K := isCompact_Icc.prod isCompact_Icc
  have hSK : S ⊆ K := prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self
  have aA8 : Qj (fun p : ℝ × ℝ =>
      p.1 * agl g F (p.1 • lO p.2)) :=
    continuous_fst.mul ((gmx g hF).comp
      (continuous_fst.smul (aDi.continuous.comp continuous_snd)))
  change (∫ z in n7, agl g F z) ≤ _
  rw [e9F]
  calc
    _ ≤ ∫ p in S, q p.2 := by
      apply setIntegral_mono_on (aA8.continuousOn.integrableOn_compact hK |>.mono_set hSK)
        ((hq.comp continuous_snd).continuousOn.integrableOn_compact hK |>.mono_set hSK)
        (measurableSet_Ioc.prod measurableSet_Ioo)
      intro p hp
      have ht : 1 - ay0 p.1 ∈ Icc (0 : ℝ) 1 := by
        obtain ⟨hl, hu⟩ := d3l p.1
        constructor <;> linarith
      have hb := uh4 g H (gamma 0) gamma p8 h0
        hp.1.1 hp.1.2 p.2 (kN.mdifferentiable one_ne_zero _)
        (hF.mdifferentiable one_ne_zero _) ((hH _ ht _).mdifferentiableAt one_ne_zero)
        (oM _ ht _) (hlast _ ht _) (aDT _ ⟨hp.1.1.le, hp.1.2⟩)
      exact hb.trans (by
        have hd : P ^ 2 / 2 * (g.edist (gamma 0) (gamma p.2)).toReal ^ 2 ≤
            P ^ 2 / 2 * c9 * E := by
          simpa only [E, speed, mul_assoc] using mul_le_mul_of_nonneg_left
            (uhV g kN p8 p.2)
            (show 0 ≤ P ^ 2 / 2 by positivity)
        exact add_le_add hd le_rfl)
    _ = (P ^ 2 / 2 * c9 ^ 2 + 2 * B ^ 2) * E := by
      have hp : (∫ t in Ioo (-Real.pi) Real.pi, speed t ^ 2) = E :=
        uhX g kN p8
      have hc : (∫ t in Ioo (-Real.pi) Real.pi, (P ^ 2 / 2 * c9 * E)) =
          c9 * (P ^ 2 / 2 * c9 * E) := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
        change (Real.pi - -Real.pi) * _ = c9 * _
        congr 1
        unfold c9
        ring
      change (∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi,
        q p.2 ∂volume.prod volume) = _
      have heq : (fun p : ℝ × ℝ => q p.2) =
          (fun p => (fun _ : ℝ => 1) p.1 * q p.2) := by funext p; rw [one_mul]
      rw [heq, setIntegral_prod_mul (fun _ : ℝ => 1) q]
      have hr : (∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ)) = 1 := by simp
      rw [hr, one_mul]
      dsimp only [q]
      have hi1 : IntegrableOn (fun _ : ℝ => P ^ 2 / 2 * c9 * E)
          (Ioo (-Real.pi) Real.pi) :=
        continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hi2 : IntegrableOn (fun t : ℝ => 2 * B ^ 2 * speed t ^ 2)
          (Ioo (-Real.pi) Real.pi) :=
        (continuous_const.mul (ovW.pow 2)).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      rw [integral_add hi1 hi2, hc, integral_const_mul, hp]
      ring
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open Poincare.Analysis.Sobolev.Weak
namespace PoincareMT.amP
theorem umQ {n m : ℕ} {M : Type*}
    [Qc M] [Qf (Qa ℝ (Fin n)) M]
    {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
    (A : amP (n := n) e c0 c1)
    {O : Set aW} (hO : IsOpen O) (hsub : O ⊆ bWu)
    {U : aW → Qa ℝ (Fin m)}
    (hae : U =ᵐ[volume.restrict O] A.fez) :
    MemLp U 2 (volume.restrict O) ∧
      (∀ i, MemLp (A.dmC i) 2 (volume.restrict O)) ∧
      ∀ i j, aaK i (fun p => A.dmC i p j)
        (fun p => U p j) O := by
  refine ⟨((A.eM2.1).mono_measure
    (Measure.restrict_mono_set volume hsub)).ae_eq hae.symm, ?_, ?_⟩
  · exact fun i => (A.eM2.2 i).mono_measure
      (Measure.restrict_mono_set volume hsub)
  · intro i j
    exact q6.gmC ((A.oxM i j).restrict hO hsub)
      (hae.mono fun p hp => congrArg (fun y : Qa ℝ (Fin m) => y j) hp)
      (Eventually.of_forall fun _ => rfl)
end PoincareMT.amP
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qc M]
  [Qf (Qa ℝ (Fin n)) M]
local notation "half" => c9 / 2
local notation "v" => g8 (c9 / 2) 0
private theorem oyn (p : aW) : g8 (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl
theorem oym
    {F G : aW → M} {Y : Set ℝ} {k : ℕ∞ω}
    (hF : Qe (𝓡 2) (𝓡 n) k F
      {p : aW | p 0 ∈ Ioo (0 : ℝ) c9 ∧ p 1 ∈ Y})
    (hG : Qe (𝓡 2) (𝓡 n) k G
      {p : aW | p 0 ∈ Ioo (0 : ℝ) c9 ∧ p 1 ∈ Y})
    (p8 : ∀ x y, F (g8 (x + c9) y) = F (g8 x y))
    (hleft : EqOn F (fun p => G (p + v))
      {p : aW | p 0 ∈ Ioo (0 : ℝ) half ∧ p 1 ∈ Y})
    (hright : EqOn F (fun p => G (p - v))
      {p : aW | p 0 ∈ Ioo half c9 ∧ p 1 ∈ Y})
    (hzero : ∀ y ∈ Y, F (g8 0 y) = G (g8 half y)) :
    Qe (𝓡 2) (𝓡 n) k F {p : aW | p 1 ∈ Y} := by
  have hP : 0 < c9 := by unfold c9; positivity
  let S : Set aW := {p | p 1 ∈ Y}
  let D : Set aW := {p | p 0 ∈ Ioo (0 : ℝ) c9 ∧ p 1 ∈ Y}
  have uor (p : aW) (hp : p ∈ S) (hp0 : p 0 = 0) :
      ContMDiffWithinAt (𝓡 2) (𝓡 n) k F S p := by
    let O : Set aW := {q | q 0 ∈ Ioo (-half) half}
    have hO : O ∈ 𝓝 p := (isOpen_Ioo.preimage (by fun_prop)).mem_nhds
      (by change -half < p 0 ∧ p 0 < half; rw [hp0]; constructor <;> linarith)
    have hm : MapsTo (fun q : aW => q + v) (S ∩ O) D := by
      intro q hq
      change (q + v) 0 ∈ Ioo (0 : ℝ) c9 ∧ (q + v) 1 ∈ Y
      simp only [PiLp.add_apply, g8, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero]
      have hqx : -half < q 0 ∧ q 0 < half := hq.2
      exact ⟨⟨by linarith [hqx.1], by linarith [hqx.2]⟩, hq.1⟩
    have hs : Ql (𝓡 2) (𝓡 2) k (fun q : aW => q + v) :=
      (contDiff_id.add contDiff_const).contMDiff
    have hc := (hG (p + v) (hm ⟨hp, mem_of_mem_nhds hO⟩)).comp p
      (hs p).contMDiffWithinAt hm
    have hc' := hc.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds hO))
    apply hc'.congr_of_eventuallyEq_of_mem _ hp
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with q hq hqO
    change F q = G (q + v)
    rcases lt_trichotomy (q 0) 0 with hneg | heq | hpos
    · let z := q + g8 c9 0
      have hzx : z 0 ∈ Ioo half c9 := by
        change half < q 0 + c9 ∧ q 0 + c9 < c9
        have hqx : -half < q 0 := hqO.1
        constructor <;> linarith
      have hzy : z 1 ∈ Y := by simpa [S, z, g8] using hq
      have hzF : F z = F q := by
        have he : z = g8 (q 0 + c9) (q 1) := by
          ext i
          fin_cases i <;> simp [z, g8]
        rw [he, p8, oyn]
      have hzG : z - v = q + v := by
        ext i
        fin_cases i <;> simp [z, g8]
        ring
      exact hzF.symm.trans ((hright ⟨hzx, hzy⟩).trans (congrArg G hzG))
    · have c7e : q = g8 0 (q 1) := by
        ext i
        fin_cases i <;> simp [g8, heq]
      have hshift : q + v = g8 half (q 1) := by
        rw [c7e]
        ext i
        fin_cases i <;> simp [g8]
      exact (congrArg F c7e).trans ((hzero _ hq).trans (congrArg G hshift.symm))
    · exact hleft ⟨⟨hpos, hqO.2⟩, hq⟩
  have gsX (p : aW) (hp : p ∈ S) (hx : p 0 ∈ Ico (0 : ℝ) c9) :
      ContMDiffWithinAt (𝓡 2) (𝓡 n) k F S p := by
    by_cases hz : p 0 = 0
    · exact uor p hp hz
    have hxp : p 0 ∈ Ioo (0 : ℝ) c9 :=
      ⟨lt_of_le_of_ne hx.1 (Ne.symm hz), hx.2⟩
    have hO : {q : aW | q 0 ∈ Ioo (0 : ℝ) c9} ∈ 𝓝 p :=
      (isOpen_Ioo.preimage (by fun_prop)).mem_nhds hxp
    exact (hF p ⟨hxp, hp⟩).mono_of_mem_nhdsWithin (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with q hq hqx
      exact ⟨hqx, hq⟩)
  intro p hp
  let j := -toIcoDiv hP 0 (p 0)
  let T := g8 (j • c9) 0
  let q := g8 (toIcoMod hP 0 (p 0)) (p 1)
  have hpoint : T + p = q := by
    ext i
    fin_cases i <;> simp [T, q, j, g8, toIcoMod, neg_smul,
      sub_eq_add_neg, add_comm]
  have hqS : q ∈ S := by simpa [q, S, g8] using hp
  have hqx : q 0 ∈ Ico (0 : ℝ) c9 := toIcoMod_mem_Ico' hP (p 0)
  have hm : MapsTo (fun z : aW => T + z) S S := by
    intro z hz
    simpa [S, T, g8] using hz
  have bWy : (fun z : aW => F (T + z)) = F := by
    funext z
    have hper : Function.Periodic (fun x => F (g8 x (z 1))) c9 :=
      fun x => p8 x (z 1)
    have he : T + z = g8 (z 0 + j • c9) (z 1) := by
      ext i
      fin_cases i <;> simp [T, g8, add_comm]
    rw [he]
    exact (hper.zsmul j (z 0)).trans (congrArg F (oyn z))
  have hs : Ql (𝓡 2) (𝓡 2) k (fun z : aW => T + z) :=
    (contDiff_const.add contDiff_id).contMDiff
  have hc := (hpoint.symm ▸ gsX q hqS hqx).comp p (hs p).contMDiffWithinAt hm
  change ContMDiffWithinAt (𝓡 2) (𝓡 n) k (fun z => F (T + z)) S p at hc
  rw [bWy] at hc
  exact hc
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology Manifold
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qc M]
  [Qf (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)} {c0 c1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
namespace amP
theorem ou7
    (A : amP (n := n) e c0 c1)
    (a : aW) {rho : ℝ} (jD : 0 < rho) (hKS : Metric.closedBall a rho ⊆ S) :
    MemLp (cfN a rho (fun i p => A.column i p)) 2 mu :=
  (k7B isOpen_interior a jD hKS
    (e ∘ A.map) (fun i p => A.column i p) A.a5r
    (fun i => Lp.memLp (A.column i)) A.bIp).2.1
theorem ou8
    (A : amP (n := n) e c0 c1)
    (a : aW) {rho : ℝ} (jD : 0 < rho) (hKS : Metric.closedBall a rho ⊆ S) :
    IntegrableOn (A.czT a rho) (Icc (0 : ℝ) 1) volume := by
  have hz := A.ou7 a jD hKS
  have hi := (memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mp hz
  exact (bO0.integrable_comp_of_integrable hi).integral_prod_right
theorem ou9
    (A : amP (n := n) e c0 c1)
    (Q : M → E →L[ℝ] E →L[ℝ] ℝ) (hQ : Qj Q) (hei : IsEmbedding e)
    {B : ℝ} (hb : ∀ q, ‖Q q‖ ≤ B) (hpos : ∀ q v, 0 ≤ Q q v v)
    {C : ℝ} (hC : 0 ≤ C)
    (atg : ∀ (q : M) (v : E), v ∈ range (mfderiv (𝓡 n) (𝓡 m) e q) →
      ‖v‖ ^ 2 ≤ C * Q q v v)
    (a : aW) {rho : ℝ} (jD : 0 < rho) (hKS : Metric.closedBall a rho ⊆ S) :
    (∫ s in Icc (0 : ℝ) 1, A.czT a rho s) ≤
      4 * C * (A.b5w Q a rho - A.b5w Q a (rho * Real.exp (-1))) := by
  let F := fun p => (Q (A.map p) (A.column 0 p) (A.column 0 p) +
    Q (A.map p) (A.column 1 p) (A.column 1 p)) / 2
  let P := aWn a rho
  let J := fun p : aW => (rho * Real.exp (-p 1)) ^ 2
  let Z := cfN a rho (fun i p => A.column i p)
  have hF : IntegrableOn F (Metric.closedBall a rho) volume :=
    (A.boa Q hQ hei hb).mono_set hKS
  have bxp (p : aW) : 0 ≤ F p :=
    div_nonneg (add_nonneg (hpos _ _) (hpos _ _)) (by norm_num)
  have hz := A.ou7 a jD hKS
  have hzi : IntegrableOn (fun p => ‖Z p‖ ^ 2) S volume :=
    (memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mp hz
  have hwi : IntegrableOn (fun p => J p * F (P p)) S volume :=
    ufL a jD hF
  have ht (i : Fin 2) := k7z a jD
    (ae_restrict_of_ae_restrict_of_subset hKS (A.tangent i))
  have hpoint : ∀ᵐ p ∂mu, ‖Z p‖ ^ 2 ≤ 4 * C * (J p * F (P p)) := by
    filter_upwards [ht 0, ht 1] with p h0 h1
    have hsum := add_le_add
      (atg (A.map (P p)) (A.column 0 (P p)) h0)
      (atg (A.map (P p)) (A.column 1 (P p)) h1)
    calc
      _ ≤ 2 * J p * (‖A.column 0 (P p)‖ ^ 2 + ‖A.column 1 (P p)‖ ^ 2) :=
        ufN a rho (fun i p => A.column i p) p
      _ ≤ 2 * J p * (C * Q (A.map (P p)) (A.column 0 (P p)) (A.column 0 (P p)) +
          C * Q (A.map (P p)) (A.column 1 (P p)) (A.column 1 (P p))) :=
        mul_le_mul_of_nonneg_left hsum (by dsimp [J]; positivity)
      _ = _ := by dsimp only [F]; ring
  have hclosed : (∫ p in Metric.closedBall a rho, F p) -
      (∫ p in Metric.closedBall a (rho * Real.exp (-1)), F p) =
      A.b5w Q a rho - A.b5w Q a (rho * Real.exp (-1)) := by
    unfold b5w
    rw [setIntegral_congr_set (q6.cYd volume a rho),
      setIntegral_congr_set (q6.cYd volume a (rho * Real.exp (-1)))]
  calc
    _ = ∫ p in S, ‖Z p‖ ^ 2 :=
      (fKa (fun p => ‖Z p‖ ^ 2) hzi).symm
    _ ≤ ∫ p in S, 4 * C * (J p * F (P p)) := integral_mono_ae hzi (hwi.const_mul _) hpoint
    _ = 4 * C * ∫ p in S, J p * F (P p) := integral_const_mul _ _
    _ ≤ 4 * C * ((∫ p in Metric.closedBall a rho, F p) -
        ∫ p in Metric.closedBall a (rho * Real.exp (-1)), F p) :=
      mul_le_mul_of_nonneg_left
        (ufM a jD hF bxp) (by positivity)
    _ = _ := by rw [hclosed]
end amP
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff NNReal
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {n : ℕ} {M : Type*} [MetricSpace M]
  [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem ukh
    (g : RiemannianMetric n M) (e : Qp M E)
    (he : Qe (𝓡 n) (𝓡 n) 1 e e.source)
    (hei : Qe (𝓡 n) (𝓡 n) 1 e.symm e.target)
    (f : Plane → M) {O V K : Set Plane} (hO : IsOpen O) (hV : IsOpen V)
    (hf : Qh f O) (hfV : MapsTo f V e.source)
    {L : ℝ≥0} (jU : Jd L (e ∘ f) V)
    {rho : Plane → ℝ} (jD : Qg ℝ ∞ rho)
    (hcompact : Qw rho) (hrange : ∀ x, rho x ∈ Icc 0 1)
    (hsupp : tsupport rho ⊆ V) (hK : MeasurableSet K) (hCK : tsupport rho ⊆ K)
    (aeW : IntegrableOn (abV g f) K) {eps : ℝ} (oQ : 0 < eps) :
    ∃ F : Plane → M, ∃ B : ℝ≥0,
      Qh F O ∧ Jd B (e ∘ F) V ∧ MapsTo F V e.source ∧
      (∀ x, x ∉ tsupport rho → F =ᶠ[𝓝 x] f) ∧
      (∀ x, Qy (𝓡 2) (𝓡 n) 1 f x → Qy (𝓡 2) (𝓡 n) 1 F x) ∧
      (∀ x, rho =ᶠ[𝓝 x] 1 → Qy (𝓡 2) (𝓡 n) 1 F x) ∧
      (∀ x, dist (F x) (f x) < eps) ∧
      IntegrableOn (abV g F) K ∧
      (∫ x in K, abV g F x) < (∫ x in K, abV g f x) + eps := by
  obtain ⟨G, B, hGc, hGl, eMV, hGa, hGp, hGs, hGv, hGI, hGA⟩ :=
    uk9 g e he hei f hO hV hf hfV jU
      jD hcompact hrange hsupp
  have cQ := hGA.eventually (gt_mem_nhds (show
    (∫ x in tsupport rho, abV g f x) <
      (∫ x in tsupport rho, abV g f x) + eps by linarith))
  obtain ⟨j, hjv, hja⟩ := ((Metric.tendstoUniformly_iff.mp hGv) eps oQ).and cQ |>.exists
  have hdiff : EqOn (abV g (G j)) (abV g f) (K \ tsupport rho) :=
    fun x hx => cOx g (hGa j x hx.2)
  have ulh : IntegrableOn (abV g (G j)) (K \ tsupport rho) := by
    apply (aeW.mono_set sdiff_subset).congr
    filter_upwards [ae_restrict_mem (hK.diff hcompact.measurableSet)] with x hx
    exact (hdiff hx).symm
  have oxc : IntegrableOn (abV g (G j)) K := by
    simpa only [sdiff_union_of_subset hCK] using ulh.union (hGI j)
  have hdecomp (w : Plane → M) (hw : IntegrableOn (abV g w) K) :
      (∫ x in K, abV g w x) =
        (∫ x in K \ tsupport rho, abV g w x) +
          ∫ x in tsupport rho, abV g w x := by
    simpa only [sdiff_union_of_subset hCK] using
      setIntegral_union disjoint_sdiff_self_left hcompact.measurableSet
        (hw.mono_set sdiff_subset) (hw.mono_set hCK)
  refine ⟨G j, B, hGc j, hGl j, eMV j, hGa j, hGp j, hGs j,
    (fun x => (dist_comm _ _).trans_lt (hjv x)), oxc, ?_⟩
  rw [hdecomp (G j) oxc, hdecomp f aeW,
    setIntegral_congr_fun (hK.diff hcompact.measurableSet) hdiff]
  linarith
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter VectorField
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {g : RiemannianMetric 2 Plane}
theorem ulb {e : Plane → Plane} {lambda : Plane → ℝ}
    {x : Plane} (aaY : 0 < lambda x)
    (d7 : ∀ v w : Plane,
      g.c7 e x v w = lambda x * inner ℝ v w) :
    g.zR e x = lambda x := by
  unfold RiemannianMetric.zR
  have hM : (Matrix.of fun i j : Fin 2 => g.inner (e x)
      (mfderiv (𝓡 2) (𝓡 2) e x (EuclideanSpace.basisFun (Fin 2) ℝ i))
      (mfderiv (𝓡 2) (𝓡 2) e x (EuclideanSpace.basisFun (Fin 2) ℝ j))) =
      lambda x • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    change g.c7 e x _ _ = _
    rw [d7]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    exact congrArg (fun t : ℝ => lambda x * t)
      ((EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_ite i j)
  rw [hM]
  simpa using Real.sqrt_sq aaY.le
theorem ulc (D : aO g)
    (e : Qp Plane Plane)
    (he : Qe (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qe (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    {lambda : Plane → ℝ} {x : Plane} (hx : x ∈ e.source)
    (aaY : 0 < lambda x)
    (d7 : ∀ v w : Plane,
      g.c7 e x v w = lambda x * inner ℝ v w)
    {u : Plane → ℝ} (hu : Qy (𝓡 2) 𝓘(ℝ, ℝ) ∞ u (e x)) (i : Fin 2) :
    g.zR e x *
      WithLp.ofLp (mpullback (𝓡 2) (𝓡 2) e (D.gradient u) x) i =
      fderiv ℝ (u ∘ e) x (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  have hD : e.MDifferentiable (𝓡 2) (𝓡 2) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hA : (mfderiv (𝓡 2) (𝓡 2) e x).IsInvertible := ⟨hD.mfderiv hx, rfl⟩
  have oR : g.c7 e x
      (mpullback (𝓡 2) (𝓡 2) e (D.gradient u) x) = fderiv ℝ (u ∘ e) x := by
    ext v
    change g.inner (e x) (mfderiv (𝓡 2) (𝓡 2) e x
      ((mfderiv (𝓡 2) (𝓡 2) e x).inverse (D.gradient u (e x))))
      (mfderiv (𝓡 2) (𝓡 2) e x v) = _
    rw [hA.self_apply_inverse, D.aha]
    have h := congrArg (fun L => L v) (mvfderiv_comp x
      (hu.mdifferentiableAt (by simp)) (hD.mdifferentiableAt hx))
    simp only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace,
      ContinuousLinearMap.comp_apply] at h
    convert! h.symm using 1
    simp only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace,
      ContinuousLinearMap.comp_apply]
  rw [ulb aaY d7]
  have hi := congrArg (fun L : Plane →L[ℝ] ℝ => L (EuclideanSpace.basisFun (Fin 2) ℝ i))
    oR
  rw [d7, EuclideanSpace.inner_basisFun_real] at hi
  exact hi
theorem ukd (D : aO g)
    (e : Qp Plane Plane)
    (he : Qe (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qe (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    {lambda : Plane → ℝ} (aaY : ∀ x ∈ e.source, 0 < lambda x)
    (d7 : ∀ x ∈ e.source, ∀ v w : Plane,
      g.c7 e x v w = lambda x * inner ℝ v w)
    {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ}
    (hu : Qe (𝓡 2) 𝓘(ℝ, ℝ) ∞ u U)
    (ab7 : ∀ x ∈ U, D.laplacian u x = 0) :
    InnerProductSpace.HarmonicOnNhd (u ∘ e) (e.source ∩ e ⁻¹' U) := by
  let S := e.source ∩ e ⁻¹' U
  have hS : IsOpen S := e.continuousOn.isOpen_inter_preimage e.open_source hU
  have hus : Qd ℝ ∞ (u ∘ e) S := contMDiffOn_iff_contDiffOn.mp
    (hu.comp (he.mono inter_subset_left) (fun _ hx => hx.2))
  have hsum (x : Plane) (hx : x ∈ S) :
      ∑ i : Fin 2, fderiv ℝ (fderiv ℝ (u ∘ e)) x
        (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i) = 0 := by
    have hxU := hu.contMDiffAt (hU.mem_nhds hx.2)
    have hdiv := D.e9Q e he hei hx.1 hxU
    rw [ab7 _ hx.2, mul_zero] at hdiv
    rw [hdiv]
    apply Finset.sum_congr rfl
    intro i _
    have aqc : (fun y => g.zR e y *
        WithLp.ofLp (mpullback (𝓡 2) (𝓡 2) e (D.gradient u) y) i) =ᶠ[𝓝 x]
        (fun y => fderiv ℝ (u ∘ e) y (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
      filter_upwards [hS.mem_nhds hx] with y hy
      exact ulc D e he hei hy.1 (aaY y hy.1) (d7 y hy.1)
        (hu.contMDiffAt (hU.mem_nhds hy.2)) i
    rw [aqc.fderiv_eq]
    have uld := (hus.contDiffAt (hS.mem_nhds hx)).fderiv_right (m := ∞) (by simp)
    have hud := uld.differentiableAt (by simp)
    rw [fderiv_clm_apply hud (differentiableAt_const _)]
    simp
  intro x hx
  refine ⟨(hus.contDiffAt (hS.mem_nhds hx)).of_le (by norm_cast : (2 : ℕ∞ω) ≤ ∞), ?_⟩
  filter_upwards [hS.mem_nhds hx] with y hy
  simpa only [Pi.zero_apply,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (u ∘ e) (EuclideanSpace.basisFun (Fin 2) ℝ),
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] using hsum y hy
end PoincareMT.agK
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qc M] [T2Space M]
  [SecondCountableTopology M]
  [Qf lQ M] [Qi (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Set.Icc a b)}
  {G : bbY F}
theorem ub5
    (dAc : eK7.{u})
    (hcompact : Qn (Set.univ : Set M))
    (analytic : d44 F G) :
    jul F G := by
  apply ub6 dAc hcompact analytic
  intro Gamma aag zeta axi
  exact (oto (F.metric a) (F.connection a)
    hcompact).h5e Gamma aag zeta axi
theorem ubP
    (dAc : eK7.{u})
    (hcompact : Qn (Set.univ : Set M))
    (flow : gtS F)
    (analytic : d44 F flow.geometry) :
    Nonempty (cln F) := by
  let approximation := ub5 dAc hcompact
    analytic
  let disks : ∀ circumference (h : 0 < circumference), ∀ t ∈ Set.Icc a b,
      d51 (flow.geometry.product circumference h) t :=
    fun circumference h t ht => ub7
      (flow.geometry.product circumference h) t
  let gtH := ub8 flow.geometry hcompact
  exact ub9 flow approximation disks gtH
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem dQc : Qn ap4 := by
  have hclosed : IsClosed ap4 :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  apply (isCompact_closedBall (0 : d6) 2).of_isClosed_subset hclosed
  intro p hp
  simpa only [Metric.mem_closedBall, dist_zero_right] using hp.2
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT
theorem lda
    {gamma : ℝ → d6} (hg : Qg ℝ ∞ gamma)
    (L : d6 ≃L[ℝ] (ℝ × ℝ)) (G : Qp ℝ ℝ)
    {f : ℝ → ℝ} (hG : Qd ℝ ∞ G G.source)
    (hf : Qd ℝ ∞ f G.target) (hmono : StrictMonoOn G G.source)
    (r7 : ∀ t ∈ G.source, L (gamma t) = (G t, f (G t)))
    {t : ℝ} (ht : t ∈ G.source) (l7 : deriv gamma t ≠ 0) : 0 < deriv G t := by
  have aks := fK3 hg L G hG hf r7 ht
  have hnonneg : 0 ≤ deriv G t := by
    rw [← derivWithin_of_isOpen G.open_source ht]
    exact hmono.monotoneOn.derivWithin_nonneg
  have hne : deriv G t ≠ 0 := by
    intro hz
    apply l7
    apply L.injective
    rw [aks, hz, zero_smul, map_zero]
  exact lt_of_le_of_ne hnonneg hne.symm
theorem oEA
    {gamma : ℝ → d6} (hg : Qg ℝ ∞ gamma)
    (L : d6 ≃L[ℝ] (ℝ × ℝ)) (G : Qp ℝ ℝ)
    {f : ℝ → ℝ} (hG : Qd ℝ ∞ G G.source)
    (hf : Qd ℝ ∞ f G.target) (hmono : StrictMonoOn G G.source)
    (r7 : ∀ t ∈ G.source, L (gamma t) = (G t, f (G t)))
    {t : ℝ} (ht : t ∈ G.source) (l7 : deriv gamma t ≠ 0)
    (ell : d6 →L[ℝ] ℝ) (terminal : Bool)
    (hsign : if terminal then ell (deriv gamma t) < 0 else 0 < ell (deriv gamma t)) :
    if terminal then (ell.comp L.symm.toContinuousLinearMap) (1, deriv f (G t)) < 0
      else 0 < (ell.comp L.symm.toContinuousLinearMap) (1, deriv f (G t)) := by
  have hd := lda hg L G hG hf hmono r7 ht l7
  have aks := fK3 hg L G hG hf r7 ht
  have heq : ell (deriv gamma t) =
      deriv G t * (ell.comp L.symm.toContinuousLinearMap) (1, deriv f (G t)) := by
    simpa only [L.symm_apply_apply, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe] using congrArg (fun v => ell (L.symm v)) aks
  rw [heq] at hsign
  cases terminal
  · exact (mul_pos_iff_of_pos_left hd).mp hsign
  · exact neg_of_mul_neg_right hsign hd.le
theorem uDq
    {gamma : ℝ → d6} (hg : Qg ℝ ∞ gamma)
    {a b : ℝ} (hab : a < b) (l7 : ∀ t ∈ Icc a b, deriv gamma t ≠ 0)
    (L : d6 ≃L[ℝ] (ℝ × ℝ)) (G : Qp ℝ ℝ)
    {f : ℝ → ℝ} (hG : Qd ℝ ∞ G G.source)
    (hf : Qd ℝ ∞ f G.target) (hmono : StrictMonoOn G G.source)
    (hI : Icc a b ⊆ G.source)
    (r7 : ∀ t ∈ G.source, L (gamma t) = (G t, f (G t)))
    (himage : G '' Icc a b = Icc (G a) (G b))
    {C : Set d6} (hC : IsClosed C)
    (kO : ∀ t ∈ Ioo a b, gamma t ∉ C)
    (da db : d6)
    (P : aF9 f (G a) (G b) (L da).1 (L da).2 (L db).1 (L db).2)
    (cs5 cs6 : d6 →L[ℝ] ℝ)
    (dAD : cs5 da = 0) (bkA : cs6 db = 0)
    (d6T : 0 < cs5 (deriv gamma a)) (d6U : cs6 (deriv gamma b) < 0)
    {WA WB : Set d6} (hWA : IsOpen WA) (hWB : IsOpen WB)
    (haW : gamma a ∈ WA) (hbW : gamma b ∈ WB)
    (eNx : ∀ z ∈ C ∩ WA, cs5 (z - gamma a) ≤ 0)
    (cQJ : ∀ z ∈ C ∩ WB, cs6 (z - gamma b) ≤ 0) :
    ∃ delta > 0, delta ≤ P.radius ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, |z| < delta →
        (t, z) ∈ (P.aIh L.symm G.open_target hf).source) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z : ℝ, |z| < delta →
        P.aIh L.symm G.open_target hf (t, z) ∉ C := by
  have ha := hI (left_mem_Icc.mpr hab.le)
  have hb := hI (right_mem_Icc.mpr hab.le)
  have hGI : Icc (G a) (G b) ⊆ G.target := by
    rw [← himage]
    rintro _ ⟨t, ht, rfl⟩
    exact G.map_source (hI ht)
  have bqC : ∀ x ∈ Ioo (G a) (G b), (x, f x) ∉ L '' C := by
    intro x hx hmem
    obtain ⟨t, ht, rfl⟩ := himage.symm ▸ Ioo_subset_Icc_self hx
    have hat : a < t := by
      by_contra hn
      have heq : t = a := le_antisymm (le_of_not_gt hn) ht.1
      exact (ne_of_lt hx.1) (congrArg G heq.symm)
    have htb : t < b := by
      by_contra hn
      have heq : t = b := le_antisymm ht.2 (le_of_not_gt hn)
      exact (ne_of_lt hx.2) (congrArg G heq)
    obtain ⟨u, hu, heq⟩ := hmem
    have htu : gamma t = u := L.injective ((r7 t (hI ht)).trans heq.symm)
    exact kO t ⟨hat, htb⟩ (htu.symm ▸ hu)
  let mA := cs5.comp L.symm.toContinuousLinearMap
  let mB := cs6.comp L.symm.toContinuousLinearMap
  have hka : mA ((L da).1, (L da).2) = 0 := by
    simpa only [mA, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Prod.eta, L.symm_apply_apply] using dAD
  have hkb : mB ((L db).1, (L db).2) = 0 := by
    simpa only [mB, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Prod.eta, L.symm_apply_apply] using bkA
  have hta : 0 < mA (1, deriv f (G a)) := oEA
    hg L G hG hf hmono r7 ha (l7 a (left_mem_Icc.mpr hab.le)) cs5 false d6T
  have htb : mB (1, deriv f (G b)) < 0 := oEA
    hg L G hG hf hmono r7 hb (l7 b (right_mem_Icc.mpr hab.le)) cs6 true d6U
  have hsa : ∀ q ∈ (L '' C) ∩ (L '' WA), mA (q - (G a, f (G a))) ≤ 0 := by
    rintro q ⟨⟨u, hu, rfl⟩, v, hv, hvu⟩
    have huW : u ∈ WA := L.injective hvu ▸ hv
    change cs5 (L.symm (L u - (G a, f (G a)))) ≤ 0
    rw [← r7 a ha, ← map_sub, L.symm_apply_apply]
    exact eNx u ⟨hu, huW⟩
  have hsb : ∀ q ∈ (L '' C) ∩ (L '' WB), mB (q - (G b, f (G b))) ≤ 0 := by
    rintro q ⟨⟨u, hu, rfl⟩, v, hv, hvu⟩
    have huW : u ∈ WB := L.injective hvu ▸ hv
    change cs6 (L.symm (L u - (G b, f (G b)))) ≤ 0
    rw [← r7 b hb, ← map_sub, L.symm_apply_apply]
    exact cQJ u ⟨hu, huW⟩
  obtain ⟨delta, hdelta, oEB, hsource, aDB, _⟩ := P.oEC
    G.open_target hf (hmono ha hb hab) hGI (L.toHomeomorph.isClosedMap C hC) bqC
    mA mB hka hkb hta htb
    (L.toHomeomorph.isOpenMap WA hWA) (L.toHomeomorph.isOpenMap WB hWB)
    ⟨gamma a, haW, r7 a ha⟩ ⟨gamma b, hbW, r7 b hb⟩ hsa hsb
  refine ⟨delta, hdelta, oEB, fun t ht z hz => ⟨hsource t ht z hz, mem_univ _⟩, ?_⟩
  intro t ht z hz hmem
  apply aDB t ht z hz
  refine ⟨P.aIh L.symm G.open_target hf (t, z), hmem, ?_⟩
  rw [P.eNA]
  exact L.apply_symm_apply _
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT
theorem uHn
    {alpha beta : ℝ → d6}
    (ha : ContDiff ℝ ∞ alpha) (hb : ContDiff ℝ ∞ beta)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (v w : d6)
    (hpa : ∀ t ∈ Icc a b, 0 < inner ℝ v (deriv alpha t))
    (hpb : ∀ t ∈ Icc c d, 0 < inner ℝ v (deriv beta t))
    (hta : ∀ t ∈ Icc a b, 0 < inner ℝ (ajJ (deriv alpha t)) w)
    (htb : ∀ t ∈ Icc c d, 0 < inner ℝ (ajJ (deriv beta t)) w)
    (j6 : alpha b = beta c)
    (nZ : ∀ s ∈ Icc a b, ∀ t ∈ Icc c d,
      alpha s = beta t → s = b ∧ t = c) :
    ∃ (L R : d6 ≃L[ℝ] (ℝ × ℝ))
      (G H : OpenPartialHomeomorph ℝ ℝ) (f g : ℝ → ℝ)
      (hf : ContDiffOn ℝ ∞ f G.target) (hg : ContDiffOn ℝ ∞ g H.target)
      (P : aF9 f (G a) (G b) (L w).1 (L w).2 (L w).1 (L w).2)
      (Q : aF9 g (H c) (H d) (R w).1 (R w).2 (R w).1 (R w).2),
      let S := P.aIh L.symm G.open_target hf
      let T := Q.aIh R.symm H.open_target hg
      ∃ delta > 0, delta ≤ P.radius ∧ delta ≤ Q.radius ∧
        (Icc a b ⊆ G.source ∧ StrictMonoOn G G.source ∧
          ContDiffOn ℝ ∞ G G.source ∧
          (∀ t ∈ G.source, L (alpha t) = (G t, f (G t))) ∧
          G '' Icc a b = Icc (G a) (G b) ∧ Icc (G a) (G b) ⊆ G.target) ∧
        (Icc c d ⊆ H.source ∧ StrictMonoOn H H.source ∧
          ContDiffOn ℝ ∞ H H.source ∧
          (∀ t ∈ H.source, R (beta t) = (H t, g (H t))) ∧
          H '' Icc c d = Icc (H c) (H d) ∧ Icc (H c) (H d) ⊆ H.target) ∧
        ((fun t => S (t, 0)) '' Icc (0 : ℝ) 1 = alpha '' Icc a b) ∧
        ((fun t => T (t, 0)) '' Icc (0 : ℝ) 1 = beta '' Icc c d) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
          ∀ z y : ℝ, |z| < delta → |y| < delta →
            (t, z) ∈ S.source ∧ (s, y) ∈ T.source ∧
              (S (t, z) = T (s, y) → t = 1 ∧ s = 0)) ∧
        ∀ h k : ℝ → ℝ,
          (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ h t ∧ h t < delta) →
          (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ k t ∧ k t < delta) →
          ∀ r : ℝ, 0 ≤ r → r ∈ P.right.parameter.source → r ∈ Q.left.parameter.source →
            h 1 = P.right.parameter r → k 0 = Q.left.parameter r →
            S '' {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ h q.1} ∩
              T '' {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ k q.1} =
                segment ℝ (alpha b) (alpha b + r • w) := by
  obtain ⟨L, G, f, hI, hG, hGs, hf, r7, himage, htarget, adx, ⟨P⟩⟩ :=
    lb5 ha hab hpa (fun _ => w) hta
  obtain ⟨R, H, g, hJ, hH, hHs, hg, cZ8, bgY, dAB, oFl, ⟨Q⟩⟩ :=
    lb5 hb hcd hpb (fun _ => w) htb
  have haG := hI (left_mem_Icc.mpr hab.le)
  have hbG := hI (right_mem_Icc.mpr hab.le)
  have hcH := hJ (left_mem_Icc.mpr hcd.le)
  have hdH := hJ (right_mem_Icc.mpr hcd.le)
  have hbase : ∀ x ∈ Icc (G a) (G b), ∀ y ∈ Icc (H c) (H d),
      L.symm (x, f x) = R.symm (y, g y) → x = G b ∧ y = H c := by
    intro x hx y hy heq
    obtain ⟨s, hs, rfl⟩ := (himage ▸ hx : x ∈ G '' Icc a b)
    obtain ⟨t, ht, rfl⟩ := (bgY ▸ hy : y ∈ H '' Icc c d)
    rw [← r7 s (hI hs), ← cZ8 t (hJ ht),
      L.symm_apply_apply, R.symm_apply_apply] at heq
    obtain ⟨rfl, rfl⟩ := nZ s hs t ht heq
    exact ⟨rfl, rfl⟩
  have hp : L.symm (G b, f (G b)) = alpha b := by
    rw [← r7 b hbG, L.symm_apply_apply]
  have hq : R.symm (H c, g (H c)) = beta c := by
    rw [← cZ8 c hcH, R.symm_apply_apply]
  obtain ⟨delta, hdelta, hdP, hdQ, hsep, hinter⟩ :=
    uHo P Q L.symm R.symm
      G.open_target hf H.open_target hg (hG haG hbG hab) htarget
      (hH hcH hdH hcd) dAB (by rw [hp, hq, j6])
      (by simp only [Prod.eta, L.symm_apply_apply, R.symm_apply_apply]) hbase
      (innerSL ℝ (-ajJ w))
      (by
        simp only [Prod.eta, L.symm_apply_apply]
        change inner ℝ (-ajJ w) w = 0
        exact (adx b (right_mem_Icc.mpr hab.le)).2.1)
      (adx b (right_mem_Icc.mpr hab.le)).2.2
      (oFl c (left_mem_Icc.mpr hcd.le)).2.2
  refine ⟨L, R, G, H, f, g, hf, hg, P, Q, delta, hdelta, hdP, hdQ,
    ⟨hI, hG, hGs, r7, himage, htarget⟩,
    ⟨hJ, hH, hHs, cZ8, bgY, dAB⟩, ?_, ?_, hsep, ?_⟩
  · exact feS L G hf hI (hG haG hbG hab).le
      r7 himage P
  · exact feS R H hg hJ (hH hcH hdH hcd).le
      cZ8 bgY Q
  · intro h k hh hk r hr hrP hrQ dQo jxo
    simpa only [hp, Prod.eta, L.symm_apply_apply] using
      hinter h k hh hk r hr hrP hrQ dQo jxo
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
namespace PoincareMT
theorem uIF
    (N : ajz)
    {e : d6 → d6} {Omega : Set d6}
    (aoV : IsOpen Omega) (cz8 : (0 : d6) ∈ Omega)
    (he : Qe (𝓡 2) (𝓡 2) ∞ e Omega)
    (d7 : ∀ v w : d6,
      N.metric.inner (e 0) (mfderiv (𝓡 2) (𝓡 2) e 0 v)
        (mfderiv (𝓡 2) (𝓡 2) e 0 w) = inner ℝ v w)
    (ow : ∀ v ∈ Omega, N.metric.og (fun t : ℝ => e (t • v))
      {t : ℝ | t • v ∈ Omega})
    (ab8 : ∀ v ∈ Omega, ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ Omega)
    {v theta : d6} {s : ℝ} (hv : v ∈ Omega) (aZy : v ≠ 0)
    (lX : ‖theta‖ = 1) (hs : 0 < s) (hsv : s • theta ∈ Omega)
    (hpoint : e v = e (s • theta))
    (axW : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc 0 s,
      e (t • v) = e (u • theta) → (t = 0 ∧ u = 0) ∨ (t = 1 ∧ u = s)) :
    ∃ alpha beta : ℝ → d6,
      Qg ℝ ∞ alpha ∧ Qg ℝ ∞ beta ∧
      N.metric.og alpha (Icc 0 ‖v‖) ∧ N.metric.og beta (Icc 0 s) ∧
      (∀ t ∈ Icc 0 ‖v‖, N.metric.inner (alpha t) (deriv alpha t) (deriv alpha t) = 1) ∧
      (∀ t ∈ Icc 0 s, N.metric.inner (beta t) (deriv beta t) (deriv beta t) = 1) ∧
      alpha 0 = e 0 ∧ beta 0 = e 0 ∧ alpha ‖v‖ = e v ∧ beta s = e v ∧
      (∀ t ∈ Icc 0 ‖v‖, alpha t = e ((t / ‖v‖) • v)) ∧
      (∀ t ∈ Icc 0 s, beta t = e (t • theta)) ∧
      (∀ t ∈ Icc 0 ‖v‖, ∀ u ∈ Icc 0 s,
        alpha t = beta u → (t = 0 ∧ u = 0) ∨ (t = ‖v‖ ∧ u = s)) ∧
      deriv alpha ‖v‖ = fderiv ℝ e v (‖v‖⁻¹ • v) ∧
      deriv beta s = fderiv ℝ e (s • theta) theta := by
  have hell : 0 < ‖v‖ := norm_pos_iff.mpr aZy
  have h98 : ‖s • theta‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg hs.le, lX, mul_one]
  have hsne : s • theta ≠ 0 := by
    intro hz
    exact hs.ne' (by simpa only [hz, norm_zero] using h98.symm)
  obtain ⟨alpha, ha, hga, hua, ha0, haT, hav, _, had⟩ :=
    lbV N aoV cz8 he
      d7 ow ab8 hv aZy
  obtain ⟨beta, hb, hgb, hub, hb0, hbT, hbv, _, hbd⟩ :=
    lbV N aoV cz8 he
      d7 ow ab8 hsv hsne
  rw [h98] at hgb hub hbT hbv hbd
  have aam (t : ℝ) (ht : t ∈ Icc 0 s) : beta t = e (t • theta) := by
    simpa only [smul_smul, div_mul_cancel₀ _ hs.ne'] using hbv t ht
  refine ⟨alpha, beta, ha, hb, hga, hgb, hua, hub, ha0, hb0, haT,
    hbT.trans hpoint.symm, hav, aam, ?_, had, ?_⟩
  · intro t ht u hu nZ
    have jg : t / ‖v‖ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 hell.le, (div_le_one hell).mpr ht.2⟩
    rcases axW _ jg u hu ((hav t ht).symm.trans (nZ.trans (aam u hu))) with h | h
    · exact Or.inl ⟨(div_eq_zero_iff.mp h.1).resolve_right hell.ne', h.2⟩
    · exact Or.inr ⟨(div_eq_one_iff_eq hell.ne').mp h.1, h.2⟩
  · simpa only [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] using hbd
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
theorem oHL
    {alpha beta : ℝ → d6}
    (ha : Qg ℝ ∞ alpha) (hb : Qg ℝ ∞ beta)
    {A B c eta : ℝ} (jh : 0 < eta) (hc : 0 < c)
    (j6 : alpha A = beta B) (hreg : deriv alpha A ≠ 0)
    (aks : deriv beta B = c • deriv alpha A) :
    ∃ epsilon > 0, epsilon < eta ∧
      (∀ t ∈ Icc (A - epsilon) A,
        0 < inner ℝ (deriv alpha A) (deriv alpha t) ∧
        0 < inner ℝ (ajJ (deriv alpha t)) (ajJ (deriv alpha A))) ∧
      (∀ t ∈ Icc B (B + epsilon),
        0 < inner ℝ (deriv alpha A) (deriv beta t) ∧
        0 < inner ℝ (ajJ (deriv beta t)) (ajJ (deriv alpha A))) ∧
      InjOn alpha (Icc (A - epsilon) A) ∧ InjOn beta (Icc B (B + epsilon)) ∧
      ∀ s ∈ Icc (A - epsilon) A, ∀ t ∈ Icc B (B + epsilon),
        alpha s = beta t → s = A ∧ t = B := by
  have hac : Qj (deriv alpha) := (contDiff_infty_iff_deriv.mp ha).2.continuous
  have hbc : Qj (deriv beta) := (contDiff_infty_iff_deriv.mp hb).2.continuous
  have hv : 0 < inner ℝ (deriv alpha A) (deriv alpha A) := real_inner_self_pos.mpr hreg
  have hw : 0 < inner ℝ (ajJ (deriv alpha A)) (ajJ (deriv alpha A)) := by
    apply real_inner_self_pos.mpr
    intro hz
    exact hreg (ajJ.injective (by simpa using hz))
  let P : Set ℝ := {s |
    (0 < inner ℝ (deriv alpha A) (deriv alpha (A + s)) ∧
      0 < inner ℝ (ajJ (deriv alpha (A + s))) (ajJ (deriv alpha A))) ∧
    (0 < inner ℝ (deriv alpha A) (deriv beta (B + s)) ∧
      0 < inner ℝ (ajJ (deriv beta (B + s))) (ajJ (deriv alpha A)))}
  have hP : IsOpen P := by
    have hca : Qj (fun s : ℝ => deriv alpha (A + s)) :=
      hac.comp (continuous_const.add continuous_id)
    have hcb : Qj (fun s : ℝ => deriv beta (B + s)) :=
      hbc.comp (continuous_const.add continuous_id)
    have hpa := isOpen_lt (continuous_const (y := (0 : ℝ)))
      ((continuous_const (y := deriv alpha A)).inner hca)
    have hta := isOpen_lt (continuous_const (y := (0 : ℝ)))
      ((ajJ.continuous.comp hca).inner
        (continuous_const (y := ajJ (deriv alpha A))))
    have hpb := isOpen_lt (continuous_const (y := (0 : ℝ)))
      ((continuous_const (y := deriv alpha A)).inner hcb)
    have htb := isOpen_lt (continuous_const (y := (0 : ℝ)))
      ((ajJ.continuous.comp hcb).inner
        (continuous_const (y := ajJ (deriv alpha A))))
    exact (hpa.inter hta).inter (hpb.inter htb)
  have hzero : (0 : ℝ) ∈ P := by
    refine ⟨⟨by simpa using hv, by simpa using hw⟩, ?_, ?_⟩
    · simp only [add_zero, aks, real_inner_smul_right]
      exact mul_pos hc hv
    · simp only [add_zero, aks, map_smul, real_inner_smul_left]
      exact mul_pos hc hw
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hP.mem_nhds hzero)
  let epsilon := min eta r / 2
  have he : 0 < epsilon := half_pos (lt_min jh hr)
  have ia4 : epsilon < min eta r := half_lt_self (lt_min jh hr)
  have fMd : epsilon < eta := ia4.trans_le (min_le_left _ _)
  have her : epsilon < r := ia4.trans_le (min_le_right _ _)
  have cQ (s : ℝ) (hs : |s| ≤ epsilon) : s ∈ P := by
    apply hball
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hs.trans_lt her
  have hleft (t : ℝ) (ht : t ∈ Icc (A - epsilon) A) :
      0 < inner ℝ (deriv alpha A) (deriv alpha t) ∧
      0 < inner ℝ (ajJ (deriv alpha t)) (ajJ (deriv alpha A)) := by
    have hs := (cQ (t - A) (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)).1
    simpa only [add_sub_cancel] using hs
  have hright (t : ℝ) (ht : t ∈ Icc B (B + epsilon)) :
      0 < inner ℝ (deriv alpha A) (deriv beta t) ∧
      0 < inner ℝ (ajJ (deriv beta t)) (ajJ (deriv alpha A)) := by
    have hs := (cQ (t - B) (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2
    simpa only [add_sub_cancel] using hs
  let f : ℝ → ℝ := fun t => inner ℝ (deriv alpha A) (alpha t)
  let g : ℝ → ℝ := fun t => inner ℝ (deriv alpha A) (beta t)
  have hfd (t : ℝ) : deriv f t = inner ℝ (deriv alpha A) (deriv alpha t) := by
    simpa only [inner_zero_left, add_zero] using
      ((hasDerivAt_const t (deriv alpha A)).inner ℝ
      ((ha.differentiable (by simp)) t).hasDerivAt).deriv
  have hgd (t : ℝ) : deriv g t = inner ℝ (deriv alpha A) (deriv beta t) := by
    simpa only [inner_zero_left, add_zero] using
      ((hasDerivAt_const t (deriv alpha A)).inner ℝ
      ((hb.differentiable (by simp)) t).hasDerivAt).deriv
  have hfc : Qj f := continuous_const.inner ha.continuous
  have hgc : Qj g := continuous_const.inner hb.continuous
  have hfm : StrictMonoOn f (Icc (A - epsilon) A) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hfc.continuousOn
      (fun t ht => by rw [hfd]; exact (hleft t (interior_subset ht)).1)
  have hgm : StrictMonoOn g (Icc B (B + epsilon)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hgc.continuousOn
      (fun t ht => by rw [hgd]; exact (hright t (interior_subset ht)).1)
  have bso : A ∈ Icc (A - epsilon) A := ⟨by linarith, le_rfl⟩
  have a5y : B ∈ Icc B (B + epsilon) := ⟨le_rfl, by linarith⟩
  have hfg : f A = g B := congrArg (inner ℝ (deriv alpha A)) j6
  refine ⟨epsilon, he, fMd, hleft, hright, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    exact hfm.injOn hs ht (congrArg (inner ℝ (deriv alpha A)) hst)
  · intro s hs t ht hst
    exact hgm.injOn hs ht (congrArg (inner ℝ (deriv alpha A)) hst)
  · intro s hs t ht hst
    have hval : f s = g t := congrArg (inner ℝ (deriv alpha A)) hst
    have hle := hfm.monotoneOn hs bso hs.2
    have hle' := hgm.monotoneOn a5y ht ht.1
    exact ⟨hfm.injOn hs bso (by linarith), hgm.injOn ht a5y (by linarith)⟩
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
private theorem uCL
    {f : ℝ → ℝ} {v : ℝ} (hf : Qm f v 0) (hzero : f 0 = 0) (hv : 0 < v) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < f r := by
  have hs := hf.tendsto_slope_zero_right.eventually_const_lt hv
  filter_upwards [hs, self_mem_nhdsWithin] with r hr hrpos
  have cz9 : 0 < r := hrpos
  simp only [zero_add, hzero, sub_zero, smul_eq_mul] at hr
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr cz9)).mp hr
theorem uCM
    {gamma : ℝ → d6} (hg : Qg ℝ ∞ gamma) {T p : ℝ}
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    {U : Set d6} (hU : IsOpen U)
    (cW : frontier U = gamma '' Icc 0 T)
    (acX : ∀ t ∈ Ioo (0 : ℝ) T, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      gamma t + r • ajJ (deriv gamma t) ∈ U)
    (hp : p ∈ Ioo (0 : ℝ) T) {w : d6}
    (hw : 0 < inner ℝ (ajJ (deriv gamma p)) w) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), gamma p + r • w ∈ U := by
  let a := p / 2
  let b := (p + T) / 2
  have ha : 0 < a := half_pos hp.1
  have hap : a < p := half_lt_self hp.1
  have hpb : p < b := by dsimp [b]; linarith [hp.2]
  have hb : b < T := by dsimp [b]; linarith [hp.2]
  have hab : a ≤ b := (hap.trans hpb).le
  have haT : a < T := hap.trans hp.2
  obtain ⟨delta, hdelta, H, hmap, _, _, ad6⟩ :=
    uCN hg j6 hinj hab ha hb
      (fun t ht => l7 t ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩)
      hU cW (acX a ⟨ha, haT⟩)
  have hpab : p ∈ Icc a b := ⟨hap.le, hpb.le⟩
  have hps : (p, (0 : ℝ)) ∈ H.source := (ad6 p hpab 0 ⟨le_rfl, hdelta.le⟩).1
  have hbase : H (p, 0) = gamma p := by rw [hmap, dQd]
  have hpt : gamma p ∈ H.target := hbase ▸ H.map_source hps
  have yQ : H.symm (gamma p) = (p, 0) := by rw [← hbase, H.left_inv hps]
  obtain ⟨L, hL, hd⟩ := gvi hg (l7 p hp)
  have fK1 : (H : (ℝ × ℝ) → d6) = bkz gamma := funext hmap
  have hHd : Qu H (L : (ℝ × ℝ) →L[ℝ] d6) (p, 0) := by
    rw [fK1]
    exact hd.hasFDerivAt
  have hdi : Qu H.symm (L.symm : d6 →L[ℝ] (ℝ × ℝ))
      (gamma p) := H.hasFDerivAt_symm hpt (yQ ▸ hHd)
  have d6N : Qm (fun r : ℝ => gamma p + r • w) w 0 := by
    convert! (hasDerivAt_const (0 : ℝ) (gamma p)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const w) using 1
    simp
  have dAk : Qu H.symm (L.symm : d6 →L[ℝ] (ℝ × ℝ))
      (gamma p + (0 : ℝ) • w) := by simpa only [zero_smul, add_zero] using hdi
  have abf : Qm (fun r : ℝ => H.symm (gamma p + r • w)) (L.symm w) 0 := by
    convert! dAk.comp_hasDerivAt 0 d6N using 1
  have hnormal : ajJ (deriv gamma p) ≠ 0 := by
    intro hn
    simp only [hn, inner_zero_left] at hw
    exact (lt_irrefl 0) hw
  have ju : 0 < (L.symm w).2 := by
    have horth : inner ℝ (ajJ (deriv gamma p)) (deriv gamma p) = 0 := by
      rw [real_inner_comm]
      exact cZ9 _
    have heq := congrArg (fun z => inner ℝ (ajJ (deriv gamma p)) z)
      (hL (L.symm w))
    rw [L.apply_symm_apply, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, horth, mul_zero, zero_add] at heq
    exact (mul_pos_iff_of_pos_right (real_inner_self_pos.mpr hnormal)).mp (heq ▸ hw)
  have fK2 : Qm (fun r : ℝ => (H.symm (gamma p + r • w)).2)
      (L.symm w).2 0 := by
    convert! hasFDerivAt_snd.comp_hasDerivAt 0 abf using 1
  have uCO : (H.symm (gamma p + (0 : ℝ) • w)).2 = 0 := by
    simp only [zero_smul, add_zero, yQ]
  have hpos := uCL fK2 uCO ju
  have iJ : ∀ᶠ r in 𝓝 (0 : ℝ),
      H.symm (gamma p + r • w) ∈ Ioo a b ×ˢ Ioo (-delta) delta := by
    have hlim : Tendsto (fun r : ℝ => H.symm (gamma p + r • w)) (𝓝 0) (𝓝 (p, 0)) := by
      simpa only [zero_smul, add_zero, yQ] using abf.continuousAt.tendsto
    have hnhds : Ioo a b ×ˢ Ioo (-delta) delta ∈ 𝓝 (p, (0 : ℝ)) :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨hap, hpb⟩, ⟨by linarith, hdelta⟩⟩
    exact hlim.eventually hnhds
  have htarget : ∀ᶠ r in 𝓝 (0 : ℝ), gamma p + r • w ∈ H.target :=
    d6N.continuousAt.preimage_mem_nhds (by
      simpa only [zero_smul, add_zero] using H.open_target.mem_nhds hpt)
  filter_upwards [hpos, iJ.filter_mono nhdsWithin_le_nhds,
    htarget.filter_mono nhdsWithin_le_nhds] with r hrpos cfw eNt
  have h := (ad6 (H.symm (gamma p + r • w)).1 ⟨cfw.1.1.le, cfw.1.2.le⟩
    (H.symm (gamma p + r • w)).2 ⟨hrpos.le, cfw.2.2.le⟩).2.2 hrpos
  simpa only [Prod.eta, H.right_inv eNt] using h
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT
private theorem uCE
    {gamma : ℝ → d6} {a b c : ℝ}
    (hab : a < b) (hbc : b < c) (hinj : InjOn gamma (Icc a c))
    (d : ℝ → d6)
    (L R : d6 ≃L[ℝ] (ℝ × ℝ))
    (G H : Qp ℝ ℝ) {f g : ℝ → ℝ}
    (hf : Qd ℝ ∞ f G.target) (hg : Qd ℝ ∞ g H.target)
    (hI : Icc a b ⊆ G.source) (hJ : Icc b c ⊆ H.source)
    (hG : StrictMonoOn G G.source) (hH : StrictMonoOn H H.source)
    (r7 : ∀ t ∈ G.source, L (gamma t) = (G t, f (G t)))
    (cZ8 : ∀ t ∈ H.source, R (gamma t) = (H t, g (H t)))
    (himage : G '' Icc a b = Icc (G a) (G b))
    (bgY : H '' Icc b c = Icc (H b) (H c))
    (htarget : Icc (G a) (G b) ⊆ G.target)
    (dAB : Icc (H b) (H c) ⊆ H.target)
    (hsep : 0 < inner ℝ (-ajJ (d b)) (L.symm (1, deriv f (G b))))
    (hsep' : 0 < inner ℝ (-ajJ (d b)) (R.symm (1, deriv g (H b))))
    (P : aF9 f (G a) (G b)
      (L (d a)).1 (L (d a)).2 (L (d b)).1 (L (d b)).2)
    (Q : aF9 g (H b) (H c)
      (R (d b)).1 (R (d b)).2 (R (d c)).1 (R (d c)).2) :
    ∃ delta > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ z w : ℝ, |z| < delta → |w| < delta →
        P.aIh L.symm G.open_target hf (t, z) =
          Q.aIh R.symm H.open_target hg (s, w) → t = 1 ∧ s = 0 := by
  have haG := hI (left_mem_Icc.mpr hab.le)
  have hbG := hI (right_mem_Icc.mpr hab.le)
  have hbH := hJ (left_mem_Icc.mpr hbc.le)
  have hcH := hJ (right_mem_Icc.mpr hbc.le)
  have hbase : ∀ x ∈ Icc (G a) (G b), ∀ y ∈ Icc (H b) (H c),
      L.symm (x, f x) = R.symm (y, g y) → x = G b ∧ y = H b := by
    intro x hx y hy heq
    obtain ⟨u, hu, rfl⟩ := (himage ▸ hx : x ∈ G '' Icc a b)
    obtain ⟨v, hv, rfl⟩ := (bgY ▸ hy : y ∈ H '' Icc b c)
    rw [← r7 u (hI hu), ← cZ8 v (hJ hv),
      L.symm_apply_apply, R.symm_apply_apply] at heq
    have huv := hinj ⟨hu.1, hu.2.trans hbc.le⟩ ⟨hab.le.trans hv.1, hv.2⟩ heq
    have hub : u = b := le_antisymm hu.2 (huv ▸ hv.1)
    have hvb : v = b := huv.symm.trans hub
    simp only [hub, hvb, and_self]
  obtain ⟨delta, hdelta, hsep⟩ := lb0 P Q L.symm R.symm
    G.open_target hf H.open_target hg (hG haG hbG hab) htarget (hH hbH hcH hbc) dAB
    (by rw [← r7 b hbG, ← cZ8 b hbH, L.symm_apply_apply, R.symm_apply_apply])
    (by simp only [Prod.eta, L.symm_apply_apply, R.symm_apply_apply]) hbase
    (innerSL ℝ (-ajJ (d b))) (by
      simp only [Prod.eta, L.symm_apply_apply]
      change inner ℝ (-ajJ (d b)) (d b) = 0
      rw [inner_neg_left, real_inner_comm, cZ9, neg_zero]) hsep hsep'
  exact ⟨delta, hdelta, fun t ht s hs z w hz hw heq =>
    (hsep t ht s hs z w hz hw).2.2 heq⟩
private theorem uCF {X : Type*} {A : X → Sort*} {Y : Sort*}
    (f : ∀ x, A x → Y) {x y : X} (h : x = y) (p : A y) :
    f x (h.symm ▸ p) = f y p := by cases h; rfl
theorem uCG
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma)
    {a b : ℝ} (hab : a < b) (hinj : InjOn gamma (Icc a b))
    (l7 : ∀ t ∈ Icc a b, deriv gamma t ≠ 0)
    (d : ℝ → d6)
    (hd : ∀ t ∈ Icc a b, 0 < inner ℝ (ajJ (deriv gamma t)) (d t)) :
    ∃ (n : ℕ) (c : Fin (n + 1) → ℝ)
      (L : Fin n → d6 ≃L[ℝ] (ℝ × ℝ))
      (G : Fin n → OpenPartialHomeomorph ℝ ℝ) (f : Fin n → ℝ → ℝ)
      (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (G i).target)
      (P : ∀ i, aF9 (f i) (G i (c i.castSucc)) (G i (c i.succ))
        (L i (d (c i.castSucc))).1 (L i (d (c i.castSucc))).2
        (L i (d (c i.succ))).1 (L i (d (c i.succ))).2),
      let F (i : Fin n) := (P i).aIh (L i).symm (G i).open_target (hf i)
      ∃ delta > 0, 0 < n ∧ StrictMono c ∧ c 0 = a ∧ c (Fin.last n) = b ∧
        (∀ i, Icc (c i.castSucc) (c i.succ) ⊆ (G i).source ∧
          StrictMonoOn (G i) (G i).source ∧ ContDiffOn ℝ ∞ (G i) (G i).source ∧
          (∀ t ∈ (G i).source, L i (gamma t) = (G i t, f i (G i t))) ∧
          G i '' Icc (c i.castSucc) (c i.succ) =
            Icc (G i (c i.castSucc)) (G i (c i.succ)) ∧
          Icc (G i (c i.castSucc)) (G i (c i.succ)) ⊆ (G i).target) ∧
        (∀ i, delta ≤ (P i).radius ∧
          Icc (0 : ℝ) 1 ×ˢ Ioo (-delta) delta ⊆ (F i).source ∧
          (fun t => F i (t, 0)) '' Icc (0 : ℝ) 1 =
            gamma '' Icc (c i.castSucc) (c i.succ)) ∧
        (∀ i j : Fin n, i.succ < j.castSucc →
          Disjoint (F i '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-delta) delta))
            (F j '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-delta) delta))) ∧
        ∀ i j : Fin n, i.succ = j.castSucc →
          ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
          ∀ z w : ℝ, |z| < delta → |w| < delta →
            F i (t, z) = F j (s, w) → t = 1 ∧ s = 0 := by
  classical
  obtain ⟨n, c, L, G, f, hn, hc, fO, hlast, aiE⟩ :=
    uCH hg hab l7 d hd
  have hI (i : Fin n) := (aiE i).1
  have hmono (i : Fin n) := (aiE i).2.1
  have hG (i : Fin n) := (aiE i).2.2.1
  have hf (i : Fin n) := (aiE i).2.2.2.1
  have r7 (i : Fin n) := (aiE i).2.2.2.2.1
  have himage (i : Fin n) := (aiE i).2.2.2.2.2.1
  have htarget (i : Fin n) := (aiE i).2.2.2.2.2.2.1
  have adx (i : Fin n) := (aiE i).2.2.2.2.2.2.2.1
  let P (i : Fin n) := Classical.choice (aiE i).2.2.2.2.2.2.2.2
  let F (i : Fin n) := (P i).aIh (L i).symm (G i).open_target (hf i)
  have hstep (i : Fin n) : c i.castSucc < c i.succ := hc Fin.castSucc_lt_succ
  have j8 (k : Fin (n + 1)) : c k ∈ Icc a b := by
    constructor
    · simpa only [fO] using hc.monotone (Fin.zero_le k)
    · simpa only [hlast] using hc.monotone (Fin.le_last k)
  have hGi (i : Fin n) : G i (c i.castSucc) < G i (c i.succ) :=
    hmono i (hI i (left_mem_Icc.mpr (hstep i).le))
      (hI i (right_mem_Icc.mpr (hstep i).le)) (hstep i)
  have mJ (i : Fin n) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t, (0 : ℝ)) ∈ (F i).source :=
    (P i).d6L (L i).symm (G i).open_target (hf i)
      (hGi i) (htarget i) ht
  have lb2 (i : Fin n) : (fun t => F i (t, 0)) '' Icc (0 : ℝ) 1 =
      gamma '' Icc (c i.castSucc) (c i.succ) :=
    feS (L i) (G i) (hf i) (hI i) (hGi i).le
      (r7 i) (himage i) (P i)
  have aDB (i j : Fin n) (hij : i.succ < j.castSucc) :
      Disjoint ((fun t => F i (t, 0)) '' Icc (0 : ℝ) 1)
        ((fun t => F j (t, 0)) '' Icc (0 : ℝ) 1) := by
    rw [lb2, lb2]
    apply disjoint_left.mpr
    rintro p ⟨t, ht, htp⟩ ⟨s, hs, hsp⟩
    have hts := hinj ⟨(j8 i.castSucc).1.trans ht.1, ht.2.trans (j8 i.succ).2⟩
      ⟨(j8 j.castSucc).1.trans hs.1, hs.2.trans (j8 j.succ).2⟩ (htp.trans hsp.symm)
    have hlt := hc hij
    linarith [ht.2, hs.1]
  let J := {p : Fin n × Fin n // p.1.succ = p.2.castSucc}
  have hadj (p : J) : ∃ r > 0,
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ z w : ℝ, |z| < r → |w| < r →
        F p.1.1 (t, z) = F p.1.2 (s, w) → t = 1 ∧ s = 0 := by
    let i := p.1.1
    let j := p.1.2
    have he : c i.succ = c j.castSucc := congrArg c p.2
    have hbc : c i.succ < c j.succ := by rw [he]; exact hstep j
    have hsub : InjOn gamma (Icc (c i.castSucc) (c j.succ)) :=
      hinj.mono (Icc_subset_Icc (j8 i.castSucc).1 (j8 j.succ).2)
    have hJ : Icc (c i.succ) (c j.succ) ⊆ (G j).source := by rw [he]; exact hI j
    have bgY : G j '' Icc (c i.succ) (c j.succ) =
        Icc (G j (c i.succ)) (G j (c j.succ)) := by rw [he]; exact himage j
    have dAB : Icc (G j (c i.succ)) (G j (c j.succ)) ⊆ (G j).target := by
      rw [he]; exact htarget j
    have hsep' : 0 < inner ℝ (-ajJ (d (c i.succ)))
        ((L j).symm (1, deriv (f j) (G j (c i.succ)))) := by
      rw [he]
      exact (adx j _ (left_mem_Icc.mpr (hstep j).le)).2.2
    let Q : aF9 (f j) (G j (c i.succ)) (G j (c j.succ))
        (L j (d (c i.succ))).1 (L j (d (c i.succ))).2
        (L j (d (c j.succ))).1 (L j (d (c j.succ))).2 := he.symm ▸ P j
    obtain ⟨r, hr, hsep⟩ := uCE
      (hstep i) hbc hsub d (L i) (L j) (G i) (G j) (hf i) (hf j)
      (hI i) hJ (hmono i) (hmono j) (r7 i) (r7 j) (himage i) bgY
      (htarget i) dAB (adx i _ (right_mem_Icc.mpr (hstep i).le)).2.2 hsep' (P i) Q
    have hQ : Q.aIh (L j).symm (G j).open_target (hf j) = F j :=
      uCF
        (A := fun t => aF9 (f j) (G j t) (G j (c j.succ))
          (L j (d t)).1 (L j (d t)).2
          (L j (d (c j.succ))).1 (L j (d (c j.succ))).2)
        (fun _ R => R.aIh (L j).symm (G j).open_target (hf j)) he (P j)
    refine ⟨r, hr, fun t ht s hs z w hz hw heq => ?_⟩
    apply hsep t ht s hs z w hz hw
    simpa only [hQ] using heq
  choose width oT hsep using hadj
  obtain ⟨epsilon, hepsilon, hle⟩ := d6M width oT
  obtain ⟨delta, hdelta, hbound, hsource, hdisjoint⟩ :=
    oDq F mJ (fun i j => i.succ < j.castSucc)
      aDB (fun i => min (P i).radius epsilon)
      (fun i => lt_min (P i).radius_pos hepsilon)
  refine ⟨n, c, L, G, f, hf, P, delta, hdelta, hn, hc, fO, hlast,
    fun i => ⟨hI i, hmono i, hG i, r7 i, himage i, htarget i⟩,
    fun i => ⟨(hbound i).trans (min_le_left _ _), hsource i, lb2 i⟩,
    hdisjoint, ?_⟩
  intro i j hij t ht s hs z w hz hw heq
  let p : J := ⟨(i, j), hij⟩
  have hdw : delta ≤ width p := ((hbound i).trans (min_le_right _ _)).trans (hle p)
  exact hsep p t ht s hs z w (hz.trans_le hdw) (hw.trans_le hdw) heq
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory Complex
open scoped ContDiff ENNReal Topology
namespace PoincareMT.M64.aES
open amO Poincare.Analysis.Sobolev.Euclidean
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {n : ℕ}
local notation "Target" => EuclideanSpace ℝ (Fin n)
theorem uzG {H : ℂ → Target} {z : ℂ}
    (hH : Qt ℝ ∞ H z) (v : ℂ) :
    fderiv ℝ (amD H) z v =
      aTt (fderiv ℝ (fderiv ℝ H) z v 1) -
        I • aTt (fderiv ℝ (fderiv ℝ H) z v I) := by
  have hd : Qx ℝ (fderiv ℝ H) z :=
    (hH.fderiv_right (m := 1)
      (WithTop.coe_le_coe.mpr le_top)).differentiableAt (by simp)
  have hc (w : ℂ) := aTt.hasFDerivAt.comp z
    (hd.hasFDerivAt.clm_apply (hasFDerivAt_const w z))
  have hder := (hc 1).sub ((hc I).const_smul I)
  change HasFDerivAt (amD H) _ z at hder
  simp only [hder.fderiv, ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
    add_apply, ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add]
theorem oCB {O : Set ℂ} (hO : IsOpen O)
    {H : ℂ → Target} (hH : Qd ℝ ∞ H O) {v : ℂ}
    (hG : MemLp (fun z => fderiv ℝ (amD H) z v) 2 (volume.restrict O)) :
    MemLp (fun z => fderiv ℝ (fderiv ℝ H) z v 1) 2 (volume.restrict O) ∧
      MemLp (fun z => fderiv ℝ (fderiv ℝ H) z v I) 2 (volume.restrict O) := by
  have heq (z : ℂ) (hz : z ∈ O) (j : Fin n) :
      (fderiv ℝ (amD H) z v) j =
        ((fderiv ℝ (fderiv ℝ H) z v 1) j : ℂ) -
          I * ((fderiv ℝ (fderiv ℝ H) z v I) j : ℂ) := by
    rw [uzG (hH.contDiffAt (hO.mem_nhds hz))]
    rfl
  constructor
  · apply MemLp.of_eval_piLp
    intro j
    apply MemLp.ae_eq ?_ (Complex.reCLM.comp_memLp' (hG.eval j))
    filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
    change ((fderiv ℝ (amD H) z v) j).re = _
    rw [heq z hz j]
    simp
  · apply MemLp.of_eval_piLp
    intro j
    apply MemLp.ae_eq ?_ (Complex.imCLM.comp_memLp' (hG.eval j)).neg
    filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
    change -((fderiv ℝ (amD H) z v) j).im = _
    rw [heq z hz j]
    simp
def aDC : Plane ≃ₗᵢ[ℝ] ℂ :=
  laq.trans Complex.orthonormalBasisOneI.repr.symm
theorem h8D (i : Fin 2) :
    aDC (EuclideanSpace.single i 1) = if i = 0 then I else 1 := by
  simp only [aDC, LinearIsometryEquiv.trans_apply,
    uuE, Complex.orthonormalBasisOneI_repr_symm_apply]
  fin_cases i <;> simp
theorem oCt {H : ℂ → Target} {p : Plane}
    (hH : Qt ℝ ∞ H (aDC p)) (a b : Fin 2) :
    fderiv ℝ (fderiv ℝ (H ∘ aDC)) p
        (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
      fderiv ℝ (fderiv ℝ H) (aDC p)
        (if a = 0 then I else 1) (if b = 0 then I else 1) := by
  let e := aDC.toContinuousLinearEquiv.toContinuousLinearMap
  have hs : Qt ℝ 2 aDC p := e.contDiff.contDiffAt
  rw [q6.dj9 (hH.of_le (WithTop.coe_le_coe.mpr le_top)) hs]
  change fderiv ℝ (fderiv ℝ H) (aDC p)
      (fderiv ℝ e p (EuclideanSpace.single a 1))
      (fderiv ℝ e p (EuclideanSpace.single b 1)) +
      fderiv ℝ H (aDC p)
        (fderiv ℝ (fderiv ℝ e) p (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) = _
  rw [show fderiv ℝ e = fun _ : Plane => e from funext fun _ => e.fderiv]
  simp only [fderiv_const_apply, zero_apply, map_zero, add_zero]
  exact congrArg₂ (fun v w => fderiv ℝ (fderiv ℝ H) (aDC p) v w)
    (h8D a) (h8D b)
theorem uzH {O : Set ℂ} (hO : IsOpen O)
    {H : ℂ → Target} (hH : Qd ℝ ∞ H O)
    (h1 : MemLp (fun z => fderiv ℝ (amD H) z 1) 2 (volume.restrict O))
    (hI : MemLp (fun z => fderiv ℝ (amD H) z I) 2 (volume.restrict O))
    (a b : Fin 2) :
    MemLp (fun p => fderiv ℝ (fderiv ℝ (H ∘ aDC)) p
      (EuclideanSpace.single a 1) (EuclideanSpace.single b 1))
      2 (volume.restrict (aDC ⁻¹' O)) := by
  have jwC := oCB hO hH h1
  have oCC := oCB hO hH hI
  have z8 : MemLp (fun z => fderiv ℝ (fderiv ℝ H) z
      (if a = 0 then I else 1) (if b = 0 then I else 1)) 2 (volume.restrict O) := by
    fin_cases a <;> fin_cases b
    · simpa using oCC.2
    · simpa using oCC.1
    · simpa using jwC.2
    · simpa using jwC.1
  have hmp := aDC.measurePreserving.restrict_preimage_emb
    aDC.toHomeomorph.measurableEmbedding O
  apply MemLp.ae_eq ?_ (z8.comp_measurePreserving hmp)
  filter_upwards [ae_restrict_mem (hO.preimage aDC.continuous).measurableSet]
    with p hp
  exact (oCt (hH.contDiffAt (hO.mem_nhds hp)) a b).symm
theorem uzI {O : Set ℂ} (hO : IsOpen O)
    {H : ℂ → Target} (hH : Qd ℝ ∞ H O)
    (h0 : MemLp H 2 (volume.restrict O))
    (hx : MemLp (fun z => fderiv ℝ H z 1) 2 (volume.restrict O))
    (hy : MemLp (fun z => fderiv ℝ H z I) 2 (volume.restrict O))
    (h1 : MemLp (fun z => fderiv ℝ (amD H) z 1) 2 (volume.restrict O))
    (hI : MemLp (fun z => fderiv ℝ (amD H) z I) 2 (volume.restrict O)) :
    ∀ j : Fin n, ac4 2 2
      (fun p => (H (aDC p)) j)
      (aDC ⁻¹' O) := by
  have hpre : IsOpen (aDC ⁻¹' O) :=
    hO.preimage aDC.continuous
  have hs : Qd ℝ ∞ (H ∘ aDC)
      (aDC ⁻¹' O) :=
    hH.comp aDC.toContinuousLinearEquiv.contDiff.contDiffOn
      (fun _ hp => hp)
  have hmp := aDC.measurePreserving.restrict_preimage_emb
    aDC.toHomeomorph.measurableEmbedding O
  apply oCh hpre hs (h0.comp_measurePreserving hmp)
  · intro i
    have hcol : MemLp (fun z => fderiv ℝ H z (if i = 0 then I else 1))
        2 (volume.restrict O) := by
      by_cases hi : i = 0
      · simpa only [if_pos hi] using hy
      · simpa only [if_neg hi] using hx
    apply MemLp.ae_eq ?_ (hcol.comp_measurePreserving hmp)
    filter_upwards [ae_restrict_mem hpre.measurableSet] with p hp
    rw [fderiv_comp p ((hH.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp))
      aDC.differentiableAt]
    rw [show fderiv ℝ aDC p =
      aDC.toContinuousLinearEquiv.toContinuousLinearMap from
      aDC.toContinuousLinearEquiv.fderiv]
    change fderiv ℝ H (aDC p) (if i = 0 then I else 1) =
      fderiv ℝ H (aDC p)
        (aDC (EuclideanSpace.single i 1))
    rw [h8D]
  · exact uzH hO hH h1 hI
end PoincareMT.M64.aES
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace PoincareMT.M64.aES
open Poincare.Analysis.Sobolev.Euclidean
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {m n : ℕ}
local notation "Source" => EuclideanSpace ℝ (Fin m)
local notation "Target" => EuclideanSpace ℝ (Fin n)
local instance ae1k : Qk (Source →L[ℝ] Target) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance ae1l : Qq ℝ (Source →L[ℝ] Target) :=
  ContinuousLinearMap.toNormedSpace
local instance ae1m :
    Qk (Source →L[ℝ] Source →L[ℝ] Target) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance ae1n :
    Qq ℝ (Source →L[ℝ] Source →L[ℝ] Target) :=
  ContinuousLinearMap.toNormedSpace
theorem uyA
    {O : Set Plane} {T : Set Source} (hO : IsOpen O) (hfinite : volume O < ⊤)
    (hT : IsOpen T) {u : Plane → Source} {F : Source → Target}
    (hs : Qd ℝ ∞ u O) (hu : ∀ j, ac4 2 2 (fun z => u z j) O)
    (hF : Qd ℝ ∞ F T) (huT : MapsTo u O T)
    {C0 C1 C2 A : ℝ} (hval : ∀ z ∈ O, ‖F (u z)‖ ≤ C0)
    (hd1 : ∀ z ∈ O, ‖fderiv ℝ F (u z)‖ ≤ C1)
    (hd2 : ∀ z ∈ O, ‖fderiv ℝ (fderiv ℝ F) (u z)‖ ≤ C2)
    (oR : ∀ i z, z ∈ O → ‖bSI i u z‖ ≤ A) :
    ∀ j, ac4 2 2 (fun z => (F (u z)) j) O := by
  let : IsFiniteMeasure (volume.restrict O) := isFiniteMeasure_restrict.mpr hfinite.ne
  let V := fun i => bSI i u
  have hcomp : Qd ℝ ∞ (F ∘ u) O := hF.comp hs huT
  have hFc : Qh (fun z => F (u z)) O := hcomp.continuousOn
  have uyB : Qh (fun z => fderiv ℝ F (u z)) O :=
    (hF.continuousOn_fderiv_of_isOpen hT (by simp)).comp hs.continuousOn huT
  have uyC : Qh (fun z => fderiv ℝ (fderiv ℝ F) (u z)) O :=
    ((hF.fderiv_of_isOpen hT (m := 1)
      (WithTop.coe_le_coe.mpr le_top)).continuousOn_fderiv_of_isOpen hT
      le_rfl).comp hs.continuousOn huT
  have hD1 : MemLp (fun z => fderiv ℝ F (u z)) ⊤ (volume.restrict O) :=
    memLp_top_of_bound (uyB.aestronglyMeasurable hO.measurableSet) C1 (by
      filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
      exact hd1 z hz)
  have hD2 : MemLp (fun z => fderiv ℝ (fderiv ℝ F) (u z)) ⊤ (volume.restrict O) :=
    memLp_top_of_bound (uyC.aestronglyMeasurable hO.measurableSet) C2 (by
      filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
      exact hd2 z hz)
  have hV (i : Fin 2) : MemLp (V i) ⊤ (volume.restrict O) := by
    have hVc : Qh (V i) O :=
      (hs.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
    apply memLp_top_of_bound (hVc.aestronglyMeasurable hO.measurableSet) A
    filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
    exact oR i z hz
  apply oCh hO hcomp
  · apply MemLp.mono_exponent (q := ⊤) _ le_top
    apply memLp_top_of_bound (hFc.aestronglyMeasurable hO.measurableSet) C0
    filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
    exact hval z hz
  · intro i
    have z8 : MemLp (fun z => fderiv ℝ F (u z) (V i z)) ⊤ (volume.restrict O) :=
      (ContinuousLinearMap.apply ℝ Target («E» := Source)).memLp_of_bilin
        (p := ⊤) (q := ⊤) ⊤ (hV i) hD1
    apply MemLp.ae_eq ?_ (z8.mono_exponent le_top)
    filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
    rw [fderiv_comp z ((hF.contDiffAt (hT.mem_nhds (huT hz))).differentiableAt (by simp))
      ((hs.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))]
    rfl
  · intro a b
    have eJI : MemLp (fun z => fderiv ℝ (fderiv ℝ F) (u z) (V a z))
        ⊤ (volume.restrict O) :=
      (ContinuousLinearMap.apply ℝ (Source →L[ℝ] Target) («E» := Source)).memLp_of_bilin
        (p := ⊤) (q := ⊤) ⊤ (hV a) hD2
    have uyD : MemLp (fun z => fderiv ℝ (fderiv ℝ F) (u z) (V a z) (V b z))
        2 (volume.restrict O) :=
      ((ContinuousLinearMap.apply ℝ Target («E» := Source)).memLp_of_bilin
        (p := ⊤) (q := ⊤) ⊤ (hV b) eJI).mono_exponent le_top
    have cqT := uyE hO hs hu a b
    have uyF : MemLp (fun z => fderiv ℝ F (u z)
        (fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)))
        2 (volume.restrict O) :=
      (ContinuousLinearMap.apply ℝ Target («E» := Source)).memLp_of_bilin
        (p := 2) (q := ⊤) 2 cqT hD1
    apply MemLp.ae_eq ?_ (uyD.add uyF)
    filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
    exact (q6.dj9
      ((hF.contDiffAt (hT.mem_nhds (huT hz))).of_le (WithTop.coe_le_coe.mpr le_top))
      ((hs.contDiffAt (hO.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top))
      (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)).symm
end PoincareMT.M64.aES
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace PoincareMT.M64.aES
open Poincare.Analysis.Sobolev
open Euclidean aPG
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Half" => acT 2
variable {n : ℕ}
local notation "Target" => EuclideanSpace ℝ (Fin n)
local instance : Qk (Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qq ℝ (Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance : Qk (Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qq ℝ (Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance : Qk
    (Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qq ℝ
    (Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private theorem lbm {O : Set Plane} (hO : IsOpen O)
    {u : Plane → Target} (hu : Qd ℝ ∞ u O) (i : Fin 2) :
    Qd ℝ ∞ (bSI i u) O :=
  (hu.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const
theorem uyQ
    {O : Set Plane} {T : Set Target} (hO : IsOpen O)
    (hfinite : volume O < ⊤) (hT : IsOpen T)
    {B : Target → Target →L[ℝ] Target →L[ℝ] ℝ} {u : Plane → Target}
    (hB : Qd ℝ 1 B T) (hs : Qd ℝ ∞ u O)
    (hu : ∀ j, ac4 2 2 (fun z => u z j) O) (huT : MapsTo u O T)
    {C0 C1 A : ℝ} (hBb : ∀ z ∈ O, ‖B (u z)‖ ≤ C0)
    (d6I : ∀ z ∈ O, ‖fderiv ℝ B (u z)‖ ≤ C1)
    (hVb : ∀ i z, z ∈ O → ‖bSI i u z‖ ≤ A) :
    ac4 1 2 (cz6 B u (fun i => bSI i u)) O := by
  let V := fun i => bSI i u
  let W := fun a i => bSI a (V i)
  have hVs (i : Fin 2) : Qd ℝ ∞ (V i) O := lbm hO hs i
  have hV (i : Fin 2) (j : Fin n) : ac4 1 2 (fun z => V i z j) O :=
    fKM 1 hO (hs.of_le (by simp)) hu i j
  have hW (a i : Fin 2) : MemLp (W a i) 2 (volume.restrict O) := by
    apply MemLp.of_eval_piLp
    intro j
    exact fKM 0 hO ((hVs i).of_le (by simp)) (hV i) a j
  exact (oCw hO hfinite hT hB (hs.of_le (by simp))
    (fun i => (hVs i).of_le (by simp)) huT (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) hBb d6I hVb hW).1
theorem uyS
    {W O : Set Plane} {T : Set Target}
    (hW : IsOpen W) (hO : IsOpen O) (hOc : Qn (closure O))
    (hOW : closure O ⊆ W) (hT : IsOpen T)
    {B : Target → Target →L[ℝ] Target →L[ℝ] ℝ} {u : Plane → Target}
    (hB : Qd ℝ 2 B T) (hs : Qd ℝ ∞ u (W ∩ Half))
    (hu : ∀ j, ac4 3 2 (fun z => u z j) (W ∩ Half))
    (huT : MapsTo u (O ∩ Half) T)
    {C0 C1 C2 A : ℝ} (hBb : ∀ z ∈ O ∩ Half, ‖B (u z)‖ ≤ C0)
    (d6I : ∀ z ∈ O ∩ Half, ‖fderiv ℝ B (u z)‖ ≤ C1)
    (h8C : ∀ z ∈ O ∩ Half, ‖fderiv ℝ (fderiv ℝ B) (u z)‖ ≤ C2)
    (hVb : ∀ i z, z ∈ O ∩ Half → ‖bSI i u z‖ ≤ A) :
    ac4 2 2 (cz6 B u (fun i => bSI i u)) (O ∩ Half) := by
  have hWH : IsOpen (W ∩ Half) := hW.inter ayw
  have hOH : IsOpen (O ∩ Half) := hO.inter ayw
  have hsub : O ∩ Half ⊆ W ∩ Half := inter_subset_inter_left _ (subset_closure.trans hOW)
  have hfinite : volume (O ∩ Half) < ⊤ :=
    lt_of_le_of_lt (measure_mono (inter_subset_left.trans subset_closure)) hOc.measure_lt_top
  let V := fun i => bSI i u
  let Q := fun a i => bSI a (V i)
  let R := fun b a i => bSI b (Q a i)
  have hVs (i : Fin 2) : Qd ℝ ∞ (V i) (W ∩ Half) :=
    lbm hWH hs i
  have hQs (a i : Fin 2) : Qd ℝ ∞ (Q a i) (W ∩ Half) :=
    lbm hWH (hVs i) a
  have hV (i : Fin 2) (j : Fin n) : ac4 2 2 (fun z => V i z j) (W ∩ Half) :=
    fKM 2 hWH (hs.of_le (by simp)) hu i j
  have hQ (a i : Fin 2) (j : Fin n) : ac4 1 2 (fun z => Q a i z j) (W ∩ Half) :=
    fKM 1 hWH ((hVs i).of_le (by simp)) (hV i) a j
  have hQ4 (a i : Fin 2) : MemLp (Q a i) 4 (volume.restrict (O ∩ Half)) := by
    apply MemLp.of_eval_piLp
    intro j
    exact uyI hW hO hOc hOW (hQ a i j)
  have hR2 (b a i : Fin 2) : MemLp (R b a i) 2 (volume.restrict (O ∩ Half)) := by
    apply MemLp.of_eval_piLp
    intro j
    have h : MemLp (fun z => R b a i z j) 2 (volume.restrict (W ∩ Half)) :=
      fKM 0 hWH ((hQs a i).of_le (by simp)) (hQ a i) b j
    exact h.mono_measure (Measure.restrict_mono_set volume hsub)
  exact uzn hOH hfinite hT hB
    ((hs.mono hsub).of_le (by simp))
    (fun i => ((hVs i).mono hsub).of_le (by simp))
    (fun a i => ((hQs a i).mono hsub).of_le (by simp)) huT
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    hBb d6I h8C hVb hQ4 hR2
end PoincareMT.M64.aES
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace PoincareMT.M64.aES
open Poincare.Analysis.Sobolev
open Weak Euclidean
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem uzt
    {O : Set Plane} (hO : IsOpen O) {u f : Plane → ℝ}
    (hs : Qd ℝ ∞ u O) (hu : ac4 2 2 u O)
    (heq : ∀ z ∈ O, -(∑ i : Fin 2,
      cZ5 i (cZ5 i u) z) = f z) :
    ∀ phi : Plane → ℝ, Qg ℝ ∞ phi → Qw phi →
      tsupport phi ⊆ O →
      (∫ z in O, ∑ i, afg 2 i u O z *
        fderiv ℝ phi z (EuclideanSpace.single i 1)) = ∫ z in O, f z * phi z := by
  intro phi jw hc hsupp
  let P := fun i => cZ5 i u
  let Q := fun i => cZ5 i (P i)
  have hPs (i : Fin 2) : Qd ℝ ∞ (P i) O :=
    (hs.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const
  have hP (i : Fin 2) : ac4 1 2 (P i) O :=
    lba 1 hO (hs.of_le (by simp)) hu i
  have hQ (i : Fin 2) : MemLp (Q i) 2 (volume.restrict O) :=
    lba 0 hO ((hPs i).of_le (by simp)) (hP i) i
  have cYv : MemLp phi 2 (volume.restrict O) :=
    (jw.continuous.memLp_of_hasCompactSupport hc).restrict O
  have fKO (i : Fin 2) : MemLp
      (fun z => fderiv ℝ phi z (EuclideanSpace.single i 1)) 2 (volume.restrict O) :=
    (((jw.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)).restrict O
  have hPI (i : Fin 2) : Integrable
      (fun z => P i z * fderiv ℝ phi z (EuclideanSpace.single i 1)) (volume.restrict O) :=
    (hP i).memLp.integrable_mul (fKO i)
  have hQI (i : Fin 2) : Integrable (fun z => Q i z * phi z) (volume.restrict O) :=
    (hQ i).integrable_mul cYv
  have aaj (i : Fin 2) :
      (∫ z in O, P i z * fderiv ℝ phi z (EuclideanSpace.single i 1)) =
        -(∫ z in O, Q i z * phi z) :=
    oCi hO ((hPs i).of_le (by simp)) i
      phi jw hc hsupp
  have aOl (i : Fin 2) : afg 2 i u O =ᵐ[volume.restrict O] P i :=
    fKt hO (hs.of_le (by simp))
      (aXW hu.aDZ i)
      (aMo hu.aDZ i)
  have hleft : (∫ z in O, ∑ i, afg 2 i u O z *
      fderiv ℝ phi z (EuclideanSpace.single i 1)) =
      -(∫ z in O, Q 0 z * phi z) - ∫ z in O, Q 1 z * phi z := by
    have hae : (fun z => ∑ i, afg 2 i u O z *
        fderiv ℝ phi z (EuclideanSpace.single i 1)) =ᵐ[volume.restrict O]
        (fun z => P 0 z * fderiv ℝ phi z (EuclideanSpace.single 0 1) +
          P 1 z * fderiv ℝ phi z (EuclideanSpace.single 1 1)) := by
      filter_upwards [aOl 0, aOl 1] with z h0 h1
      simp only [Fin.sum_univ_two, h0, h1]
    rw [integral_congr_ae hae, integral_add (hPI 0) (hPI 1), aaj 0, aaj 1]
    ring
  rw [hleft]
  have hright : (∫ z in O, f z * phi z) =
      -(∫ z in O, Q 0 z * phi z) - ∫ z in O, Q 1 z * phi z := by
    have hae : (fun z => f z * phi z) =ᵐ[volume.restrict O]
        (fun z => -(Q 0 z * phi z) - Q 1 z * phi z) := by
      filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
      rw [← heq z hz, Fin.sum_univ_two]
      change -(Q 0 z + Q 1 z) * phi z = _
      ring
    have hneg : Integrable (fun z => -(Q 0 z * phi z)) (volume.restrict O) := (hQI 0).neg
    rw [integral_congr_ae hae, integral_sub hneg (hQI 1), integral_neg]
  exact hright.symm
theorem oCn {n : ℕ}
    {O : Set Plane} (hO : IsOpen O) {u : Plane → Qa ℝ (Fin n)}
    {f : Plane → ℝ} (hs : Qd ℝ ∞ u O) (j : Fin n)
    (hu : ac4 2 2 (fun z => u z j) O)
    (heq : ∀ z ∈ O, -(∑ i : Fin 2, (fderiv ℝ (fderiv ℝ u) z
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) j) = f z) :
    ∀ phi : Plane → ℝ, Qg ℝ ∞ phi → Qw phi →
      tsupport phi ⊆ O →
      (∫ z in O, ∑ i, afg 2 i (fun p => u p j) O z *
        fderiv ℝ phi z (EuclideanSpace.single i 1)) = ∫ z in O, f z * phi z := by
  apply uzt hO
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hs) hu
  intro z hz
  rw [← heq z hz]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact oCk (hs.contDiffAt (hO.mem_nhds hz)) i i j
end PoincareMT.M64.aES
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.M64.aES
variable {n : ℕ} {M : Type u} [Qc M]
  [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)}
  {ι : Type v} [Fintype ι]
local notation "W" => EuclideanSpace ℝ ι
theorem uw5
    (F : bY n M (Icc a b))
    {e : M → W} (he : Ql (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {rho : W → M}
    (jD : Qe 𝓘(ℝ, W) (𝓡 n) ∞ rho U) (hre : ∀ p, rho (e p) = p)
    {time : ℝ} (htime : time ∈ Icc a b)
    {gamma : ℝ → M} (kN : Ql 𝓘(ℝ, ℝ) (𝓡 n) 2 gamma)
    (hp : Function.Periodic gamma c9)
    (ajq : ∀ x, jV (n := n) gamma x ≠ 0)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ sigma : ℝ → M,
      Ql 𝓘(ℝ, ℝ) (𝓡 n) 2 sigma →
      (∀ x, ‖(e ∘ sigma) x - (e ∘ gamma) x‖ < delta ∧
        ‖deriv (e ∘ sigma) x - deriv (e ∘ gamma) x‖ < delta ∧
        ‖deriv (deriv (e ∘ sigma)) x - deriv (deriv (e ∘ gamma)) x‖ < delta) →
      (∀ x, jV (n := n) sigma x ≠ 0) ∧
      (∀ x, |oc F (fun y _ => sigma y) time x -
        oc F (fun y _ => gamma y) time x| < epsilon) ∧
      ∀ x, |ah2 F (fun y _ => sigma y) time x *
          oc F (fun y _ => sigma y) time x -
        ah2 F (fun y _ => gamma y) time x *
          oc F (fun y _ => gamma y) time x| < epsilon := by
  obtain ⟨hO, speed, density, oM, hdensity, adD⟩ :=
    jwb F he hU heU jD hre htime
  let c := e ∘ gamma
  have hc : Qg ℝ 2 c :=
    ((he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp kN).contDiff
  have hc1 : Qg ℝ 1 (deriv c) := hc.deriv' (n := 1)
  have hcp : Function.Periodic c c9 := hp.comp e
  have hp1 := hcp.a2J (hc.differentiable (by norm_num))
  have hp2 := hp1.a2J (hc1.differentiable (by norm_num))
  let jet := fun x => (c x, deriv c x, deriv (deriv c) x)
  have h8u : Function.Periodic jet c9 := by
    intro x
    simp only [jet, hcp x, hp1 x, hp2 x]
  have epQ : Qj jet :=
    hc.continuous.prodMk (hc1.continuous.prodMk hc1.continuous_deriv_one)
  have p8 : 0 < c9 := by unfold c9; positivity
  have hcompact : Qn (range jet) :=
    h8u.compact_of_continuous p8.ne' epQ
  obtain ⟨eta, jh, hthick⟩ := hcompact.exists_thickening_subset_open hO (by
    rintro _ ⟨x, rfl⟩
    exact (adD gamma kN ajq x).1)
  obtain ⟨ds, hds, cHl⟩ := h8v hO oM
    p8 hc hcp (fun x => (adD gamma kN ajq x).1) hepsilon
  obtain ⟨dk, hdk, laQ⟩ := h8v hO hdensity
    p8 hc hcp (fun x => (adD gamma kN ajq x).1) hepsilon
  let delta := min eta (min ds dk)
  refine ⟨delta, lt_min jh (lt_min hds hdk), ?_⟩
  intro sigma oO iJ
  have laR (x : ℝ) : jV (n := n) sigma x ≠ 0 := by
    have hmem : ((e ∘ sigma) x, deriv (e ∘ sigma) x,
        deriv (deriv (e ∘ sigma)) x) ∈
        {z : W × W × W | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) rho z.1 z.2.1 ≠ 0} := by
      apply hthick
      apply Metric.mem_thickening_iff.mpr
      refine ⟨jet x, mem_range_self x, ?_⟩
      rw [dist_eq_norm]
      exact (max_lt (iJ x).1 (max_lt (iJ x).2.1 (iJ x).2.2)).trans_le
        (min_le_left _ _)
    have abx := oBB he hU heU jD hre
      (oO.mdifferentiable (by norm_num)) x
    exact abx ▸ hmem.2
  have hs := cHl (e ∘ sigma) (fun x =>
    ⟨(iJ x).1.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      (iJ x).2.1.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      (iJ x).2.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩)
  have hk := laQ (e ∘ sigma) (fun x =>
    ⟨(iJ x).1.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
      (iJ x).2.1.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
      (iJ x).2.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩)
  refine ⟨laR, ?_, ?_⟩
  · intro x
    simpa only [c, (adD sigma oO laR x).2.1,
      (adD gamma kN ajq x).2.1] using hs x
  · intro x
    simpa only [c, (adD sigma oO laR x).2.2,
      (adD gamma kN ajq x).2.2] using hk x
theorem uw6
    (F : bY n M (Icc a b))
    {e : M → W} (he : Ql (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {rho : W → M}
    (jD : Qe 𝓘(ℝ, W) (𝓡 n) ∞ rho U) (hre : ∀ p, rho (e p) = p)
    {time : ℝ} (htime : time ∈ Icc a b)
    {gamma : ℝ → M} (kN : Ql 𝓘(ℝ, ℝ) (𝓡 n) 2 gamma)
    (hp : Function.Periodic gamma c9)
    (ajq : ∀ x, jV (n := n) gamma x ≠ 0)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ sigma : ℝ → M,
      Ql 𝓘(ℝ, ℝ) (𝓡 n) 2 sigma →
      (∀ x, ‖(e ∘ sigma) x - (e ∘ gamma) x‖ < delta ∧
        ‖deriv (e ∘ sigma) x - deriv (e ∘ gamma) x‖ < delta ∧
        ‖deriv (deriv (e ∘ sigma)) x - deriv (deriv (e ∘ gamma)) x‖ < delta) →
      (∀ x, jV (n := n) sigma x ≠ 0) ∧
      ∀ alpha beta : ℝ, alpha ≤ beta → beta ≤ alpha + c9 →
        |akH F (fun y _ => sigma y) time alpha beta -
          akH F (fun y _ => gamma y) time alpha beta| < epsilon ∧
        |aNF F (fun y _ => sigma y) time alpha beta -
          aNF F (fun y _ => gamma y) time alpha beta| < epsilon := by
  have p8 : 0 < c9 := by unfold c9; positivity
  obtain ⟨delta, hdelta, iJ⟩ := uw5 F he hU heU jD hre
    htime kN hp ajq (show 0 < epsilon / (2 * c9) by positivity)
  refine ⟨delta, hdelta, ?_⟩
  intro sigma oO lZ
  obtain ⟨fKJ, oM, aqn⟩ := iJ sigma oO lZ
  have hc := guZ F he hU heU jD hre htime kN ajq
  have hs := guZ F he hU heU jD hre htime oO fKJ
  refine ⟨fKJ, ?_⟩
  intro alpha beta hab uj
  exact ⟨jwc hs.1 hc.1 p8 hepsilon oM hab uj,
    jwc hs.2 hc.2 p8 hepsilon aqn hab uj⟩
end PoincareMT.M64.aES
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.M64.aES
variable {n : ℕ} {M : Type u} [Qc M]
  [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
  {ι : Type v} [Fintype ι]
local notation "W" => EuclideanSpace ℝ ι
theorem uxp
    (P : oY.ac5 F circumference)
    {time : ℝ} (htime : time ∈ Icc a b)
    {e : P.charts.Point → W} (he : Ql (𝓡 (n + 1)) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {rho : W → P.charts.Point}
    (jD : Qe 𝓘(ℝ, W) (𝓡 (n + 1)) ∞ rho U)
    (hre : ∀ p, rho (e p) = p)
    {gamma : ℝ → P.charts.Point}
    (kN : Ql 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 gamma)
    (hp : Function.Periodic gamma c9) (a0y : aKM P gamma time)
    {r : ℝ} (hr : 0 < r)
    (uj : r ≤ aik P.flow (fun y _ => gamma y) time)
    (aqn : ∀ alpha beta : ℝ, alpha ≤ beta → beta ≤ alpha + c9 →
      akH P.flow (fun y _ => gamma y) time alpha beta ≤ r →
      aNF P.flow (fun y _ => gamma y) time alpha beta < (1 / 200 : ℝ))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ sigma : ℝ → P.charts.Point, Ql 𝓘(ℝ, ℝ) (𝓡 (n + 1)) ∞ sigma ∧
      Function.Periodic sigma c9 ∧ aKM P sigma time ∧
      (∀ x, ‖(e ∘ sigma) x - (e ∘ gamma) x‖ < epsilon ∧
        ‖deriv (e ∘ sigma) x - deriv (e ∘ gamma) x‖ < epsilon ∧
        ‖deriv (deriv (e ∘ sigma)) x - deriv (deriv (e ∘ gamma)) x‖ < epsilon) ∧
      |aik P.flow (fun y _ => sigma y) time -
        aik P.flow (fun y _ => gamma y) time| < epsilon ∧
      r / 2 < aik P.flow (fun y _ => sigma y) time ∧
      ∀ alpha beta : ℝ, alpha ≤ beta → beta ≤ alpha + c9 →
        akH P.flow (fun y _ => sigma y) time alpha beta ≤ r / 2 →
        aNF P.flow (fun y _ => sigma y) time alpha beta < (3 / 400 : ℝ) := by
  let tolerance := min epsilon (min (r / 4) (1 / 400))
  have a2B : 0 < tolerance := lt_min hepsilon (lt_min (by positivity) (by norm_num))
  have h8y : tolerance ≤ r / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have aR4 : tolerance ≤ (1 / 400 : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨sigma, oO, dP5, fKK, iJ, awT⟩ :=
    oBH P htime he hU heU jD hre
      kN hp a0y a2B
  have p8 : 0 ≤ c9 := by unfold c9; positivity
  have kL : |aik P.flow (fun y _ => sigma y) time -
      aik P.flow (fun y _ => gamma y) time| < tolerance :=
    (awT 0 c9 p8 (by simp)).1
  refine ⟨sigma, oO, dP5, fKK, ?_, kL.trans_le (min_le_left _ _), ?_, ?_⟩
  · intro x
    exact ⟨(iJ x).1.trans_le (min_le_left _ _),
      (iJ x).2.1.trans_le (min_le_left _ _),
      (iJ x).2.2.trans_le (min_le_left _ _)⟩
  · have hbound := (abs_lt.mp (kL.trans_le h8y)).1
    linarith
  · intro alpha beta hab aDY tO
    have cF3 := awT alpha beta hab aDY
    have ae1h := (abs_lt.mp (cF3.1.trans_le h8y)).1
    have hsource : akH P.flow (fun y _ => gamma y) time alpha beta ≤ r := by
      linarith
    have ae1i := aqn alpha beta hab aDY hsource
    have ae1j := (abs_lt.mp (cF3.2.trans_le aR4)).2
    linarith
end PoincareMT.M64.aES
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate SchwartzMap
namespace Complex
theorem t6L (μ : ℂ → ℂ)
    (k5I : Qg ℝ ∞ μ) (hzero : ∀ᶠ z in 𝓝 (0 : ℂ), μ z = 0)
    (hout : ∀ z, 1 ≤ ‖z‖ → μ z = 0) (hsub : ∀ z, ‖μ z‖ < 1) :
    ∃ f : ℂ ≃ₜ ℂ, Qg ℝ ∞ (f : ℂ → ℂ) ∧ Qg ℝ ∞ (f.symm : ℂ → ℂ) ∧
      f 0 = 0 ∧ f 1 = 1 ∧ (∀ z, ‖f z‖ ≤ 1 ↔ ‖z‖ ≤ 1) ∧
      (∀ z, ‖f z‖ < 1 ↔ ‖z‖ < 1) ∧
      ∀ z, ‖z‖ ≤ 1 → fderiv ℝ (f : ℂ → ℂ) z 1 + I * fderiv ℝ (f : ℂ → ℂ) z I =
        μ z * (fderiv ℝ (f : ℂ → ℂ) z 1 - I * fderiv ℝ (f : ℂ → ℂ) z I) := by
  have hμ0 := hzero.self_of_nhds
  have orn : Qw μ := by
    apply exists_compact_iff_hasCompactSupport.mp
    refine ⟨Metric.closedBall (0 : ℂ) 1, isCompact_closedBall _ _, ?_⟩
    intro z hz
    exact hout z (le_of_lt (lt_of_not_ge (fun h => hz (mem_closedBall_zero_iff.mpr h))))
  have jtQ : ∀ᶠ z in cocompact ℂ, μ z = 0 := by
    simpa only [coclosedCompact_eq_cocompact, Filter.EventuallyEq, Pi.zero_apply] using
      hasCompactSupport_iff_eventuallyEq.mp orn
  have bCu : ∀ᶠ z in 𝓝 (0 : ℂ), μ (aKd z) = 0 := by
    have hh := k5J.eventually jtQ
    filter_upwards [eventually_nhdsWithin_iff.mp hh] with z hz
    by_cases hzne : z = 0
    · subst z
      simpa only [aKd, map_zero, inv_zero] using hμ0
    · exact hz hzne
  let σ : ℂ → ℂ := fun z => (z / conj z) ^ 2
  let ν : ℂ → ℂ := fun z => μ z + σ z * conj (μ (aKd z))
  have jtS : ∀ᶠ z in 𝓝 (0 : ℂ), ν z = 0 := by
    filter_upwards [hzero, bCu] with z hz hj
    simp only [ν, hz, hj, map_zero, mul_zero, add_zero]
  have t6M : Qg ℝ ∞ ν := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z = 0
    · subst z
      exact contDiffAt_const.congr_of_eventuallyEq jtS
    · have hσ : Qt ℝ ∞ σ z := by
        simpa only [σ, div_eq_mul_inv] using!
          ((contDiffAt_id : Qt ℝ ∞ (fun z : ℂ => z) z).mul
            (conjCLE.contDiff.contDiffAt.inv (star_ne_zero.mpr hz))).pow 2
      have hμJ := k5I.contDiffAt.comp z (h6j hz)
      exact k5I.contDiffAt.add (hσ.mul (conjCLE.contDiff.contDiffAt.comp z hμJ))
  have oro : Qw ν := by
    rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact]
    filter_upwards [jtQ,
      (k5K.mono_right nhdsWithin_le_nhds).eventually hzero]
      with z hz hj
    simp only [ν, hz, hj, map_zero, mul_zero, add_zero, Pi.zero_apply]
  have lU (z : ℂ) (hz : ‖z‖ ≤ 1) : ν z = μ z := by
    have hj : μ (aKd z) = 0 := by
      by_cases hne : z = 0
      · subst z
        simpa only [aKd, map_zero, inv_zero] using hμ0
      · apply hout
        simp only [aKd, norm_inv, norm_conj]
        exact (one_le_inv₀ (norm_pos_iff.mpr hne)).mpr hz
    simp only [ν, hj, map_zero, mul_zero, add_zero]
  obtain ⟨fIq, hmax⟩ :=
    k5I.continuous.norm.exists_forall_ge_of_hasCompactSupport orn.norm
  have t6O (z : ℂ) : ‖ν z‖ ≤ ‖μ fIq‖ := by
    by_cases hz : ‖z‖ ≤ 1
    · rw [lU z hz]
      exact hmax z
    · have hzne : z ≠ 0 := by intro he; simp only [he, norm_zero] at hz; exact hz (by norm_num)
      have hσ : ‖σ z‖ = 1 := by
        simp only [σ, norm_pow, norm_div, norm_conj,
          div_self (norm_ne_zero_iff.mpr hzne), one_pow]
      simp only [ν, hout z (le_of_lt (lt_of_not_ge hz)), zero_add, norm_mul, norm_conj, hσ, one_mul]
      exact hmax _
  have href (z : ℂ) (hz : z ≠ 0) :
      ν z = (z / conj z) ^ 2 * conj (ν (aKd z)) := by
    have hc : conj z ≠ 0 := star_ne_zero.mpr hz
    dsimp only [ν, σ]
    simp only [map_add, map_mul, map_pow, map_div₀, conj_conj,
      aKd, map_inv₀]
    field_simp
    ring
  let νS := oro.toSchwartzMap t6M
  obtain ⟨f, hf, hfi, hf0, hf1, hclosed, hopen, heq⟩ :=
    t6Q νS oro (hsub fIq) t6O jtS href
  refine ⟨f, hf, hfi, hf0, hf1, hclosed, hopen, ?_⟩
  intro z hz
  have hh := heq z
  change _ = ν z * _ at hh
  rw [lU z hz] at hh
  exact hh
end Complex
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Matrix
open scoped Topology ContDiff ComplexConjugate
namespace Complex
def cHx (K : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  ((K 0 0 - K 1 1 : ℝ) + (2 * K 0 1 : ℝ) * I) /
    (K 0 0 + K 1 1 + 2 * Real.sqrt K.det : ℝ)
private theorem jtU (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : K.PosDef) :
    0 < K 0 0 + K 1 1 + 2 * Real.sqrt K.det ∧
      (Real.sqrt K.det) ^ 2 = K 0 0 * K 1 1 - (K 0 1) ^ 2 := by
  have hs : K 1 0 = K 0 1 := hK.isHermitian.apply 0 1
  have hdet : K.det = K 0 0 * K 1 1 - (K 0 1) ^ 2 := by
    rw [Matrix.det_fin_two, hs]
    ring
  refine ⟨?_, ?_⟩
  · linarith [hK.diag_pos (i := 0), hK.diag_pos (i := 1), Real.sqrt_nonneg K.det]
  · rw [Real.sq_sqrt hK.det_pos.le, hdet]
theorem t6V
    (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : K.PosDef) :
    ‖cHx K‖ < 1 := by
  let d := K 0 0 + K 1 1 + 2 * Real.sqrt K.det
  let N : ℂ := (K 0 0 - K 1 1 : ℝ) + (2 * K 0 1 : ℝ) * I
  have hd : 0 < d := (jtU K hK).1
  have dl4 : ‖N‖ ^ 2 = (K 0 0 - K 1 1) ^ 2 + 4 * (K 0 1) ^ 2 := by
    simp only [N, Complex.sq_norm, normSq_apply, add_re, add_im,
      ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
    ring
  have htrace : 0 < K 0 0 + K 1 1 := add_pos hK.diag_pos hK.diag_pos
  have yT : 0 < Real.sqrt K.det := Real.sqrt_pos.mpr hK.det_pos
  have hnorm : ‖N‖ < d := by
    have hs := (jtU K hK).2
    dsimp only [d]
    nlinarith [norm_nonneg N, Real.sqrt_nonneg K.det]
  change ‖N / (d : ℂ)‖ < 1
  rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hd]
  exact (div_lt_one hd).mpr hnorm
theorem t6T
    (K : Matrix (Fin 2) (Fin 2) ℝ) (hK : K.PosDef) (v : ℂ) :
    K 0 0 * v.re ^ 2 + 2 * K 0 1 * v.re * v.im + K 1 1 * v.im ^ 2 =
      ((K 0 0 + K 1 1 + 2 * Real.sqrt K.det) / 4) *
        ‖v + cHx K * conj v‖ ^ 2 := by
  let d := K 0 0 + K 1 1 + 2 * Real.sqrt K.det
  let p := (K 0 0 - K 1 1) / d
  let q := (2 * K 0 1) / d
  have hd : d ≠ 0 := (jtU K hK).1.ne'
  have hs := (jtU K hK).2
  have h0 : (d / 4) * ((1 + p) ^ 2 + q ^ 2) = K 0 0 := by
    apply mul_right_cancel₀ hd
    calc
      _ = ((d + (K 0 0 - K 1 1)) ^ 2 + (2 * K 0 1) ^ 2) / 4 := by
        dsimp only [p, q]
        field_simp
      _ = K 0 0 * d := by dsimp only [d]; nlinarith
  have h1 : (d / 4) * ((1 - p) ^ 2 + q ^ 2) = K 1 1 := by
    apply mul_right_cancel₀ hd
    calc
      _ = ((d - (K 0 0 - K 1 1)) ^ 2 + (2 * K 0 1) ^ 2) / 4 := by
        dsimp only [p, q]
        field_simp
      _ = K 1 1 * d := by dsimp only [d]; nlinarith
  have h01 : (d / 4) * (2 * q) = K 0 1 := by dsimp only [q]; field_simp; ring
  have hp : (cHx K).re = p := by
    simp only [cHx, div_ofReal_re, add_re, ofReal_re,
      mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero]
    rfl
  have hq : (cHx K).im = q := by
    simp only [cHx, div_ofReal_im, add_im, ofReal_im,
      mul_im, ofReal_re, I_re, I_im, mul_one, zero_mul, add_zero, zero_add]
    rfl
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im,
    mul_re, mul_im, conj_re, conj_im, hp, hq]
  change _ = (d / 4) * _
  linear_combination -v.re ^ 2 * h0 - v.im ^ 2 * h1 - (2 * v.re * v.im) * h01
end Complex
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 3
open Set Bundle Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
noncomputable def bft (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (p : M) (z : ℝ × ℝ) :
    csE n :=
  (z.1, ((chartAt (Qa ℝ (Fin n)) p) (c z.2 z.1).1,
    (oc P.flow c z.1 z.2, aoD P c z.1 z.2)))
noncomputable def eMF (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (p : M) (z : ℝ × ℝ) :
    dmm n :=
  (bft P c p z,
    deriv (fun x => bft P c p (z.1, x)) z.2,
    deriv (deriv (fun x => bft P c p (z.1, x))) z.2)
theorem fd8
    (P : oY.ac5 F circumference) (c : ℝ → ℝ → P.charts.Point)
    (hc : aeE P.flow c) (p : M) {t x : ℝ} (ht : t ∈ Ioo a b)
    (hx : (c x t).1 ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    Qt ℝ ∞ (bft P c p) (t, x) := by
  let := P.charts.chartedSpace
  have hswap : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (z.2, z.1)) (t, x) := by fun_prop
  have iJ : univ ×ˢ Ioo a b ∈ 𝓝 (x, t) :=
    (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, ht⟩
  have aak : Qy 𝓘(ℝ, ℝ × ℝ) (𝓡 (n + 1)) ∞
      (fun z : ℝ × ℝ => c z.2 z.1) (t, x) :=
    (hc.aoa.contMDiffAt iJ).comp (t, x) hswap.contMDiffAt
  have hfst : Ql (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.charts.Point → M) :=
    contMDiff_fst.comp P.charts.aI7
  have hbase := hfst.contMDiffAt.comp (t, x) aak
  have lC : Qy (𝓡 n) (𝓡 n) ∞
      (chartAt (Qa ℝ (Fin n)) p) (c x t).1 :=
    contMDiffOn_chart.contMDiffAt
      ((chartAt (Qa ℝ (Fin n)) p).open_source.mem_nhds hx)
  have hq := (lC.comp (t, x) hbase).contDiffAt
  have hv := ((oY.bqj P.flow c hc).contDiffAt iJ).comp
    (t, x) hswap
  have hu := ((k6d P c hc).contDiffAt iJ).comp (t, x) hswap
  exact contDiffAt_fst.prodMk (hq.prodMk (hv.prodMk hu))
theorem h6E
    (P : oY.ac5 F circumference) (c : ℝ → ℝ → P.charts.Point)
    (hc : aeE P.flow c) (p : M) {t x : ℝ} (ht : t ∈ Ioo a b)
    (hx : (c x t).1 ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    deriv (fun y => bft P c p (t, y)) x =
      (0, (deriv (fun y => (chartAt (Qa ℝ (Fin n)) p) (c y t).1) x,
        (deriv (oc P.flow c t) x, deriv (aoD P c t) x))) := by
  have hq := (gtR P c hc p
    (Ioo_subset_Icc_self ht) hx).differentiableAt.hasDerivAt
  have hv := ((oY.c8U P.flow c hc (Ioo_subset_Icc_self ht)).differentiable
    (by norm_num) x).hasDerivAt
  have hu := (jui P c hc
    (Ioo_subset_Icc_self ht) x).differentiableAt.hasDerivAt
  exact ((hasDerivAt_const x t).prodMk (hq.prodMk (hv.prodMk hu))).deriv
theorem os9 [T2Space M]
    (P : oY.ac5 F circumference) (c : ℝ → ℝ → P.charts.Point)
    (hc : aeE P.flow c) (p : M) {t x : ℝ} (ht : t ∈ Ioo a b)
    (hx : (c x t).1 ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    deriv (deriv (fun y => bft P c p (t, y))) x =
      (0, (deriv (deriv (fun y => (chartAt (Qa ℝ (Fin n)) p) (c y t).1)) x,
        (deriv (deriv (oc P.flow c t)) x, deriv (deriv (aoD P c t)) x))) := by
  have hq := (otc P c hc p ht hx).differentiableAt.hasDerivAt
  have hv : Qg ℝ ∞ (oc P.flow c t) :=
    (oY.bqj P.flow c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hu : Qg ℝ ∞ (aoD P c t) :=
    (k6d P c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hv' : Qm (deriv (oc P.flow c t))
      (deriv (deriv (oc P.flow c t)) x) x :=
    ((hv.contDiffAt.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt
  have hu' : Qm (deriv (aoD P c t))
      (deriv (deriv (aoD P c t)) x) x :=
    ((hu.contDiffAt.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt
  have hprod := (hasDerivAt_const x (0 : ℝ)).prodMk (hq.prodMk (hv'.prodMk hu'))
  have hbase : Qj (fun y => (c y t).1) :=
    continuous_fst.comp (hc.wA_regular t (Ioo_subset_Icc_self ht)).continuous
  have heq : deriv (fun y => bft P c p (t, y)) =ᶠ[𝓝 x]
      fun y => (0, (deriv (fun z => (chartAt (Qa ℝ (Fin n)) p) (c z t).1) y,
        (deriv (oc P.flow c t) y, deriv (aoD P c t) y))) := by
    filter_upwards [hbase.continuousAt
      ((chartAt (Qa ℝ (Fin n)) p).open_source.mem_nhds hx)] with y hy
    exact h6E P c hc p ht hy
  exact (hprod.congr_of_eventuallyEq heq).deriv
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.bSv
variable {M : Type u} [Qc M] [Qf lQ M]
  [Qi (𝓡 3) ∞ M]
set_option maxHeartbeats 1200000 in
theorem tQ5
    [T2Space M] [CompactSpace M]
    {a b : ℝ} (F : bY 3 M (Icc a b))
    (k21 : ∀ q ∈ Ioo a b, ∀ gamma : yW (M := M),
      Ql (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (qo gamma) →
      (∀ x, jV (n := 3) (qo gamma) x ≠ 0) →
      Function.Injective (gamma : q9 → M) →
      Nonempty (aok (F.metric q) gamma) →
      Nonempty (aAy (F.metric q) (F.connection q) gamma))
    (tUm : ∀ q ∈ Ioo a b,
      olS (F.metric q) (F.connection q)) :
    jr0 F := by
  intro J hJ hJF C q hq hinj epsilon _hepsilon aVp delta hdelta
  have hsmooth : Ql (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (qo (C.loops q)) :=
    C.aoa.comp_contMDiff
      (contDiff_id.prodMk (contDiff_const (c := q))).contMDiff
      (fun _ => ⟨mem_univ _, hq⟩)
  obtain ⟨S⟩ := k21 q (hJF hq) (C.loops q) hsmooth (C.immersed q hq) hinj (C.filled q hq)
  obtain ⟨E, W, hW, hagree, hRI, hE0, avZ, hder⟩ :=
    tT0 F hJ hJF C hq hinj S
  obtain ⟨H, hH⟩ := tUh (F.connection q) (C.loops q) hinj
  obtain ⟨hQI, hHI, hGB⟩ := tUm q (hJF hq) (C.loops q) S
    hsmooth (C.immersed q hq) hinj H hH
  have hWI := tUi (F.metric q) S.cQf W hW.continuous
  have hres (x : ℝ) : (F.metric q).cV (qo (C.loops q) x)
      (W (qo (C.loops q) x) - H (qo (C.loops q) x)) ≤ epsilon := by
    rw [hagree x, hH x]
    exact aVp x
  have aqc := tUk S hsmooth (C.immersed q hq) W H hres hWI hHI
  obtain ⟨tUn, hscalar⟩ := tUl F (Ioo_subset_Icc_self (hJF hq)) S
  let R := ∫ z in n7, c9x (F.connection q) S.disk.map z
  let B := ∫ theta in (-Real.pi)..Real.pi,
    (F.metric q).inner (S.disk.map (Proofs.lT.lO theta))
      (W (S.disk.map (Proofs.lT.lO theta)))
      (mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7
        (Proofs.lT.lO theta) (Proofs.lT.lO theta))
  let bound := -2 * Real.pi - aSJ F q *
    als (F.metric q) (C.loops q) / 2 +
    epsilon * ayZ (F.metric q) (C.loops q)
  have aoW : (∫ z in n7,
      c9x (F.connection q) S.disk.map z -
        (F.connection q).aF (S.disk.map z) *
          abV (F.metric q) S.disk.map z / 2) =
      R - ∫ z in n7, (F.connection q).aF (S.disk.map z) *
        abV (F.metric q) S.disk.map z / 2 :=
    integral_sub hRI tUn
  rw [aoW] at hGB
  have hbound : -R + B ≤ bound := by
    dsimp only [bound, R, B]
    linarith [hGB, aqc, hscalar]
  have hslope : Tendsto (fun h : ℝ => (E (q + h) - E q) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (-R + B)) := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using hder.tendsto_slope_zero_right
  have tUo : ∀ᶠ h in 𝓝[>] (0 : ℝ), (E (q + h) - E q) / h < -R + B + delta :=
    hslope.eventually (Iio_mem_nhds (by linarith))
  have hshift : Tendsto (fun h : ℝ => q + h) (𝓝[>] (0 : ℝ)) (𝓝 q) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds.add tendsto_id :
        Tendsto (fun h : ℝ => q + h) (𝓝 (0 : ℝ)) (𝓝 (q + 0))).mono_left nhdsWithin_le_nhds)
  filter_upwards [tUo, hshift.eventually avZ, self_mem_nhdsWithin] with h hs hb hh
  have hpos : 0 < h := hh
  have hnum : als (F.metric (q + h)) (C.loops (q + h)) -
      als (F.metric q) (C.loops q) ≤ E (q + h) - E q := by
    rw [hE0]
    exact sub_le_sub_right hb _
  exact (div_le_div_of_nonneg_right hnum hpos.le).trans
    (hs.le.trans (by change -R + B + delta ≤ bound + delta; linarith))
end PoincareMT.bSv
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 5
noncomputable section
open Set Filter Metric Complex MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.amO
variable {n : ℕ}
def bdK
    (G : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (q : Fin n → ℂ) : Qa ℝ (Fin n) × Qa ℝ (Fin n) :=
  let a := aM2 q
  let b := a7H q
  let s := (Real.sqrt (G a a))⁻¹
  (s • a, s • b)
private theorem tTD :
    Qd ℝ ∞
      (fun p : (Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n) →L[ℝ] ℝ) × (Fin n → ℂ) =>
          bdK p.1 p.2)
      {p | 0 < p.1 (aM2 p.2) (aM2 p.2)} := by
  let V := {p : (Qa ℝ (Fin n) →L[ℝ]
    Qa ℝ (Fin n) →L[ℝ] ℝ) × (Fin n → ℂ) |
      0 < p.1 (aM2 p.2) (aM2 p.2)}
  have ha : Qg ℝ ∞ (fun p : (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ) × (Fin n → ℂ) => aM2 p.2) :=
    aM2.contDiff.comp contDiff_snd
  have hb : Qg ℝ ∞ (fun p : (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ) × (Fin n → ℂ) => a7H p.2) :=
    a7H.contDiff.comp contDiff_snd
  have hs : Qd ℝ ∞
      (fun p : (Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n) →L[ℝ] ℝ) × (Fin n → ℂ) =>
          (Real.sqrt (p.1 (aM2 p.2) (aM2 p.2)))⁻¹) V :=
    (((contDiff_fst.clm_apply ha).clm_apply ha).contDiffOn.sqrt
      (fun _ h => ne_of_gt h)).inv (fun _ h => (Real.sqrt_pos.mpr h).ne')
  exact (hs.smul ha.contDiffOn).prodMk (hs.smul hb.contDiffOn)
theorem omb
    (G : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (q : Fin n → ℂ)
    (hpos : 0 < G (aM2 q) (aM2 q))
    (mD : G (aM2 q) (a7H q) = 0)
    (hdiag : G (a7H q) (a7H q) =
      G (aM2 q) (aM2 q)) :
    let F := bdK G q
    G F.1 F.1 = 1 ∧ G F.1 F.2 = 0 ∧ G F.2 F.2 = 1 := by
  let rho := G (aM2 q) (aM2 q)
  have hs : Real.sqrt rho ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have jg : (Real.sqrt rho)⁻¹ * ((Real.sqrt rho)⁻¹ * rho) = 1 := by
    field_simp
    exact (Real.sq_sqrt hpos.le).symm
  simpa only [bdK, map_smul, smul_apply, smul_eq_mul,
    mD, hdiag, mul_zero, rho] using
      And.intro jg (And.intro (show (0 : ℝ) = 0 from rfl) jg)
private theorem tTE
    {E F : Type*} [Qk E] [Qq ℝ E]
    [Qk F] [Qq ℝ F]
    {q : ℂ → E} {H : E → F} {K : Set ℂ} {V : Set E}
    (hK : Qn K) (hq : Qh q K) (hV : IsOpen V)
    (hqV : MapsTo q K V) (hH : Qd ℝ 1 H V)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ z ∈ K, ∀ w ∈ K, ‖q z - q w‖ ≤ C * Real.sqrt ‖z - w‖) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z ∈ K, ∀ w ∈ K,
      ‖H (q z) - H (q w)‖ ≤ D * Real.sqrt ‖z - w‖ := by
  have hloc : LocallyLipschitzOn (q '' K) H := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨L, T, hT, hL⟩ :=
      (hH.contDiffAt (hV.mem_nhds (hqV hz))).exists_lipschitzOnWith
    exact ⟨L, T, mem_nhdsWithin_of_mem_nhds hT, hL⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact (hK.image_of_continuousOn hq)
  refine ⟨L * C, mul_nonneg L.coe_nonneg hC, ?_⟩
  intro z hz w hw
  calc
    ‖H (q z) - H (q w)‖ ≤ L * ‖q z - q w‖ := by
      simpa only [dist_eq_norm] using
        hL.dist_le_mul (q z) (mem_image_of_mem q hz) (q w) (mem_image_of_mem q hw)
    _ ≤ L * (C * Real.sqrt ‖z - w‖) :=
      mul_le_mul_of_nonneg_left (hb z hz w hw) L.coe_nonneg
    _ = _ := by ring
set_option maxHeartbeats 1800000 in
theorem omt {n : ℕ}
    (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
    {H : ℂ → EuclideanSpace ℝ (Fin n)} {Q : ℂ → Fin n → ℂ}
    {r : ℝ} (hr : 0 < r) (m : ℕ)
    (hH : ContDiffOn ℝ 1 H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hQ : ContinuousOn Q (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hQ1 : ContDiffOn ℝ 1 Q (ball (0 : ℂ) r ∩ {z | 0 < z.im}))
    (bb6 : ∀ z ∈ closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}, Q z ≠ 0)
    (xg : ∀ z ∈ closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im},
      atB.aEQ H r z = z ^ m • Q z)
    (abP : ∀ z ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im},
      let T := fderivWithin ℝ H (closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im}) z
      g.inner (H z) (T 1) (T 1) = g.inner (H z) (T I) (T I) ∧
        g.inner (H z) (T 1) (T I) = 0)
    (dPj : MemLp (fun z => fderiv ℝ Q z 1)
      2 (volume.restrict (ball (0 : ℂ) r ∩ {z | 0 < z.im})))
    (dPk : MemLp (fun z => fderiv ℝ Q z I)
      2 (volume.restrict (ball (0 : ℂ) r ∩ {z | 0 < z.im})))
    {C : ℝ} (hC : 0 ≤ C)
    (aru : ∀ z ∈ closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im},
      ∀ w ∈ closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im},
        ‖Q z - Q w‖ ≤ C * Real.sqrt ‖z - w‖) :
    let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
    let W := ball (0 : ℂ) r ∩ {z | 0 < z.im}
    let F := fun z => bdK (g.jd (H z)) (Q z)
    ContinuousOn F K ∧ ContDiffOn ℝ 1 F W ∧
      (∀ z ∈ K, g.inner (H z) (F z).1 (F z).1 = 1 ∧
        g.inner (H z) (F z).1 (F z).2 = 0 ∧
        g.inner (H z) (F z).2 (F z).2 = 1) ∧
      MemLp (fun z => fderiv ℝ F z 1) 2 (volume.restrict W) ∧
      MemLp (fun z => fderiv ℝ F z I) 2 (volume.restrict W) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ z ∈ K, ∀ w ∈ K,
        ‖F z - F w‖ ≤ D * Real.sqrt ‖z - w‖ := by
  let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  let W := ball (0 : ℂ) r ∩ {z | 0 < z.im}
  let G := fun z => g.jd (H z)
  let a := fun z => aM2 (Q z)
  let b := fun z => a7H (Q z)
  let F := fun z => bdK (G z) (Q z)
  obtain ⟨hW, _hKclosed, fI3, hclosure⟩ := atB.bsY hr
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) r).inter_right
    (isClosed_le continuous_const continuous_im)
  have hWK : W ⊆ K := fun z hz => ⟨ball_subset_closedBall hz.1, (show 0 < z.im from hz.2).le⟩
  have hKW : K ⊆ closure W := by rw [hclosure]
  have hKconv : Convex ℝ K := (convex_closedBall (0 : ℂ) r).inter
    ((convex_Ici (0 : ℝ)).linear_preimage Complex.imCLM.toLinearMap)
  have hG : ContDiffOn ℝ 1 G K :=
    ((contDiff_iff_contDiffAt.mpr g.afL).of_le
      (by simp)).comp_contDiffOn hH
  have ha : ContinuousOn a K := aM2.continuous.comp_continuousOn hQ
  have hb : ContinuousOn b K := a7H.continuous.comp_continuousOn hQ
  have omu (z : ℂ) (hz : z ∈ W) : G z (a z) (b z) = 0 ∧
      G z (b z) (b z) = G z (a z) (a z) := by
    have hf := xg z (hWK hz)
    have hc := abP z (hWK hz)
    have hn := atB.dzH hz
    simp only [atB.aEQ, fderivWithin_of_mem_nhds hn] at hf
    change amD H z = z ^ m • Q z at hf
    dsimp only at hc
    rw [fderivWithin_of_mem_nhds hn] at hc
    change G z (fderiv ℝ H z 1) (fderiv ℝ H z 1) =
        G z (fderiv ℝ H z I) (fderiv ℝ H z I) ∧
      G z (fderiv ℝ H z 1) (fderiv ℝ H z I) = 0 at hc
    obtain ⟨he1, heI⟩ := b97 H z
    rw [hf] at he1 heI
    have hzne : z ≠ 0 := by
      intro he
      have hi : 0 < z.im := hz.2
      simp only [he, zero_im, lt_self_iff_false] at hi
    exact h4G (G z) (fun v w => g.symm (H z) v w)
      (pow_ne_zero m hzne) (Q z) (by simpa only [he1, heI] using hc.2)
      (by simpa only [he1, heI] using hc.1.symm)
  have mD : EqOn (fun z => G z (a z) (b z)) (fun _ => 0) K :=
    (show EqOn (fun z => G z (a z) (b z)) (fun _ => 0) W from
      fun z hz => (omu z hz).1).of_subset_closure
        ((hG.continuousOn.clm_apply ha).clm_apply hb) continuousOn_const hWK hKW
  have hdiag : EqOn (fun z => G z (b z) (b z)) (fun z => G z (a z) (a z)) K :=
    (show EqOn (fun z => G z (b z) (b z)) (fun z => G z (a z) (a z)) W from
      fun z hz => (omu z hz).2).of_subset_closure
        ((hG.continuousOn.clm_apply hb).clm_apply hb)
        ((hG.continuousOn.clm_apply ha).clm_apply ha) hWK hKW
  have hpos (z : ℂ) (hz : z ∈ K) : 0 < G z (a z) (a z) :=
    eL0 (G z) (g.pos (H z)) (bb6 z hz) (hdiag hz)
  let E := (EuclideanSpace ℝ (Fin n) →L[ℝ]
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) × (Fin n → ℂ)
  let : NormedAddCommGroup E := inferInstance
  let : NormedSpace ℝ E := inferInstance
  let q : ℂ → E := fun z => (G z, Q z)
  let V : Set E := {p | 0 < p.1 (aM2 p.2) (aM2 p.2)}
  let N : E → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    fun p => bdK p.1 p.2
  have hV : IsOpen V := isOpen_lt continuous_const
    ((continuous_fst.clm_apply (aM2.continuous.comp continuous_snd)).clm_apply
      (aM2.continuous.comp continuous_snd))
  have hq : ContinuousOn q K := hG.continuousOn.prodMk hQ
  have hq1 : ContDiffOn ℝ 1 q W := (hG.mono hWK).prodMk hQ1
  have hqV : MapsTo q K V := fun z hz => hpos z hz
  have hN : ContDiffOn ℝ 1 N V := tTD.of_le (by simp)
  have hpart (v : ℂ) (hv : v = 1 ∨ v = I) :
      MemLp (fun z => fderiv ℝ F z v) 2 (volume.restrict W) := by
    have hdG := fI4 hK fI3 hW hWK hG v
    rw [inter_eq_right.mpr hWK] at hdG
    have hdQ : MemLp (fun z => fderiv ℝ Q z v) 2 (volume.restrict W) :=
      hv.elim (fun h => h ▸ dPj) (fun h => h ▸ dPk)
    have hdq : MemLp (fun z => fderiv ℝ q z v) 2 (volume.restrict (K ∩ W)) := by
      rw [inter_eq_right.mpr hWK]
      have z8 : MemLp (fun z => (fderiv ℝ G z v, fderiv ℝ Q z v))
          2 (volume.restrict W) := memLp_prod_iff.mpr ⟨hdG, hdQ⟩
      apply z8.ae_eq
      filter_upwards [ae_restrict_mem hW.measurableSet] with z hz
      have hh := ((hG.mono hWK).contDiffAt (hW.mem_nhds hz)).differentiableAt one_ne_zero
      have hqz := (hQ1.contDiffAt (hW.mem_nhds hz)).differentiableAt one_ne_zero
      exact (congrArg (fun L : ℂ →L[ℝ] E => L v)
        (hh.hasFDerivAt.prodMk hqz.hasFDerivAt).fderiv).symm
    have hh := jsc hK hW hV hq hq1 hqV hN v hdq
    change MemLp (fun z => fderiv ℝ F z v) 2 (volume.restrict (K ∩ W)) at hh
    rwa [inter_eq_right.mpr hWK] at hh
  refine ⟨hN.continuousOn.comp hq hqV, hN.comp hq1 (hqV.mono hWK Subset.rfl),
    (fun z hz => omb (G z) (Q z)
      (hpos z hz) (mD hz) (hdiag hz)), hpart 1 (Or.inl rfl), hpart I (Or.inr rfl), ?_⟩
  obtain ⟨L, hL⟩ := hG.exists_lipschitzOnWith one_ne_zero hKconv hK
  have kPH : ∀ z ∈ K, ∀ w ∈ K,
      ‖q z - q w‖ ≤ (L * Real.sqrt (2 * r) + C) * Real.sqrt ‖z - w‖ := by
    intro z hz w hw
    have hd : ‖z - w‖ ≤ 2 * r := by
      have hh := norm_sub_le z w
      have hz' := mem_closedBall_zero_iff.mp hz.1
      have hw' := mem_closedBall_zero_iff.mp hw.1
      linarith
    have hds : ‖z - w‖ ≤ Real.sqrt (2 * r) * Real.sqrt ‖z - w‖ := by
      calc
        _ = Real.sqrt ‖z - w‖ * Real.sqrt ‖z - w‖ := (Real.mul_self_sqrt (norm_nonneg _)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hd) (Real.sqrt_nonneg _)
    have hGb : ‖G z - G w‖ ≤ L * ‖z - w‖ := by
      simpa only [dist_eq_norm] using hL.dist_le_mul z hz w hw
    change max ‖G z - G w‖ ‖Q z - Q w‖ ≤ _
    apply max_le
    · calc
        _ ≤ L * ‖z - w‖ := hGb
        _ ≤ L * (Real.sqrt (2 * r) * Real.sqrt ‖z - w‖) :=
          mul_le_mul_of_nonneg_left hds L.coe_nonneg
        _ ≤ _ := by nlinarith [Real.sqrt_nonneg ‖z - w‖]
    · calc
        _ ≤ C * Real.sqrt ‖z - w‖ := aru z hz w hw
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (mul_nonneg L.coe_nonneg (Real.sqrt_nonneg _)))
          (Real.sqrt_nonneg _)
  exact tTE hK hq hV hqV hN
    (by positivity : 0 ≤ (L : ℝ) * Real.sqrt (2 * r) + C) kPH
end PoincareMT.amO
namespace PoincareMT.aAy
open amO atB
open scoped Manifold
variable {M : Type*} [Qc M] [T2Space M]
  [Qf lQ M] [Qi (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {connection : aO g}
  {gamma : yW (M := M)}
set_option maxHeartbeats 1200000 in
theorem tSs (S : aAy g connection gamma)
    (hinj : Function.Injective (gamma : q9 → M))
    (hsmooth : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (gamma ∘ al7))
    (l7 : ∀ s : ℝ, jV (n := 3) (gamma ∘ al7) s ≠ 0)
    {x : aW} (hx : ‖x‖ = 1) :
    let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
    let p := e.symm x
    let chart := chartAt lQ (S.disk.map x)
    let P := e ∘ awh p
    let H := chart ∘ S.disk.map ∘ P
    ∃ (gE : RiemannianMetric 3 lQ) (DE : aO gE)
      (r : ℝ) (m : ℕ) (Q : ℂ → Fin 3 → ℂ), 0 < r ∧ Even m ∧
      let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
      let W := ball (0 : ℂ) r ∩ {z | 0 < z.im}
      let F := fun z => bdK (gE.jd (H z)) (Q z)
      MapsTo P K n7 ∧ MapsTo (S.disk.map ∘ P) K chart.source ∧
      ContDiffOn ℝ 1 H K ∧ ContDiffOn ℝ ∞ H W ∧
      (∀ z ∈ K, ∀ᶠ y in 𝓝 (H z), ∀ a b : lQ,
        gE.inner y a b = g.inner (chart.symm y)
          (mfderiv (𝓡 3) (𝓡 3) chart.symm y a)
          (mfderiv (𝓡 3) (𝓡 3) chart.symm y b)) ∧
      (∀ z ∈ K, ∀ v : ℂ,
        gE.inner (H z) (fderivWithin ℝ H K z v) (fderivWithin ℝ H K z v) =
          bLu g S.disk.map (P z) *
            ‖Complex.I * awh p z‖ ^ 2 * ‖v‖ ^ 2) ∧
      (∀ z ∈ W, ahO (amD H) z =
        bfp DE H z (amD H z)) ∧
      ContinuousOn Q K ∧ ContDiffOn ℝ 1 Q W ∧
      (∀ z ∈ K, Q z ≠ 0) ∧
      (∀ z ∈ K, aEQ H r z = z ^ m • Q z) ∧
      ContinuousOn F K ∧ ContDiffOn ℝ 1 F W ∧
      (∀ z ∈ K, gE.inner (H z) (F z).1 (F z).1 = 1 ∧
        gE.inner (H z) (F z).1 (F z).2 = 0 ∧
        gE.inner (H z) (F z).2 (F z).2 = 1) ∧
      MemLp (fun z => fderiv ℝ F z 1) 2 (volume.restrict W) ∧
      MemLp (fun z => fderiv ℝ F z I) 2 (volume.restrict W) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ w ∈ K,
        ‖F z - F w‖ ≤ C * Real.sqrt ‖z - w‖ := by
  obtain ⟨gE, DE, r, m, Q, hr, hm, hP, hsrc, hH, hHi, hg, hn, heq,
      hQc, hQi, bb6, hf, h1, hI, C, hC, aru⟩ :=
    S.tTr hinj hsmooth l7 hx
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let P := e ∘ awh (e.symm x)
  let H := (chartAt lQ (S.disk.map x)) ∘ S.disk.map ∘ P
  let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  have abP (z : ℂ) (hz : z ∈ K) :
      let T := fderivWithin ℝ H K z
      gE.inner (H z) (T 1) (T 1) = gE.inner (H z) (T I) (T I) ∧
        gE.inner (H z) (T 1) (T I) = 0 := by
    let T := fderivWithin ℝ H K z
    have hn1 := hn z hz 1
    have hnI := hn z hz I
    have hsum := hn z hz (1 + I)
    have hnorm : ‖(1 : ℂ) + I‖ ^ 2 = 2 := by
      norm_num [Complex.sq_norm, Complex.normSq_apply]
    simp only [norm_one, norm_I, one_pow, mul_one] at hn1 hnI
    rw [hnorm, map_add] at hsum
    change gE.inner (H z) (T 1 + T I) (T 1 + T I) = _ at hsum
    simp only [map_add, add_apply] at hsum
    rw [gE.symm (H z) (T I) (T 1)] at hsum
    exact ⟨hn1.trans hnI.symm, by linarith⟩
  obtain ⟨hFc, hFi, k2M, hF1, hFI, k2Z⟩ :=
    omt gE hr m hH hQc hQi bb6 hf abP h1 hI hC aru
  exact ⟨gE, DE, r, m, Q, hr, hm, hP, hsrc, hH, hHi, hg, hn, heq,
    hQc, hQi, bb6, hf, hFc, hFi, k2M, hF1, hFI, k2Z⟩
end PoincareMT.aAy
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter Complex InnerProductSpace
open scoped Topology ContDiff Laplacian
namespace PoincareMT.ak2
theorem olT {f : aW → ℝ} {x : aW}
    (hf : Qt ℝ 2 f x) :
    Δ f x = ∑ i : Fin 2, fderiv ℝ (fun y =>
      fderiv ℝ f y (EuclideanSpace.basisFun (Fin 2) ℝ i)) x
        (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 2) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  have hd : Qx ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero,
    zero_add, ContinuousLinearMap.flip_apply]
theorem olU (f : aW → ℝ) (z : ℂ) :
    Δ (f ∘ orthonormalBasisOneI.repr) z = Δ f (orthonormalBasisOneI.repr z) := by
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have he1 : e 1 = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    ext i
    fin_cases i <;> simp [e, orthonormalBasisOneI_repr_apply, EuclideanSpace.basisFun_apply]
  have heI : e I = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i
    fin_cases i <;> simp [e, orthonormalBasisOneI_repr_apply, EuclideanSpace.basisFun_apply]
  have h := e.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (Set.mem_univ (e z)) 2
  simp only [preimage_univ, iteratedFDerivWithin_univ] at h
  rw [laplacian_eq_iteratedFDeriv_complexPlane,
    laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 2) ℝ)]
  change (iteratedFDeriv ℝ 2 (f ∘ e) z) ![1, 1] +
    (iteratedFDeriv ℝ 2 (f ∘ e) z) ![I, I] = _
  rw [h]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, Fin.sum_univ_two]
  congr 1 <;> congr 1 <;> funext i <;> fin_cases i <;> simp [he1, heI]
theorem olV {x a : aW} (hxa : x ≠ a) :
    HarmonicAt (fun y : aW => Real.log ‖y - a‖) x := by
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let f := fun y : aW => Real.log ‖y - a‖
  have hc : HarmonicAt (fun z : ℂ => Real.log ‖z - e.symm a‖) (e.symm x) :=
    (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm
      (sub_ne_zero.mpr (fun h => hxa (e.symm.injective h)))
  have heq : f ∘ e = fun z : ℂ => Real.log ‖z - e.symm a‖ := by
    funext z
    change Real.log ‖e z - a‖ = Real.log ‖z - e.symm a‖
    congr 1
    have h := orthonormalBasisOneI.repr.norm_map (z - e.symm a)
    change ‖e (z - e.symm a)‖ = ‖z - e.symm a‖ at h
    simpa only [map_sub, e.apply_symm_apply] using h
  constructor
  · have hs : Qt ℝ 2 (fun y : aW => y - a) x :=
      contDiffAt_id.sub contDiffAt_const
    exact (hs.norm ℝ (sub_ne_zero.mpr hxa)).log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxa))
  · have ht : ∀ᶠ y in 𝓝 x,
        Δ (fun z : ℂ => Real.log ‖z - e.symm a‖) (e.symm y) = 0 :=
      e.symm.continuous.continuousAt.eventually hc.2
    filter_upwards [ht] with y hy
    have hh := olU f (e.symm y)
    change Δ (f ∘ e) (e.symm y) = Δ f (e (e.symm y)) at hh
    rw [heq, e.apply_symm_apply] at hh
    exact hh.symm.trans hy
private theorem tRH {ι : Type*} (B : Finset ι)
    (a : ι → aW) (m : ι → ℝ)
    {x : aW} (hx : ∀ i ∈ B, x ≠ a i) :
    HarmonicAt (fun y => ∑ i ∈ B, m i * Real.log ‖y - a i‖) x := by
  classical
  induction B using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (harmonicAt_const (x := x) (0 : ℝ))
  | @insert i B hi ih =>
    have hxi : x ≠ a i := hx i (Finset.mem_insert_self i B)
    have hxb : ∀ j ∈ B, x ≠ a j := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    have hh := (olV hxi).const_smul (c := m i)
    have hs := hh.add (ih hxb)
    change HarmonicAt (fun y => m i * Real.log ‖y - a i‖ +
      ∑ j ∈ B, m j * Real.log ‖y - a j‖) x at hs
    simpa only [Finset.sum_insert hi] using hs
theorem tRI {ι : Type*} (B : Finset ι)
    (a : ι → aW) (m : ι → ℝ)
    {f u : aW → ℝ} {x : aW} {c : ℝ}
    (hf : Qt ℝ 2 f x) (hx : ∀ i ∈ B, x ≠ a i)
    (heq : u =ᶠ[𝓝 x] fun y => c * f y - ∑ i ∈ B, m i * Real.log ‖y - a i‖) :
    Δ u x = c * Δ f x := by
  have hsum := tRH B a m hx
  have hh := (laplacian_congr_nhds heq).self_of_nhds
  have hsub := (hf.const_smul c).laplacian_sub hsum.1
  change Δ (fun y => c * f y - ∑ i ∈ B, m i * Real.log ‖y - a i‖) x =
    Δ (fun y => c * f y) x - Δ (fun y => ∑ i ∈ B, m i * Real.log ‖y - a i‖) x at hsub
  have hmul := laplacian_smul c hf
  change Δ (fun y => c * f y) x = c * Δ f x at hmul
  rw [hsub, hmul, hsum.2.self_of_nhds, Pi.zero_apply, sub_zero] at hh
  exact hh
end PoincareMT.ak2
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 5
noncomputable section
open Set Filter Complex Metric MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.amO
open ak2
theorem tSH {n : ℕ}
    {g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))} (D : aO g)
    {H : ℂ → EuclideanSpace ℝ (Fin n)} {Q : ℂ → Fin n → ℂ}
    {K U : Set ℂ} (hK : IsCompact K) (hKU : UniqueDiffOn ℝ K)
    (hU : IsOpen U) (hUK : U ⊆ K) (hclosure : K ⊆ closure U)
    (hH : ContDiffOn ℝ ∞ H K) (hQ : ContDiffOn ℝ 1 Q K)
    (bb6 : ∀ z ∈ K, Q z ≠ 0)
    (xg : ∀ z ∈ U, ∃ s : ℂ, s ≠ 0 ∧ amD H z = s • Q z)
    (abP : ∀ z ∈ K,
      let T := fderivWithin ℝ H K z
      g.inner (H z) (T 1) (T 1) = g.inner (H z) (T I) (T I) ∧
        g.inner (H z) (T 1) (T I) = 0) :
    let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
    let F := H ∘ e.symm
    let lam := fun z => g.inner (F z)
      (fderivWithin ℝ H K (e.symm z) 1) (fderivWithin ℝ H K (e.symm z) 1)
    IntegrableOn (fun z => -(∑ i : Fin 2, fderiv ℝ (fun y =>
      fderiv ℝ (fun w => Real.log (lam w)) y (EuclideanSpace.basisFun (Fin 2) ℝ i))
        z (EuclideanSpace.basisFun (Fin 2) ℝ i)) / 2) (e.symm ⁻¹' U) volume := by
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let Kp := e.symm ⁻¹' K
  let Up := e.symm ⁻¹' U
  let F := H ∘ e.symm
  let G := fun z => g.jd (H z)
  let PC := fun z => b5k (G z)
    (aM2 (Q z)) (a7H (Q z))
  let P := PC ∘ e.symm
  let lam := fun z => G (e.symm z)
    (fderivWithin ℝ H K (e.symm z) 1) (fderivWithin ℝ H K (e.symm z) 1)
  have hG : ContDiffOn ℝ 1 G K :=
    ((contDiff_iff_contDiffAt.mpr g.afL).of_le
      (by simp)).comp_contDiffOn (hH.of_le (by simp))
  have hnhds (z : ℂ) (hz : z ∈ U) : K ∈ 𝓝 z :=
    mem_of_superset (hU.mem_nhds hz) hUK
  have gsM (z : ℂ) (hz : z ∈ U) :
      G z (fderiv ℝ H z 1) (fderiv ℝ H z I) = 0 ∧
        G z (fderiv ℝ H z I) (fderiv ℝ H z I) = G z (fderiv ℝ H z 1) (fderiv ℝ H z 1) := by
    have hh := abP z (hUK hz)
    dsimp only at hh
    rw [fderivWithin_of_mem_nhds (hnhds z hz)] at hh
    exact ⟨hh.2, hh.1.symm⟩
  have hpart (v : ℂ) : ContinuousOn PC K ∧
      (∀ z ∈ U, PC z = b5k (G z) (fderiv ℝ H z 1) (fderiv ℝ H z I)) ∧
      MemLp (fun z => fderiv ℝ PC z v) 2 (volume.restrict U) := by
    have hh := ol2 hK hU hUK hclosure hG.continuousOn
      (hG.mono hUK) (fun z _ v w => g.symm (H z) v w)
      (fun z _ v hv => g.pos (H z) v hv) hQ.continuousOn (hQ.mono hUK) bb6
      xg gsM v (fI4 hK hKU hU hUK hG v)
      (fI4 hK hKU hU hUK hQ v)
    change ContinuousOn PC K ∧
      (∀ z ∈ U, PC z = b5k (G z) (fderiv ℝ H z 1) (fderiv ℝ H z I)) ∧
      MemLp (fun z => fderiv ℝ PC z v) 2 (volume.restrict (K ∩ U)) at hh
    rwa [inter_eq_right.mpr hUK] at hh
  have hpos (z : ℂ) (hz : z ∈ U) : 0 < G z (fderiv ℝ H z 1) (fderiv ℝ H z 1) := by
    obtain ⟨s, hs, hf⟩ := xg z hz
    have hne : amD H z ≠ 0 := by
      rw [hf]
      exact smul_ne_zero hs (bb6 z (hUK hz))
    obtain ⟨ha, hb⟩ := b97 H z
    have hh := eL0 (G z) (fun v hv => g.pos (H z) v hv) hne
      (by simpa only [ha, hb] using (gsM z hz).2)
    simpa only [ha] using hh
  have hKp : IsCompact Kp := e.symm.toHomeomorph.isCompact_preimage.mpr hK
  have hUp : IsOpen Up := hU.preimage e.symm.continuous
  have gsO : Up ⊆ Kp := preimage_mono hUK
  have hFs : ContDiffOn ℝ ∞ F Up :=
    (hH.mono hUK).comp e.symm.contDiff.contDiffOn (fun _ hz => hz)
  have hFc : ContinuousOn F Kp :=
    hH.continuousOn.comp e.symm.continuous.continuousOn (fun _ hz => hz)
  have hDc : ContinuousOn (fun z => fderivWithin ℝ H K z 1) K :=
    (hH.continuousOn_fderivWithin hKU (by simp)).clm_apply continuousOn_const
  have aq3 : ContinuousOn lam Kp :=
    ((hG.continuousOn.clm_apply hDc).clm_apply hDc).comp e.symm.continuous.continuousOn
      (fun _ hz => hz)
  have he0 : e.symm (b 0) = (1 : ℂ) := by
    apply e.injective
    rw [e.apply_symm_apply]
    ext k
    fin_cases k <;> simp [e, b, orthonormalBasisOneI_repr_apply, EuclideanSpace.basisFun_apply]
  have heI : e.symm (b 1) = I := by
    apply e.injective
    rw [e.apply_symm_apply]
    ext k
    fin_cases k <;> simp [e, b, orthonormalBasisOneI_repr_apply, EuclideanSpace.basisFun_apply]
  have hF0 (z : aW) : fderiv ℝ F z (b 0) = fderiv ℝ H (e.symm z) 1 := by
    rw [e.symm.comp_right_fderiv]
    change fderiv ℝ H (e.symm z) (e.symm (b 0)) = _
    rw [he0]
  have hF1 (z : aW) : fderiv ℝ F z (b 1) = fderiv ℝ H (e.symm z) I := by
    rw [e.symm.comp_right_fderiv]
    change fderiv ℝ H (e.symm z) (e.symm (b 1)) = _
    rw [heI]
  have dzL (z : aW) (hz : z ∈ Up) :
      lam z = G (e.symm z) (fderiv ℝ H (e.symm z) 1) (fderiv ℝ H (e.symm z) 1) := by
    dsimp only [lam]
    rw [fderivWithin_of_mem_nhds (hnhds (e.symm z) hz)]
  have hGs : ContDiffOn ℝ ∞ (fun z => g.jd (F z)) Up :=
    (contDiff_iff_contDiffAt.mpr g.afL).comp_contDiffOn hFs
  have hDs : ContDiffOn ℝ ∞ (fun z => fderiv ℝ F z (b 0)) Up :=
    (hFs.fderiv_of_isOpen (m := ∞) hUp (by simp)).clm_apply contDiffOn_const
  have gsN : ContDiffOn ℝ ∞ lam Up := by
    apply ((hGs.clm_apply hDs).clm_apply hDs).congr
    intro z hz
    rw [dzL z hz, hF0]
    rfl
  have a99 (z : aW) (hz : z ∈ Up) :
      0 < lam z ∧ xZ g F z = lam z • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hc := gsM (e.symm z) hz
    refine ⟨by rw [dzL z hz]; exact hpos (e.symm z) hz, ?_⟩
    have hpair (a d : Fin 2) :
        g.jd (F z) (fderiv ℝ F z (b a)) (fderiv ℝ F z (b d)) =
          if a = d then lam z else 0 := by
      fin_cases a <;> fin_cases d
      · change G (e.symm z) (fderiv ℝ F z (b 0)) (fderiv ℝ F z (b 0)) = lam z
        rw [hF0, dzL z hz]
      · change G (e.symm z) (fderiv ℝ F z (b 0)) (fderiv ℝ F z (b 1)) = 0
        rw [hF0, hF1]
        exact hc.1
      · change G (e.symm z) (fderiv ℝ F z (b 1)) (fderiv ℝ F z (b 0)) = 0
        rw [hF1, hF0]
        exact (g.symm _ _ _).trans hc.1
      · change G (e.symm z) (fderiv ℝ F z (b 1)) (fderiv ℝ F z (b 1)) = lam z
        rw [hF1, dzL z hz]
        exact hc.2
    ext a d
    simpa +instances only [xZ, mfderiv_eq_fderiv, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, b] using! hpair a d
  have hP : ContinuousOn P Kp :=
    (hpart 1).1.comp e.symm.continuous.continuousOn (fun _ hz => hz)
  have aQg (z : aW) (hz : z ∈ Up) : P z = cfG g F z := by
    change PC (e.symm z) = b5k (g.jd (F z))
      (fderiv ℝ F z (b 0)) (fderiv ℝ F z (b 1))
    rw [hF0, hF1]
    exact (hpart 1).2.1 (e.symm z) hz
  have hDP (i : Fin 2) : MemLp (fun z => fderiv ℝ P z (b i))
      2 (volume.restrict (Kp ∩ Up)) := by
    rw [inter_eq_right.mpr gsO]
    have heμ := orthonormalBasisOneI.measurePreserving_repr_symm.restrict_preimage_emb
      e.symm.toHomeomorph.measurableEmbedding U
    have z8 := (hpart (e.symm (b i))).2.2.comp_measurePreserving heμ
    apply z8.ae_eq
    filter_upwards with z
    rw [e.symm.comp_right_fderiv]
    rfl
  have hN (i j : Fin 2) :=
    olZ D hKp hUp hFc hFs aq3 a99 hP aQg i j (hDP i)
  have hh := ol3 D hKp hUp hFc hFs aq3 gsN a99 hN
  rwa [inter_eq_right.mpr gsO] at hh
end PoincareMT.amO
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.aAy
variable {M : Type*} [Qc M]
  [Qf lQ M] [Qi (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {connection : aO g}
  {gamma : yW (M := M)}
theorem jr7 (S : aAy g connection gamma)
    {z : aW} (hz : z ∈ ball (0 : aW) 1) :
    xZ g S.disk.map z = S.aAf z • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  have hh := S.jr1 (ball_subset_closedBall hz) i j
  simpa only [S.h4z hz, xZ, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] using hh
private theorem tRB (S : aAy g connection gamma)
    (i : Fin 2) :
    Qh (fun z => connection.e4 (S.disk.map z)
      (mfderiv (𝓡 2) (𝓡 3) S.disk.map z (EuclideanSpace.basisFun (Fin 2) ℝ i))
      (mfderiv (𝓡 2) (𝓡 3) S.disk.map z (EuclideanSpace.basisFun (Fin 2) ℝ i)))
        (ball (0 : aW) 1) := by
  let v := EuclideanSpace.basisFun (Fin 2) ℝ i
  let V := fun z => mfderiv (𝓡 2) (𝓡 3) S.disk.map z v
  have oq : Ql ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞
      (fun z : aW × aW => (⟨z.1, z.2⟩ : Qr (𝓡 2) aW)) := by
    convert! (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 2) (n := ∞)) using 1
    rw [chartedSpaceSelf_prod]
    rfl
  have hpre : Ql (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞
      (fun z => (⟨z, v⟩ : Qr (𝓡 2) aW)) :=
    oq.comp (contMDiff_id.prodMk contMDiff_const)
  have ars := S.clj.contMDiffOn_tangentMapWithin
    (m := ∞) (by simp) isOpen_ball.uniqueMDiffOn
  have hcol : Qe (𝓡 2) ((𝓡 3).prod (𝓡 3)) ∞
      (fun z => (⟨S.disk.map z, V z⟩ : Qr (𝓡 3) M))
        (ball (0 : aW) 1) := by
    apply (ars.comp hpre.contMDiffOn (fun _ hz => hz)).congr
    intro z hz
    simp only [Function.comp_apply, tangentMapWithin, V,
      mfderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hz)]
  intro z hz
  have hh := q6.nUY
    (M04.isSmoothCovariantTensor_ricciEvaluation connection)
    (S.clj.contMDiffAt (isOpen_ball.mem_nhds hz))
    (fun _ : Fin 2 => V) (fun _ => hcol.contMDiffAt (isOpen_ball.mem_nhds hz))
  exact hh.continuousAt.continuousWithinAt
set_option maxHeartbeats 1600000 in
theorem tRC (S : aAy g connection gamma) :
    IntegrableOn (fun z => c9x connection S.disk.map z -
      connection.aF (S.disk.map z) * abV g S.disk.map z / 2)
        n7 volume := by
  classical
  let Q := fun z => c9x connection S.disk.map z -
    connection.aF (S.disk.map z) * abV g S.disk.map z / 2
  let U := ball (0 : aW) 1
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have aJ9 := connection.dPh
  have hscalar := (k2J connection aJ9).continuous
  have hnorm : Qj connection.z6 := by
    simpa only [olP] using
      (M04.contMDiff_tensorNorm_sq g (M04.isSmoothCovariantTensor_ricciEvaluation
        connection)).continuous
  have hK : Qn (S.disk.map '' n7) :=
    (isCompact_closedBall (0 : aW) 1).image_of_continuousOn
      S.cQf.continuousOn
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hnorm.continuousOn
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hscalar.continuousOn
  let C := max A 1
  let D := max B 0
  have hC : 0 ≤ C := le_trans zero_le_one (le_max_right _ _)
  have hD : 0 ≤ D := le_max_right _ _
  have m5 (z : aW) (hz : z ∈ n7)
      (v : Qo (𝓡 3) (S.disk.map z)) :
      |connection.e4 (S.disk.map z) v v| ≤ C * g.inner (S.disk.map z) v v := by
    apply olQ connection aJ9 _ hC
    have hbound := (le_abs_self (connection.z6 (S.disk.map z))).trans
      (hA _ ⟨z, hz, rfl⟩)
    have hAC : A ≤ C := le_max_left _ _
    have hC1 : 1 ≤ C := le_max_right _ _
    nlinarith
  have hSc (z : aW) (hz : z ∈ n7) :
      |connection.aF (S.disk.map z)| ≤ D :=
    (hB _ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  have aoW (z : aW) (hz : z ∈ U) : Q z =
      (∑ i : Fin 2, connection.e4 (S.disk.map z)
        (mfderiv (𝓡 2) (𝓡 3) S.disk.map z (e i))
        (mfderiv (𝓡 2) (𝓡 3) S.disk.map z (e i))) -
      connection.aF (S.disk.map z) * S.aAf z / 2 := by
    dsimp only [Q]
    rw [k2F connection S.disk.map z
      (S.aAf z) (S.jr7 hz),
      h4B g S.disk.map z (S.aAf z)
        (S.jr7 hz)]
  have hcont : Qh Q U := by
    apply ((continuousOn_finsetSum Finset.univ (fun i _ => S.tRB i)).sub
      (((hscalar.comp_continuousOn S.clj.continuousOn).mul
        (S.k2D.mono ball_subset_closedBall)).div_const 2)).congr
    intro z hz
    exact aoW z hz
  have hbound (z : aW) (hz : z ∈ U) :
      ‖Q z‖ ≤ (2 * C + D / 2) * S.aAf z := by
    have hzK := ball_subset_closedBall hz
    have hcol (i : Fin 2) : g.inner (S.disk.map z)
        (mfderiv (𝓡 2) (𝓡 3) S.disk.map z (e i))
        (mfderiv (𝓡 2) (𝓡 3) S.disk.map z (e i)) = S.aAf z := by
      simpa only [S.h4z hz, ite_true, e] using
        S.jr1 hzK i i
    have h0 := m5 z hzK (mfderiv (𝓡 2) (𝓡 3) S.disk.map z (e 0))
    have h1 := m5 z hzK (mfderiv (𝓡 2) (𝓡 3) S.disk.map z (e 1))
    rw [hcol] at h0 h1
    rw [aoW z hz, Fin.sum_univ_two, Real.norm_eq_abs]
    calc
      _ ≤ |connection.e4 (S.disk.map z)
          (mfderiv (𝓡 2) (𝓡 3) S.disk.map z (e 0))
          (mfderiv (𝓡 2) (𝓡 3) S.disk.map z (e 0))| +
          |connection.e4 (S.disk.map z)
          (mfderiv (𝓡 2) (𝓡 3) S.disk.map z (e 1))
          (mfderiv (𝓡 2) (𝓡 3) S.disk.map z (e 1))| +
          |connection.aF (S.disk.map z) * S.aAf z / 2| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ C * S.aAf z + C * S.aAf z +
          D * S.aAf z / 2 := by
        rw [abs_div, abs_mul, abs_of_nonneg (S.fIZ z),
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact add_le_add (add_le_add h0 h1)
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hSc z hzK) (S.fIZ z))
            (by norm_num))
      _ = _ := by ring
  have hInt : IntegrableOn S.aAf U volume :=
    (S.k2D.integrableOn_compact
      (isCompact_closedBall (0 : aW) 1)).mono_set ball_subset_closedBall
  have hQU : IntegrableOn Q U volume :=
    (hInt.const_mul (2 * C + D / 2)).mono' (hcont.aestronglyMeasurable isOpen_ball.measurableSet)
      ((ae_restrict_mem isOpen_ball.measurableSet).mono fun z hz => hbound z hz)
  have heq : n7 =ᵐ[volume] U := by
    have aag : ∀ᵐ z : aW ∂volume, z ∉ sphere (0 : aW) 1 := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using
        Measure.addHaar_sphere volume (0 : aW) 1
    filter_upwards [aag] with z hz
    apply propext
    constructor
    · intro hK
      exact mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp hK)
        (by simpa only [mem_sphere_zero_iff_norm] using hz))
    · intro hzU
      exact ball_subset_closedBall hzU
  change Integrable Q (volume.restrict n7)
  rw [Measure.restrict_congr_set heq]
  exact hQU
end PoincareMT.aAy
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Manifold ContDiff
namespace PoincareMT
variable {M : Type*} [Qc M] [T2Space M]
  [Qf lQ M] [Qi (𝓡 3) ∞ M]
  {N : ℕ}
theorem tQ1
    (g : RiemannianMetric 3 M) (D : aO g)
    (e : M → Qa ℝ (Fin N))
    (he : Ql (𝓡 3) (𝓡 N) ∞ e) (hei : Function.Injective e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (gamma : yW (M := M))
    (kN : Function.Injective (gamma : q9 → M))
    (hsmooth : Ql (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (gamma ∘ al7))
    (l7 : ∀ s : ℝ, jV (n := 3) (gamma ∘ al7) s ≠ 0)
    (a b c : q9) :
    olB g D e gamma a b c := by
  intro F _hmin abP f hf hb htrace
  have hc := k2z F he hinj hf abP
  have hfinite := atB.tQ2 D he hei hf.smooth hb hc hf.harmonic
    gamma.continuous kN hsmooth l7 F.cZG.surjective htrace
  have hi := atB.tQV hb hc F.parameter
    F.cZG htrace hfinite
  let E := Equiv.ofBijective F.parameter ⟨hi, F.cZG.surjective⟩
  let beta : q9 ≃ₜ q9 :=
    Continuous.homeoOfEquivCompactToT2 (f := E) F.parameter.continuous
  exact ⟨beta, fun _ => rfl, hfinite⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Metric MeasureTheory
open scoped Topology ContDiff ENNReal
namespace PoincareMT.aqW
def aYN {M : Type*} (P : Qa ℝ (Fin 3) → M)
    (r : ℝ) (v0 : Qa ℝ (Fin 3))
    (v : ℝ → Qa ℝ (Fin 3)) (x z : aW) : M :=
  P (asZ r v0 v (bLy x z).1 (bLy x z).2)
def aTu {E : Type*} [Qk E] [Qq ℝ E]
    (g : Qa ℝ (Fin 3) → E) (r : ℝ)
    (v0 : Qa ℝ (Fin 3)) (v d : ℝ → Qa ℝ (Fin 3))
    (x : aW) (i : Fin 2) (z : aW) : E :=
  aW4 g r v0 v d (bLy x z).1 (bLy x z).2 i
theorem jsC {M : Type*} (P : Qa ℝ (Fin 3) → M)
    (r : ℝ) (v0 : Qa ℝ (Fin 3))
    (v : ℝ → Qa ℝ (Fin 3)) (x : aW) {p : ℝ × ℝ}
    (hp : p ∈ polarCoord.target) :
    aYN P r v0 v x (ad2 x p) = P (asZ r v0 v p.1 p.2) := by
  simp only [aYN, h5j x hp]
theorem fJe {E : Type*} [Qk E] [Qq ℝ E]
    (g : Qa ℝ (Fin 3) → E) (r : ℝ)
    (v0 : Qa ℝ (Fin 3)) (v d : ℝ → Qa ℝ (Fin 3))
    (x : aW) (i : Fin 2) {p : ℝ × ℝ} (hp : p ∈ polarCoord.target) :
    aTu g r v0 v d x i (ad2 x p) =
      aW4 g r v0 v d p.1 p.2 i := by
  simp only [aTu, h5j x hp]
theorem tWH {r ρ : ℝ} (hr : 0 < r)
    {v0 : Qa ℝ (Fin 3)} {v : ℝ → Qa ℝ (Fin 3)}
    (h0 : v0 ∈ closedBall 0 ρ)
    (hv : MapsTo v (Icc (-Real.pi) Real.pi) (closedBall 0 ρ))
    (x : aW) {z : aW} (hz : z ∈ closedBall x r) :
    asZ r v0 v (bLy x z).1 (bLy x z).2 ∈
      closedBall 0 ρ := by
  have hp : bLy x z ∈ Icc (0 : ℝ) r ×ˢ Icc (-Real.pi) Real.pi := by
    rwa [← onM x r] at hz
  exact cfI hr h0 (hv hp.2) hp.1
theorem k3s {E : Type*} [Qk E] [Qq ℝ E]
    {g : Qa ℝ (Fin 3) → E}
    {v d : ℝ → Qa ℝ (Fin 3)} {v0 : Qa ℝ (Fin 3)}
    {r ρ K : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hv : Qh v (Icc (-Real.pi) Real.pi))
    (hg : Qd ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ)
    (hvb : MapsTo v (Icc (-Real.pi) Real.pi) (closedBall 0 ρ))
    (hd : MemLp d 2 (volume.restrict (Icc (-Real.pi) Real.pi)))
    (hD : ∀ y ∈ closedBall (0 : Qa ℝ (Fin 3)) ρ, ‖fderiv ℝ g y‖ ≤ K)
    (x : aW) :
    MemLp (aYN g r v0 v x) 2 (volume.restrict (closedBall x r)) ∧
      ∀ i, MemLp (aTu g r v0 v d x i) 2
        (volume.restrict (closedBall x r)) := by
  let S : Set (ℝ × ℝ) := Icc 0 r ×ˢ Icc (-Real.pi) Real.pi
  have hS : Qn S := isCompact_Icc.prod isCompact_Icc
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  have hc := (dPr hr hρ hv hg h0 hvb).1
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hc
  have hm : MemLp (fun p : ℝ × ℝ => g (asZ r v0 v p.1 p.2)) 2
      (volume.restrict S) := by
    apply MemLp.of_bound (hc.aestronglyMeasurable hS.measurableSet) B
    filter_upwards [ae_restrict_mem hS.measurableSet] with p hp
    exact hB p hp
  refine ⟨onN hm x, fun i => ?_⟩
  exact onN
    (eL7 hr hρ hK hv hg h0 hvb hd hD i) x
end PoincareMT.aqW
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.aqW
theorem jsU {g : Qa ℝ (Fin 3) → ℝ}
    {v d : ℝ → Qa ℝ (Fin 3)} {v0 : Qa ℝ (Fin 3)}
    {r ρ a b s : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hab : a < b)
    (hv : Qz v a b)
    (hg : Qd ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ) (hvb : MapsTo v (Icc a b) (closedBall 0 ρ))
    (hd : Ja d volume a b)
    (hinc : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, v u - v t = ∫ θ in t..u, d θ)
    (hs : s ∈ Icc 0 r) (x : aW) (test : aW → ℝ)
    (ht : Qg ℝ 1 test) (i : Fin 2) :
    Qz (fun θ => bg3 g r v0 v x test i s θ) a b := by
  have hcone := (k3W hr hρ hab hv hg h0 hvb hd hinc hs).1
  have hτ : Qg ℝ 1 (fun θ => Proofs.lT.aoc θ i) := by
    fin_cases i
    · exact Real.contDiff_sin.neg
    · exact Real.contDiff_cos
  have hp : Qg ℝ 1 (fun θ => ad2 x (s, θ)) :=
    contDiff_const.add ((Proofs.lT.aDi.of_le (by simp)).const_smul s)
  exact (hτ.contDiffOn.absolutelyContinuousOnInterval.fun_mul hcone).fun_mul
    (ht.comp hp).contDiffOn.absolutelyContinuousOnInterval
theorem tXI {g : Qa ℝ (Fin 3) → ℝ}
    {v d : ℝ → Qa ℝ (Fin 3)} {v0 : Qa ℝ (Fin 3)}
    {r ρ s : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hv : Qz v (-Real.pi) Real.pi)
    (hper : v (-Real.pi) = v Real.pi)
    (hg : Qd ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ)
    (hvb : MapsTo v (Icc (-Real.pi) Real.pi) (closedBall 0 ρ))
    (hd : Ja d volume (-Real.pi) Real.pi)
    (hinc : ∀ t ∈ Icc (-Real.pi) Real.pi, ∀ u ∈ Icc (-Real.pi) Real.pi,
      v u - v t = ∫ θ in t..u, d θ)
    (hs : s ∈ Icc 0 r) (x : aW) (test : aW → ℝ)
    (ht : Qg ℝ 1 test) (i : Fin 2) :
    (∫ θ in (-Real.pi)..Real.pi,
      deriv (fun q => bg3 g r v0 v x test i s q) θ) = 0 := by
  rw [(jsU hr hρ (by linarith [Real.pi_pos]) hv hg h0 hvb hd hinc
    hs x test ht i).integral_deriv_eq_sub]
  simp [bg3, asZ, hper, ad2, Proofs.lT.lO,
    Proofs.lT.aoc]
theorem jsS {g : Qa ℝ (Fin 3) → ℝ}
    (v : ℝ → Qa ℝ (Fin 3)) {v0 : Qa ℝ (Fin 3)}
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hg : Qd ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ) (θ : ℝ) (hv : v θ ∈ closedBall 0 ρ)
    (x : aW) (test : aW → ℝ) (ht : Qg ℝ 1 test) (i : Fin 2) :
    (∫ s in (0 : ℝ)..r, deriv (fun q => cad g r v0 v x test i q θ) s) =
      r * Proofs.lT.lO θ i * g (v θ) * test (ad2 x (r, θ)) := by
  have hc : Qg ℝ 1 (fun s => asZ r v0 v s θ) :=
    contDiff_const.add ((contDiff_id.div_const r).smul contDiff_const)
  have hm : MapsTo (fun s => asZ r v0 v s θ) (uIcc 0 r) (ball 0 (2 * ρ)) := by
    intro s hs
    rw [uIcc_of_le hr.le] at hs
    exact (closedBall_subset_ball (by linarith)) (cfI hr h0 hv hs)
  have hcone : Qd ℝ 1 (fun s => g (asZ r v0 v s θ)) (uIcc 0 r) :=
    hg.comp hc.contDiffOn hm
  have hp : Qg ℝ 1 (fun s => ad2 x (s, θ)) := by
    change ContDiff ℝ 1 (fun s : ℝ => x + s • Proofs.lT.lO θ)
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have aqc : Qd ℝ 1 (fun s => cad g r v0 v x test i s θ) (uIcc 0 r) :=
    ((((contDiff_id : Qg ℝ 1 (fun s : ℝ => s)).mul contDiff_const).contDiffOn.mul hcone).mul
      (ht.comp hp).contDiffOn)
  rw [aqc.absolutelyContinuousOnInterval.integral_deriv_eq_sub]
  simp [cad, asZ, hr.ne']
end PoincareMT.aqW
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.aqW
theorem gs8 {g : Qa ℝ (Fin 3) → ℝ}
    {v : ℝ → Qa ℝ (Fin 3)} {v0 : Qa ℝ (Fin 3)}
    {r ρ a b : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hv : Qh v (Icc a b))
    (hg : Qd ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ) (hvb : MapsTo v (Icc a b) (closedBall 0 ρ))
    (x : aW) (test : aW → ℝ) (ht : Qg ℝ 1 test) (i : Fin 2) :
    Qh (fun p : ℝ × ℝ =>
      deriv (fun s => cad g r v0 v x test i s p.2) p.1)
      (Icc 0 r ×ˢ Icc a b) := by
  let S : Set (ℝ × ℝ) := Icc 0 r ×ˢ Icc a b
  have hQ := (dPr hr hρ hv hg h0 hvb).1
  have hA := (dPr hr hρ hv hg h0 hvb).2
  have hvp : Qh (fun p : ℝ × ℝ => v p.2 - v0) S :=
    (hv.comp continuous_snd.continuousOn (fun _ hp => hp.2)).sub continuousOn_const
  have heV : Qj (fun p : ℝ × ℝ => Proofs.lT.lO p.2) :=
    Proofs.lT.aDi.continuous.comp continuous_snd
  have he : Qj (fun p : ℝ × ℝ => Proofs.lT.lO p.2 i) :=
    (EuclideanSpace.proj i : aW →L[ℝ] ℝ).continuous.comp heV
  have hp : Qj (ad2 x) := continuous_const.add (continuous_fst.smul heV)
  have hψ := ht.continuous.comp hp
  have hψD := ((ht.continuous_fderiv one_ne_zero).comp hp).clm_apply heV
  have hR : Qh (fun p : ℝ × ℝ =>
      Proofs.lT.lO p.2 i * g (asZ r v0 v p.1 p.2) *
          test (ad2 x p) +
        p.1 * Proofs.lT.lO p.2 i *
          (r⁻¹ * fderiv ℝ g (asZ r v0 v p.1 p.2) (v p.2 - v0) *
              test (ad2 x p) +
            g (asZ r v0 v p.1 p.2) *
              fderiv ℝ test (ad2 x p) (Proofs.lT.lO p.2))) S :=
    ((he.continuousOn.mul hQ).mul hψ.continuousOn).add
      ((continuous_fst.continuousOn.mul he.continuousOn).mul
        (((continuousOn_const.mul (hA.clm_apply hvp)).mul hψ.continuousOn).add
          (hQ.mul hψD.continuousOn)))
  apply hR.congr
  intro p hpS
  have hm : asZ r v0 v p.1 p.2 ∈ ball (0 : Qa ℝ (Fin 3)) (2 * ρ) :=
    (closedBall_subset_ball (by linarith))
      (cfI hr h0 (hvb hpS.2) hpS.1)
  exact (h5z r v0 v x test i p.1 p.2
    ((hg.contDiffAt (isOpen_ball.mem_nhds hm)).differentiableAt one_ne_zero)
    (ht.differentiable one_ne_zero _)).deriv
theorem k31 {g : Qa ℝ (Fin 3) → ℝ}
    {v d : ℝ → Qa ℝ (Fin 3)} {v0 : Qa ℝ (Fin 3)}
    {r ρ a b K : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hv : Qh v (Icc a b))
    (hg : Qd ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ) (hvb : MapsTo v (Icc a b) (closedBall 0 ρ))
    (hd : MemLp d 2 (volume.restrict (Icc a b)))
    (hD : ∀ y ∈ closedBall (0 : Qa ℝ (Fin 3)) ρ, ‖fderiv ℝ g y‖ ≤ K)
    (x : aW) (test : aW → ℝ) (ht : Qg ℝ 1 test) (i : Fin 2) :
    IntegrableOn (fun p : ℝ × ℝ =>
      p.1 * (aW4 g r v0 v d p.1 p.2 i * test (ad2 x p) +
        g (asZ r v0 v p.1 p.2) *
          fderiv ℝ test (ad2 x p) (EuclideanSpace.basisFun (Fin 2) ℝ i)))
      (Icc 0 r ×ˢ Icc a b) := by
  let S : Set (ℝ × ℝ) := Icc 0 r ×ˢ Icc a b
  have hS : Qn S := isCompact_Icc.prod isCompact_Icc
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  have aaL : IntegrableOn
      (fun p : ℝ × ℝ => aW4 g r v0 v d p.1 p.2 i) S :=
    (eL7 hr hρ hK hv hg h0 hvb hd hD i).integrable
      (by norm_num : (1 : ENNReal) ≤ 2)
  have hp : Qj (ad2 x) := continuous_const.add
    (continuous_fst.smul (Proofs.lT.aDi.continuous.comp continuous_snd))
  have hψ := ht.continuous.comp hp
  have hψD : Qj (fun p =>
      fderiv ℝ test (ad2 x p) (EuclideanSpace.basisFun (Fin 2) ℝ i)) :=
    ((ht.continuous_fderiv one_ne_zero).comp hp).clm_apply continuous_const
  have hQ := (dPr hr hρ hv hg h0 hvb).1
  exact IntegrableOn.continuousOn_mul continuous_fst.continuousOn
    ((aaL.mul_continuousOn hψ.continuousOn hS).add
      ((hQ.mul hψD.continuousOn).integrableOn_compact hS)) hS
theorem jsR {g : Qa ℝ (Fin 3) → ℝ}
    {v d : ℝ → Qa ℝ (Fin 3)} {v0 : Qa ℝ (Fin 3)}
    {r ρ a b K : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hK : 0 ≤ K) (hab : a < b)
    (hv : Qh v (Icc a b))
    (hg : Qd ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ) (hvb : MapsTo v (Icc a b) (closedBall 0 ρ))
    (hd : MemLp d 2 (volume.restrict (Icc a b)))
    (hinc : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, v u - v t = ∫ θ in t..u, d θ)
    (hD : ∀ y ∈ closedBall (0 : Qa ℝ (Fin 3)) ρ, ‖fderiv ℝ g y‖ ≤ K)
    (x : aW) (test : aW → ℝ) (ht : Qg ℝ 1 test) (i : Fin 2) :
    IntegrableOn (fun p : ℝ × ℝ =>
      deriv (fun θ => bg3 g r v0 v x test i p.1 θ) p.2)
      (Icc 0 r ×ˢ Icc a b) := by
  have hI : Ja d volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
      (hd.integrable (by norm_num : (1 : ENNReal) ≤ 2))
  have hθ := gs7 hab hI hinc
  have hprod : ∀ᵐ p ∂volume.restrict (Icc (0 : ℝ) r ×ˢ Icc a b),
      Qm v (d p.2) p.2 := by
    have h := (Measure.quasiMeasurePreserving_snd
      (μ := volume.restrict (Icc (0 : ℝ) r))).ae hθ
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h
  have hR : IntegrableOn (fun p : ℝ × ℝ =>
      deriv (fun s => cad g r v0 v x test i s p.2) p.1) (Icc 0 r ×ˢ Icc a b) :=
    (gs8 hr hρ hv hg h0 hvb x test ht i).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  apply ((k31 hr hρ hK hv hg h0 hvb hd hD x test ht i).sub hR).congr
  filter_upwards [hprod, ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp hpS
  have hm : asZ r v0 v p.1 p.2 ∈ ball (0 : Qa ℝ (Fin 3)) (2 * ρ) :=
    (closedBall_subset_ball (by linarith))
      (cfI hr h0 (hvb hpS.2) hpS.1)
  have h := gs9 r v0 v d x test i p.1 p.2 hp
    ((hg.contDiffAt (isOpen_ball.mem_nhds hm)).differentiableAt one_ne_zero)
    (ht.differentiable one_ne_zero _)
  dsimp only [Pi.sub_apply]
  linarith
end PoincareMT.aqW
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter Metric MeasureTheory Complex
open scoped Topology InnerProductSpace ENNReal
universe u
namespace PoincareMT
private theorem k4v {N : ℕ}
    (u : Lp (Qa ℝ (Fin N)) 2 (volume.restrict n7)) (j : Fin N) :
    bmx u j =
      (EuclideanSpace.proj j : Qa ℝ (Fin N) →L[ℝ] ℝ).compLpL
        2 (volume.restrict n7) u := by
  apply Lp.ext
  exact (cHp u j).trans
    ((EuclideanSpace.proj j : Qa ℝ (Fin N) →L[ℝ] ℝ).coeFn_compLpL u).symm
private theorem t1x {N : ℕ}
    (u : Lp (Qa ℝ (Fin N)) 2 (volume.restrict n7)) (j : Fin N) :
    ‖bmx u j‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cHp u j] with z hz
  rw [hz]
  exact PiLp.norm_apply_le (u z) j
private theorem t1y {N : ℕ}
    (u : Lp (Qa ℝ (Fin N)) 2 (volume.restrict n7)) :
    (∑ j, ‖bmx u j‖ ^ 2) = ‖u‖ ^ 2 := by
  have hi (j : Fin N) : Integrable (fun z => (u z j) ^ 2)
      (volume.restrict n7) := ((Lp.memLp u).eval_piLp j).integrable_sq
  have heq (j : Fin N) : ‖bmx u j‖ ^ 2 =
      ∫ z in n7, (u z j) ^ 2 := by
    rw [Lp.dzQ]
    apply integral_congr_ae
    filter_upwards [cHp u j] with z hz
    simp only [hz, Real.norm_eq_abs, sq_abs]
  simp_rw [heq]
  rw [← integral_finsetSum _ fun j _ => hi j, Lp.dzQ]
  apply integral_congr_ae
  exact ae_of_all _ fun z => (EuclideanSpace.real_norm_sq_eq (u z)).symm
theorem t1z {M : Type u} {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {γ : q9 → M}
    (F : ℕ → awE e γ) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (he : ∀ p, ‖e p‖ ≤ C) (hd : ∀ n i, ‖(F n).derivative i‖ ≤ D) :
    ∃ (σ : ℕ → ℕ)
      (u0 : Lp (Qa ℝ (Fin N)) 2 (volume.restrict n7)),
      StrictMono σ ∧ Tendsto (fun n => (F (σ n)).bAb) atTop (𝓝 u0) := by
  let coord (j : Fin N) (n : ℕ) := bmx (F n).bAb j
  have ht (j : Fin N) : TotallyBounded (range (coord j)) := by
    apply t1l (coord j)
      (fun n i => bmx ((F n).derivative i) j)
      (fun n => a5q ((F n).boundary j))
      (fun n => (F n).d56 j) hC hD
    · intro n
      filter_upwards [cHp (F n).bAb j,
        (F n).czJ] with z hz hv
      rw [hz, hv]
      exact (PiLp.norm_apply_le (e ((F n).value z)) j).trans (he _)
    · intro n i
      exact (t1x ((F n).derivative i) j).trans (hd n i)
  have hc : Qn (pi univ (fun j => closure (range (coord j)))) :=
    isCompact_univ_pi (fun j => isCompact_iff_totallyBounded_isComplete.mpr
      ⟨(ht j).closure, isClosed_closure.isComplete⟩)
  obtain ⟨v, _hv, σ, hσ, hlim⟩ := hc.tendsto_subseq
    (fun n j _ => subset_closure (mem_range_self (f := coord j) n))
  let f : aW → Qa ℝ (Fin N) := fun z => WithLp.toLp 2 (fun j => v j z)
  have hf : MemLp f 2 (volume.restrict n7) :=
    MemLp.of_eval_piLp (fun j => Lp.memLp (v j))
  let u0 := hf.toLp f
  have jU (j : Fin N) : bmx u0 j = v j := by
    apply Lp.ext
    filter_upwards [cHp u0 j, hf.coeFn_toLp] with z hz hfz
    rw [hz, hfz]
  have t1A (j : Fin N) : Tendsto (fun n => coord j (σ n)) atTop (𝓝 (v j)) :=
    (tendsto_pi_nhds.mp hlim) j
  have hsq (j : Fin N) : Tendsto (fun n =>
      ‖bmx ((F (σ n)).bAb - u0) j‖ ^ 2) atTop (𝓝 0) := by
    have heq (n : ℕ) : bmx ((F (σ n)).bAb - u0) j =
        coord j (σ n) - v j := by
      calc
        _ = bmx (F (σ n)).bAb j - bmx u0 j := by
          simp only [k4v, map_sub]
        _ = _ := by rw [jU j]
    simp_rw [heq]
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      ((t1A                                        j).sub (tendsto_const_nhds (x := v j))).norm.pow 2
  have hsum := tendsto_finsetSum Finset.univ (fun j _ => hsq j)
  simp only [t1y, Finset.sum_const_zero] at hsum
  refine ⟨σ, u0, hσ, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hsum.sqrt
theorem tZU
    {M : Type u} [Qc M] {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {γ : q9 → M}
    (F : ℕ → awE e γ) (compact : Qn (univ : Set M))
    (he : Qj e) (hγ : Qj γ) (fJs : Function.Injective (e ∘ γ))
    {a b c : q9} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (b0E : ∀ n, (F n).Normalized a b c) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ n i, ‖(F n).derivative i‖ ≤ D) :
    ∃ (σ : ℕ → ℕ) (G : awE e γ), StrictMono σ ∧ G.Normalized a b c ∧
      Tendsto (fun n => (F (σ n)).bAb) atTop (𝓝 G.bAb) ∧
      (∀ i v, Tendsto (fun n => ⟪(F (σ n)).derivative i, v⟫_ℝ) atTop
        (𝓝 ⟪G.derivative i, v⟫_ℝ)) ∧
      Tendsto (fun n => (F (σ n)).parameter) atTop (𝓝 G.parameter) := by
  classical
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  let : Nonempty M := ⟨γ a⟩
  have heK : IsCompact (range e) := by simpa only [image_univ] using compact.image he
  obtain ⟨C0, hC0⟩ := heK.isBounded.exists_norm_le
  let C := max C0 0
  have hC : 0 ≤ C := le_max_right _ _
  have heC (p : M) : ‖e p‖ ≤ C := (hC0 _ (mem_range_self p)).trans (le_max_left _ _)
  have aed (n : ℕ) : ‖(F n).derivative 0‖ ^ 2 +
      ‖(F n).derivative 1‖ ^ 2 ≤ 2 * D ^ 2 := by
    nlinarith [(sq_le_sq₀ (norm_nonneg _) hD).mpr (hd n 0),
      (sq_le_sq₀ (norm_nonneg _) hD).mpr (hd n 1)]
  obtain ⟨σ1, β, hσ1, hβ, t1B, t1C⟩ :=
    t05 F he hγ fJs hab hac hbc b0E
      (2 * D ^ 2) aed
  obtain ⟨σ2, u0, hσ2, hu⟩ := t1z (fun n => F (σ1 n))
    hC hD heC (fun n i => hd (σ1 n) i)
  let d (n : ℕ) : PiLp 2 (fun _ : Fin 2 =>
      Lp (Qa ℝ (Fin N)) 2 (volume.restrict n7)) :=
    WithLp.toLp 2 (fun i => (F (σ1 (σ2 n))).derivative i)
  have hdn (n : ℕ) : ‖d n‖ ≤ 2 * D := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    change (∑ i : Fin 2, ‖(F (σ1 (σ2 n))).derivative i‖ ^ 2) ≤ (2 * D) ^ 2
    rw [Fin.sum_univ_two]
    nlinarith [aed (σ1 (σ2 n)), sq_nonneg D]
  obtain ⟨d0, σ3, hσ3, _hd0, aaj⟩ :=
    InnerProductSpace.t1D d hdn
  let σ := σ1 ∘ σ2 ∘ σ3
  have awx : Tendsto (fun n => (F (σ n)).bAb) atTop (𝓝 u0) :=
    hu.comp hσ3.tendsto_atTop
  have apA : Tendsto (fun n => (F (σ n)).parameter) atTop (𝓝 β) :=
    (hβ.comp hσ2.tendsto_atTop).comp hσ3.tendsto_atTop
  have opm (i : Fin 2) (v : Lp (Qa ℝ (Fin N)) 2
      (volume.restrict n7)) :
      Tendsto (fun n => ⟪(F (σ n)).derivative i, v⟫_ℝ) atTop (𝓝 ⟪d0 i, v⟫_ℝ) := by
    have af9 (w : PiLp 2 (fun _ : Fin 2 =>
        Lp (Qa ℝ (Fin N)) 2 (volume.restrict n7))) :
        ⟪w, PiLp.single 2 i v⟫_ℝ = ⟪w i, v⟫_ℝ := by
      simp only [PiLp.inner_apply, PiLp.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · simp
    simpa only [af9, d, σ, Function.comp_apply, WithLp.ofLp_toLp]
      using aaj (PiLp.single 2 i v)
  have huK : ∀ᵐ z ∂volume.restrict n7, u0 z ∈ range e :=
    Lp.t1E heK.isClosed awx (fun n =>
      (F (σ n)).czJ.mono fun z hz => hz ▸ mem_range_self ((F (σ n)).value z))
  let q := fun z : aW => Function.invFun e (u0 z)
  have hq : u0 =ᵐ[volume.restrict n7] fun z => e (q z) := by
    filter_upwards [huK] with z hz
    exact (Function.invFun_eq hz).symm
  let Γ (j : Fin N) : C(q9, ℝ) :=
    ⟨fun z => e (γ z) j, (EuclideanSpace.proj j).continuous.comp (he.comp hγ)⟩
  choose b0 hb0 using fun j => k4k ((Γ j).comp β)
  have t1F (j : Fin N) :
      Tendsto (fun n => a5q ((F (σ n)).boundary j)) atTop
        (𝓝 (a5q (b0 j))) := by
    apply t06
      (fun n => (Γ j).comp (F (σ n)).parameter) ((Γ j).comp β)
    · exact fun n => (F (σ n)).eqq j
    · exact hb0 j
    · exact ((Γ j).continuous_postcomp.tendsto β).comp apA
  have htrace (j : Fin N) : bvq (bmx u0 j)
      (fun i => bmx (d0 i) j) (a5q (b0 j)) := by
    apply h5C (fun n => (F (σ n)).d56 j) _ _ (t1F j)
    · simp only [k4v]
      exact ((EuclideanSpace.proj j : Qa ℝ (Fin N) →L[ℝ] ℝ).compLpL
        2 (volume.restrict n7)).continuous.tendsto u0 |>.comp awx
    · intro i v
      let A := (EuclideanSpace.proj j : Qa ℝ (Fin N) →L[ℝ] ℝ).compLpL
        2 (volume.restrict n7)
      simpa only [ContinuousLinearMap.adjoint_inner_right, k4v]
        using opm i (A.adjoint v)
  let G : awE e γ := {
    value := q
    bAb := u0
    czJ := hq
    derivative := fun i => d0 i
    parameter := β
    cZG := t1B
    boundary := b0
    eqq := hb0
    d56 := htrace }
  exact ⟨σ, G, hσ1.comp (hσ2.comp hσ3), t1C, awx, opm, apA⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aKP
variable {M : Type u} [Qc M] [Qf lQ M]
  [Qi (𝓡 3) ∞ M] {a b : ℝ} {F : bY 3 M (Icc a b)}
  {J : Set ℝ} {n : ℕ}
def cal (C : bFj F J)
    (dQ : Fin n → M × ℝ → M) (beta : Fin n → ℝ → ℝ) (L : List (Fin n)) (q : M)
    (w : (Fin n → ℝ) × lQ) : lQ :=
  (chartAt lQ q) (bmA dQ beta L w.1 (w.2 0)
    (qo (C.loops (w.2 2)) (w.2 0))) -
  (chartAt lQ q) (bmA dQ beta L w.1 (w.2 1)
    (qo (C.loops (w.2 2)) (w.2 1)))
theorem t8p (C : bFj F J) (hJ : IsOpen J)
    (dQ : Fin n → M × ℝ → M) (beta : Fin n → ℝ → ℝ) (d : ℝ) (hd : 0 < d)
    (aaV : ∀ i, Qe ((𝓡 3).prod (𝓘(ℝ, ℝ))) (𝓡 3) ∞ (dQ i)
      (univ ×ˢ Ioo (-d) d))
    (hzero : ∀ i y, dQ i (y, 0) = y)
    (aam : ∀ i, Qg ℝ ∞ (beta i)) (hbound : ∀ i x, |beta i x| ≤ 1)
    (L : List (Fin n)) (q : M) (z : lQ) (ht : z 2 ∈ J)
    (hx : qo (C.loops (z 2)) (z 0) ∈ (chartAt lQ q).source)
    (hy : qo (C.loops (z 2)) (z 1) ∈ (chartAt lQ q).source) :
    Qt ℝ ∞ (cal C dQ beta L q) (0, z) := by
  have acg := osf F C dQ beta d aaV aam hbound L
  have hpart (i : Fin 3)
      (hi : qo (C.loops (z 2)) (z i) ∈ (chartAt lQ q).source) :
      Qt ℝ ∞ (fun w : (Fin n → ℝ) × lQ =>
        (chartAt lQ q) (bmA dQ beta L w.1 (w.2 i)
          (qo (C.loops (w.2 2)) (w.2 i)))) (0, z) := by
    have ao3 : Qg ℝ ∞ (fun w : (Fin n → ℝ) × lQ =>
        (w.1, (w.2 i, w.2 2))) :=
      contDiff_fst.prodMk (((EuclideanSpace.proj i : lQ →L[ℝ] ℝ).contDiff.comp
        contDiff_snd).prodMk ((EuclideanSpace.proj 2 : lQ →L[ℝ] ℝ).contDiff.comp
          contDiff_snd))
    have b0H := (acg.contMDiffAt
      ((isOpen_ball.prod (isOpen_univ.prod hJ)).mem_nhds
        ⟨mem_ball_self hd, mem_univ (z i), ht⟩)).comp (0, z) ao3.contMDiff.contMDiffAt
    have hpoint : bmA dQ beta L 0 (z i)
        (qo (C.loops (z 2)) (z i)) =
        qo (C.loops (z 2)) (z i) :=
      h6r dQ beta hzero L 0 _ _ (fun _ _ => rfl)
    have he : Qy (𝓡 3) (𝓡 3) ∞ (chartAt lQ q)
        (bmA dQ beta L 0 (z i) (qo (C.loops (z 2)) (z i))) := by
      rw [hpoint]
      exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q) hi
    exact (he.comp (0, z) b0H).contDiffAt
  exact (hpart 0 hx).sub (hpart 1 hy)
theorem k5X (C : bFj F J)
    (dQ : Fin n → M × ℝ → M) (beta : Fin n → ℝ → ℝ) (d : ℝ) (hd : 0 < d)
    (aaV : ∀ i, Qe ((𝓡 3).prod (𝓘(ℝ, ℝ))) (𝓡 3) ∞ (dQ i)
      (univ ×ˢ Ioo (-d) d))
    (hzero : ∀ i y, dQ i (y, 0) = y)
    (aam : ∀ i, Qg ℝ ∞ (beta i)) (hbound : ∀ i x, |beta i x| ≤ 1)
    (L : List (Fin n)) (hL : L.Nodup) (j : Fin n) (hj : j ∈ L)
    (q : M) (z : lQ)
    (hx : qo (C.loops (z 2)) (z 0) ∈ (chartAt lQ q).source)
    (hy : qo (C.loops (z 2)) (z 1) ∈ (chartAt lQ q).source) :
    fderiv ℝ (fun p => cal C dQ beta L q (p, z)) 0 (Pi.single j 1) =
      (@HSMul.hSMul ℝ lQ lQ _ (beta j (z 0))
        (mfderiv (𝓡 3) (𝓡 3) (chartAt lQ q)
        (qo (C.loops (z 2)) (z 0))
        (jV (n := 3) (fun r => dQ j (qo (C.loops (z 2)) (z 0), r)) 0) :
          lQ)) -
      (@HSMul.hSMul ℝ lQ lQ _ (beta j (z 1))
        (mfderiv (𝓡 3) (𝓡 3) (chartAt lQ q)
        (qo (C.loops (z 2)) (z 1))
        (jV (n := 3) (fun r => dQ j (qo (C.loops (z 2)) (z 1), r)) 0) :
          lQ)) := by
  have hpart (i : Fin 3)
      (hi : qo (C.loops (z 2)) (z i) ∈ (chartAt lQ q).source) :
      Qx ℝ (fun p => (chartAt lQ q)
        (bmA dQ beta L p (z i) (qo (C.loops (z 2)) (z i)))) 0 := by
    have hf := k5Y dQ beta d hd aaV aam hbound L (z i)
      (qo (C.loops (z 2)) (z i))
    have hpoint := h6r dQ beta hzero L 0 (z i)
      (qo (C.loops (z 2)) (z i)) (fun _ _ => rfl)
    have he : Qy (𝓡 3) (𝓡 3) ∞ (chartAt lQ q)
        (bmA dQ beta L 0 (z i) (qo (C.loops (z 2)) (z i))) := by
      rw [hpoint]
      exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q) hi
    exact (he.comp 0 hf).contDiffAt.differentiableAt (by simp)
  have hsub := congrArg (fun A : (Fin n → ℝ) →L[ℝ] lQ => A (Pi.single j 1))
    (((hpart 0 hx).hasFDerivAt.sub (hpart 1 hy).hasFDerivAt).fderiv)
  have eIQ := congrArg₂ (fun v w : lQ => v - w)
    (ose dQ beta d hd aaV hzero aam hbound L hL j hj
      (z 0) _ q hx)
    (ose dQ beta d hd aaV hzero aam hbound L hL j hj
      (z 1) _ q hy)
  exact hsub.trans eIQ
variable [T2Space M] [CompactSpace M]
set_option maxHeartbeats 700000 in
theorem t8o (C : bFj F J)
    (z : lQ)
    (hxy : (⟨Proofs.lT.lO (z 0), Proofs.lT.amC (z 0)⟩ : q9) ≠
      ⟨Proofs.lT.lO (z 1), Proofs.lT.amC (z 1)⟩)
    (heq : qo (C.loops (z 2)) (z 0) = qo (C.loops (z 2)) (z 1)) :
    ∃ (d : ℝ) (beta : aW → ℝ) (dQ : Fin 3 → M × ℝ → M),
      0 < d ∧ Qg ℝ ∞ beta ∧ (∀ w, beta w ∈ Icc (0 : ℝ) 1) ∧
      beta (Proofs.lT.lO (z 0)) = 1 ∧
      beta (Proofs.lT.lO (z 1)) = 0 ∧
      (∀ i, Qe ((𝓡 3).prod (𝓘(ℝ, ℝ))) (𝓡 3) ∞ (dQ i)
        (univ ×ˢ Ioo (-d) d)) ∧
      (∀ i y, dQ i (y, 0) = y) ∧
      Function.Bijective (fderiv ℝ (fun p =>
        cal C dQ (fun _ x => beta (Proofs.lT.lO x))
          (List.finRange 3) (qo (C.loops (z 2)) (z 0)) (p, z)) 0) := by
  let q := qo (C.loops (z 2)) (z 0)
  obtain ⟨d, beta, dQ, hd, aam, hbound, hx, hy, aaV, hzero, abx⟩ :=
    t9e
      ⟨Proofs.lT.lO (z 0), Proofs.lT.amC (z 0)⟩
      ⟨Proofs.lT.lO (z 1), Proofs.lT.amC (z 1)⟩ hxy q
  obtain ⟨aiL, _, k5W⟩ := jt4 beta aam hbound
  let A := fderiv ℝ (fun p => cal C dQ
    (fun _ x => beta (Proofs.lT.lO x)) (List.finRange 3) q (p, z)) 0
  have hcol (i : Fin 3) : A (Pi.single i 1) = EuclideanSpace.single i 1 := by
    have hxq : qo (C.loops (z 2)) (z 0) ∈ (chartAt lQ q).source :=
      mem_chart_source _ _
    have hyq : qo (C.loops (z 2)) (z 1) ∈ (chartAt lQ q).source :=
      heq ▸ hxq
    have aPw := k5X C dQ
      (fun _ x => beta (Proofs.lT.lO x)) d hd aaV hzero
      (fun _ => aiL) (fun _ => k5W) (List.finRange 3)
      (List.nodup_finRange 3) i (List.mem_finRange i) q z hxq hyq
    have fO : A (Pi.single i 1) =
        mfderiv (𝓡 3) (𝓡 3) (chartAt lQ q) q
          (jV (n := 3) (fun r => dQ i (q, r)) 0) := by
      simpa +instances only [hx, hy, one_smul, zero_smul, sub_zero] using! aPw
    exact fO.trans (abx i)
  let B := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have hAB : A = B.toContinuousLinearMap := by
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.pi_ext
    intro i r
    have hr : (Pi.single i r : Fin 3 → ℝ) = r • Pi.single i 1 := by
      ext j
      by_cases hji : j = i <;> simp [hji]
    change A (Pi.single i r) = B (Pi.single i r)
    rw [hr, map_smul, map_smul, hcol]
    rfl
  refine ⟨d, beta, dQ, hd, aam, hbound, hx, hy, aaV, hzero, ?_⟩
  change Function.Bijective A
  rw [hAB]
  exact B.bijective
end PoincareMT.aKP
end
end
section
noncomputable section
open Set Filter Metric Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aKP
local notation "ang" => (fun x : ℝ =>
  (Subtype.mk (Proofs.lT.lO x) (Proofs.lT.amC x) : q9))
variable {P : Type*} [Qk P] [Qq ℝ P] [CompleteSpace P]
  {M : Type u} [Qc M] [Qf lQ M]
  [Qi (𝓡 3) ∞ M]
omit [Qk P] [Qq ℝ P] [CompleteSpace P] in
private theorem t84 (gamma : yW (M := M))
    (x y : ℝ) (hxy : ang x = ang y) :
    (jV (n := 3) (qo gamma) x : lQ) =
      jV (n := 3) (qo gamma) y := by
  have h := (jss gamma x).trans
    ((congrArg (aSw gamma) hxy).trans (jss gamma y).symm)
  exact congrArg (fun v : Qr (𝓡 3) M => (v.2 : lQ)) h
theorem t85
    (Gamma : P → ℝ → yW (M := M)) (J : Set ℝ) (d : ℝ)
    (hJ : IsOpen J) (hd : 0 < d)
    (ahj : Qe 𝓘(ℝ, (ℝ × P) × ℝ) (𝓡 3) 1
      (fun z => qo (Gamma z.1.2 z.2) z.1.1)
      ((univ ×ˢ ball 0 d) ×ˢ J))
    (x q : ℝ) (hq : q ∈ J)
    (l7 : jV (n := 3) (qo (Gamma 0 q)) x ≠ 0) :
    ∃ (V : Set P) (A : Set q9) (T : Set ℝ),
      IsOpen V ∧ 0 ∈ V ∧ IsOpen A ∧ ang x ∈ A ∧ IsOpen T ∧ q ∈ T ∧
      ∀ p ∈ V, ∀ t ∈ T,
        InjOn (Gamma p t : q9 → M) A ∧
        ∀ y : ℝ, ang y ∈ A →
          jV (n := 3) (qo (Gamma p t)) y ≠ 0 := by
  obtain ⟨W, hW, hw, _, abx, hinj⟩ := t86
    (fun z : (ℝ × P) × ℝ => qo (Gamma z.1.2 z.2) z.1.1)
    ((univ ×ˢ ball 0 d) ×ˢ J) ((isOpen_univ.prod isOpen_ball).prod hJ)
    ahj ((x, 0), q) ⟨⟨mem_univ _, mem_ball_self hd⟩, hq⟩ l7
  obtain ⟨B, T, hB, hxB, hT, hqT, hBT⟩ :=
    mem_nhds_prod_iff'.mp (hW.mem_nhds hw)
  obtain ⟨I, V, hI, hxI, hV, hzero, hIV⟩ :=
    mem_nhds_prod_iff'.mp (hB.mem_nhds hxB)
  have hA : IsOpen (ang '' I) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨y, hy, rfl⟩
    rw [← jub y]
    exact image_mem_map (hI.mem_nhds hy)
  refine ⟨V, ang '' I, T, hV, hzero, hA, ⟨x, hxI, rfl⟩, hT, hqT, ?_⟩
  intro p hp t ht
  have hmem (y : ℝ) (hy : y ∈ I) : ((y, p), t) ∈ W := hBT ⟨hIV ⟨hy, hp⟩, ht⟩
  constructor
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ heq
    have p8 : qo (Gamma p t) y = qo (Gamma p t) z :=
      ((Gamma p t).boundary (ang y)).trans (heq.trans ((Gamma p t).boundary (ang z)).symm)
    exact congrArg ang (hinj p t (hmem y hy) (hmem z hz) p8)
  · intro y hy
    obtain ⟨z, hz, hzy⟩ := hy
    have hnonzero := abx ((z, p), t) (hmem z hz)
    rw [← t84 (Gamma p t) z y hzy]
    exact hnonzero
set_option maxHeartbeats 800000 in
theorem osj
    (Gamma : P → ℝ → yW (M := M)) (J K : Set ℝ) (d : ℝ)
    (hJ : IsOpen J) (hd : 0 < d) (hK : Qn K) (hKJ : K ⊆ J)
    (ahj : Qe 𝓘(ℝ, (ℝ × P) × ℝ) (𝓡 3) 1
      (fun z => qo (Gamma z.1.2 z.2) z.1.1)
      ((univ ×ˢ ball 0 d) ×ˢ J))
    (l7 : ∀ t ∈ K, ∀ x : ℝ,
      jV (n := 3) (qo (Gamma 0 t)) x ≠ 0) :
    ∃ delta rho : ℝ, 0 < delta ∧ delta ≤ d ∧ 0 < rho ∧
      ∀ p ∈ ball (0 : P) delta, ∀ t ∈ K,
        (∀ x : ℝ, jV (n := 3) (qo (Gamma p t)) x ≠ 0) ∧
        ∀ x y : q9, dist x y < rho → Gamma p t x = Gamma p t y → x = y := by
  classical
  let S : Set (q9 × ℝ) := univ ×ˢ K
  have hS : Qn S := isCompact_univ.prod hK
  have hlocal (z : S) : ∃ (V : Set P) (A : Set q9) (T : Set ℝ),
      IsOpen V ∧ 0 ∈ V ∧ IsOpen A ∧ z.1.1 ∈ A ∧ IsOpen T ∧ z.1.2 ∈ T ∧
      ∀ p ∈ V, ∀ t ∈ T, InjOn (Gamma p t : q9 → M) A ∧
        ∀ y : ℝ, ang y ∈ A →
          jV (n := 3) (qo (Gamma p t)) y ≠ 0 := by
    obtain ⟨x, hx⟩ := gtI z.1.1
    obtain ⟨V, A, T, hV, hpV, hA, hxA, hT, htT, hrest⟩ :=
      t85 Gamma J d hJ hd ahj x z.1.2 (hKJ z.2.2)
        (l7 z.1.2 z.2.2 x)
    exact ⟨V, A, T, hV, hpV, hA, hx ▸ hxA, hT, htT, hrest⟩
  choose V A T hV hpV hA hxA hT htT adh using hlocal
  have hcover : S ⊆ ⋃ z : S, A z ×ˢ T z := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hxA ⟨z, hz⟩, htT ⟨z, hz⟩⟩
  obtain ⟨L, hL⟩ := hS.elim_finite_subcover (fun z : S => A z ×ˢ T z)
    (fun z => (hA z).prod (hT z)) hcover
  have azl : ∀ᶠ p in 𝓝 (0 : P), ∀ z ∈ L, p ∈ V z :=
    (eventually_all_finset L).mpr (fun z _ => (hV z).mem_nhds (hpV z))
  obtain ⟨eps, oQ, k52⟩ := Metric.mem_nhds_iff.mp azl
  have t87 : S ⊆ ⋃ z : {z // z ∈ L}, A z.1 ×ˢ T z.1 := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hL hz)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hzi⟩
  obtain ⟨rho, jD, osm⟩ := lebesgue_number_lemma_of_metric hS
    (fun z : {z // z ∈ L} => (hA z.1).prod (hT z.1)) t87
  refine ⟨min eps d, rho, lt_min oQ hd, min_le_right _ _, jD, ?_⟩
  intro p hp t ht
  have osn : ∀ z ∈ L, p ∈ V z :=
    k52 (ball_subset_ball (min_le_left _ _) hp)
  constructor
  · intro x
    obtain ⟨i, hi⟩ := osm (ang x, t) ⟨mem_univ _, ht⟩
    have hbase := hi (mem_ball_self jD)
    exact (adh i.1 p (osn i.1 i.2) t hbase.2).2 x hbase.1
  · intro x y hxy heq
    obtain ⟨i, hi⟩ := osm (x, t) ⟨mem_univ _, ht⟩
    have hx := hi (mem_ball_self jD)
    have hy : (y, t) ∈ A i.1 ×ˢ T i.1 := by
      apply hi
      simpa only [mem_ball, Prod.dist_eq, dist_self, max_eq_left (dist_nonneg), dist_comm]
        using hxy
    exact (adh i.1 p (osn i.1 i.2) t hx.2).1 hx.1 hy.1 heq
end PoincareMT.aKP
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter Metric
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.u9
open oY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem tCu [T2Space M]
    (F : bY n M (Icc a b)) (hcompact : Qn (univ : Set M))
    {e : M → W} (he : Ql (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {rho : W → M}
    (jD : Qe 𝓘(ℝ, W) (𝓡 n) ∞ rho U)
    (bEJ : ∀ p, rho (e p) = p)
    {tau R nu0 V0 B0 : ℝ} (hat : a < tau) (htb : tau < b)
    (hR : 0 ≤ R) (cPO : 0 < nu0) (hV0 : 0 ≤ V0) (hB0 : 0 ≤ B0) :
    ∀ epsilon : ℝ, 0 < epsilon → ∃ eta : ℝ, 0 < eta ∧
      ∀ c : ℝ → ℝ → M, aeE F c →
        (∀ x, nu0 ≤ oc F c a x ∧ oc F c a x ≤ V0) →
        (∀ x, |deriv (oc F c a) x| ≤ B0) →
        (∀ t ∈ Ioo a b, ∀ x, abB F c t x ≤ R) →
        ∀ s ∈ Icc tau b, ∀ t ∈ Icc tau b, |s - t| < eta → ∀ x : ℝ,
          ‖e (c x s) - e (c x t)‖ < epsilon ∧
          ‖deriv (fun y => e (c y s)) x - deriv (fun y => e (c y t)) x‖ < epsilon ∧
          ‖deriv (deriv (fun y => e (c y s))) x -
              deriv (deriv (fun y => e (c y t))) x‖ < epsilon := by
  classical
  have hab : a < b := hat.trans htb
  obtain ⟨K, J, m, V, G, J1, J2, hK, af6, hJ, hm, hV, hG, hJ1, hJ2, agh⟩ :=
    tC1 F hcompact hat htb hR cPO hV0 hB0
  obtain ⟨E1, _E2, _E3, ⟨hE1, _hE2, _hE3⟩, hE⟩ :=
    epv F hcompact he
  obtain ⟨C01, hS5, h01⟩ := tB6 F hcompact he
    (Real.sqrt_nonneg R) hV hJ1
  obtain ⟨CH, hCH, cZl⟩ := oeK F hcompact hab he
    hK hK hK af6 (Real.sqrt_nonneg R) hJ1 hJ2
  let Cv := (K + R) * V
  let Cg := (K + R) * V * (G / m) +
    V ^ 2 * (K + 2 * K * Real.sqrt R + 2 * Real.sqrt R * J1)
  have hCv : 0 ≤ Cv := mul_nonneg (add_nonneg hK hR) hV
  have hCg : 0 ≤ Cg := by dsimp only [Cg]; positivity
  let L := 1 + C01 + CH + Cv + Cg
  have hL : 0 < L := by dsimp only [L]; linarith only [hS5, hCH, hCv, hCg]
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith only [hS5, hCH, hCv, hCg]
  have jpi : C01 ≤ L := by dsimp only [L]; linarith only [hCH, hCv, hCg]
  have hLH : CH ≤ L := by dsimp only [L]; linarith only [hS5, hCv, hCg]
  have hLv : Cv ≤ L := by dsimp only [L]; linarith only [hS5, hCH, hCg]
  have hLg : Cg ≤ L := by dsimp only [L]; linarith only [hS5, hCH, hCv]
  let X := ((ℝ × W) × W) × (W × (ℝ × ℝ))
  let D : Set X := ((Icc tau b ×ˢ range e) ×ˢ closedBall (0 : W) (E1 * V)) ×ˢ
    (closedBall (0 : W) (E1 * Real.sqrt R) ×ˢ (Icc m V ×ˢ Icc (-G) G))
  have tDn : Qn (range e) := by
    simpa only [image_univ] using hcompact.image he.continuous
  have hD : Qn D :=
    ((isCompact_Icc.prod tDn).prod (isCompact_closedBall _ _)).prod
      ((isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc))
  let B : (ℝ × W) × W → W := fun z => auE (F.connection z.1.1) e (rho z.1.2)
    (mfderiv 𝓘(ℝ, W) (𝓡 n) rho z.1.2 z.2) (mfderiv 𝓘(ℝ, W) (𝓡 n) rho z.1.2 z.2)
  let dQ : X → W := fun z => B z.1 + z.2.2.1 ^ 2 • z.2.1 +
    (z.2.2.2 / z.2.2.1) • z.1.2
  have hBC : Qh B ((Icc a b ×ˢ U) ×ˢ univ) :=
    (fHs F he hU jD).continuousOn
  have hp : Qj (fun z : X => z.1.2) := continuous_fst.snd
  have hh : Qj (fun z : X => z.2.1) := continuous_snd.fst
  have hv : Qj (fun z : X => z.2.2.1) := continuous_snd.snd.fst
  have hg : Qj (fun z : X => z.2.2.2) := continuous_snd.snd.snd
  have tDo : Qh (fun z : X => B z.1) D :=
    hBC.comp continuous_fst.continuousOn (fun z hz =>
      ⟨⟨⟨hat.le.trans hz.1.1.1.1, hz.1.1.1.2⟩, heU hz.1.1.2⟩, mem_univ _⟩)
  have aaV : Qh dQ D :=
    (tDo.add ((hv.pow 2).continuousOn.smul hh.continuousOn)).add
      ((hg.continuousOn.div hv.continuousOn
        (fun z hz => (hm.trans_le hz.2.2.1.1).ne')).smul hp.continuousOn)
  have hUC := Metric.uniformContinuousOn_iff.mp (hD.uniformContinuousOn_of_continuous aaV)
  have hleft := (boq he hU heU jD bEJ).2.2
  have a2K (r : ℝ) (p : M) (Y : Qo (𝓡 n) p) :
      B ((r, e p), (mfderiv (𝓡 n) 𝓘(ℝ, W) e p Y : W)) =
        auE (F.connection r) e p Y Y := by
    dsimp only [B]
    rw [hleft, bEJ]
  intro epsilon hepsilon
  obtain ⟨d, hd, tDp⟩ := hUC epsilon hepsilon
  refine ⟨min epsilon d / L, div_pos (lt_min hepsilon hd) hL, ?_⟩
  intro c hc z5 d3G kq s hs t ht hst x
  obtain ⟨tDq, kXs, cZm⟩ := agh c hc z5 d3G kq
  have oM (r : ℝ) (hr : r ∈ Icc a b) (y : ℝ) :
      m ≤ oc F c r y ∧ oc F c r y ≤ V :=
    ⟨(kXs r hr y).1, (kXs r hr y).2.1⟩
  have oR (r : ℝ) (hr : r ∈ Icc a b) (y : ℝ) :
      |deriv (oc F c r) y| ≤ G := (kXs r hr y).2.2
  have hclosed (r : ℝ) (hr : r ∈ Icc tau b) : r ∈ Icc a b :=
    ⟨hat.le.trans hr.1, hr.2⟩
  have fcF (r : ℝ) (hr : r ∈ Icc a b) (y : ℝ) :
      abB F c r y ≤ R := by
    have hcont : Qh (fun z => abB F c z y) (Icc a b) :=
      (c8X F c hc).comp
        (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨mem_univ _, hz⟩)
    apply le_on_closure (fun z hz => kq z hz y)
    · simpa only [closure_Ioo hab.ne] using hcont
    · exact continuousOn_const
    · simpa only [closure_Ioo hab.ne] using hr
  have hk (r : ℝ) (hr : r ∈ Icc a b) (y : ℝ) : ah2 F c r y ≤ Real.sqrt R :=
    Real.sqrt_le_sqrt (fcF r hr y)
  have oeL (r : ℝ) (hr : r ∈ Ioo tau b) (y : ℝ) :
      ah2 F c r y ≤ Real.sqrt R := hk r ⟨hat.le.trans hr.1.le, hr.2.le⟩ y
  have jpj := h01 c hc tau b hat.le htb.le le_rfl oeL
    (fun r hr y => (oM r ⟨hat.le.trans hr.1.le, hr.2.le⟩ y).2)
    (fun r hr y => (cZm r hr y).1) s hs t ht x
  have bpX := cZl c hc tau b hat.le htb.le le_rfl oeL
    (fun r hr y => (cZm r hr y).1) (fun r hr y => (cZm r hr y).2) s hs t ht x
  have fHJ : |deriv (oc F c s) x - deriv (oc F c t) x| ≤ Cg * |s - t| :=
    tCv F c hc hK hR hJ hm hV hG hJ1 af6
      kq tDq oM oR hat.le htb.le le_rfl (fun r hr y => (cZm r hr y).1)
      s hs t ht x
  have tDr : |oc F c s x - oc F c t x| ≤ Cv * |s - t| := by
    have hder (r : ℝ) (hr : r ∈ Ioo tau b) :
        Qx ℝ (fun z => oc F c z x) r ∧
          ‖deriv (fun z => oc F c z x) r‖ ≤ Cv := by
      have hr' : r ∈ Ioo a b := ⟨hat.trans hr.1, hr.2⟩
      have hrc := Ioo_subset_Icc_self hr'
      have hdv := czh F c hc hr' x
      have hunit := (bxQ F c hc hrc x).le
      have awc : |ajm F c r x| ≤ K :=
        af6.e4 r hrc (c x r) (afv F c r x)
          (afv F c r x) hunit hunit
      have hco : |ajm F c r x + abB F c r x| ≤ K + R := by
        calc
          _ ≤ |ajm F c r x| + |abB F c r x| := abs_add_le _ _
          _ ≤ K + R := add_le_add awc (by
            rw [abs_of_nonneg (bOJ F c r x)]
            exact kq r hr' x)
      refine ⟨hdv.differentiableAt, ?_⟩
      rw [hdv.deriv, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (aPJ F c r x)]
      exact mul_le_mul hco (oM r hrc x).2 (aPJ F c r x) (add_nonneg hK hR)
    have hcont : Qh (fun r => oc F c r x) (Icc tau b) :=
      (bdE F c hc).comp
        (continuous_const.prodMk continuous_id).continuousOn
        (fun r hr => ⟨mem_univ _, hclosed r hr⟩)
    have hopen : Jd ⟨Cv, hCv⟩ (fun r => oc F c r x) (Ioo tau b) :=
      (convex_Ioo tau b).lipschitzOnWith_of_nnnorm_deriv_le
        (fun r hr => (hder r hr).1) (fun r hr => (hder r hr).2)
    have hcont' : Qh (fun r => oc F c r x) (closure (Ioo tau b)) := by
      simpa only [closure_Ioo htb.ne] using hcont
    have lZ : Jd ⟨Cv, hCv⟩ (fun r => oc F c r x) (Icc tau b) := by
      simpa only [closure_Ioo htb.ne] using LipschitzOnWith.closure hcont' hopen
    simpa only [Real.dist_eq] using! lZ.dist_le_mul s hs t ht
  let P : ℝ → W := fun r => deriv (fun y => e (c y r)) x
  let H : ℝ → W := fun r =>
    mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x r) (adK F c r x)
  let input : ℝ → X := fun r =>
    (((r, e (c x r)), P r), (H r, (oc F c r x, deriv (oc F c r) x)))
  have z4 := b9I (b0q hc) he
  have hP (r : ℝ) (hr : r ∈ Icc a b) : P r =
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x r) (jV (fun y => c y r) x) : W) :=
    (z4.2.1 r hr x).deriv
  have hin (r : ℝ) (hr : r ∈ Icc tau b) : input r ∈ D := by
    have hrc := hclosed r hr
    have hPb : ‖P r‖ ≤ E1 * V := by
      rw [hP r hrc]
      exact ((hE r hrc (c x r) (jV (fun y => c y r) x) 0 0).1).trans
        (mul_le_mul_of_nonneg_left (oM r hrc x).2 hE1)
    have hHb : ‖H r‖ ≤ E1 * Real.sqrt R :=
      ((hE r hrc (c x r) (adK F c r x) 0 0).1).trans
        (mul_le_mul_of_nonneg_left (hk r hrc x) hE1)
    exact ⟨⟨⟨hr, mem_range_self _⟩, by simpa only [mem_closedBall, dist_zero_right] using hPb⟩,
      ⟨by simpa only [mem_closedBall, dist_zero_right] using hHb,
        ⟨oM r hrc x, abs_le.mp (oR r hrc x)⟩⟩⟩
  have kJ (r : ℝ) (hr : r ∈ Icc tau b) :
      deriv (deriv (fun y => e (c y r))) x = dQ (input r) := by
    have hrc := hclosed r hr
    have hne := (aDl F c hc hrc x).ne'
    have eIx : B ((r, e (c x r)), P r) = auE (F.connection r) e (c x r)
        (jV (fun y => c y r) x) (jV (fun y => c y r) x) := by
      rw [hP r hrc]
      exact a2K r (c x r) _
    have kq := fHL F he c
      (hc.wA_regular r hrc) (hc.immersed r hrc) x
    rw [← eIx] at kq
    apply PiLp.ext
    intro i
    have hi := congrArg (fun z : W => z i) kq
    simp only [dQ, input, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi
    change _ = B ((r, e (c x r)), P r) i + oc F c r x ^ 2 * H r i +
      (deriv (oc F c r) x / oc F c r x) * P r i
    change H r i = (oc F c r x ^ 2)⁻¹ *
      (_ - B ((r, e (c x r)), P r) i) -
      (deriv (oc F c r) x / oc F c r x ^ 3) * P r i at hi
    field_simp [hne] at hi ⊢
    nlinarith only [hi]
  have kXt : dist (input s) (input t) ≤ L * |s - t| := by
    have habs := abs_nonneg (s - t)
    have htime : |s - t| ≤ L * |s - t| := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hL1 habs
    have arx := jpj.1.trans (mul_le_mul_of_nonneg_right jpi habs)
    have fO := jpj.2.trans (mul_le_mul_of_nonneg_right jpi habs)
    have acn := bpX.trans (mul_le_mul_of_nonneg_right hLH habs)
    have tDs := tDr.trans (mul_le_mul_of_nonneg_right hLv habs)
    have awQ := fHJ.trans (mul_le_mul_of_nonneg_right hLg habs)
    simp only [input]
    exact max_le (max_le (max_le htime arx) fO)
      (max_le acn (max_le tDs awQ))
  have cQ : L * |s - t| < min epsilon d := by
    simpa only [mul_comm] using (lt_div_iff₀ hL).mp hst
  have eKH := cQ.trans_le (min_le_left _ _)
  have hS6 := cQ.trans_le (min_le_right _ _)
  refine ⟨(jpj.1.trans (mul_le_mul_of_nonneg_right jpi (abs_nonneg _))).trans_lt eKH,
    (jpj.2.trans (mul_le_mul_of_nonneg_right jpi (abs_nonneg _))).trans_lt eKH, ?_⟩
  rw [kJ s hs, kJ t ht]
  simpa only [dist_eq_norm] using tDp (input s) (hin s hs) (input t) (hin t ht)
    (kXt.trans_lt hS6)
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem tBQ
    {n : ℕ} {M : Type u} [Qc M] [T2Space M]
    [SecondCountableTopology M]
    [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    {a b : ℝ} (F : bY n M (Icc a b)) (hcompact : Qn (univ : Set M))
    (cZh : dOo.{u}) (G : bbY F)
    (hbase : b46 F)
    (ad7 : ∀ circumference (h : 0 < circumference),
      b46 (G.product circumference h).flow)
    (huniform : ∀ L0 czf : ℝ, 0 ≤ L0 → 0 ≤ czf →
      Nonempty (joM G L0 czf)) :
    d44 F G := by
  let : CompactSpace M := ⟨hcompact⟩
  have hprod (circumference : ℝ) (h : 0 < circumference)
      (T : ℝ) (hT : a < T) (_hTb : T ≤ b)
      (c : ℝ → ℝ → (G.product circumference h).charts.Point)
      (hc : akG (G.product circumference h).flow c (Icc a T)) :
      dlE (G.product circumference h).flow c T G.K0 G.K1 G.K2 := by
    let : Fact (0 < circumference) := ⟨h⟩
    exact u9.jph cZh (G.product circumference h).flow isCompact_univ
      (ad7 circumference h) G.nonnegative.1 G.nonnegative.2.1 G.nonnegative.2.2
      (G.cPJ circumference h) c hc hT
  exact
    { tBD := hbase
      tBE := ad7
      tBF := fun _ hT _ c hc => u9.jph cZh F hcompact
        hbase G.nonnegative.1 G.nonnegative.2.1 G.nonnegative.2.2 G.bounds c hc hT
      joP := hprod
      slope := fun circumference h _ hT _ c hc =>
        u9.h1X (G.product circumference h) (ad7 circumference h)
          (G.cPJ circumference h) c hc hT
      tBG := fun circumference h gamma hper hreg _ _ a0y =>
        jq0 (G.product circumference h) gamma hper hreg a0y
      preservation := fun circumference h T hT hTb c hc a0y =>
        u9.tM6 (G.product circumference h) (ad7 circumference h)
          c hc hT G.nonnegative.1 G.nonnegative.2.1 G.nonnegative.2.2
          (G.cPJ circumference h) (hprod circumference h T hT hTb c hc) a0y
      tBH := fun circumference h =>
        u9.ojE (G.product circumference h) (ad7 circumference h)
          G.nonnegative.1 G.nonnegative.2.1 G.nonnegative.2.2
          (G.cPJ circumference h) (hprod circumference h)
      j8j_existence := fun circumference h =>
        u9.oeD (G.product circumference h)
          (ad7 circumference h) G.nonnegative.1 G.nonnegative.2.1 G.nonnegative.2.2
          (G.cPJ circumference h) (hprod circumference h)
      polygons := fun circumference h t _ _ hN polygon =>
        tCW (G.product circumference h) t polygon hN
      tBJ := tCy F
      odQ := huniform }
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.u9
open amv
variable {n : ℕ} {M : Type u} [Qc M]
  [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b L : ℝ} [Fact (0 < L)]
local notation "W" => EuclideanSpace ℝ ι
local notation "S" => State ((ℤ × Fin 2) × ι)
theorem ogM (F : bY n M (Icc a b))
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    {K : Set (W × W)} (hK : IsCompact K)
    (hsub : K ⊆ {z : W × W | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0})
    (w : S) {a5n : ℝ} (bLs : 0 < a5n) (dlT : a5n < b - a) :
    let lambda := fun p : (ℤ × Fin 2) × ι => aTn L p.1
    let jet := fun (z : S) (x : AddCircle L) =>
      (WithLp.toLp 2 (akB (L := L) 1 0 (by omega) z x),
        WithLp.toLp 2 (akB (L := L) 1 1 (by omega) z x))
    (∀ x, jet w x ∈ K) →
    (∀ x, awC F ρ a (jet w x).1 (jet w x).2 = 1) →
    ∃ T : ℝ, ∃ hT : 0 < T, T ≤ a5n ∧ T ≤ 1 ∧
      ∃ (B : Set S) (u : S → aiB ((ℤ × Fin 2) × ι) T),
        IsOpen B ∧ w ∈ B ∧
        ContDiffOn ℝ ∞ (fun z => avR lambda z hT.le (u z)) B ∧
        let q := fun z => bOL (L := L) hT.le z (u z)
        ContinuousOn (fun z : S × (ℝ × ℝ) => q z.1 z.2.1 z.2.2) (B ×ˢ univ) ∧
        ContinuousOn (fun z : S × (ℝ × ℝ) => deriv (q z.1 z.2.1) z.2.2) (B ×ˢ univ) ∧
        (∀ z ∈ B, ∀ t, Function.Periodic (q z t) L) ∧
        (∀ z ∈ B, ∀ x : ℝ, q z 0 x = (jet z (x : AddCircle L)).1) ∧
        (∀ z ∈ B, ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
          q z t x ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (q z t x) (deriv (q z t) x) ≠ 0) ∧
        ∀ z ∈ B,
          ContDiffAt ℝ ∞ (fun s : ℝ => arK (L := L) s z) 0 →
          ContDiffOn ℝ ∞ (Function.uncurry (q z)) (Icc (0 : ℝ) T ×ˢ univ) ∧
          (∀ t : Icc (0 : ℝ) T, ContDiffAt ℝ ∞
            (fun s : ℝ => arK (L := L) s
              (avR lambda z hT.le (u z) t)) 0) ∧
          (∀ t ∈ Ioo (0 : ℝ) T, ∀ x, HasDerivAt (fun s => q z s x)
            (awC F ρ (a + t) (q z t x) (deriv (q z t) x) •
                iteratedDeriv 2 (q z t) x +
              aHn F e ρ (a + t) (q z t x) (deriv (q z t) x)) t) ∧
          ((∀ x, q z 0 x = e (ρ (q z 0 x))) →
            ∀ t ∈ Icc (0 : ℝ) T, ∀ x, q z t x = e (ρ (q z t x))) := by
  dsimp only
  intro nQ hunit
  obtain ⟨T, hT, dOM, hT1, _F0, u, B, hB, hwB, _huw, _hu,
      abf, ajQ, lU, hsource⟩ :=
    tIJ (L := L) F he hU hρ hK hsub w bLs dlT
      nQ hunit
  let lambda := fun p : (ℤ × Fin 2) × ι => aTn L p.1
  let V := fun z : S => avR lambda z hT.le (u z)
  let q := fun z : S => bOL (L := L) hT.le z (u z)
  let E : (ι → ℝ) ≃L[ℝ] W :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  have hspec (z : S) := grf (L := L) hT.le z (u z)
  have hVc : ContinuousOn (fun z : S × (ℝ × ℝ) =>
      V z.1 (projIcc 0 T hT.le z.2.1)) (B ×ˢ univ) := by
    have harg : ContinuousOn (fun z : S × (ℝ × ℝ) =>
        (V z.1, projIcc 0 T hT.le z.2.1)) (B ×ˢ univ) := by
      refine (abf.continuousOn.comp continuousOn_fst (fun _ hz => hz.1)).prodMk ?_
      exact (continuous_projIcc.comp (continuous_fst.comp continuous_snd)).continuousOn
    exact continuous_eval.comp_continuousOn harg
  have epQ (j : ℕ) (hj : j ≤ 1) : ContinuousOn
      (fun z : S × (ℝ × ℝ) => E (akB (L := L) 1 j hj
        (V z.1 (projIcc 0 T hT.le z.2.1)) (z.2.2 : AddCircle L))) (B ×ˢ univ) := by
    apply E.continuous.comp_continuousOn
    have harg : ContinuousOn (fun z : S × (ℝ × ℝ) =>
        (akB (L := L) 1 j hj (V z.1 (projIcc 0 T hT.le z.2.1)),
          (z.2.2 : AddCircle L))) (B ×ˢ univ) := by
      refine ((akB (L := L) (ι := ι) 1 j hj).continuous.comp_continuousOn
        hVc).prodMk ?_
      exact ((AddCircle.continuous_mk' L).comp
        (continuous_snd.comp continuous_snd)).continuousOn
    exact continuous_eval.comp_continuousOn harg
  have anG (z : S) (hz : z ∈ B) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : ℝ) :
      q z t x ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (q z t x) (deriv (q z t) x) ≠ 0 := by
    have bIj : q z t x = E
        (akB (L := L) 1 0 (by omega) (V z ⟨t, ht⟩) (x : AddCircle L)) := by
      dsimp only [q, bOL]
      rw [projIcc_of_mem hT.le ht]
      rfl
    have cyx : deriv (q z t) x = E
        (akB (L := L) 1 1 (by omega) (V z ⟨t, ht⟩) (x : AddCircle L)) := by
      have hd := ((hspec z).2.2.2 t x).deriv
      rw [projIcc_of_mem hT.le ht] at hd
      exact hd
    rw [bIj, cyx]
    exact lU z hz ⟨t, ht⟩ (x : AddCircle L)
  refine ⟨T, hT, dOM, hT1, B, u, hB, hwB, abf, epQ 0 (by omega),
    ?_, fun z _ => (hspec z).2.1, fun z _ => (hspec z).2.2.1, anG, ?_⟩
  · apply (epQ 1 (by omega)).congr
    intro z _
    exact ((hspec z.1).2.2.2 z.2.1 z.2.2).deriv
  · intro z hz zW
    have hTb : a + T < b := by linarith
    have amZ := ogo (L := L)
      hT.le z (u z) u (abf.contDiffAt (hB.mem_nhds hz)) zW (ajQ z hz)
    have bB3 (t : Icc (0 : ℝ) T) : ContDiffAt ℝ ∞
        (fun s : ℝ => arK (L := L) s (V z t)) 0 := by
      have heval := ((ContinuousMap.evalCLM ℝ t :
        C(Icc (0 : ℝ) T, S) →L[ℝ] S).contDiff.contDiffAt).comp 0 amZ
      have heq : (fun s : ℝ => avR lambda
          (arK (L := L) s z) hT.le
          ((arK (L := L) s).compLpL
            2 (aeL T) (u z)) t) =
          fun s : ℝ => arK (L := L) s (V z t) := by
        funext s
        exact kXP (L := L) hT.le z (u z) s t
      change ContDiffAt ℝ ∞ (fun s : ℝ => avR lambda
        (arK (L := L) s z) hT.le
        ((arK (L := L) s).compLpL
          2 (aeL T) (u z)) t) 0 at heval
      rw [heq] at heval
      exact heval
    obtain ⟨oD, qO⟩ :=
      kXJ (L := L) hT.le z (u z) amZ
    obtain ⟨htime, _hC1⟩ :=
      ofe F he hU hρ hT.le hTb.le z (u z) amZ
        (lU z hz) (hsource z hz)
    have aox (k : ℕ) : ContinuousOn
        (fun p : ℝ × ℝ => iteratedDeriv k (q z p.1) p.2) (Icc 0 T ×ˢ univ) := by
      obtain ⟨J, hJ⟩ := qO k
      have hcont : Continuous (fun p : ℝ × ℝ =>
          J (projIcc 0 T hT.le p.1) (p.2 : AddCircle L)) :=
        continuous_eval.comp ((J.continuous.comp
          (continuous_projIcc.comp continuous_fst)).prodMk
            ((AddCircle.continuous_mk' L).comp continuous_snd))
      apply hcont.continuousOn.congr
      intro p hp
      change iteratedDeriv k (q z p.1) p.2 = J (projIcc 0 T hT.le p.1) (p.2 : AddCircle L)
      rw [projIcc_of_mem hT.le hp.1]
      exact hJ ⟨p.1, hp.1⟩ p.2
    have hsmooth := ogE F he hU hρ
      (Fact.out : 0 < L) hT hTb (fun t _ => (hspec z).2.1 t)
      (fun t _ => oD t) aox (anG z hz) htime
    refine ⟨hsmooth, bB3, htime, ?_⟩
    intro nT
    have c81 : ContinuousOn (fun p : ℝ × ℝ => deriv (q z p.1) p.2)
        (Icc 0 T ×ˢ univ) := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using aox 1
    exact ohZ F he hU heU hρ hρe
      (Fact.out : 0 < L) hT hTb.le (q z) (hspec z).1.continuousOn c81
      (fun t _ => (hspec z).2.1 t)
      (fun t _ => (oD t).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
      (anG z hz) htime nT
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qc M]
  [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {a b : ℝ}
theorem ohf
    [T2Space M] (F : bY n M (Icc a b))
    (hcompact : Qn (univ : Set M))
    {S : ℝ} (haS : a < S) (hSb : S ≤ b)
    {c : ℝ → ℝ → M}
    (hc : akG F c (Icc a S))
    (hi : bom F c (Ico a S)) :
    bom F c (Icc a S) ∧
      ∀ i, Ql 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) 1
        (fun x => (⟨c x S, abb F c i S x⟩ :
          Qr (𝓡 n) M)) := by
  classical
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  let : Nonempty M := ⟨c 0 a⟩
  obtain ⟨N, e, he, hemb, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
  obtain ⟨U, ρ, hU, heU, hρ, hρe, _hmin, _huniq⟩ :=
    czj e hemb he hinj
  have bHx : akG F c (Ico a S) :=
    bsM hc Ico_subset_Icc_self
  have lZ (r : ℝ) (har : a < r) (hrS : r ≤ S) :
      (∀ i, Ql 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) 1
        (fun x => (⟨c x S, abb F c i S x⟩ :
          Qr (𝓡 n) M))) ∧
      ∀ i, Qh
        (fun z : ℝ × ℝ =>
          (⟨c z.1 z.2, abb F c i z.2 z.1⟩ :
            Qr (𝓡 n) M)) (univ ×ˢ Icc r S) := by
    obtain ⟨alpha, haa, glu⟩ := exists_between har
    obtain ⟨tau, hat, htr⟩ := exists_between glu
    have htS : tau < S := htr.trans_le hrS
    have eLw : alpha < S := hat.trans htS
    have aal : alpha ∈ Icc a S := ⟨haa.le, eLw.le⟩
    let ell := ∫ x in (0 : ℝ)..c9,
      oc F (fun y _ => c y alpha) alpha x
    obtain ⟨hell, phi, _hformula, jw, aad, _hzero, hpos, ck6,
        _hshift, c9c, _hper, _hreg, _himm, axB, _hprincipal⟩ :=
      grb F (fun x => c x alpha) alpha
        (hc.periodic alpha aal) (hc.wA_regular alpha aal)
        (hc.immersed alpha aal)
    let d : ℝ → ℝ → M := fun x t => c (phi.symm x) t
    let v0 : ℝ := ell / c9
    have hv0 : 0 < v0 := div_pos hell Real.two_pi_pos
    have z5 (x : ℝ) : oc F d alpha x = v0 := by
      change oc F (fun y _ => c (phi.symm y) alpha) alpha x = _
      exact axB x
    have hd : akG F d (Icc alpha S) :=
      bsM (epL F hc aad ck6 c9c)
        (Icc_subset_Icc_left haa.le)
    have hsmooth (s : ℝ) (hs : s ∈ Ioo alpha S) :
        bxP F d (Icc alpha s) := by
      have abC : Icc alpha s ⊆ Ico a S :=
        fun t ht => ⟨haa.le.trans ht.1, ht.2.trans_lt hs.2⟩
      obtain ⟨_Q, _hQvalue, _hQ, oD, qO⟩ :=
        jpY F bHx hi haa hs.1
          abC aad ck6 c9c z5 he hU heU hρ hρe
      exact jpM F hs.1
        (bsM hd (Icc_subset_Icc_right hs.2.le)) he hU heU hρ hρe
        (fun t ht => (he.comp (oD t (Ioo_subset_Icc_self ht))).contDiff)
        (fun k => (qO k).mono (prod_mono Subset.rfl Ioo_subset_Icc_self))
    have dOS : bxP F d (Icc alpha S) := by
      refine ⟨hd, ?_⟩
      rw [interior_Icc]
      intro z hz
      obtain ⟨s, hzs, hsS⟩ := exists_between hz.2.2
      have hs : s ∈ Ioo alpha S := ⟨hz.2.1.trans hzs, hsS⟩
      have cy5 : z ∈ univ ×ˢ interior (Icc alpha s) :=
        ⟨mem_univ _, by rw [interior_Icc]; exact ⟨hz.2.1, hzs⟩⟩
      exact (((hsmooth s hs).2 z cy5).contMDiffAt
        ((isOpen_univ.prod isOpen_interior).mem_nhds cy5)).contMDiffWithinAt
    let F0 := bkh F alpha S (Icc_subset_Icc haa.le hSb) eLw
    have hd0 : aeE F0 d :=
      bLl dOS alpha S Subset.rfl eLw
    have tHR : Qh
        (fun z : ℝ × ℝ => abB F d z.2 z.1)
        (univ ×ˢ Icc alpha S) := oY.c8X F0 d hd0
    have afm : Qn (Icc (0 : ℝ) c9 ×ˢ Icc alpha S) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨R0, hR0⟩ := afm.bddAbove_image
      (tHR.mono (prod_mono (subset_univ _) Subset.rfl))
    let R : ℝ := max R0 0
    have hR : 0 ≤ R := le_max_right _ _
    have kq (t : ℝ) (ht : t ∈ Ioo alpha S) (x : ℝ) :
        abB F d t x ≤ R := by
      have hp : Function.Periodic (abB F d t) c9 :=
        oY.fcY F0 d hd0 ht
      obtain ⟨y, hy, hxy⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos x
      rw [hxy]
      exact (hR0 ⟨(y, t), ⟨Ico_subset_Icc_self hy, Ioo_subset_Icc_self ht⟩, rfl⟩).trans
        (le_max_left _ _)
    obtain ⟨_K, _J, _m, _V, G, _J1, _J2, _hK, _hBounds, _hJ, _hm,
        _hV, hG, _hJ1, _hJ2, _hshort, _hspeed, oR, _htail, _hprimitive⟩ :=
      og3 F hcompact haa.le hat htS hSb
        hsmooth hR hv0 z5 kq
    have qO : ∀ i : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Ioo tau S, ∀ x,
        (F.metric t).cV (d x t) (abb F d i t x) ≤ K := by
      intro i
      obtain ⟨C, _hC, hcap⟩ := gq6 F hcompact i
        haa.le eLw hSb hR (sub_pos.mpr hat)
      refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun t ht x => ?_⟩
      have hb := hcap S eLw le_rfl d dOS kq t
        ⟨hat.trans ht.1, ht.2⟩ (sub_le_sub_right ht.1.le alpha) x
      exact Real.sqrt_le_sqrt hb
    have awQ : ∃ G : ℝ, 0 ≤ G ∧ ∀ t ∈ Ioo tau S, ∀ x,
        |deriv (oc F d t) x| ≤ G :=
      ⟨G, hG, fun t ht x => oR t ⟨(hat.trans ht.1).le, ht.2⟩ x⟩
    obtain ⟨_eta, _heta, _hrec, ag1, hclosed⟩ :=
      tGY F hcompact haa.le hat htS hSb
        he hU heU hρ hρe dOS qO awQ
    have wL : (fun x t => d (phi x) t) = c := by
      funext x t
      exact congrArg (fun y => c y t) (phi.symm_apply_apply x)
    have aeF (i : ℕ) (t : ℝ) (ht : t ∈ Icc tau S) (x : ℝ) :
        (⟨c x t, abb F c i t x⟩ : Qr (𝓡 n) M) =
          (⟨d (phi x) t, abb F d i t (phi x)⟩ :
            Qr (𝓡 n) M) := by
      have ht' : t ∈ Icc alpha S := ⟨hat.le.trans ht.1, ht.2⟩
      have nQ := jpX F d
        ((hd.wA_regular t ht').mdifferentiable (by norm_num))
        (jw.differentiable (by norm_num)) hpos
        (fun y => (b9M F d (hd.wA_regular t ht')
          (hd.immersed t ht') (phi y)).mdifferentiableAt (by norm_num))
        (fun k y => (ag1 k ⟨t, ht⟩ (phi y)).mdifferentiableAt (by norm_num)) i x
      calc
        _ = (⟨d (phi x) t, abb F (fun y s => d (phi y) s) i t x⟩ :
            Qr (𝓡 n) M) :=
          congrArg (fun f : ℝ → ℝ → M =>
            (⟨f x t, abb F f i t x⟩ : Qr (𝓡 n) M)) wL.symm
        _ = _ := by rw [nQ]
    refine ⟨?_, ?_⟩
    · intro i
      have hp := (ag1 i ⟨S, htS.le, le_rfl⟩).comp
        (jw.of_le (by norm_num)).contMDiff
      exact hp.congr (fun x => aeF i S ⟨htS.le, le_rfl⟩ x)
    · intro i
      let B : ℝ × ℝ → ℝ × ℝ := fun z => (phi z.1, z.2)
      have hB : Qj B := (jw.continuous.comp continuous_fst).prodMk continuous_snd
      have hp := (hclosed i).comp (s := univ ×ˢ Icc tau S) (f := B)
        hB.continuousOn (fun _ hz => ⟨mem_univ _, hz.2⟩)
      have hnew : Qh
          (fun z : ℝ × ℝ =>
            (⟨c z.1 z.2, abb F c i z.2 z.1⟩ : Qr (𝓡 n) M))
          (univ ×ˢ Icc tau S) :=
        hp.congr (fun z hz => aeF i z.2 hz.2 z.1)
      exact hnew.mono (prod_mono Subset.rfl (Icc_subset_Icc_left htr.le))
  refine ⟨{ cG0 := ?_, dOp := ?_ }, (lZ S haS le_rfl).1⟩
  · intro i
    simpa only [interior_Ico, interior_Icc] using hi.cG0 i
  · intro r t har hrt abC i
    have hrS : r ≤ S := (abC ⟨le_rfl, hrt⟩).2
    have htS : t ≤ S := (abC ⟨hrt, le_rfl⟩).2
    exact ((lZ r har hrS).2 i).mono
      (prod_mono Subset.rfl (Icc_subset_Icc_right htS))
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.u9
open oY
variable {n : ℕ} {M : Type u} [Qc M] [T2Space M]
  [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
local notation "X" => C(AddCircle c9, W)
local notation "XR" => C(AddCircle c9, ℝ)
theorem ofk
    (F : bY n M (Icc a b)) (hab : a < b)
    (hcompact : Qn (univ : Set M))
    {e : M → W} (he : Ql (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : Qe 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    {K R J m0 V0 : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) (hJ : 0 ≤ J)
    (af6 : awg F K K K) (hm0 : 0 < m0) (hmV : m0 ≤ V0)
    (c : ℕ → ℝ → ℝ → M) (hc : ∀ j, aeE F (c j))
    (a8S : ℕ → ℝ) (v0 : ℝ) (bE7 : ∀ j, a8S j ∈ Icc m0 V0)
    (hv0 : Tendsto a8S atTop (𝓝 v0))
    (z5 : ∀ j x, oc F (c j) a x = a8S j)
    (kq : ∀ j t, t ∈ Ioo a b → ∀ x, abB F (c j) t x ≤ R)
    (nQ : ∀ j t, t ∈ Ioo a b → ∀ x,
      (F.metric t).cV (c j x t) (abb F (c j) 1 t x) ≤
        J / Real.sqrt (t - a))
    (Rn Sn Hn : ℕ → C(Icc a b, X)) (r s h : C(Icc a b, X))
    (hRn : Tendsto Rn atTop (𝓝 r)) (hSn : Tendsto Sn atTop (𝓝 s))
    (hHn : Tendsto Hn atTop (𝓝 h))
    (a2L : ∀ j (t : Icc a b) (x : ℝ), Rn j t (x : Qb c9) = e (c j x t))
    (bz5 : ∀ j (t : Icc a b) (x : ℝ), Sn j t (x : Qb c9) =
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j x t) (afv F (c j) t x))
    (biO : ∀ j (t : Icc a b) (x : ℝ), Hn j t (x : Qb c9) =
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j x t) (adK F (c j) t x))
    (hrU : ∀ (t : Icc a b) z, r t z ∈ U) :
    ∃ (Vn Wn : ℕ → ℝ → XR) (v g : ℝ → XR),
      (∀ j t, t ∈ Icc a b → ∀ x : ℝ,
        Vn j t (x : Qb c9) = oc F (c j) t x) ∧
      (∀ j t, t ∈ Icc a b → ∀ x : ℝ,
        Wn j t (x : Qb c9) = deriv (oc F (c j) t) x) ∧
      Qh v (Icc a b) ∧ Qh g (Icc a b) ∧
      TendstoUniformlyOn Vn v atTop (Icc a b) ∧
      TendstoUniformlyOn Wn g atTop (Icc a b) ∧
      (∀ t ∈ Icc a b, ∀ x : ℝ,
        m0 * Real.exp (-(K + R) * (b - a)) ≤ v t (x : Qb c9) ∧
        v t (x : Qb c9) ≤ V0 * Real.exp ((K + R) * (b - a))) ∧
      v a = ContinuousMap.const _ v0 ∧ g a = 0 ∧
      ∀ t ∈ Icc a b, ∀ x : ℝ,
        Qm (fun y : ℝ => v t (y : Qb c9))
          (g t (x : Qb c9)) x := by
  classical
  let : Fact (0 < c9) := ⟨by unfold c9; positivity⟩
  have hper (j : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
      Function.Periodic (oc F (c j) t) c9 :=
    czl F (c j) (hc j) ht
  have cZn (j : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
      Function.Periodic (deriv (oc F (c j) t)) c9 := by
    intro x
    rw [← deriv_comp_add_const]
    exact congrArg (fun f : ℝ → ℝ => deriv f x) (funext (hper j t ht))
  let Vn : ℕ → ℝ → XR := fun j t => if ht : t ∈ Icc a b then
    ⟨(hper j t ht).lift,
      (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples c9)).continuous_iff.mpr
        (c8U F (c j) (hc j) ht).continuous⟩ else 0
  let Wn : ℕ → ℝ → XR := fun j t => if ht : t ∈ Icc a b then
    ⟨(cZn j t ht).lift,
      (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples c9)).continuous_iff.mpr
        (c8U F (c j) (hc j) ht).continuous_deriv_one⟩ else 0
  have bmp (j : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      Vn j t (x : Qb c9) = oc F (c j) t x := by
    simp only [Vn, dif_pos ht, ContinuousMap.coe_mk, Function.Periodic.lift_coe]
  have dOJ (j : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      Wn j t (x : Qb c9) = deriv (oc F (c j) t) x := by
    simp only [Wn, dif_pos ht, ContinuousMap.coe_mk, Function.Periodic.lift_coe]
  obtain ⟨Ac, A0c, hAc, d5n, _hA0rep⟩ :=
    ofR F he hU heU hρ hρe c
      Rn Sn Hn r s h hRn hSn hHn a2L bz5 biO hrU
  let A : ℕ → ℝ → XR := fun j t => if ht : t ∈ Icc a b then Ac j ⟨t, ht⟩ else 0
  let A0 : ℝ → XR := fun t => if ht : t ∈ Icc a b then A0c ⟨t, ht⟩ else 0
  have czu (j : ℕ) (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      A j t (x : Qb c9) =
        ajm F (c j) t x + abB F (c j) t x := by
    simpa only [A, dif_pos (Ioo_subset_Icc_self ht)] using
      d5n j ⟨t, Ioo_subset_Icc_self ht⟩ x
  have a0q (t : ℝ) (ht : t ∈ Ioo a b) :
      Tendsto (fun j => A j t) atTop (𝓝 (A0 t)) := by
    simpa +instances only [A, A0, dif_pos (Ioo_subset_Icc_self ht), Function.comp_def] using!
      (continuous_eval_const (⟨t, Ioo_subset_Icc_self ht⟩ : Icc a b)).tendsto A0c |>.comp hAc
  obtain ⟨v, hvc, bE9, _hvformula, fcM, epO⟩ :=
    ofE F hab hK hR af6 hm0 hmV c hc
      a8S v0 bE7 hv0 z5 kq Vn A A0 bmp czu a0q
  have jqe (t : ℝ) (ht : t ∈ Ioo a b) :
      ∃ (B : ℕ → XR) (b0 : XR),
        (∀ j (x : ℝ), B j (x : Qb c9) =
          deriv (fun y => ajm F (c j) t y + abB F (c j) t y) x) ∧
        Tendsto B atTop (𝓝 b0) := by
    let t0 : Icc a b := ⟨t, Ioo_subset_Icc_self ht⟩
    obtain ⟨_Dn, _J1n, B, _dh, _j1, b0, _hDrep, _hJrep, fHX,
        _hDlim, _hJlim, a7x, _hrest⟩ :=
      tFm F hcompact he hU heU hρ hρe
        c hc hR hm0 hmV a8S bE7 z5 kq ht
        (fun j => Rn j t0) (fun j => Sn j t0) (fun j => Hn j t0) (fun j => Vn j t)
        (r t0) (s t0) (h t0) (v t)
        ((continuous_eval_const t0).tendsto r |>.comp hRn)
        ((continuous_eval_const t0).tendsto s |>.comp hSn)
        ((continuous_eval_const t0).tendsto h |>.comp hHn)
        (bE9.tendsto_at (Ioo_subset_Icc_self ht))
        (fun j => a2L j t0) (fun j => bz5 j t0) (fun j => biO j t0)
        (fun j => bmp j t (Ioo_subset_Icc_self ht)) (hrU t0)
    exact ⟨B, b0, fHX, a7x⟩
  choose tIA tIB tIC tID using fun t : Ioo a b => jqe t t.property
  let B : ℕ → ℝ → XR := fun j t => if ht : t ∈ Ioo a b then tIA ⟨t, ht⟩ j else 0
  let B0 : ℝ → XR := fun t => if ht : t ∈ Ioo a b then tIB ⟨t, ht⟩ else 0
  have cG4 (j : ℕ) (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      B j t (x : Qb c9) =
        deriv (fun y => ajm F (c j) t y + abB F (c j) t y) x := by
    simpa only [B, dif_pos ht] using tIC ⟨t, ht⟩ j x
  have a7x (t : ℝ) (ht : t ∈ Ioo a b) :
      Tendsto (fun j => B j t) atTop (𝓝 (B0 t)) := by
    simpa only [B, B0, dif_pos ht] using tID ⟨t, ht⟩
  obtain ⟨g, hgc, eLn, _hgformula, kZv, hderiv⟩ :=
    tEQ F hab hK hR hJ af6 hm0 hmV
      c hc a8S bE7 z5 kq nQ Vn Wn B v B0
      bmp dOJ cG4 hvc bE9 a7x
  exact ⟨Vn, Wn, v, g, bmp, dOJ, hvc, hgc, bE9, eLn,
    fcM, epO, kZv, hderiv⟩
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle intervalIntegral
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qc M] [T2Space M]
  [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem ogB (F : bY n M (Icc a b))
    {e : M → W} (he : Ql (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : Qe 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    (gamma : ℝ → M) (p8 : Function.Periodic gamma c9)
    (kN : Ql 𝓘(ℝ, ℝ) (𝓡 n) ∞ gamma)
    (ajq : ∀ x, jV (n := n) gamma x ≠ 0) :
    ∃ T : ℝ, a < T ∧ T < b ∧ ∃ c : ℝ → ℝ → M,
      bxP F c (Icc a T) ∧
      (∀ x, c x a = gamma x) ∧ bom F c (Icc a T) ∧
      Qe 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞
        (fun z : ℝ × ℝ => c z.1 z.2) (univ ×ˢ Icc a T) := by
  classical
  have hab : a < b := by
    obtain ⟨s, hs, t, ht, hne⟩ := F.nontrivial
    by_contra! h
    apply hne
    linarith [hs.1, hs.2, ht.1, ht.2]
  let L := ∫ x in (0 : ℝ)..c9, oc F (fun y _ => gamma y) a x
  obtain ⟨hL, σ, _hσformula, hσ, _hσinv, _hσzero, a6u, _hσinvpos, fHP,
      _hσinvshift, fH6, axj, d5u, _hunit0, tGb, _hrecover⟩ :=
    tF8 F gamma a p8 kN ajq
  let ad9 := fun y => gamma (σ.symm y)
  let ogC := fun y => e (ad9 y)
  have ogD : Qg ℝ ∞ ogC := (he.comp axj).contDiff
  have hfper : Function.Periodic ogC L := fH6.comp e
  let f : C(Qb L, W) := ⟨hfper.lift,
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples L)).continuous_iff.mpr
      ogD.continuous⟩
  have hf : Qg ℝ ∞ (fun x : ℝ => f (x : Qb L)) := ogD
  have hρf : (fun y : ℝ => ρ (f (y : Qb L))) = ad9 :=
    funext fun y => hρe (ad9 y)
  have aAt (x : ℝ) :
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (f (x : Qb L))
          (deriv (fun y : ℝ => f (y : Qb L)) x) =
        jV (n := n) ad9 x := by
    have hv : jV (n := n) (fun y : ℝ => ρ (f (y : Qb L))) x =
        mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (f (x : Qb L))
          (deriv (fun y : ℝ => f (y : Qb L)) x) := by
      change (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (ρ ∘ fun y : ℝ => f (y : AddCircle L)) x) 1 = _
      erw [mfderiv_comp x
        ((hρ.contMDiffAt (hU.mem_nhds (heU (mem_range_self _)))).mdifferentiableAt (by simp))
        ((hf.contMDiff x).mdifferentiableAt (by simp)),
        ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
      rfl
    rw [hρf] at hv
    exact hv.symm
  have dOI (x : ℝ) : f (x : Qb L) ∈ U ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (f (x : Qb L))
        (deriv (fun y : ℝ => f (y : Qb L)) x) ≠ 0 := by
    refine ⟨heU (mem_range_self _), ?_⟩
    rw [aAt]
    exact d5u x
  have ckq (x : ℝ) : awC F ρ a (f (x : Qb L))
      (deriv (fun y : ℝ => f (y : Qb L)) x) = 1 := by
    unfold awC
    rw [aAt]
    change ((F.metric a).inner (ρ (e (ad9 x)))
      (jV ad9 x) (jV ad9 x))⁻¹ = 1
    rw [hρe, ← oY.cr6 F (fun y _ => ad9 y) a x]
    exact tGb x
  have kXW (x : ℝ) : f (x : Qb L) = e (ρ (f (x : Qb L))) := by
    change e (ad9 x) = e (ρ (e (ad9 x)))
    rw [hρe]
  obtain ⟨T0, hT0, bLs, _hT1, q, _hqc, b9K, ajO, d5q, hXQ,
      cG6, bZu, _hqC1, bvl⟩ :=
    tGc F he hU heU hρ hρe hL f hf
      dOI ckq kXW (a5n := (b - a) / 2) (by linarith) (by linarith)
  have dy1 : a + T0 < b := by linarith
  have qO (k : ℕ) : Qh
      (fun z : ℝ × ℝ => iteratedDeriv k (q z.1) z.2) (Icc 0 T0 ×ˢ univ) := by
    obtain ⟨J, hJ⟩ := hXQ k
    have hcont : Qj (fun z : ℝ × ℝ =>
        J (projIcc 0 T0 hT0.le z.1) (z.2 : Qb L)) :=
      continuous_eval.comp ((J.continuous.comp
        (continuous_projIcc.comp continuous_fst)).prodMk
          ((AddCircle.continuous_mk' L).comp continuous_snd))
    apply hcont.continuousOn.congr
    intro z hz
    change iteratedDeriv k (q z.1) z.2 = J (projIcc 0 T0 hT0.le z.1) (z.2 : AddCircle L)
    rw [projIcc_of_mem hT0.le hz.1]
    exact hJ ⟨z.1, hz.1⟩ z.2
  have fcO := ogE F he hU hρ hL hT0 dy1
    (fun t _ => b9K t) (fun t _ => d5q t) qO cG6 bZu
  let A := fun t y => awC F ρ (a + t) (q t y) (deriv (q t) y)
  let w := fun t y => deriv (A t) y / 2
  obtain ⟨hw, kXE⟩ := kXF F hU hρ hT0 dy1.le
    fcO (fun t _ => b9K t) cG6
  let v := fun t y => if t ∈ Icc 0 T0 then w t y else 0
  have cPQ (t : ℝ) : Function.Periodic (v t) L := by
    intro y
    dsimp only [v]
    split_ifs with ht
    · exact kXE t ht y
    · rfl
  have hv : Qd ℝ ∞ (Function.uncurry v) (Ico 0 T0 ×ˢ univ) := by
    apply (hw.mono (prod_mono Ico_subset_Icc_self Subset.rfl)).congr
    intro z hz
    exact if_pos ⟨hz.1.1, hz.1.2.le⟩
  obtain ⟨δ, hδ, hδT, _hδ1, ψ, aV4, grc, eLf, fHO, dOz, _hψbij⟩ :=
    tGd hL hT0 v cPQ hv
  have ogF : δ < T0 := by linarith
  have jpm (t : ℝ) (ht : t ∈ Icc 0 δ) (y : ℝ) :
      Jc (fun s => ψ s y)
        (deriv (A t) (ψ t y) / 2) (Icc 0 δ) t := by
    have hm : t ∈ Icc 0 T0 := ⟨ht.1, ht.2.trans ogF.le⟩
    simpa only [v, if_pos hm] using fHO t ht y
  have htime (t : ℝ) (ht : t ∈ Ioo 0 T0) (y : ℝ) :
      Qm (fun s => q s y)
        (awC F ρ (a + t) (q t y) (deriv (q t) y) •
            deriv (deriv (q t)) y +
          aHn F e ρ (a + t) (q t y) (deriv (q t) y)) t := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using bZu t ht y
  obtain ⟨hc, tGe, cPV⟩ := oe2 F he hU heU hρ hρe
    hT0 dy1.le fcO (fun t _ => b9K t) cG6 bvl htime
    hσ a6u fHP hδ ogF aV4 eLf grc dOz jpm
  let c := fun x t => ρ (q (t - a) (ψ (t - a) (σ x)))
  have tO : Icc a (a + δ / 2) ⊆ Icc a (a + δ) :=
    fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  refine ⟨a + δ / 2, by linarith, by linarith, c,
    ⟨bsM hc.1 tO, hc.2.mono (prod_mono Subset.rfl (interior_mono tO))⟩,
    ?_, ?_, cPV.mono (prod_mono Subset.rfl tO)⟩
  · intro x
    calc c x a = ρ (q 0 (σ x)) := tGe x
         _ = gamma x := ?_
    rw [ajO]
    change ρ (e (gamma (σ.symm (σ x)))) = gamma x
    rw [hρe, σ.symm_apply_apply]
  · exact tF7 F c
      (by linarith) (by linarith) (by linarith) hc
theorem ogz [CompactSpace M] (F : bY n M (Icc a b))
    (gamma : ℝ → M) (p8 : Function.Periodic gamma c9)
    (kN : Ql 𝓘(ℝ, ℝ) (𝓡 n) ∞ gamma)
    (ajq : ∀ x, jV (n := n) gamma x ≠ 0) :
    ∃ T : ℝ, a < T ∧ T < b ∧ ∃ c : ℝ → ℝ → M,
      bxP F c (Icc a T) ∧
      (∀ x, c x a = gamma x) ∧ bom F c (Icc a T) ∧
      Qe 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞
        (fun z : ℝ × ℝ => c z.1 z.2) (univ ×ˢ Icc a T) := by
  let : Nonempty M := ⟨gamma 0⟩
  obtain ⟨N, e, he, hemb, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
  obtain ⟨U, ρ, hU, heU, hρ, hρe, _hmin, _huniq⟩ :=
    czj e hemb he hinj
  exact ogB F he hU heU hρ hρe gamma p8 kN ajq
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.u9
open amv
variable {n : ℕ} {M : Type u} [Qc M] [T2Space M]
  [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b L S R m0 V0 : ℝ} [Fact (0 < L)]
local notation "W" => EuclideanSpace ℝ ι
local notation "StateV" => State ((ℤ × Fin 2) × ι)
local notation "X" => C(AddCircle L, W)
local notation "Y" => C(AddCircle c9, W)
theorem oe5
    (F : bY n M (Icc a b)) (hcompact : IsCompact (univ : Set M))
    (hS : 0 < S) (kXI : S ≤ 1) (hSb : a + S < b)
    (hR : 0 ≤ R) (hm0 : 0 < m0) (hmV : m0 ≤ V0)
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    (Vn : ℕ → C(Icc (0 : ℝ) S, StateV)) (V : C(Icc (0 : ℝ) S, StateV))
    (D : ℕ → C(Icc (0 : ℝ) S, C(AddCircle L, ℝ)))
    (d : C(Icc (0 : ℝ) S, C(AddCircle L, ℝ)))
    (psi : ℕ → ℝ → ℝ → ℝ) (c : ℕ → ℝ → ℝ → M) (a8S : ℕ → ℝ)
    (hV : Tendsto Vn atTop (𝓝 V)) (hD : Tendsto D atTop (𝓝 d))
    (zW : ∀ j (t : Icc (0 : ℝ) S), DifferentiableAt ℝ
      (fun r : ℝ => arK (L := L) r (Vn j t)) 0) :
    let _ : Fact (0 < c9) := ⟨by unfold c9; positivity⟩
    let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
    let D0 := (E.toContinuousLinearMap.compLeftContinuous ℝ (AddCircle L)).comp
      (akB (L := L) 1 0 (by omega))
    let D1 := (E.toContinuousLinearMap.compLeftContinuous ℝ (AddCircle L)).comp
      (akB (L := L) 1 1 (by omega))
    let qn := fun j (t : Icc (0 : ℝ) S) (x : ℝ) => D0 (Vn j t) (x : AddCircle L)
    let pn := fun j (t : Icc (0 : ℝ) S) (x : ℝ) => D1 (Vn j t) (x : AddCircle L)
    let q := fun (t : Icc (0 : ℝ) S) (x : ℝ) => D0 (V t) (x : AddCircle L)
    let p := fun (t : Icc (0 : ℝ) S) (x : ℝ) => D1 (V t) (x : AddCircle L)
    let t0 : Icc (0 : ℝ) S := ⟨0, le_rfl, hS.le⟩
    let f := q t0
    (∀ j t x, qn j t x ∈ U ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (qn j t x) (pn j t x) ≠ 0) →
    (∀ j t x, qn j t x = e (ρ (qn j t x))) →
    (∀ t x, q t x ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (q t x) (p t x) ≠ 0) →
    ContDiff ℝ 2 f →
    (∀ eps > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ x,
      ‖deriv (deriv (qn j t0)) x - deriv (deriv f) x‖ < eps) →
    ∀ ell : ℝ, 0 < ell →
    (∀ j (t : Icc (0 : ℝ) S), ContDiff ℝ 1 (psi j t)) →
    (∀ j (t : Icc (0 : ℝ) S) x, ell ≤ deriv (psi j t) x) →
    (∀ j (t : Icc (0 : ℝ) S) (x : ℝ), D j t (x : AddCircle L) = psi j t x - x) →
    (∀ j x, psi j 0 x = x) →
    (∀ j, aeE F (c j)) →
    (∀ j, a8S j ∈ Icc m0 V0) →
    (∀ j x, oc F (c j) a x = a8S j) →
    (∀ j t, t ∈ Ioo a b → ∀ x, abB F (c j) t x ≤ R) →
    (∀ j (t : Icc (0 : ℝ) S) x,
      c j x (a + t) = ρ (qn j t (psi j t ((L / c9) * x)))) →
    d t0 = 0 →
    ∃ (Rn Sn Hn : ℕ → C(Icc a (a + S), Y)) (r s h : C(Icc a (a + S), Y)),
      Tendsto Rn atTop (𝓝 r) ∧ Tendsto Sn atTop (𝓝 s) ∧ Tendsto Hn atTop (𝓝 h) ∧
      (∀ j (t : Icc a (a + S)) (x : ℝ),
        Rn j t (x : AddCircle c9) = e (c j x t)) ∧
      (∀ j (t : Icc a (a + S)) (x : ℝ), Sn j t (x : AddCircle c9) =
        mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j x t) (afv F (c j) t x)) ∧
      (∀ j (t : Icc a (a + S)) (x : ℝ), Hn j t (x : AddCircle c9) =
        mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j x t) (adK F (c j) t x)) ∧
      (∀ (t : Icc a (a + S)) z, r t z ∈ U) ∧
      ∀ x : ℝ, r ⟨a, le_rfl, le_add_of_nonneg_right hS.le⟩ (x : AddCircle c9) =
        f ((L / c9) * x) := by
  classical
  let : Fact (0 < c9) := ⟨by unfold c9; positivity⟩
  dsimp only
  intro anG nT c8Z hf kJ ell hell aad hderiv ck3 cG5 hc
    bE7 z5 kq sO hd0
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  let D0 : StateV →L[ℝ] X :=
    (E.toContinuousLinearMap.compLeftContinuous ℝ (AddCircle L)).comp
      (akB (L := L) 1 0 (by omega))
  let D1 : StateV →L[ℝ] X :=
    (E.toContinuousLinearMap.compLeftContinuous ℝ (AddCircle L)).comp
      (akB (L := L) 1 1 (by omega))
  let Q := fun j => D0.compLeftContinuous ℝ (Icc (0 : ℝ) S) (Vn j)
  let P := fun j => D1.compLeftContinuous ℝ (Icc (0 : ℝ) S) (Vn j)
  let q := D0.compLeftContinuous ℝ (Icc (0 : ℝ) S) V
  let p := D1.compLeftContinuous ℝ (Icc (0 : ℝ) S) V
  have hQ : Tendsto Q atTop (𝓝 q) :=
    (D0.compLeftContinuous ℝ (Icc (0 : ℝ) S)).continuous.tendsto V |>.comp hV
  have hP : Tendsto P atTop (𝓝 p) :=
    (D1.compLeftContinuous ℝ (Icc (0 : ℝ) S)).continuous.tendsto V |>.comp hV
  obtain ⟨_hfirst0, _secondFields, qO, _hjetlim⟩ :=
    oe6 Vn V hV zW
  have hT8 (j : ℕ) (t : Icc (0 : ℝ) S) (z : AddCircle L) :
      Q j t z ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (Q j t z) (P j t z) ≠ 0 := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact anG j t x
  have cG6 (t : Icc (0 : ℝ) S) (z : AddCircle L) :
      q t z ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (q t z) (p t z) ≠ 0 := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact c8Z t x
  have tDQ (j : ℕ) (t : Icc (0 : ℝ) S) (z : AddCircle L) :
      Q j t z = e (ρ (Q j t z)) := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact nT j t x
  obtain ⟨R0, S0, r0, s0, hR0, hS0, tDR, tDS, hvalue⟩ :=
    tDT F hS hSb.le he hU heU hρ hρe
      Q P q p D d psi c hQ hP hD (fun j t x => (qO j t).2.1 x)
      hT8 cG6 tDQ aad (fun j t x => hell.trans_le (hderiv j t x))
      ck3 sO
  obtain ⟨ae0g, hreal, _hinit, biK, biO, _hinitrep, _hHstart,
      jpn, _hhstart, gre, _htrace⟩ :=
    tDU F hcompact hS kXI hSb
      hR hm0 hmV he hU heU hρ hρe Vn V D d psi c a8S hV hD zW
      anG nT c8Z hf kJ ell hell aad hderiv ck3 cG5
      hc bE7 z5 kq sO
  let shift : C(Icc a (a + S), Icc (0 : ℝ) S) :=
    ⟨fun t => ⟨t - a, sub_nonneg.mpr t.property.1, by linarith only [t.property.2]⟩,
      (continuous_subtype_val.sub continuous_const).subtype_mk _⟩
  have htime (t : Icc a (a + S)) : a + (shift t : ℝ) = t := by
    change a + ((t : ℝ) - a) = t
    ring
  let Rn := fun j => (R0 j).comp shift
  let Sn := fun j => (S0 j).comp shift
  let r := r0.comp shift
  let s := s0.comp shift
  let Hn : ℕ → C(Icc a (a + S), Y) := fun j => ⟨_, (biK j).domRestrict⟩
  let h : C(Icc a (a + S), Y) := ⟨_, jpn.domRestrict⟩
  have hRn : Tendsto Rn atTop (𝓝 r) := (shift.continuous_precomp.tendsto r0).comp hR0
  have hSn : Tendsto Sn atTop (𝓝 s) := (shift.continuous_precomp.tendsto s0).comp hS0
  have hHn : Tendsto Hn atTop (𝓝 h) :=
    (jpn.tendsto_domRestrict_iff_tendstoUniformlyOn biK).mpr gre
  refine ⟨Rn, Sn, Hn, r, s, h, hRn, hSn, hHn, ?_, ?_, ?_, ?_, ?_⟩
  · intro j t x
    change R0 j (shift t) (x : AddCircle c9) = e (c j x t)
    simpa only [htime] using tDR j (shift t) x
  · intro j t x
    change S0 j (shift t) (x : AddCircle c9) = _
    refine (tDS j (shift t) x).trans ?_
    exact congrArg (fun u : ℝ => (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j x u)
      (afv F (c j) u x) : W)) (htime t)
  · intro j t x
    exact biO j t t.property x
  · intro t z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    change r0 (shift t) (x : AddCircle c9) ∈ U
    rw [(hvalue (shift t) x).1]
    exact (cG6 (shift t) _).1
  · intro x
    let ta : Icc a (a + S) := ⟨a, le_rfl, le_add_of_nonneg_right hS.le⟩
    let t0 : Icc (0 : ℝ) S := ⟨0, le_rfl, hS.le⟩
    have hshift : shift ta = t0 := by
      apply Subtype.ext
      change a - a = 0
      exact sub_self a
    change r0 (shift ta) (x : AddCircle c9) = _
    rw [hshift, (hvalue t0 x).1]
    change d t0 = 0 at hd0
    rw [hd0]
    simp only [ContinuousMap.zero_apply, add_zero]
    rfl
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral NNReal
universe u v
namespace PoincareMT.u9
open oY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
local notation "X" => C(AddCircle c9, W)
local notation "XR" => C(AddCircle c9, ℝ)
theorem tG7
    [T2Space M] (F : bY n M (Icc a b))
    (hcompact : Qn (univ : Set M))
    {alpha tau T : ℝ} (haa : a ≤ alpha) (hat : alpha < tau)
    (htT : tau < T) (hTb : T ≤ b)
    {e : M → W} (he : Ql (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U)
    {ρ : W → M} (hρ : Qe 𝓘(ℝ, W) (𝓡 n) ∞ ρ U)
    (hρe : ∀ p, ρ (e p) = p)
    {c : ℝ → ℝ → M}
    (hsmooth : ∀ s, s ∈ Ioo alpha T → bxP F c (Icc alpha s))
    {K R m V G J1 J2 : ℝ}
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hm : 0 < m)
    (hV : 0 ≤ V) (hG : 0 ≤ G) (hJ1 : 0 ≤ J1) (hJ2 : 0 ≤ J2)
    (af6 : awg F K K K)
    (kq : ∀ t, t ∈ Ioo alpha T → ∀ x, abB F c t x ≤ R)
    (oM : ∀ t, t ∈ Ico alpha T → ∀ x,
      m ≤ oc F c t x ∧ oc F c t x ≤ V)
    (awQ : ∀ t, t ∈ Ico alpha T → ∀ x, |deriv (oc F c t) x| ≤ G)
    (qO : ∀ t, t ∈ Ico tau T → ∀ x,
      (F.metric t).cV (c x t) (abb F c 1 t x) ≤ J1 ∧
      (F.metric t).cV (c x t) (abb F c 2 t x) ≤ J2)
    (anz : ∀ t, t ∈ Ico alpha T → ∀ x,
      Ja (fun r => deriv (fun y =>
        ajm F c r y + abB F c r y) x) volume alpha t ∧
      deriv (oc F c t) x = -oc F c t x *
        ∫ r in alpha..t, deriv (fun y =>
          ajm F c r y + abB F c r y) x) :
    ∃ r s h : C(Icc tau T, X), ∃ v g : C(Icc tau T, XR),
      (∀ (t : Icc tau T), (t : ℝ) < T → ∀ x : ℝ,
        r t (x : Qb c9) = e (c x t) ∧
        s t (x : Qb c9) =
          (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (afv F c t x) : W) ∧
        h t (x : Qb c9) =
          (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c x t) (adK F c t x) : W) ∧
        v t (x : Qb c9) = oc F c t x ∧
        g t (x : Qb c9) = deriv (oc F c t) x) ∧
      (∀ (t : Icc tau T) z, r t z ∈ range e) ∧
      (∀ (t : Icc tau T) z, m ≤ v t z) ∧
      (∀ (t : Icc tau T) (x : ℝ), Qm
        (fun y : ℝ => r t (y : Qb c9))
        (v t (x : Qb c9) • s t (x : Qb c9)) x) ∧
      (∀ (t : Icc tau T) (x : ℝ), Qm
        (fun y : ℝ => v t (y : Qb c9) • s t (y : Qb c9))
        (HAdd.hAdd (α := W) (β := W) (γ := W)
          (g t (x : Qb c9) • s t (x : Qb c9))
          (v t (x : Qb c9) ^ 2 • HAdd.hAdd (α := W) (β := W) (γ := W)
            (h t (x : Qb c9))
            (auE (F.connection t) e (ρ (r t (x : Qb c9)))
              (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r t (x : Qb c9))
                (s t (x : Qb c9)))
              (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r t (x : Qb c9))
                (s t (x : Qb c9)))))) x) ∧
      ∀ (t : Icc tau T) (x : ℝ), Qm
        (fun y : ℝ => v t (y : Qb c9)) (g t (x : Qb c9)) x := by
  classical
  let : Fact (0 < c9) := ⟨Real.two_pi_pos⟩
  let J := Ico tau T
  let C := Icc tau T
  let Ω : Set (ℝ × ℝ) := univ ×ˢ Ioo alpha T
  have hΩ : IsOpen Ω := isOpen_univ.prod isOpen_Ioo
  have htime (t : ℝ) (ht : t ∈ J) : t ∈ Ioo alpha T := ⟨hat.trans_le ht.1, ht.2⟩
  have hsub (s : ℝ) (hs : s ∈ Ioo alpha T) : Icc alpha s ⊆ Icc a b :=
    Icc_subset_Icc haa (hs.2.le.trans hTb)
  let Fs (s : ℝ) (hs : s ∈ Ioo alpha T) :=
    bkh F alpha s (hsub s hs) hs.1
  have hcs (s : ℝ) (hs : s ∈ Ioo alpha T) : aeE (Fs s hs) c :=
    bLl (hsmooth s hs) alpha s Subset.rfl hs.1
  have j8 (t : ℝ) (ht : t ∈ Ioo alpha T) : ∃ s, s ∈ Ioo alpha T ∧ t < s := by
    refine ⟨(t + T) / 2, ⟨?_, ?_⟩, ?_⟩ <;> linarith [ht.1, ht.2]
  have cZt (s : ℝ) (hs : s ∈ Ioo alpha T) (i : ℕ) (t x : ℝ) :
      abb (Fs s hs) c i t x = abb F c i t x := by
    induction i generalizing x with
    | zero => rfl
    | succ i ih =>
      change arh F c t (fun y => abb (Fs s hs) c i t y) x =
        arh F c t (fun y => abb F c i t y) x
      rw [show (fun y => abb (Fs s hs) c i t y) =
        (fun y => abb F c i t y) from funext ih]
  let A : ℝ × ℝ → W := fun z => e (c z.1 z.2)
  let H : ℝ × ℝ → W := fun z =>
    mfderiv (𝓡 n) 𝓘(ℝ, W) e (c z.1 z.2) (adK F c z.2 z.1)
  let vv : ℝ × ℝ → ℝ := fun z => oc F c z.2 z.1
  let gg : ℝ × ℝ → ℝ := fun z => deriv (oc F c z.2) z.1
  let N : ℝ × ℝ → ℝ := fun z => ajm F c z.2 z.1 +
    abB F c z.2 z.1
  have hA : Qd ℝ ∞ A Ω := by
    intro z hz
    obtain ⟨s, hs, hts⟩ := j8 z.2 hz.2
    exact (((he.comp_contMDiffOn (hcs s hs).aoa).contDiffOn).contDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz.2.1, hts⟩)).contDiffWithinAt
  have hpush : Ql ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, W) ∞
      (fun p : Qr (𝓡 n) M => (mfderiv (𝓡 n) 𝓘(ℝ, W) e p.1 p.2 : W)) :=
    (contMDiff_snd_tangentBundle_modelSpace (n := ∞) W 𝓘(ℝ, W)).comp
      (he.contMDiff_tangentMap (by simp))
  have hH : Qd ℝ ∞ H Ω := by
    intro z hz
    obtain ⟨s, hs, hts⟩ := j8 z.2 hz.2
    exact ((hpush.comp_contMDiffOn (bsO
      (Fs s hs) c (hcs s hs) 0)).contDiffOn.contDiffAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz.2.1, hts⟩)).contDiffWithinAt
  have hv : Qd ℝ ∞ vv Ω := by
    intro z hz
    obtain ⟨s, hs, hts⟩ := j8 z.2 hz.2
    exact ((bqj (Fs s hs) c (hcs s hs)).contDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz.2.1, hts⟩)).contDiffWithinAt
  have hN : Qd ℝ ∞ N Ω := by
    intro z hz
    obtain ⟨s, hs, hts⟩ := j8 z.2 hz.2
    exact ((czi (Fs s hs) c (hcs s hs)).contDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz.2.1, hts⟩)).contDiffWithinAt
  have kYN (t : ℝ) (ht : t ∈ Ioo alpha T) (x : ℝ) :
      Qm (oc F c t) (M08.aue vv (x, t)) x :=
    M08.bkj vv (p := (x, t))
      ((hv.contDiffAt (hΩ.mem_nhds ⟨mem_univ _, ht⟩)).differentiableAt (by simp))
  have hg : Qd ℝ ∞ gg Ω :=
    (M08.b48 hΩ vv hv).congr
      (fun z hz => (kYN z.2 hz.2 z.1).deriv)
  let P : ℝ × ℝ → W := fun z => deriv (fun y => A (y, z.2)) z.1
  have hP : Qd ℝ ∞ P Ω :=
    (M08.b48 hΩ A hA).congr (fun z hz =>
      (M08.bkj A (p := z)
        ((hA.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp))).deriv)
  let I : ℝ × ℝ → ℝ := fun z => -gg z / vv z
  have alA (t : ℝ) (ht : t ∈ Ioo alpha T) (x : ℝ) : 0 < vv (x, t) :=
    hm.trans_le (oM t (Ioo_subset_Ico_self ht) x).1
  have hI : Qd ℝ ∞ I Ω := hg.neg.div hv (fun z hz => (alA z.2 hz.2 z.1).ne')
  have fIg (t : ℝ) (ht : t ∈ Ioo alpha T) (x : ℝ) :
      I (x, t) = ∫ u in alpha..t, deriv (fun y => N (y, u)) x := by
    have hf := (anz t (Ioo_subset_Ico_self ht) x).2
    dsimp only [I, gg, vv, N]
    rw [hf]
    have hv0 : oc F c t x ≠ 0 := (alA t ht x).ne'
    field_simp [hv0]
  let Q : ℝ × ℝ → W × W × ℝ × ℝ := fun z => (A z, H z, vv z, I z)
  have hQ : Qd ℝ ∞ Q Ω := hA.prodMk (hH.prodMk (hv.prodMk hI))
  have cZn {E : Type v} [Qk E] [Qq ℝ E]
      {f : ℝ → E} (hf : Function.Periodic f c9) :
      Function.Periodic (deriv f) c9 := by
    intro x
    rw [← deriv_comp_add_const]
    exact congrArg (fun g : ℝ → E => deriv g x) (funext hf)
  have hper (t : ℝ) (ht : t ∈ J) :
      Function.Periodic (fun x => Q (x, t)) c9 := by
    obtain ⟨s, hs, hts⟩ := j8 t (htime t ht)
    have htc : t ∈ Icc alpha s := ⟨(htime t ht).1.le, hts.le⟩
    have hh := (hWk (Fs s hs) c hs.1 (hcs s hs) he).1
    have hvs := czl (Fs s hs) c (hcs s hs) htc
    have hgs : Function.Periodic (deriv (oc F c t)) c9 := by
      intro x
      rw [← deriv_comp_add_const]
      exact congrArg (fun f : ℝ → ℝ => deriv f x) (funext hvs)
    intro x
    apply Prod.ext
    · exact congrArg e ((hcs s hs).periodic t htc x)
    · apply Prod.ext
      · exact hh t htc x
      · exact Prod.ext (hvs x) (congrArg₂ (fun y z : ℝ => -y / z) (hgs x) (hvs x))
  have descend {E : Type v} [Qk E] (f : ℝ × ℝ → E)
      (hf : Qh f (univ ×ˢ J))
      (hper : ∀ t ∈ J, Function.Periodic (fun x => f (x, t)) c9) :
      ∃ q : ℝ → C(Qb c9, E), Qh q J ∧
        ∀ t ∈ J, ∀ x : ℝ, q t (x : Qb c9) = f (x, t) := by
    let q : ℝ → C(Qb c9, E) := fun t => if ht : t ∈ J then
      ⟨(hper t ht).lift,
        (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples c9)).continuous_iff.mpr
          (hf.comp_continuous (continuous_id.prodMk continuous_const)
            (fun _ => ⟨mem_univ _, ht⟩))⟩ else 0
    have hq (t : ℝ) (ht : t ∈ J) (x : ℝ) : q t (x : Qb c9) = f (x, t) := by
      simp only [q, dif_pos ht, ContinuousMap.coe_mk, Function.Periodic.lift_coe]
    refine ⟨q, continuousOn_iff_continuous_domRestrict.mpr ?_, hq⟩
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hquot : IsOpenQuotientMap
        (fun p : J × ℝ => (p.1, (p.2 : Qb c9))) :=
      IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    apply hquot.continuous_comp_iff.mp
    exact (hf.comp_continuous
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
      (fun p => ⟨mem_univ _, p.1.2⟩)).congr (fun p => (hq p.1 p.1.2 p.2).symm)
  have hJΩ : univ ×ˢ J ⊆ Ω := fun z hz => ⟨mem_univ _, htime z.2 hz.2⟩
  obtain ⟨q, hq, bvm⟩ := descend Q (hQ.continuousOn.mono hJΩ) hper
  obtain ⟨p, hp, hYy⟩ := descend P (hP.continuousOn.mono hJΩ) (fun t ht => by
    have hAp : Function.Periodic (fun x => A (x, t)) c9 :=
      fun x => congrArg Prod.fst (hper t ht x)
    exact cZn hAp)
  obtain ⟨E1, E2, _E3, ⟨hE1, hE2, _hE3⟩, hE⟩ :=
    epv F hcompact he
  let k := Real.sqrt R
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have b5e (t : ℝ) (ht : t ∈ Ioo alpha T) (x : ℝ) : ah2 F c t x ≤ k :=
    Real.sqrt_le_sqrt (kq t ht x)
  let CR := E1 * k
  let CH := E2 * k ^ 2 + E1 * (J2 + 2 * k ^ 3 + (K + 4 * K) * k + 4 * K + 2 * k * J1)
  let CV := (K + R) * V
  let CI := V * (K + 2 * K * k + 2 * k * J1)
  let CQ := CR + CH + CV + CI
  have hCR : 0 ≤ CR := mul_nonneg hE1 hk
  have hCH : 0 ≤ CH := by dsimp only [CH]; positivity
  have hCV : 0 ≤ CV := mul_nonneg (add_nonneg hK hR) hV
  have hCI : 0 ≤ CI := by dsimp only [CI]; positivity
  have hCQ : 0 ≤ CQ := by dsimp only [CQ]; positivity
  have hqt (t : ℝ) (ht : t ∈ J) (x : ℝ) :
      Qx ℝ (fun u => Q (x, u)) t ∧ ‖deriv (fun u => Q (x, u)) t‖ ≤ CQ := by
    obtain ⟨s, hs, hts⟩ := j8 t (htime t ht)
    have hto : t ∈ Ioo alpha s := ⟨(htime t ht).1, hts⟩
    have htc := Ioo_subset_Icc_self hto
    have htf := hsub s hs htc
    have hBs := dlF af6 alpha s (hsub s hs) hs.1
    have hdR := (epw
      (b0q (hcs s hs)) he).2 t (by simpa only [interior_Icc] using hto) x
    obtain ⟨hdH, hbH⟩ := ogd (Fs s hs) c (hcs s hs) he
      hK hK hK hBs hto x hE1 hE2
      (fun Y => (hE t htf (c x t) Y 0 0).1)
      (fun Y Z => (hE t htf (c x t) Y Z 0).2.1)
    have hdV := czh (Fs s hs) c (hcs s hs) hto x
    let Nx : ℝ → ℝ := fun u => deriv (fun y => N (y, u)) x
    have hNx : Qh Nx (Ioo alpha T) := by
      apply ((M08.b48 hΩ N hN).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun u hu => ⟨mem_univ _, hu⟩)).congr
      · intro u hu
        exact (M08.bkj N (p := (x, u))
          ((hN.contDiffAt (hΩ.mem_nhds ⟨mem_univ _, hu⟩)).differentiableAt (by simp))).deriv
    have hdI := intervalIntegral.integral_hasDerivAt_right
      (anz t (Ioo_subset_Ico_self (htime t ht)) x).1
      (hNx.stronglyMeasurableAtFilter isOpen_Ioo t (htime t ht))
      (hNx.continuousAt (isOpen_Ioo.mem_nhds (htime t ht)))
    have kYO : Qm (fun u => I (x, u)) (Nx t) t :=
      hdI.congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds (htime t ht)] with u hu
        exact fIg u hu x)
    have hd := hdR.prodMk (hdH.prodMk (hdV.prodMk kYO))
    change HasDerivAt (fun u => Q (x, u)) _ t at hd
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    have hbR : ‖H (x, t)‖ ≤ CR :=
      ((hE t htf (c x t) (adK F c t x) 0 0).1).trans
        (mul_le_mul_of_nonneg_left (b5e t (htime t ht) x) hE1)
    have tG8 := hbH.trans (show
        E2 * ah2 (Fs s hs) c t x ^ 2 + E1 *
          ((F.metric t).cV (c x t) (abb (Fs s hs) c 2 t x) +
            2 * ah2 (Fs s hs) c t x ^ 3 +
            (K + 4 * K) * ah2 (Fs s hs) c t x + 4 * K +
            2 * ah2 (Fs s hs) c t x *
              (F.metric t).cV (c x t) (abb (Fs s hs) c 1 t x)) ≤ CH from by
      rw [cZt s hs, cZt s hs]
      have hkr : ah2 (Fs s hs) c t x ≤ k := b5e t (htime t ht) x
      have hur := (qO t ht x).1
      have hwr := (qO t ht x).2
      have hk0 : 0 ≤ ah2 (Fs s hs) c t x := bIe F c t x
      have hu0 : 0 ≤ (F.metric t).cV (c x t) (abb F c 1 t x) :=
        Real.sqrt_nonneg _
      dsimp only [CH]
      gcongr)
    have hunit := (bxQ (Fs s hs) c (hcs s hs) htc x).le
    have m5 : |ajm F c t x| ≤ K :=
      af6.e4 t htf (c x t) (afv F c t x)
        (afv F c t x) hunit hunit
    have hbV : |-(N (x, t)) * vv (x, t)| ≤ CV := by
      rw [abs_mul, abs_neg, abs_of_pos (alA t (htime t ht) x)]
      apply mul_le_mul _ (oM t (Ioo_subset_Ico_self (htime t ht)) x).2
        (aPJ F c t x) (add_nonneg hK hR)
      exact (abs_add_le _ _).trans (add_le_add m5
        (by rw [abs_of_nonneg (bOJ F c t x)]; exact kq t (htime t ht) x))
    have hbI : |Nx t| ≤ CI := by
      have hb := fcx (Fs s hs) c (hcs s hs) hBs hto x
      rw [cZt s hs] at hb
      apply hb.trans
      have hvr : oc (Fs s hs) c t x ≤ V :=
        (oM t (Ioo_subset_Ico_self (htime t ht)) x).2
      have hkr : ah2 (Fs s hs) c t x ≤ k := b5e t (htime t ht) x
      have hur : ((Fs s hs).metric t).cV (c x t) (abb F c 1 t x) ≤ J1 :=
        (qO t ht x).1
      have hv0 : 0 ≤ oc (Fs s hs) c t x := aPJ F c t x
      have hk0 : 0 ≤ ah2 (Fs s hs) c t x := bIe F c t x
      have hu0 : 0 ≤ ((Fs s hs).metric t).cV (c x t) (abb F c 1 t x) :=
        Real.sqrt_nonneg _
      dsimp only [CI]
      gcongr
    simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs]
    exact ⟨hbR.trans (by dsimp only [CQ]; linarith),
      tG8.trans (by dsimp only [CQ]; linarith),
      hbV.trans (by dsimp only [CQ]; linarith), hbI.trans (by dsimp only [CQ]; linarith)⟩
  have tG9 : Jd ⟨CQ, hCQ⟩ q J := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht u hu
    apply (ContinuousMap.dist_le (mul_nonneg hCQ dist_nonneg)).mpr
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [bvm t ht, bvm u hu]
    exact ((convex_Ico tau T).lipschitzOnWith_of_nnnorm_deriv_le (C := ⟨CQ, hCQ⟩)
      (fun w hw => (hqt w hw x).1) (fun w hw => (hqt w hw x).2)).dist_le_mul t ht u hu
  have eLv : ∃ qT, Tendsto q (𝓝[<] T) (𝓝 qT) :=
    cauchy_map_iff_exists_tendsto.mp (((cauchy_nhds (a := T)).mono
      (show 𝓝[<] T ≤ 𝓝 T from inf_le_left)).map_of_le
      tG9.uniformContinuousOn (le_principal_iff.mpr (Ico_mem_nhdsLT htT)))
  have close {E : Type v} [Qk E] [CompleteSpace E]
      (f : ℝ → C(Qb c9, E)) (hf : Qh f J)
      (hl : ∃ fT, Tendsto f (𝓝[<] T) (𝓝 fT)) :
      ∃ dzl : C(C, C(Qb c9, E)),
        (∀ t (ht : t ∈ J), dzl ⟨t, Ico_subset_Icc_self ht⟩ = f t) ∧
        Tendsto f (𝓝[<] T) (𝓝 (dzl ⟨T, htT.le, le_rfl⟩)) := by
    obtain ⟨fT, hlim⟩ := hl
    have hc : Qh (extendFrom J f) C := by
      apply continuousOn_extendFrom (by rw [closure_Ico htT.ne])
      intro t ht
      rcases ht.2.eq_or_lt with h | h
      · subst t
        exact ⟨fT, by simpa only [J, nhdsWithin_Ico_eq_nhdsLT htT] using hlim⟩
      · exact ⟨f t, hf t ⟨ht.1, h⟩⟩
    refine ⟨⟨fun t => extendFrom J f t, hc.domRestrict⟩,
      fun t ht => extendFrom_extends hf t ht, ?_⟩
    have heq : extendFrom J f T = fT := extendFrom_eq
      (by rw [closure_Ico htT.ne]; exact ⟨htT.le, le_rfl⟩)
      (by simpa only [J, nhdsWithin_Ico_eq_nhdsLT htT] using hlim)
    simpa only [ContinuousMap.coe_mk, heq] using hlim
  obtain ⟨qbar, hYF, _hqlim⟩ := close q hq eLv
  let r : C(C, X) := (⟨fun z : C × Qb c9 => (qbar z.1 z.2).1,
    qbar.uncurry.continuous.fst⟩ : C(C × Qb c9, W)).curry
  let h : C(C, X) := (⟨fun z : C × Qb c9 => (qbar z.1 z.2).2.1,
    qbar.uncurry.continuous.snd.fst⟩ : C(C × Qb c9, W)).curry
  let v : C(C, XR) := (⟨fun z : C × Qb c9 => (qbar z.1 z.2).2.2.1,
    qbar.uncurry.continuous.snd.snd.fst⟩ : C(C × Qb c9, ℝ)).curry
  let ip : C(C, XR) := (⟨fun z : C × Qb c9 => (qbar z.1 z.2).2.2.2,
    qbar.uncurry.continuous.snd.snd.snd⟩ : C(C × Qb c9, ℝ)).curry
  let g : C(C, XR) := (⟨fun z : C × Qb c9 => -v z.1 z.2 * ip z.1 z.2,
    v.uncurry.continuous.neg.mul ip.uncurry.continuous⟩ :
      C(C × Qb c9, ℝ)).curry
  have hrep (t : C) (ht : (t : ℝ) < T) (x : ℝ) :
      r t (x : Qb c9) = A (x, t) ∧
      h t (x : Qb c9) = H (x, t) ∧
      v t (x : Qb c9) = vv (x, t) ∧
      g t (x : Qb c9) = gg (x, t) := by
    have htJ : (t : ℝ) ∈ J := ⟨t.2.1, ht⟩
    have heq : qbar t (x : Qb c9) = Q (x, t) := by
      rw [hYF t htJ, bvm t htJ]
    change (qbar t (x : AddCircle c9)).1 = _ ∧
      (qbar t (x : Qb c9)).2.1 = _ ∧
      (qbar t (x : Qb c9)).2.2.1 = _ ∧
      -(qbar t (x : Qb c9)).2.2.1 *
        (qbar t (x : Qb c9)).2.2.2 = _
    rw [heq]
    refine ⟨rfl, rfl, rfl, ?_⟩
    change -vv (x, t) * (-gg (x, t) / vv (x, t)) = gg (x, t)
    field_simp [(alA t (htime t htJ) x).ne']
  let endTime : C := ⟨T, htT.le, le_rfl⟩
  let ti : ℝ → C := fun u => if hu : u ∈ J then ⟨u, Ico_subset_Icc_self hu⟩ else
    ⟨tau, le_rfl, htT.le⟩
  have hti (u : ℝ) : (ti u : ℝ) ∈ J := by
    dsimp only [ti]
    split_ifs with hu
    · exact hu
    · exact ⟨le_rfl, htT⟩
  have htieq : ∀ᶠ u in 𝓝[<] T, (ti u : ℝ) = u := by
    filter_upwards [Ico_mem_nhdsLT htT] with u hu
    simp only [ti, J, dif_pos hu]
  have fIh : Tendsto ti (𝓝[<] T) (𝓝 endTime) := by
    apply tendsto_subtype_rng.mpr
    exact (tendsto_id.mono_left inf_le_left).congr' (htieq.mono (fun _ hu => hu.symm))
  have hrange : ∀ (t : C) z, r t z ∈ range e := by
    intro t z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    by_cases ht : (t : ℝ) < T
    · rw [(hrep t ht x).1]
      exact mem_range_self _
    · have hte : t = endTime := Subtype.ext (le_antisymm t.2.2 (le_of_not_gt ht))
      subst t
      have hclosed : IsClosed (range e) := by
        simpa only [image_univ] using (hcompact.image he.continuous).isClosed
      exact hclosed.mem_of_tendsto
        (((continuous_eval_const (x : Qb c9)).tendsto (r endTime)).comp
          (r.continuous.tendsto endTime |>.comp fIh))
        (Eventually.of_forall (fun u => by
          change r (ti u) (x : AddCircle c9) ∈ range e
          rw [(hrep (ti u) (hti u).2 x).1]
          exact mem_range_self _))
  have cZk : ∀ (t : C) z, m ≤ v t z := by
    intro t z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    by_cases ht : (t : ℝ) < T
    · rw [(hrep t ht x).2.2.1]
      exact (oM t ⟨hat.le.trans t.2.1, ht⟩ x).1
    · have hte : t = endTime := Subtype.ext (le_antisymm t.2.2 (le_of_not_gt ht))
      subst t
      apply ge_of_tendsto
        (((continuous_eval_const (x : Qb c9)).tendsto (v endTime)).comp
          (v.continuous.tendsto endTime |>.comp fIh))
      exact Eventually.of_forall (fun u => by
        change m ≤ v (ti u) (x : AddCircle c9)
        rw [(hrep (ti u) (hti u).2 x).2.2.1]
        exact (oM (ti u) ⟨hat.le.trans (hti u).1, (hti u).2⟩ x).1)
  let S : ℝ × ℝ → W := fun z => mfderiv (𝓡 n) 𝓘(ℝ, W) e (c z.1 z.2)
    (afv F c z.2 z.1)
  let B0 : ℝ × ℝ → W := fun z => auE (F.connection z.2) e (c z.1 z.2)
    (afv F c z.2 z.1) (afv F c z.2 z.1)
  let Z0 : ℝ × ℝ → W := fun z => gg z • S z + vv z ^ 2 • (H z + B0 z)
  have fO (t : ℝ) (ht : t ∈ J) (x : ℝ) :
      Qm (fun y => A (y, t)) (P (x, t)) x :=
    (((hA.comp_contDiff (contDiff_id.prodMk contDiff_const)
      (fun _ => ⟨mem_univ _, htime t ht⟩)).differentiable (by simp)) x).hasDerivAt
  have nQ (t : ℝ) (ht : t ∈ J) (x : ℝ) :
      P (x, t) = vv (x, t) • S (x, t) ∧
      Qm (fun y => P (y, t)) (Z0 (x, t)) x := by
    obtain ⟨s, hs, hts⟩ := j8 t (htime t ht)
    have htc : t ∈ Icc alpha s := ⟨(htime t ht).1.le, hts.le⟩
    have hc2 := b0q (hcs s hs)
    let v0 := oc F c t x
    let S0 := afv F c t x
    have hv0 : v0 ≠ 0 := (alA t (htime t ht) x).ne'
    have abx : jV (fun y => c y t) x = v0 • S0 := by
      dsimp only [S0, afv]
      rw [smul_smul, mul_inv_cancel₀ hv0, one_smul]
    have hd := (b9I hc2 he).2.1 t htc x
    rw [abx, map_smul] at hd
    have anH : P (x, t) = vv (x, t) • S (x, t) := hd.deriv
    refine ⟨anH, ?_⟩
    have jg : auE (F.connection t) e (c x t) (v0 • S0) (v0 • S0) =
        v0 ^ 2 • auE (F.connection t) e (c x t) S0 S0 := by
      ext i
      have hei : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun p => e p i) :=
        (EuclideanSpace.proj i).contDiff.contMDiff.comp he
      obtain ⟨L, hL⟩ := (M04.cG3 (F.connection t) hei).1 (c x t)
      have h0 (Y Q : Qo (𝓡 n) (c x t)) :
          Function.update ![S0, Q] 0 Y = ![Y, Q] := by
        ext j
        fin_cases j <;> simp [Function.update]
      have h1 (Y : Qo (𝓡 n) (c x t)) :
          Function.update ![S0, S0] 1 Y = ![S0, Y] := by
        ext j
        fin_cases j <;> simp [Function.update]
      have hfst : (F.connection t).k8 (fun p => e p i) (c x t) (v0 • S0) (v0 • S0) =
          v0 * (F.connection t).k8 (fun p => e p i) (c x t) S0 (v0 • S0) := by
        simpa only [h0, ← hL, smul_eq_mul] using! L.map_update_smul ![S0, v0 • S0] 0 v0 S0
      have hsnd : (F.connection t).k8 (fun p => e p i) (c x t) S0 (v0 • S0) =
          v0 * (F.connection t).k8 (fun p => e p i) (c x t) S0 S0 := by
        simpa only [h1, ← hL, smul_eq_mul] using! L.map_update_smul ![S0, S0] 1 v0 S0
      change (F.connection t).k8 (fun p => e p i) (c x t) (v0 • S0) (v0 • S0) =
        v0 ^ 2 * (F.connection t).k8 (fun p => e p i) (c x t) S0 S0
      rw [hfst, hsnd]
      ring
    have hacc := fHL F he c
      (hc2.wA_regular t htc) (hc2.immersed t htc) x
    rw [abx, jg, hd.deriv] at hacc
    have hZ : deriv (fun y => P (y, t)) x = Z0 (x, t) := by
      ext i
      have hi := congrArg (fun z : W => z i) hacc
      simp only [Z0, S, H, B0, vv, gg, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul] at hi ⊢
      change _ = deriv (oc F c t) x * _ + v0 ^ 2 * (_ + _)
      change (H (x, t)).ofLp i = (v0 ^ 2)⁻¹ *
        ((deriv (fun y => P (y, t)) x).ofLp i - v0 ^ 2 * (B0 (x, t)).ofLp i) -
        (deriv (oc F c t) x / v0 ^ 3) * (v0 * (S (x, t)).ofLp i) at hi
      field_simp [hv0] at hi
      nlinarith only [hi]
    exact (((hP.comp_contDiff (contDiff_id.prodMk contDiff_const)
      (fun _ => ⟨mem_univ _, htime t ht⟩)).differentiable (by simp) x).hasDerivAt).congr_deriv hZ
  let L := G * E1 + V ^ 2 * (E1 * k + E2)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have tHa (t : ℝ) (ht : t ∈ J) :
      LipschitzWith ⟨L, hL⟩ (fun x : ℝ => p t (x : Qb c9)) := by
    have heq : (fun x : ℝ => p t (x : Qb c9)) = (fun x => P (x, t)) :=
      funext (hYy t ht)
    rw [heq]
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (nQ t ht x).2.differentiableAt)
    intro x
    change ‖deriv (fun y => P (y, t)) x‖ ≤ L
    rw [(nQ t ht x).2.deriv]
    obtain ⟨s, hs, hts⟩ := j8 t (htime t ht)
    have htc : t ∈ Icc alpha s := ⟨(htime t ht).1.le, hts.le⟩
    have htf := hsub s hs htc
    have hunit : (F.metric t).cV (c x t) (afv F c t x) = 1 :=
      bxQ (Fs s hs) c (hcs s hs) htc x
    have hSn : ‖S (x, t)‖ ≤ E1 := by
      simpa only [hunit, mul_one] using
        (hE t htf (c x t) (afv F c t x) 0 0).1
    have hHn : ‖H (x, t)‖ ≤ E1 * k :=
      ((hE t htf (c x t) (adK F c t x) 0 0).1).trans
        (mul_le_mul_of_nonneg_left (b5e t (htime t ht) x) hE1)
    have hBn : ‖B0 (x, t)‖ ≤ E2 := by
      simpa only [hunit, mul_one] using
        (hE t htf (c x t) (afv F c t x)
          (afv F c t x) 0).2.1
    calc
      ‖Z0 (x, t)‖ ≤ |gg (x, t)| * ‖S (x, t)‖ +
          vv (x, t) ^ 2 * (‖H (x, t)‖ + ‖B0 (x, t)‖) := by
        exact (norm_add_le _ _).trans (add_le_add (by rw [norm_smul, Real.norm_eq_abs])
          ((norm_smul _ _).le.trans (by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _))))
      _ ≤ L := add_le_add
        (mul_le_mul (awQ t (Ioo_subset_Ico_self (htime t ht)) x) hSn (norm_nonneg _) hG)
        (mul_le_mul (pow_le_pow_left₀ (aPJ F c t x)
          (oM t (Ioo_subset_Ico_self (htime t ht)) x).2 2)
          (add_le_add hHn hBn) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg V))
  obtain ⟨pT, tHb, hpT⟩ := og0
    (l := 𝓝[<] T) (fun u => r (ti u)) (fun u => p (ti u)) (r endTime)
    (fun u x => by
      have hd := fO (ti u) (hti u) x
      rw [← hYy (ti u) (hti u) x] at hd
      exact hd.congr_of_eventuallyEq
        (Eventually.of_forall (fun y => (hrep (ti u) (hti u).2 y).1)))
    (fun u => tHa (ti u) (hti u)) (r.continuous.tendsto endTime |>.comp fIh)
  have dlV : Tendsto p (𝓝[<] T) (𝓝 pT) := tHb.congr' (htieq.mono (fun u hu => by rw [hu]))
  obtain ⟨pbar, hpbar, tHc⟩ := close p hp ⟨pT, dlV⟩
  have tHd : pbar endTime = pT := tendsto_nhds_unique tHc dlV
  let s : C(C, X) := (⟨fun z : C × Qb c9 => (v z.1 z.2)⁻¹ • pbar z.1 z.2,
    (v.uncurry.continuous.inv₀ (fun z => (hm.trans_le (cZk z.1 z.2)).ne')).smul
      pbar.uncurry.continuous⟩ : C(C × Qb c9, W)).curry
  have hps (t : C) (z : Qb c9) : pbar t z = v t z • s t z := by
    change pbar t z = v t z • ((v t z)⁻¹ • pbar t z)
    rw [smul_smul, mul_inv_cancel₀ (hm.trans_le (cZk t z)).ne', one_smul]
  have fcR (t : C) (ht : (t : ℝ) < T) (x : ℝ) :
      s t (x : Qb c9) = S (x, t) := by
    have htJ : (t : ℝ) ∈ J := ⟨t.2.1, ht⟩
    change (v t (x : AddCircle c9))⁻¹ • pbar t (x : AddCircle c9) = _
    rw [(hrep t ht x).2.2.1, hpbar t htJ, hYy t htJ, (nQ t htJ x).1]
    rw [smul_smul, inv_mul_cancel₀ (alA t (htime t htJ) x).ne', one_smul]
  have hdr (t : C) (x : ℝ) : Qm (fun y : ℝ => r t (y : Qb c9))
      (pbar t (x : Qb c9)) x := by
    by_cases ht : (t : ℝ) < T
    · have htJ : (t : ℝ) ∈ J := ⟨t.2.1, ht⟩
      rw [hpbar t htJ, hYy t htJ]
      exact (fO t htJ x).congr_of_eventuallyEq
        (Eventually.of_forall (fun y => (hrep t ht y).1))
    · have hte : t = endTime := Subtype.ext (le_antisymm t.2.2 (le_of_not_gt ht))
      subst t
      rw [tHd]
      exact hpT x
  let B : (ℝ × W) × (W × W) → W := fun z =>
    auE (F.connection z.1.1) e (ρ z.1.2)
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2.1)
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2.2)
  have hBC : Qh B ((Icc a b ×ˢ U) ×ˢ univ) :=
    (epD F he hU hρ).continuousOn
  let input : C × Qb c9 → (ℝ × W) × (W × W) :=
    fun z => (((z.1 : ℝ), r z.1 z.2), (s z.1 z.2, s z.1 z.2))
  have anc : Qj input :=
    ((continuous_subtype_val.comp continuous_fst).prodMk r.uncurry.continuous).prodMk
      (s.uncurry.continuous.prodMk s.uncurry.continuous)
  have tHe (z : C × Qb c9) : input z ∈ ((Icc a b ×ˢ U) ×ˢ univ) :=
    ⟨⟨⟨haa.trans (hat.le.trans z.1.2.1), z.1.2.2.trans hTb⟩,
      heU (hrange z.1 z.2)⟩, mem_univ _⟩
  let Z : C(C, X) := (⟨fun z : C × Qb c9 =>
    g z.1 z.2 • s z.1 z.2 + v z.1 z.2 ^ 2 • (h z.1 z.2 + B (input z)),
    (g.uncurry.continuous.smul s.uncurry.continuous).add
      ((v.uncurry.continuous.pow 2).smul (h.uncurry.continuous.add
        (hBC.comp_continuous (f := input) anc tHe)))⟩ :
      C(C × Qb c9, W)).curry
  have hleft := (boq he hU heU hρ hρe).2.2
  have tHf (t : C) (ht : (t : ℝ) < T) (x : ℝ) :
      Z t (x : Qb c9) = Z0 (x, t) := by
    change g t (x : AddCircle c9) • s t (x : AddCircle c9) +
      v t (x : Qb c9) ^ 2 • (h t (x : Qb c9) +
        B (((t : ℝ), r t (x : Qb c9)),
          (s t (x : Qb c9), s t (x : Qb c9)))) = _
    rw [(hrep t ht x).2.2.2, (hrep t ht x).2.2.1, (hrep t ht x).2.1,
      (hrep t ht x).1, fcR t ht x]
    dsimp only [B, S, A, Z0, B0]
    rw [hleft, hρe]
  have hdP (t : C) (ht : (t : ℝ) < T) (x : ℝ) :
      Qm (fun y : ℝ => pbar t (y : Qb c9))
        (Z t (x : Qb c9)) x := by
    rw [tHf t ht x]
    exact ((nQ t ⟨t.2.1, ht⟩ x).2).congr_of_eventuallyEq
      (Eventually.of_forall (fun y => by
        change pbar t (y : AddCircle c9) = P (y, t)
        rw [hpbar t ⟨t.2.1, ht⟩, hYy t ⟨t.2.1, ht⟩]))
  have hdv (t : C) (ht : (t : ℝ) < T) (x : ℝ) :
      Qm (fun y : ℝ => v t (y : Qb c9))
        (g t (x : Qb c9)) x := by
    rw [(hrep t ht x).2.2.2]
    exact ((kYN t (htime t ⟨t.2.1, ht⟩) x).congr_deriv
      (kYN t (htime t ⟨t.2.1, ht⟩) x).deriv.symm).congr_of_eventuallyEq
        (Eventually.of_forall (fun y => (hrep t ht y).2.2.1))
  have tHg (x : ℝ) : Qm
      (fun y : ℝ => pbar endTime (y : Qb c9))
      (Z endTime (x : Qb c9)) x :=
    hasDerivAt_of_tendstoUniformly
      ((ContinuousMap.tendsto_iff_tendstoUniformly.mp
        (Z.continuous.tendsto endTime |>.comp fIh)).comp
          (fun y : ℝ => (y : Qb c9)))
      (Eventually.of_forall (fun u y => hdP (ti u) (hti u).2 y))
      (fun y => (continuous_eval_const (y : Qb c9)).tendsto (pbar endTime)
        |>.comp (pbar.continuous.tendsto endTime |>.comp fIh)) x
  have tHh (x : ℝ) : Qm
      (fun y : ℝ => v endTime (y : Qb c9))
      (g endTime (x : Qb c9)) x :=
    hasDerivAt_of_tendstoUniformly
      ((ContinuousMap.tendsto_iff_tendstoUniformly.mp
        (g.continuous.tendsto endTime |>.comp fIh)).comp
          (fun y : ℝ => (y : Qb c9)))
      (Eventually.of_forall (fun u y => hdv (ti u) (hti u).2 y))
      (fun y => (continuous_eval_const (y : Qb c9)).tendsto (v endTime)
        |>.comp (v.continuous.tendsto endTime |>.comp fIh)) x
  refine ⟨r, s, h, v, g, ?_, hrange, cZk, ?_, ?_, ?_⟩
  · intro t ht x
    exact ⟨(hrep t ht x).1, fcR t ht x, (hrep t ht x).2⟩
  · intro t x
    exact (hdr t x).congr_deriv (hps t _)
  · intro t x
    have hd : Qm (fun y : ℝ => pbar t (y : Qb c9))
        (Z t (x : Qb c9)) x := by
      by_cases ht : (t : ℝ) < T
      · exact hdP t ht x
      · have hte : t = endTime := Subtype.ext (le_antisymm t.2.2 (le_of_not_gt ht))
        subst t
        exact tHg x
    exact hd.congr_of_eventuallyEq (Eventually.of_forall (fun y => (hps t _).symm))
  · intro t x
    by_cases ht : (t : ℝ) < T
    · exact hdv t ht x
    · have hte : t = endTime := Subtype.ext (le_antisymm t.2.2 (le_of_not_gt ht))
      subst t
      exact tHh x
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
variable {M : Type} [Qc M]
  [Qf (Qa ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  [Qv M] [Jb M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qs M]
theorem aBl.yG0
    {b κ Q : ℝ} {F : bY 3 M (Iic b)} {G : bY 3 M (Iic 0)}
    (hF : ∀ t ≤ b, ∀ p : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Ioc (t - r ^ 2) t, ∀ x ∈ (F.metric t).ball p r,
        |(F.connection s).iQ x| ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ 3) ≤ m7 (F.metric t)
        ((F.metric t).ball p r))
    (hQ : 0 < Q)
    (atI : ∀ s : ℝ, aI5 (F.metric (b + s / Q))
      (G.metric s) (Diffeomorph.refl (𝓡 3) M ∞) Q) :
    aBl G κ := by
  intro r₀ _ t ht p r hr _ kq
  have hq : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hr' : 0 < r / Real.sqrt Q := div_pos hr hq
  have ht' : b + t / Q ≤ b :=
    add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg ht hQ.le)
  have hrad : (r / Real.sqrt Q) ^ 2 = r ^ 2 / Q := by
    rw [div_pow, Real.sq_sqrt hQ.le]
  have hball : (F.metric (b + t / Q)).ball p (r / Real.sqrt Q) =
      (G.metric t).ball p r := by
    have h := (atI t).ceW p (r / Real.sqrt Q)
    simpa only [Diffeomorph.coe_refl, id_eq, image_id', mul_div_cancel₀ r hq.ne'] using h
  have hnorm (s : ℝ) (x : M) :
      (G.connection s).iQ x =
        (F.connection (b + s / Q)).iQ x / Q := by
    simpa only [Diffeomorph.coe_refl, id_eq] using
      (atI s).bEU (F.connection (b + s / Q)) (G.connection s) x
  have bl8 : ∀ s ∈ Ioc (b + t / Q - (r / Real.sqrt Q) ^ 2) (b + t / Q),
      ∀ x ∈ (F.metric (b + t / Q)).ball p (r / Real.sqrt Q),
        |(F.connection s).iQ x| ≤ (r / Real.sqrt Q)⁻¹ ^ 2 := by
    intro s hs x hx
    have htime : Q * (s - b) ∈ Ioc (t - r ^ 2) t := by
      rw [hrad] at hs
      constructor
      · have h := mul_lt_mul_of_pos_left hs.1 hQ
        field_simp at h
        nlinarith
      · have h := mul_le_mul_of_nonneg_left hs.2 hQ.le
        field_simp at h
        nlinarith
    have h := kq (Q * (s - b)) htime x (hball ▸ hx)
    have aI4 : b + Q * (s - b) / Q = s := by field_simp; ring
    rw [hnorm, aI4, abs_div, abs_of_pos hQ] at h
    have hbound := (div_le_iff₀ hQ).mp h
    have aao : r⁻¹ ^ 2 * Q = (r / Real.sqrt Q)⁻¹ ^ 2 := by
      rw [inv_div, div_pow, Real.sq_sqrt hQ.le]
      simp only [div_eq_mul_inv, inv_pow]
      ring
    exact aao ▸ hbound
  have hvol := hF (b + t / Q) ht' p (r / Real.sqrt Q) hr' bl8
  have abK := ((atI t).mb5 hQ p
    (r / Real.sqrt Q) κ).mpr hvol
  simpa only [Diffeomorph.coe_refl, id_eq, mul_div_cancel₀ r hq.ne'] using abK
namespace bY
variable {b κ : ℝ} (F : bY 3 M (Iic b))
theorem yG1
    (P : auG)
    (hc : ∀ t ≤ b, mC (F.metric t))
    (hop : ∀ t ≤ b, ∀ x, (F.connection t).aaO x)
    (hnc : ∀ t ≤ b, ∀ p : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Ioc (t - r ^ 2) t, ∀ x ∈ (F.metric t).ball p r,
        |(F.connection s).iQ x| ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ 3) ≤ m7 (F.metric t)
        ((F.metric t).ball p r))
    (q : M) (r : ℝ) {Q : ℝ} (hQ : 0 < Q)
    (hscalar : (F.connection b).aF q = Q)
    (adh : ∀ t ≤ b, ∀ x ∈ (F.metric b).ball q r,
      |(F.connection t).iQ x| ≤ 4 * Q) :
    ∃ G : bY 3 M (Iic 0),
      (∀ s : ℝ, aI5 (F.metric (b + s / Q))
        (G.metric s) (Diffeomorph.refl (𝓡 3) M ∞) Q) ∧
      (∀ s ≤ 0, mC (G.metric s)) ∧
      (∀ s ≤ 0, ∀ x, (G.connection s).aaO x) ∧
      aBl G κ ∧
      (G.connection 0).aF q = 1 ∧
      ∀ s ≤ 0, ∀ x ∈ (G.metric 0).ball q (r * Real.sqrt Q),
        |(G.connection s).iQ x| ≤ 4 := by
  let I : mO :=
    ⟨Iic b, ordConnected_Iic, ⟨b - 1, by simp, b, by simp, by linarith⟩⟩
  obtain ⟨R⟩ := P.ev3 M I F Q hQ b
  let G : bY 3 M (Iic 0) :=
    Poincare.Geometry.bY.ad8.asr R.flow
      (by
        intro s hs
        rw [a4i]
        change b + s / Q ≤ b
        exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs hQ.le))
      ordConnected_Iic bDx.nontrivial
  have atI (s : ℝ) : aI5 (F.metric (b + s / Q))
      (G.metric s) (Diffeomorph.refl (𝓡 3) M ∞) Q := R.ctA s
  have htime (s : ℝ) (hs : s ≤ 0) : b + s / Q ≤ b :=
    add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs hQ.le)
  have hnorm (s : ℝ) (x : M) : (G.connection s).iQ x =
      (F.connection (b + s / Q)).iQ x / Q := by
    simpa only [Diffeomorph.coe_refl, id_eq] using
      (atI s).bEU (F.connection (b + s / Q)) (G.connection s) x
  have hball : (F.metric b).ball q r = (G.metric 0).ball q (r * Real.sqrt Q) := by
    simpa only [zero_div, add_zero, Diffeomorph.coe_refl, id_eq, image_id', mul_comm] using
      (atI 0).ceW q r
  refine ⟨G, atI, ?_, ?_, aBl.yG0 hnc hQ atI, ?_, ?_⟩
  · intro s hs
    exact (atI s).fbh.mpr (hc _ (htime s hs))
  · intro s hs x
    simpa only [Diffeomorph.coe_refl, id_eq] using
      ((atI s).jkP (F.connection (b + s / Q))
        (G.connection s) x).mpr (hop _ (htime s hs) x)
  · have h := (atI 0).scalar_eq (F.connection (b + 0 / Q)) (G.connection 0) q
    change (G.connection 0).aF q =
      (F.connection (b + 0 / Q)).aF q / Q at h
    rw [zero_div, add_zero, hscalar, div_self hQ.ne'] at h
    exact h
  · intro s hs x hx
    rw [hnorm, abs_div, abs_of_pos hQ]
    exact (div_le_iff₀ hQ).mpr (adh _ (htime s hs) x (hball.symm ▸ hx))
theorem yG2
    (P : auG)
    (hc : ∀ t ≤ b, mC (F.metric t))
    (hop : ∀ t ≤ b, ∀ x, (F.connection t).aaO x)
    (hmono : ∀ s ≤ b, ∀ x,
      (F.connection s).aF x ≤ (F.connection b).aF x)
    (hnc : ∀ t ≤ b, ∀ p : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Ioc (t - r ^ 2) t, ∀ x ∈ (F.metric t).ball p r,
        |(F.connection s).iQ x| ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ 3) ≤ m7 (F.metric t)
        ((F.metric t).ball p r))
    (p : M) (aFo : ¬ BddAbove (range (F.connection b).aF)) :
    ∃ (q : ℕ → M) (r : ℕ → ℝ) (G : ℕ → bY 3 M (Iic 0)),
      let Q := fun i => (F.connection b).aF (q i)
      (∀ i, 0 < Q i ∧ 0 < r i ∧
        (∀ s : ℝ, aI5 (F.metric (b + s / Q i))
          ((G i).metric s) (Diffeomorph.refl (𝓡 3) M ∞) (Q i)) ∧
        (∀ s ≤ 0, mC ((G i).metric s)) ∧
        (∀ s ≤ 0, ∀ x, ((G i).connection s).aaO x) ∧
        aBl (G i) κ ∧
        ((G i).connection 0).aF (q i) = 1 ∧
        (∀ s ≤ 0, ((G i).connection s).aF (q i) ≤ 1) ∧
        ∀ s ≤ 0, ∀ x ∈ ((G i).metric 0).ball (q i) (r i * Real.sqrt (Q i)),
          |((G i).connection s).iQ x| ≤ 4) ∧
      Tendsto (fun i => ((F.metric b).edist p (q i)).toReal) atTop atTop ∧
      Tendsto Q atTop atTop ∧
      Tendsto (fun i => r i * Real.sqrt (Q i)) atTop atTop ∧
      Tendsto (fun i => ((F.metric b).edist p (q i)).toReal * Real.sqrt (Q i)) atTop atTop ∧
      Tendsto (fun i => r i / ((F.metric b).edist p (q i)).toReal) atTop (𝓝 0) := by
  classical
  obtain ⟨q, r, aeG, hdist, hQ, hR, abK, hratio⟩ :=
    F.yG3
      P (hc b le_rfl) hop hmono p aFo
  have hexists (i : ℕ) := F.yG1 P hc hop hnc
    (q i) (r i) (aeG i).1 rfl (aeG i).2.2.2
  choose G atI hcomplete yZ aUG aC5 hbound using hexists
  refine ⟨q, r, G, fun i => ⟨(aeG i).1, (aeG i).2.1, atI i,
    hcomplete i, yZ i, aUG i, aC5 i, ?_, hbound i⟩,
    hdist, hQ, hR, abK, hratio⟩
  intro s hs
  have hscalar := (atI i s).scalar_eq
    (F.connection (b + s / (F.connection b).aF (q i)))
    ((G i).connection s) (q i)
  simp only [Diffeomorph.coe_refl, id_eq] at hscalar
  rw [hscalar, div_le_one (aeG i).1]
  exact hmono _ (add_le_of_nonpos_right
    (div_nonpos_of_nonpos_of_nonneg hs (aeG i).1.le)) (q i)
end bY
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.bGs
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance yGQ (D : d5 3) : Qs D.carrier :=
  connectedSpace_iff_univ.mpr D.connected
variable (C : ℕ → d5.{0} 3)
  (F : ∀ k, bY 3 (C k).carrier (Iic 0)) (p : ∀ k, (C k).carrier)
theorem fpy
    (P : auG)
    (hop : ∀ k t, t ≤ 0 → ∀ x, ((F k).connection t).aaO x)
    (k : ℕ) (t : ℝ) (ht : t ≤ 0) (q : (C k).carrier) (r : ℝ) :
    ((F k).metric t).ball q r ⊆ ((F k).metric 0).ball q r := by
  apply (F k).ioW q r ht
  intro s hs x _ v
  exact (((F k).connection s).aH9
    (P.acO 3 (C k).carrier ((F k).metric s) ((F k).connection s))
    x (hop k s hs x) v).1
variable {δ a b : ℝ}
def cvu (k : ℕ) (ha : a < 0) (hb : 0 < b) (hbδ : b ≤ δ) :
    bY 3 (C k).carrier (Ioo a b) :=
  (F k).translate (-δ)
    (by rintro _ ⟨t, ht, rfl⟩; change t + -δ ≤ 0; linarith [ht.2])
    ordConnected_Ioo
    (by refine ⟨a / 2, ⟨?_, ?_⟩, b / 2, ⟨?_, ?_⟩, ?_⟩ <;> linarith)
noncomputable def beo (k : ℕ) (ha : a < 0) (hb : 0 < b) (hbδ : b ≤ δ) :
    anZ 3 a b (C k) where
  base := p k
  flow := cvu C F k ha hb hbδ
  e6 := (C k).cg9
    ((cvu C F k ha hb hbδ).metric 0)
  dDG := fun _ _ => (1, 0)
  eSJ := fun _ _ => rfl
  dpn := fun _ _ => rfl
theorem fpw (k : ℕ) (ha : a < 0) (hb : 0 < b) (hbδ : b ≤ δ) (r : ℝ) :
    (beo C F p k ha hb hbδ).azx r = ((F k).metric (-δ)).ball (p k) r := by
  simp only [anZ.azx, beo, cvu,
    bY.translate, d5.bXB, zero_add]
noncomputable def edO (ha : a < 0) (hb : 0 < b) (hbδ : b ≤ δ) :
    auw 3 a b where
  carrier := C
  flow := fun k => beo C F p k ha hb hbδ
noncomputable def c3v
    (P : auG)
    {κ : ℝ} (hκ : 0 < κ)
    (hc : ∀ k t, t ≤ 0 → mC ((F k).metric t))
    (hop : ∀ k t, t ≤ 0 → ∀ x, ((F k).connection t).aaO x)
    (hnc : ∀ k, aBl (F k) κ)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hbound : ∀ k t, t ≤ 0 → ∀ x ∈ ((F k).metric 0).ball (p k) (L k),
      |((F k).connection t).iQ x| ≤ 4)
    (ha : a < 0) (hb : 0 < b) (hbδ : b ≤ δ) :
    axa 3 a b where
  aTF := ⟨ha, hb⟩
  sequence := edO C F p ha hb hbδ
  dTu := fun _ => rfl
  dpo := by
    intro A _
    refine Eventually.of_forall fun k => ?_
    change IsCompact (closure ((beo C F p k ha hb hbδ).azx A))
    rw [fpw C F p k ha hb hbδ]
    exact ((F k).metric (-δ)).aLd
      (hc k (-δ) (by linarith)) (p k) A
  evx := by
    intro A hA I _ _ _ hI
    refine ⟨4, by norm_num, ?_⟩
    filter_upwards [hL.eventually_ge_atTop A] with k hk
    refine ⟨aNa.refl (beo C F p k ha hb hbδ)
      (I ×ˢ (beo C F p k ha hb hbδ).azx A), fun _ _ => rfl,
      by norm_num, ?_⟩
    intro t ht x hx
    change x ∈ (beo C F p k ha hb hbδ).azx A at hx
    rw [fpw C F p k ha hb hbδ] at hx
    have hx0 := fpy C F P hop k (-δ) (by linarith) (p k) A hx
    exact (le_abs_self _).trans (hbound k (t - δ) (by linarith [(hI ht).2]) x
      (hx0.trans_le (ENNReal.ofReal_le_ofReal hk)))
  cmZ := by
    intro A _
    refine ⟨4, by norm_num, ?_⟩
    filter_upwards [hL.eventually_ge_atTop A] with k hk
    dsimp only
    intro t₀ ht₀ t ht x hx
    have hx0 := fpy C F P hop k (t₀ - δ)
      (by linarith [ht₀.2]) (p k) A hx
    exact (le_abs_self _).trans (hbound k (t - δ) (by linarith [ht.2]) x
      (hx0.trans_le (ENNReal.ofReal_le_ofReal hk)))
  cSE := by
    have atI := ENNReal.toReal_pos (edN 3).ne'
      (f0K 3)
    refine ⟨1 / 2, κ / (aO1 3).toReal,
      by norm_num, div_pos hκ atI, ?_⟩
    filter_upwards [hL.eventually_ge_atTop (1 / 2)] with k hk
    have hvol := hnc k (1 / 2) (by norm_num) (-δ) (by linarith) (p k)
      (1 / 2) (by norm_num) le_rfl (by
        intro s hs x hx
        have hx0 := fpy C F P hop k (-δ) (by linarith) (p k) (1 / 2) hx
        have h := hbound k s (by linarith [hs.2]) x
          (hx0.trans_le (ENNReal.ofReal_le_ofReal hk))
        norm_num at h ⊢
        exact h)
    have z8 := gK6 (C k) ((F k).metric (-δ))
      (((F k).metric (-δ)).ball (p k) (1 / 2)) hκ (by norm_num) hvol
    change ENNReal.ofReal ((κ / (aO1 3).toReal) * (1 / 2) ^ 3) ≤
      (beo C F p k ha hb hbδ).c2e (1 / 2)
    simpa only [anZ.c2e, anZ.azx, d5.bXB,
      beo, cvu, bY.translate, zero_add] using z8
end PoincareMT.bGs
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.oz
open RiemannianMetric
variable {M : Type u} [Qc M]
  [Qf (Qa ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  [Qv M] [Jb M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qs M]
theorem waY
    (K : oz 3 M) {r : M → ℝ}
    (hr : Ql (𝓡 3) 𝓘(ℝ, ℝ) ∞ r)
    (hp : ∀ t ≤ 0, (K.flow.connection t).gradient r = (K.flow.connection 0).gradient r)
    (hu : ∀ t ≤ 0, aJ6 (K.flow.connection t) r)
    (hz : ∀ t ≤ 0, aIC (K.flow.connection t) r) :
    ∃ (N : Type u) (_ : Qc N) (_ : T3Space N)
      (_ : Qs N) (_ : Qv N) (_ : Jb N)
      (_ : Qf (Qa ℝ (Fin 2)) N)
      (_ : Qi (𝓡 2) ∞ N) (_ : SecondCountableTopology N)
      (A : oz 2 N), A.kappa = K.kappa / 2 ∧
      ∃ e : (N × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ M,
        (∀ z, r (e z) = z.2) ∧
        (∀ t ≤ 0, ∀ (z : N × ℝ) (a b : Qo ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
          (K.flow.metric t).inner (e z)
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z a)
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z b) =
              (A.flow.metric t).inner z.1 a.1 b.1 + a.2 * b.2) := by
  let : Fact (Module.finrank ℝ (Qa ℝ (Fin 3)) = 3) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun q (_ : q ∈ (⊤ : Opens M)) => awM (hu 0 le_rfl) q
  let := ahu hr (⊤ : Opens M) hreg 2 0
  let := alx hr (⊤ : Opens M) hreg 2 0
  let H := K.flow.dSr hr (show (0 : ℝ) ∈ Iic 0 by simp) hu hz
  have hs (t : ℝ) (ht : t ≤ 0) :=
    dNc (n := 2)
      (K.complete t ht) hr (hu t ht) (hz t ht)
  let : Qs (aty r) := (hs 0 le_rfl).2.1
  let : SecondCountableTopology (aty r) := (H.metric 0).secondCountableTopology
  have hn (t : ℝ) (ht : t ≤ 0) (y : aty r) :
      (H.connection t).iQ y =
        (K.flow.connection t).iQ (aFs r y) :=
    (eI1 hr (hu t ht) (hz t ht) y).2.2.2.2.1
  let A : oz 2 (aty r) :=
    { flow := H
      kappa := K.kappa / 2
      aqS := div_pos K.aqS (by norm_num)
      complete := fun t ht => (hs t ht).2.2.1
      au2 := fun t ht y =>
        (eI1 hr (hu t ht) (hz t ht) y).2.2.2.2.2
          (K.au2 t ht _)
      a72 := by
        intro t ht
        obtain ⟨B, hB, hbound⟩ := K.a72 t ht
        exact ⟨B, hB, fun y => by rw [hn t ht]; exact hbound _⟩
      a6N := by
        intro t ht
        obtain ⟨x, hx⟩ := K.a6N t ht
        obtain ⟨_, _, _, _, d, _, _, _, _, _, _, hnorm, _⟩ := hs t ht
        exact ⟨(d.symm x).1, fun hzero => hx ((hnorm x).symm.trans hzero)⟩
      asd := K.flow.lyv
        K.complete hr hu hz hp K.asd }
  obtain ⟨_, _, _, Φ, e, h0, hΦ, he, jU, _, _, _, _⟩ := hs 0 le_rfl
  refine ⟨aty r, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    A, rfl, e, jU, ?_⟩
  intro t ht z a b
  obtain ⟨_, _, _, Ψ, d, hΨ0, hΨ, hd, _, d7, _⟩ := hs t ht
  have hde : d = e := by
    apply Diffeomorph.ext
    intro y
    rw [hd, he]
    have aak := hΨ (aFs r y.1)
    rw [hp t ht] at aak
    have aap := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
      ((K.flow.connection 0).bp1 hr |>.of_le (by simp)) aak
      (hΦ (aFs r y.1))
      (show Ψ 0 (aFs r y.1) = Φ 0 (aFs r y.1) by rw [hΨ0, h0])
    exact congrFun aap y.2
  rw [hde] at d7
  exact d7 z a b
theorem pcv [SimplyConnectedSpace M]
    (P : dS3.{u})
    (K : oz 3 M) (x : M) (v w : Qo (𝓡 3) x)
    (hv : (K.flow.metric 0).inner x v v = 1)
    (hw : (K.flow.metric 0).inner x w w = 1)
    (hvw : (K.flow.metric 0).inner x v w = 0)
    (hzero : (K.flow.connection 0).jW x v w v w = 0) :
    ∃ (N : Type u) (_ : Qc N) (_ : T3Space N)
      (_ : Qs N) (_ : Qv N) (_ : Jb N)
      (_ : Qf (Qa ℝ (Fin 2)) N)
      (_ : Qi (𝓡 2) ∞ N) (_ : SecondCountableTopology N)
      (A : oz 2 N),
      Nonempty (bC7 A) ∧
      ∃ e : (N × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ M,
        ∀ t ≤ 0, ∀ (z : N × ℝ) (a b : Qo ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
          (K.flow.metric t).inner (e z)
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z a)
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z b) =
              (A.flow.metric t).inner z.1 a.1 b.1 + a.2 * b.2 := by
  obtain ⟨r, hr, _, hp⟩ :=
    K.waZ x v w hv hw hvw hzero
  obtain ⟨N, hN, hT, hconn, hm, hb, lC, cj2, kJ, A, _, e, _, he⟩ :=
    K.waY hr
      (fun t ht => (hp t ht).1) (fun t ht => (hp t ht).2.1) (fun t ht => (hp t ht).2.2)
  exact ⟨N, hN, hT, hconn, hm, hb, lC, cj2, kJ, A,
    P.cSm N A, e, he⟩
end PoincareMT.oz
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qc M] [T2Space M]
  [Qf (Qa ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {X : Set M}
theorem oPZ
    (T : auu g X) (C : ae2 T.carrier)
    (U : TopologicalSpace.Opens M) [PreconnectedSpace U]
    (hU : (U : Set M) = C.tail true (1 / 2)) (f : M → ℝ)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤)
    (D : aO (ag0 g U))
    (hsec : D.ahW) :
    letI := aD6 g U hfinite
    ∀ (E : UniformSpace.Completion U) (alpha : ℝ), 0 < alpha →
      (∀ eta : ℝ, 0 < eta → ∃ c : ℝ, 1 / 2 < c ∧ c < 1 ∧
        ∀ x : U, c < (C.inverse x).2 →
          dist (x : UniformSpace.Completion U) E < eta) →
      (∀ x : U, dist (x : UniformSpace.Completion U) E < alpha → 0 < f x) →
      (∀ p q : U, 0 < f p → 0 < f q →
        ∃ mu : ℝ → U, mu 0 = p ∧ mu 1 = q ∧ Continuous mu ∧
          (∀ t : ℝ, (3 / 4 : ℝ) ≤ (C.inverse (mu t)).2) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            (ag0 g U).edist (mu s) (mu t) =
              ENNReal.ofReal |s - t| * (ag0 g U).edist p q) →
      ∃ K : au1 E alpha → au1 E alpha → ℝ,
        (∀ P Q : au1 E alpha, K P Q ∈ Icc (0 : ℝ) 4) ∧
        (∀ P Q : au1 E alpha,
          ∀ S ∈ Ioo (0 : ℝ) P.length, ∀ V ∈ Ioo (0 : ℝ) Q.length,
          bhn (fun s t => dist (P.point s) (Q.point t)) S V ≤ K P Q) ∧
        ∀ P Q : au1 E alpha, Tendsto
          (fun p : ℝ × ℝ => bhn (fun s t => dist (P.point s) (Q.point t)) p.1 p.2)
          ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 (K P Q)) := by
  classical
  let := aD6 g U hfinite
  intro E alpha aal htail avZ aDQ
  have mK (P Q : au1 E alpha) {S V : ℝ}
      (hS : 0 < S) (hSP : S < P.length) (hV : 0 < V) (hVQ : V < Q.length)
      (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) S)
      (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) V) :
      dist (P.point s) (Q.point t) ^ 2 ≥ s ^ 2 + t ^ 2 -
        2 * s * t * ((S ^ 2 + V ^ 2 - dist (P.point S) (Q.point V) ^ 2) /
          (2 * S * V)) := by
    have h := vev T C U hU f hfinite D hsec
      E alpha aal htail avZ aDQ
      P.oRL Q.oRL P.idZ Q.idZ
      hS hSP (hSP.trans P.length_lt) hV hVQ (hVQ.trans Q.length_lt) s hs t ht
    simpa only [au1.inward, sub_sub_cancel] using h
  have hexists (P Q : au1 E alpha) :
      ∃ k : ℝ, k ∈ Icc (0 : ℝ) 4 ∧
        (∀ s ∈ Ioc (0 : ℝ) (P.length / 2),
          ∀ t ∈ Ioc (0 : ℝ) (Q.length / 2),
            bhn (fun u v => dist (P.point u) (Q.point v)) s t ≤ k) ∧
        Tendsto
          (fun p : ℝ × ℝ => bhn (fun s t => dist (P.point s) (Q.point t)) p.1 p.2)
          ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 k) := by
    apply vep
      (half_pos P.length_pos) (half_pos Q.length_pos)
    · intro s hs t ht
      exact P.vdD Q s
        ⟨hs.1, hs.2.trans (half_le_self P.length_pos.le)⟩ t
        ⟨ht.1, ht.2.trans (half_le_self Q.length_pos.le)⟩
    · intro S hS V hV s hs t ht
      exact mK P Q hS.1 (hS.2.trans_lt (half_lt_self P.length_pos))
        hV.1 (hV.2.trans_lt (half_lt_self Q.length_pos)) s hs t ht
  choose K hK _hsmall abE using hexists
  refine ⟨K, hK, ?_, abE⟩
  intro P Q S hS V hV
  exact ves hS.1 hV.1
    (abE P Q) (mK P Q hS.1 hS.2 hV.1 hV.2)
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.nF
variable {M : Type*} [Qc M] [T2Space M]
  [Qf (Qa ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {X : Set M}
theorem vak
    (T : auu g X) (A : ae2 T.carrier)
    (U : TopologicalSpace.Opens M) (f : M → ℝ)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) :
    letI := aD6 g U hfinite
    ∀ (E : UniformSpace.Completion U) (alpha : ℝ), 0 < alpha →
      E ∉ range ((↑) : U → UniformSpace.Completion U) →
      let r : U → ℝ := fun x => dist (x : UniformSpace.Completion U) E
      (∀ p : U, r p < alpha → 0 < f p) →
      (∀ p : U, 0 < f p → ∃ gamma : ℝ → U,
        gamma 0 = p ∧ Isometry (fun t : Ico (0 : ℝ) (r p) => gamma t.1) ∧
        (∀ s ∈ Ico (0 : ℝ) (r p), ∀ t ∈ Ico (0 : ℝ) (r p),
          dist (gamma s) (gamma t) = |s - t|) ∧
        (∀ t ∈ Ico (0 : ℝ) (r p), r (gamma t) = r p - t) ∧
        ∀ t ∈ Ico (0 : ℝ) (r p), (3 / 4 : ℝ) ≤ (A.inverse (gamma t)).2) →
      ∀ m : PseudoMetricSpace (au1 E alpha),
        letI := m
        CompactSpace (UniformSpace.Completion (au1 E alpha)) →
        (∀ P Q : au1 E alpha,
          ∀ s ∈ Ioo (0 : ℝ) P.length, ∀ t ∈ Ioo (0 : ℝ) Q.length,
            bhn (fun u v => dist (P.point u) (Q.point v)) s t ≤ dist P Q ^ 2) →
        (∀ P Q : au1 E alpha, ∀ r s : ℝ, 0 < r → 0 < s → Tendsto
          (fun h : ℝ => dist (P.point (h * r)) (Q.point (h * s)) / h)
          (𝓝[>] (0 : ℝ)) (𝓝 (aYZ r s (dist P Q)))) →
        ∀ (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
          (adp : ∀ x y z : UniformSpace.Completion (au1 E alpha),
            ∀ r s t : ℝ, 0 < r → 0 < s → 0 < t →
              aYZ r t (dist x z) ≤
                aYZ r s (dist x y) + aYZ s t (dist y z)),
          letI := caZ ha hab adp
          ∃ F : ℝ → U →
              b1g (UniformSpace.Completion (au1 E alpha)) a b,
            (∀ (h : ℝ) (x : U), r x / h ∈ Icc a b →
              ((F h x).2 : ℝ) = r x / h) ∧
            ∀ eta : ℝ, 0 < eta → ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
              ∀ x : U, r x / h ∈ Icc a b →
              ∀ y : U, r y / h ∈ Icc a b →
                0 ≤ dist (F h x) (F h y) - dist x y / h ∧
                  dist (F h x) (F h y) - dist x y / h < eta := by
  classical
  let := aD6 g U hfinite
  intro E alpha aal abY
  let r : U → ℝ := fun x => dist (x : UniformSpace.Completion U) E
  dsimp only
  intro avZ dAv m
  let := m
  intro hcompact j4 abK a b ha hab adp
  let := hcompact
  let := caZ ha hab adp
  have z4 : ∀ x : {x : U // r x < alpha / 4},
      ∃ P : au1 E alpha,
        P.length = r x.1 ∧ P.point P.length = x.1 := by
    intro x
    obtain ⟨P, uj, hpoint, _hlower⟩ :=
      vaJ T A U f hfinite
        E alpha aal abY avZ dAv x.1 x.2
    exact ⟨P, uj, hpoint⟩
  choose P uj hpoint using z4
  obtain ⟨P₀, _Q₀, _hdifferent, _hP₀, _hQ₀⟩ :=
    oO0 T A U f hfinite
      E alpha aal abY avZ dAv
  let datum (x : U) : au1 E alpha :=
    if hx : r x < alpha / 4 then P ⟨x, hx⟩ else P₀
  have jAn (x : U) (hx : r x < alpha / 4) :
      (datum x).length = r x ∧ (datum x).point (datum x).length = x := by
    dsimp only [datum]
    rw [dif_pos hx]
    exact ⟨uj ⟨x, hx⟩, hpoint ⟨x, hx⟩⟩
  let z₀ : b1g
      (UniformSpace.Completion (au1 E alpha)) a b :=
    bAw P₀ ⟨a, le_rfl, hab⟩
  let F (h : ℝ) (x : U) : b1g
      (UniformSpace.Completion (au1 E alpha)) a b :=
    if hx : r x / h ∈ Icc a b then
      bAw (datum x) ⟨r x / h, hx⟩
    else z₀
  have hF (h : ℝ) (x : U) (hx : r x / h ∈ Icc a b) :
      F h x = bAw (datum x) ⟨r x / h, hx⟩ := by
    dsimp only [F]
    rw [dif_pos hx]
  have hb : 0 < b := ha.trans_le hab
  have id0 : 0 < alpha / (4 * b) :=
    div_pos aal (mul_pos (by norm_num) hb)
  have hcap {h : ℝ} (hh : 0 < h) (cQ : h < alpha / (4 * b))
      {x : U} (hx : r x / h ∈ Icc a b) : r x < alpha / 4 := by
    have hxbound : r x ≤ b * h := (div_le_iff₀ hh).mp hx.2
    have hbound : h * (4 * b) < alpha :=
      (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hb)).mp cQ
    nlinarith only [hxbound, hbound]
  refine ⟨F, ?_, ?_⟩
  · intro h x hx
    rw [hF h x hx]
    rfl
  · intro eta jh
    have huniform := u9z
      (E := E) (alpha := alpha) ha hab adp j4 abK eta jh
    have cQ : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h < alpha / (4 * b) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds id0)
    filter_upwards [huniform, cQ, self_mem_nhdsWithin] with h huniform cQ hh
    have bxO : 0 < h := hh
    intro x hx y hy
    have fN0 := jAn x (hcap bxO cQ hx)
    have oQb := jAn y (hcap bxO cQ hy)
    let sx : Icc a b := ⟨r x / h, hx⟩
    let sy : Icc a b := ⟨r y / h, hy⟩
    have oQc : h * (sx : ℝ) = (datum x).length := by
      change h * (r x / h) = (datum x).length
      calc
        h * (r x / h) = (r x / h) * h := mul_comm _ _
        _ = r x := div_mul_cancel₀ _ bxO.ne'
        _ = (datum x).length := fN0.1.symm
    have oQd : h * (sy : ℝ) = (datum y).length := by
      change h * (r y / h) = (datum y).length
      calc
        h * (r y / h) = (r y / h) * h := mul_comm _ _
        _ = r y := div_mul_cancel₀ _ bxO.ne'
        _ = (datum y).length := oQb.1.symm
    have lmf : (datum x).point (h * sx) = x := by
      rw [oQc]
      exact fN0.2
    have vaK : (datum y).point (h * sy) = y := by
      rw [oQd]
      exact oQb.2
    have hbound := huniform (datum x) (datum y) sx sy oQc.le oQd.le
    rw [lmf, vaK] at hbound
    simpa only [hF h x hx, hF h y hy] using hbound
end PoincareMT.nF
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
structure lqT {epsilon C A D₀ D : ℝ}
    (E : amR.{u} epsilon C A D₀ D)
    (γ : ℝ → (E.flow.slice E.time).carrier) where
  cover : avV (E.flow.metric E.time)
  byi : cover.epsilon = epsilon
  lpE : cover.aan = C
  gy7 : (E.flow.slice E.time).carrier
  cgA : cover.X = connectedComponentIn
    {p | 4 * E.flow.scalar ⟨E.time, E.basepoint⟩ < E.flow.scalar ⟨E.time, p⟩}
    gy7
  carrier : Set (E.flow.slice E.time).carrier
  rO : IsOpen carrier
  gy1 : cover.X ⊆ carrier
  c1g : carrier ⊆ cover.fPi
  cmc : MapsTo γ (Icc (0 : ℝ) 1) carrier
  minimizing : (E.flow.metric E.time).pathELength γ 0 1 =
    adk (E.flow.metric E.time) carrier (γ 0) (γ 1)
  etP : (E.flow.metric E.time).pathELength γ 0 1 ≠ ⊤
  ctV : E.flow.scalar ⟨E.time, γ 0⟩ ≤
    8 * (max C 2) * E.flow.scalar ⟨E.time, E.basepoint⟩
  fOS : 32 * (max C 2) ^ 3 * E.flow.scalar ⟨E.time, E.basepoint⟩ <
    E.flow.scalar ⟨E.time, γ 1⟩
theorem voE
    (P : kD.{u}) (T : aKf.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (epsilon C A D₀ D : ℝ), 0 < epsilon → epsilon ≤ l8 →
        0 < C → 0 < D₀ → 32 * (max C 2) ^ 4 ≤ D →
        ∀ E : amR.{u} epsilon C A D₀ D,
          let Q := E.flow.scalar ⟨E.time, E.basepoint⟩
          ∃ γ : ℝ → (E.flow.slice E.time).carrier,
            ∃ R : lqT E γ, ∃ s t : ℝ,
            0 < s ∧ s < t ∧ t < 1 ∧
            ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
            (E.flow.metric E.time).pathELength γ s t <
              ENNReal.ofReal ((A + 2 * bhq epsilon C) *
                Q ^ (-1 / 2 : ℝ)) ∧
            E.flow.scalar ⟨E.time, γ s⟩ = 16 * (max C 2) ^ 2 * Q ∧
            D * Q < 2 * (max C 2) ^ 2 * E.flow.scalar ⟨E.time, γ t⟩ ∧
            E.flow.scalar ⟨E.time, γ t⟩ = E.flow.scalar ⟨E.time, γ 1⟩ / (2 * max C 2) ∧
            (∀ v ∈ Icc s t, E.flow.scalar ⟨E.time, γ v⟩ ∈
              Icc (16 * (max C 2) ^ 2 * Q) (E.flow.scalar ⟨E.time, γ t⟩)) ∧
            ∃ kF : epsilon < 1 / 2, ∃ K : axp (E.flow.metric E.time),
              K.X = γ '' Icc s t ∧ K.epsilon = epsilon ∧
              K.X ⊆ R.cover.X ∧
              (∀ N ∈ K.vP, ∃ J : zS E.flow E.time epsilon,
                N = bPt J kF ∧ J.center ∈ K.X) ∧
              ∀ v ∈ Icc s t, ∃ J : zS E.flow E.time epsilon,
                J.center = γ v := by
  obtain ⟨dB1, a8C, vrd, hcover⟩ :=
    vre P
  obtain ⟨igt, dlc, _, ai4⟩ := vqx T
  obtain ⟨b1j, aF8, _, aHH⟩ := vpz P
  let l8 := min dB1 (min igt b1j)
  refine ⟨l8, lt_min a8C (lt_min dlc aF8),
    (min_le_left _ _).trans vrd, ?_⟩
  intro epsilon C A D₀ D hepsilon cQ hC hD₀ hD E
  dsimp only
  let Q := E.flow.scalar ⟨E.time, E.basepoint⟩
  have hQ : 0 < Q := lt_of_lt_of_le hD₀ E.fNO
  have lrN : epsilon ≤ dB1 := cQ.trans (min_le_left _ _)
  have fhG : epsilon ≤ igt :=
    cQ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d6D : epsilon ≤ b1j :=
    cQ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hB : 1 ≤ max C 2 := le_trans (by norm_num) (le_max_right C 2)
  have hD2 : 32 * (max C 2) ^ 2 ≤ D :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by norm_num : 2 ≤ 4))
      (by norm_num : (0 : ℝ) ≤ 32)).trans hD
  obtain ⟨S, c, H, _, hc, oW, hHX, d8G, hHC, hsource, lrT, _⟩ :=
    hcover epsilon C A D₀ D hepsilon lrN hC hD₀ hD2 E
  have abo : D * Q < E.flow.scalar ⟨E.time, S.path 1⟩ := by
    simpa only [Q, S.jDU] using E.fgy
  have hy : 32 * (max H.aan 2) ^ 4 * Q <
      (E.flow.connection E.time).aF (S.path 1) := by
    rw [hHC]
    exact (mul_le_mul_of_nonneg_right hD hQ.le).trans_lt abo
  obtain ⟨U, hUopen, hXU, hUV, γ, hlo, hhi, acM, hγ, hγU, hmin, hfinite, uj⟩ :=
    ai4 (E.flow.slice E.time).carrier (E.flow.metric E.time)
      (E.flow.connection E.time) H (by simpa only [d8G] using fhG)
      Q A S.path c 1 hQ hc.le S.byp.contMDiffOn hsource lrT oW hy
  rw [hHC] at hlo hhi acM
  rw [d8G, hHC] at uj
  obtain ⟨s, t, h0s, hst, ht1, c9u, dB4, sW, vrf,
      kF, K, hKX, igl, fPh, gy2, akf⟩ :=
    aHH E.flow E.time epsilon C Q hepsilon d6D hC hQ H d8G hHC
      (S.path c) U γ 0 1 zero_le_one hHX hXU hUV hγ hγU hfinite hmin hlo hhi E.canonical
  have am1 : 0 < max C 2 := lt_of_lt_of_le (by norm_num) (le_max_right C 2)
  have hdenom : 2 * max C 2 ≠ 0 := ne_of_gt (mul_pos (by norm_num) am1)
  have vrg : E.flow.scalar ⟨E.time, γ t⟩ * (2 * max C 2) =
      E.flow.scalar ⟨E.time, γ 1⟩ := by
    rw [dB4]
    exact div_mul_cancel₀ _ hdenom
  have ana : D * Q < 2 * (max C 2) ^ 2 * E.flow.scalar ⟨E.time, γ t⟩ := by
    calc
      D * Q < E.flow.scalar ⟨E.time, S.path 1⟩ := abo
      _ ≤ max C 2 * E.flow.scalar ⟨E.time, γ 1⟩ := acM
      _ = 2 * (max C 2) ^ 2 * E.flow.scalar ⟨E.time, γ t⟩ := by
        rw [← vrg]
        ring
  let R : lqT E γ := {
    cover := H
    byi := d8G
    lpE := hHC
    gy7 := S.path c
    cgA := hHX
    carrier := U
    rO := hUopen
    gy1 := hXU
    c1g := hUV
    cmc := hγU
    minimizing := hmin
    etP := hfinite
    ctV := hlo
    fOS := hhi }
  refine ⟨γ, R, s, t, h0s, hst, ht1, hγ, vrf.trans_lt uj,
    c9u, ana, dB4, ?_, kF, K, hKX, igl, fPh,
    gy2, akf⟩
  intro v hv
  rw [dB4]
  exact sW v hv
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {E : Type*} [Qk E] [Qq ℝ E]
set_option maxHeartbeats 800000 in
theorem vFV
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (b : G.jN.index)
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (t₀ : (G.oZ.interval (G.jN.interval b)).Point)
    (x₀ : G.jN.wA b) {T l r d : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hrd : r < d)
    {x : G.Point} (ζ : E → G.Horizontal x) {U : Set E} (hU : IsOpen U)
    {z₀ : E} (hz₀ : z₀ ∈ U)
    (hγ : Qe ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
      (fun z => aNV G T x (ζ z.1) z.2) (U ×ˢ Icc 0 r))
    (akt : ∀ z ∈ U, (ζ z, r) ∈ aXj G T x)
    (β₀ : E × ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b)
    (hβ₀ : Qe ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ β₀
      (U ×ˢ Icc l r))
    (ijs : ∀ z ∈ U ×ˢ Icc l r,
      (G.jN.cylinder b).tol9 (β₀ z) = aNV G T x (ζ z.1) z.2)
    (htime : ∀ s ∈ Icc l d, T - s ^ 2 ∈ (G.jN.interval b).domain)
    (Φ : E → Qa ℝ (Fin n) × Qa ℝ (Fin n))
    (hΦ : Qd ℝ ∞ Φ U)
    (hi : ∀ z ∈ U, Φ z = ((β₀ (z, r)).2.val,
      M08.aPc (M08.ac9 W.flow T x₀ (r, (β₀ (z, r)).2.val))
        (derivWithin (fun s => (β₀ (z, s)).2.val) (Icc l r) r)))
    {A : Set (Qa ℝ (Fin n) × Qa ℝ (Fin n))}
    (hA : IsOpen A) (hcenter : Φ z₀ ∈ A)
    (Ψ : (Qa ℝ (Fin n) × Qa ℝ (Fin n)) × ℝ →
      Qa ℝ (Fin n) × Qa ℝ (Fin n))
    (hΨ : Qd ℝ ∞ Ψ (A ×ˢ Icc l d))
    (z4 : ∀ y ∈ A, Ψ (y, r) = y ∧ ∀ s ∈ Icc l d,
      (Ψ (y, s)).1 ∈ (extChartAt (𝓡 n) x₀).target ∧
        Jc (fun t => Ψ (y, t))
          (M08.aSd W.flow T x₀ (Icc l d) s (Ψ (y, s))) (Icc l d) s) :
    ∃ V : Set E, IsOpen V ∧ z₀ ∈ V ∧ V ⊆ U ∧
      (∀ z ∈ V ×ˢ Icc 0 d, (ζ z.1, z.2) ∈ aXj G T x) ∧
      Qe ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
        (fun z => aNV G T x (ζ z.1) z.2) (V ×ˢ Icc 0 d) := by
  let V := U ∩ Φ ⁻¹' A
  have hV : IsOpen V := hΦ.continuousOn.isOpen_inter_preimage hU hA
  have hzV : z₀ ∈ V := ⟨hz₀, hcenter⟩
  have hVU : V ⊆ U := inter_subset_left
  have hr : 0 < r := hl.trans_lt hlr
  have hd : 0 < d := hr.trans hrd
  let ψ : E × ℝ → Qa ℝ (Fin n) × Qa ℝ (Fin n) :=
    fun z => Ψ (Φ z.1, z.2)
  have hψ : Qd ℝ ∞ ψ (V ×ˢ Icc l d) := hΨ.comp
    (((hΦ.mono hVU).comp contDiffOn_fst (fun _ hz => hz.1)).prodMk contDiffOn_snd)
    (fun _ hz => ⟨hz.1.2, hz.2⟩)
  obtain ⟨β, hβ, cbh, c1r⟩ := o0t
    ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ))) b t₀ x₀
    (S := V ×ˢ Icc l d) (c := fun z => T - z.2 ^ 2) (q := fun z => (ψ z).1)
    (contMDiffOn_const.sub (contMDiffOn_snd.pow 2)) (fun z hz => htime z.2 hz.2)
    (by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hψ.fst.contMDiffOn)
    (fun z hz => ((z4 (Φ z.1) hz.1.2).2 z.2 hz.2).1)
  have hCr : nU 0 (r ^ 2) = Icc 0 r := by
    rw [nU, Real.sqrt_zero, Real.sqrt_sq hr.le]
  have hCd : nU 0 (d ^ 2) = Icc 0 d := by
    rw [nU, Real.sqrt_zero, Real.sqrt_sq hd.le]
  have arf (z : E) (hz : z ∈ V) :
      ∃ y : G.Point, ∃ Q : aIj G T (d ^ 2) x y (ζ z),
        EqOn Q.adZ.curve (fun s => (G.jN.cylinder b).tol9 (β (z, s)))
          (Icc l d) := by
    obtain ⟨y, ⟨P⟩⟩ := (doE hr).mp (akt z hz.1)
    have vGR : Qe (𝓘(ℝ, ℝ)) (gI n) ∞
        (fun s => β₀ (z, s)) (Icc l r) := hβ₀.comp
      (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hs => ⟨hz.1, hs⟩)
    have hrec (s : ℝ) (hs : s ∈ Icc l r) :
        (G.jN.cylinder b).tol9 (β₀ (z, s)) = P.adZ.curve s := by
      have hsP : s ∈ nU 0 (r ^ 2) := hCr ▸ ⟨hl.trans hs.1, hs.2⟩
      exact (ijs (z, s) ⟨hz.1, hs⟩).trans
        (doD jo j5 P hsP)
    have hψz : Qd ℝ ∞ (fun s => ψ (z, s)) (Icc l d) :=
      hψ.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hs => ⟨hz, hs⟩)
    exact vGO jo j5 b W t₀ x₀
      hl hlr hrd P (fun s => β₀ (z, s)) vGR hrec htime
      (fun s => ψ (z, s)) hψz
      (fun s hs => ((z4 (Φ z) hz.2).2 s hs).1)
      (fun s hs => ((z4 (Φ z) hz.2).2 s hs).2)
      (((z4 (Φ z) hz.2).1).trans (hi z hz.1)) (fun s => β (z, s))
      (fun s hs => cbh (z, s) ⟨hz, hs⟩) (fun s hs => c1r (z, s) ⟨hz, hs⟩)
  refine ⟨V, hV, hzV, hVU, ?_, ?_⟩
  · intro z hz
    obtain ⟨y, Q, _⟩ := arf z.1 hz.1
    exact fiy (Or.inr ⟨hd, y, ⟨Q⟩⟩) hz.2.1 hz.2.2
  · apply vEI (gI n) hlr
      (hγ.mono (prod_mono hVU (Subset.refl _)))
    apply ((G.jN.cylinder b).smooth.comp_contMDiffOn hβ).congr
    intro z hz
    obtain ⟨_, Q, hQ⟩ := arf z.1 hz.1
    have hsQ : z.2 ∈ nU 0 (d ^ 2) :=
      hCd ▸ ⟨hl.trans hz.2.1, hz.2.2⟩
    exact (doD jo j5 Q hsQ).trans (hQ hz.2)
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {P : Type} [Qk P] [Qq ℝ P]
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
  {R : agU G p}
theorem vFx
    (v8 : ao8.{0} n) (j5 : aaM.{u} n)
    (E : ahK G R.curve (nU a b) R.zP)
    (aCz : ∀ s ∈ nU a b, ∀ W,
      aCy G R E s W = 0)
    (V : aoo G p R) (γ : ℝ × P → G.Point) {C : Set ℝ} {U : Set P}
    (hγ : Qe ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, P))) (gI n) ∞ γ (C ×ˢ U))
    (hsub : nU a b ⊆ C)
    (lB : ∀ s ∈ C, ∀ z ∈ U, G.e9.rW (γ (s, z)) = T - s ^ 2)
    (z d : P) (u7 : ∀ u ∈ V.afZ, z + u • d ∈ U)
    (hV : ∀ s ∈ nU a b, ∀ u, V.wJ s u = γ (s, z + u • d))
    (hzero : axO V (Real.sqrt a) = 0)
    (hdiff : Qx ℝ (doC G γ C (Real.sqrt a) (Real.sqrt b)) z) :
    fderiv ℝ (doC G γ C (Real.sqrt a) (Real.sqrt b)) z d =
      G.e9.q8.inner (R.curve (Real.sqrt b))
        (R.zP (Real.sqrt b)) (axO V (Real.sqrt b)) := by
  have fO := fP1 v8 j5 E aCz V hzero
  have h0 : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  have hP : IsOpen V.afZ := V.afZ_eq ▸ isOpen_Ioo
  have heq : (fun u => doC G γ C (Real.sqrt a) (Real.sqrt b) (z + u • d)) =ᶠ[𝓝 0]
      a5G V := by
    filter_upwards [hP.mem_nhds h0] with u hu
    exact (vFR j5 V γ hγ hsub lB hu
      (u7 u hu) (fun s hs => hV s hs u)).symm
  have w8 : Qm (fun u : ℝ => z + u • d) d 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add z
  have adD := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 w8
    (by simp only [zero_smul, add_zero])
  exact adD.unique (fO.congr_of_eventuallyEq heq)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Metric
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vGc
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (b : G.jN.index)
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (t₀ : (G.oZ.interval (G.jN.interval b)).Point)
    (x₀ : G.jN.wA b)
    (Z : G.Horizontal ((G.jN.cylinder b).tol9 (t₀, x₀)))
    {bIT : ℝ} (aJh : 0 < bIT)
    (htime : ∀ s ∈ Icc 0 bIT, t₀.val - s ^ 2 ∈ (G.jN.interval b).domain) :
    ∃ s : ℝ, 0 < s ∧ s ≤ bIT ∧
      ∃ U : Set (G.Horizontal ((G.jN.cylinder b).tol9 (t₀, x₀))),
        IsOpen U ∧ Z ∈ U ∧ ∀ V ∈ U, ∃ y : G.Point,
          Nonempty (aIj G t₀.val (s ^ 2)
            ((G.jN.cylinder b).tol9 (t₀, x₀)) y V) := by
  let j := (G.jN.metric b).abS t₀ x₀
  let B := M08.aGl W.flow t₀.val x₀ (0, x₀.val)
  let z : G.Horizontal ((G.jN.cylinder b).tol9 (t₀, x₀)) →
      Qa ℝ (Fin n) × Qa ℝ (Fin n) :=
    fun V => (x₀.val, B ((2 : ℝ) • j.symm V))
  have hz : Qj z := continuous_const.prodMk
    (B.continuous.comp (j.symm.continuous.const_smul (2 : ℝ)))
  have hx₀ : x₀.val ∈ (extChartAt (𝓡 n) x₀).target := by
    have hval : extChartAt (𝓡 n) x₀ x₀ = x₀.val := by rw [extChartAt_coe]; rfl
    rw [← hval]
    exact mem_extChartAt_target x₀
  obtain ⟨δ, hδ, r, hr, _, α, _, hα⟩ :=
    vFM W.flow jo t₀.val x₀ aJh htime
      (show (0 : ℝ) ∈ Icc 0 bIT from ⟨le_rfl, aJh.le⟩) (z₀ := z Z) hx₀
  have hleft : max (0 : ℝ) (0 - δ) = 0 := max_eq_left (by linarith)
  rw [hleft, zero_add] at hα
  let c : ℝ := min bIT δ
  have hc : 0 < c := lt_min aJh hδ
  have aNQ : c ≤ bIT := min_le_left _ _
  have hC : nU 0 (c ^ 2) = Icc 0 c := by
    rw [nU, Real.sqrt_zero, Real.sqrt_sq hc.le]
  refine ⟨c, hc, aNQ, z ⁻¹' ball (z Z) r, isOpen_ball.preimage hz,
    mem_ball_self hr, ?_⟩
  intro V hV
  obtain ⟨hi, hmap, hsm, hd⟩ := hα (z V) (ball_subset_closedBall hV)
  refine vA3 jo j5 b W t₀ x₀ V
    (sq_pos_of_pos hc) (q := fun s => (α (z V, s)).1) (P := fun s => (α (z V, s)).2)
    ?_ ?_ ?_ ?_ hi
  · intro s hs
    rw [hC] at hs
    exact htime s ⟨hs.1, hs.2.trans aNQ⟩
  · rw [hC]
    exact hsm.fst
  · rw [hC]
    exact hmap
  · rw [hC]
    exact hd
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x y : G.Point} {Z : G.Horizontal x}
theorem lwM
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (P : aIj G T τ x y Z) :
    ∃ r : ℝ, Real.sqrt τ ≤ r ∧
      Icc 0 r ∈ 𝓝[{s | 0 ≤ s ∧ T - s ^ 2 ∈ I.domain}] (Real.sqrt τ) ∧
      ∃ z : G.Point, ∃ Q : aIj G T (r ^ 2) x z Z,
        EqOn Q.adZ.curve P.adZ.curve (nU 0 τ) := by
  have hτ : 0 < τ := P.path.ad4
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hT : T ∈ I.domain := by
    rw [← G.e9.ct9]
    refine ⟨x, ?_⟩
    simpa only [ald.rW, sub_zero] using P.path.a0H
  have hsC : Real.sqrt τ ∈ nU 0 τ := by
    exact ⟨by simpa only [Real.sqrt_zero] using hs.le, le_rfl⟩
  obtain ⟨l, r, hl, hls, hsr, iJ, x', y', p, R, E, aCz, hpoint, abx⟩ :=
    vAS jo j5 hT hs
      (P.adZ.curve (Real.sqrt τ)) (P.adZ.ay6 _ hsC)
      (P.adZ.zP (Real.sqrt τ))
  have hr : 0 < r := hs.trans_le hsr
  have hC : nU (l ^ 2) (r ^ 2) = Icc l r := by
    rw [nU, Real.sqrt_sq hl.le, Real.sqrt_sq hr.le]
  have bPB : Icc l (Real.sqrt τ) ⊆ nU 0 τ := by
    simpa only [nU, Real.sqrt_zero] using
      Icc_subset_Icc hl.le (le_refl (Real.sqrt τ))
  have bZt : Icc l (Real.sqrt τ) ⊆ nU (l ^ 2) (r ^ 2) := by
    rw [hC]
    exact Icc_subset_Icc le_rfl hsr
  have heq : EqOn P.adZ.curve R.curve (Icc l (Real.sqrt τ)) := by
    have h := iiK jo j5 R P.adZ hls bZt bPB
      E P.extension (fun s hs' => aCz s (bZt hs'))
      (fun s hs' => P.euler s (bPB hs')) ⟨hls.le, le_rfl⟩ hpoint abx
    exact fun s hs' => (h s hs').1.symm
  let c := (l + Real.sqrt τ) / 2
  have hlc : l < c := by dsimp only [c]; linarith
  have hcs : c < Real.sqrt τ := by dsimp only [c]; linarith
  have hc : 0 < c := hl.trans hlc
  have dSh : c ^ 2 < τ := by
    have h := (sq_lt_sq₀ hc.le hs.le).mpr hcs
    rwa [Real.sq_sqrt hτ.le] at h
  let P₀ := ijj P (sq_pos_of_pos hc) dSh.le
  have adq : EqOn P₀.adZ.curve R.curve
      (nU (l ^ 2) (c ^ 2)) := by
    rw [nU, Real.sqrt_sq hl.le, Real.sqrt_sq hc.le]
    exact fun s hs' => heq ⟨hs'.1, hs'.2.trans hcs.le⟩
  obtain ⟨z, Q, _, _⟩ := lwG j5 P₀ R E aCz
    ((sq_lt_sq₀ hl.le hc.le).mpr hlc) ((sq_lt_sq₀ hc.le hr.le).mpr (hcs.trans_le hsr))
    adq
  have h4a : τ ≤ r ^ 2 := by
    have h := (sq_le_sq₀ hs.le hr.le).mpr hsr
    rwa [Real.sq_sqrt hτ.le] at h
  have aap := lwL jo j5 Q P
  rw [min_eq_right h4a] at aap
  exact ⟨r, hsr, mem_of_superset iJ (Icc_subset_Icc hl.le le_rfl), z, Q, aap⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vGp
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (b : G.jN.index)
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (t₀ : (G.oZ.interval (G.jN.interval b)).Point)
    (x₀ : G.jN.wA b)
    (Z : G.Horizontal ((G.jN.cylinder b).tol9 (t₀, x₀)))
    {τ : ℝ} (hτ : 0 < τ)
    (htime : ∀ s ∈ nU 0 τ,
      t₀.val - s ^ 2 ∈ (G.jN.interval b).domain)
    {q P : ℝ → Qa ℝ (Fin n)}
    (hq : Qd ℝ ∞ q (nU 0 τ))
    (hmap : MapsTo q (nU 0 τ) (extChartAt (𝓡 n) x₀).target)
    (zW : ∀ s ∈ nU 0 τ,
      Jc (fun r => (q r, P r))
        (M08.aSd W.flow t₀.val x₀ (nU 0 τ)
          s (q s, P s)) (nU 0 τ) s)
    (hq₀ : q 0 = x₀.val)
    (hv₀ : derivWithin q (nU 0 τ) 0 =
      (2 : ℝ) • ((G.jN.metric b).abS t₀ x₀).symm Z)
    (β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b)
    (cbh : ∀ s ∈ nU 0 τ, (β s).1.val = t₀.val - s ^ 2)
    (c1r : ∀ s ∈ nU 0 τ, (β s).2.val = q s) :
    ∃ y : G.Point, ∃ Q : aIj G t₀.val τ
        ((G.jN.cylinder b).tol9 (t₀, x₀)) y Z,
      EqOn Q.adZ.curve (fun s => (G.jN.cylinder b).tol9 (β s))
        (nU 0 τ) := by
  obtain ⟨β', _, lB, jU, p, R, E, _, hR, hE, hv⟩ :=
    iiD jo j5 b W t₀ x₀ le_rfl hτ htime hq hmap zW
  have hzero : (0 : ℝ) ∈ nU 0 τ :=
    ⟨by simp only [Real.sqrt_zero, le_refl], Real.sqrt_nonneg τ⟩
  have hβ₀ : β' 0 = (t₀, x₀) := by
    apply Prod.ext
    · apply Subtype.ext
      simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero] using lB 0 hzero
    · exact Subtype.ext ((jU 0 hzero).trans hq₀)
  have hstart : (G.jN.cylinder b).tol9 (β' (Real.sqrt 0)) =
      (G.jN.cylinder b).tol9 (t₀, x₀) := by rw [Real.sqrt_zero, hβ₀]
  let p' : zH G t₀.val 0 τ
      ((G.jN.cylinder b).tol9 (t₀, x₀))
      ((G.jN.cylinder b).tol9 (β' (Real.sqrt τ))) :=
    { p with
      a0H := by simpa only [sub_zero] using (G.jN.cylinder b).asE (t₀, x₀)
      aTy := p.aTy.trans hstart }
  let R' : agU G p' := { R with curve := R.curve }
  have hR₀ : R.curve 0 = (G.jN.cylinder b).tol9 (t₀, x₀) :=
    (hR 0 hzero).trans (congrArg (G.jN.cylinder b).tol9 hβ₀)
  have oC : hR₀ ▸ R.zP 0 = (2 : ℝ) • Z := by
    have aom := hv 0 hzero
    rw [hβ₀, hv₀, map_smul, ContinuousLinearEquiv.apply_symm_apply] at aom
    have ht : HEq (hR₀ ▸ R.zP 0) (R.zP 0) := eqRec_heq _ _
    exact eq_of_heq (ht.trans aom)
  let Q : aIj G t₀.val τ
      ((G.jN.cylinder b).tol9 (t₀, x₀))
      ((G.jN.cylinder b).tol9 (β' (Real.sqrt τ))) Z := {
    path := p'
    adZ := R'
    extension := E
    euler := hE
    bSZ := ⟨hR₀, oC⟩ }
  refine ⟨_, Q, ?_⟩
  intro s hs
  apply (hR s hs).trans
  apply congrArg (G.jN.cylinder b).tol9
  exact Prod.ext (Subtype.ext ((lB s hs).trans (cbh s hs).symm))
    (Subtype.ext ((jU s hs).trans (c1r s hs).symm))
theorem vF0
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (b : G.jN.index)
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (t₀ : (G.oZ.interval (G.jN.interval b)).Point)
    (x₀ : G.jN.wA b)
    (Z : G.Horizontal ((G.jN.cylinder b).tol9 (t₀, x₀)))
    {τ : ℝ} (hτ : 0 < τ)
    (htime : ∀ s ∈ nU 0 τ,
      t₀.val - s ^ 2 ∈ (G.jN.interval b).domain)
    {q P : ℝ → Qa ℝ (Fin n)}
    (hq : Qd ℝ ∞ q (nU 0 τ))
    (hmap : MapsTo q (nU 0 τ) (extChartAt (𝓡 n) x₀).target)
    (zW : ∀ s ∈ nU 0 τ,
      Jc (fun r => (q r, P r))
        (M08.aSd W.flow t₀.val x₀ (nU 0 τ)
          s (q s, P s)) (nU 0 τ) s)
    (hi : (q 0, P 0) = (x₀.val, M08.aGl W.flow t₀.val x₀ (0, x₀.val)
      ((2 : ℝ) • ((G.jN.metric b).abS t₀ x₀).symm Z)))
    (β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b)
    (cbh : ∀ s ∈ nU 0 τ, (β s).1.val = t₀.val - s ^ 2)
    (c1r : ∀ s ∈ nU 0 τ, (β s).2.val = q s) :
    ∃ y : G.Point, ∃ Q : aIj G t₀.val τ
        ((G.jN.cylinder b).tol9 (t₀, x₀)) y Z,
      EqOn Q.adZ.curve (fun s => (G.jN.cylinder b).tol9 (β s))
        (nU 0 τ) := by
  have hzero : (0 : ℝ) ∈ nU 0 τ :=
    ⟨by simp only [Real.sqrt_zero, le_refl], Real.sqrt_nonneg τ⟩
  have hv : Jc q
      (Ring.inverse (M08.aGl W.flow t₀.val x₀ (0, q 0)) (P 0))
      (nU 0 τ) 0 := (zW 0 hzero).fst
  have hv₀ := hv.derivWithin
    (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt (le_refl (0 : ℝ)) hτ) 0 hzero)
  have hq₀ := congrArg Prod.fst hi
  have hP₀ := congrArg Prod.snd hi
  dsimp only [Prod.fst, Prod.snd] at hq₀ hP₀
  have hx₀ : x₀.val ∈ (extChartAt (𝓡 n) x₀).target := hq₀ ▸ hmap hzero
  rw [hq₀, hP₀] at hv₀
  exact vGp jo j5 b W t₀ x₀ Z hτ
    htime hq hmap zW hq₀ (hv₀.trans (M08.cyC _
      (M08.dbL W.flow t₀.val x₀ hx₀) _)) β cbh c1r
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b c : ℝ} {x y : G.Point}
theorem vFh
    (jo : kD.{0}) (v8 : ao8.{0} n)
    (j5 : aaM.{u} n)
    (q : zH G T a b x y) (hq : ajV q)
    (p : zH G T a c x (q.curve c)) (hp : ajV p) (hc : c < b) :
    EqOn p.curve q.curve (Icc a c) := by
  have hprefix := jER j5 q hq ⟨p.ad4, hc⟩
  have afT : ag5 G p =
      ag5 G (cmv q c p.ad4 hc.le) :=
    le_antisymm (hp _) (hprefix p)
  obtain ⟨Ep₀, vGH⟩ := iia v8 j5 T a c x (q.curve c) p hp
  obtain ⟨Eq₀, vGJ⟩ := iia v8 j5 T a b x y q hq
  obtain ⟨Rp, Ep, hEp⟩ := jES v8 j5
    T a c x (q.curve c) p Ep₀ vGH
  obtain ⟨Rq, Eq, hEq⟩ := jES v8 j5
    T a b x y q Eq₀ vGJ
  have abx := vFE v8 j5
    q hq p hc afT Rp Rq Ep Eq hEp hEq
  have hsub : nU a c ⊆ nU a b :=
    Icc_subset_Icc le_rfl (Real.sqrt_le_sqrt hc.le)
  have hs : Real.sqrt c ∈ nU a c :=
    ⟨Real.sqrt_le_sqrt p.ad4.le, le_rfl⟩
  have hpoint : Rp.curve (Real.sqrt c) = Rq.curve (Real.sqrt c) := by
    rw [Rp.agrees _ hs, Rq.agrees _ (hsub hs),
      Real.sq_sqrt (p.akW.trans p.ad4.le), p.aQy]
  have aap := iiK jo j5 Rp Rq
    (Real.sqrt_lt_sqrt p.akW p.ad4) Subset.rfl hsub Ep Eq hEp
    (fun s hs => hEq s (hsub hs)) hs hpoint abx
  intro t ht
  have yT : Real.sqrt t ∈ nU a c :=
    ⟨Real.sqrt_le_sqrt ht.1, Real.sqrt_le_sqrt ht.2⟩
  calc
    p.curve t = Rp.curve (Real.sqrt t) := by
      rw [Rp.agrees _ yT, Real.sq_sqrt (p.akW.trans ht.1)]
    _ = Rq.curve (Real.sqrt t) := (aap _ yT).1
    _ = q.curve t := by
      rw [Rq.agrees _ (hsub yT), Real.sq_sqrt (p.akW.trans ht.1)]
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b c : ℝ} {x y : G.Point}
theorem o0s
    (j5 : aaM.{u} n) (p : zH G T a b x y)
    (α : ℝ → G.Point)
    (hα : Qe (𝓘(ℝ, ℝ)) (gI n) ∞ α (nU a b))
    (lB : ∀ s ∈ nU a b,
      G.e9.rW (α s) = T - s ^ 2)
    (heq : EqOn (fun t => α (Real.sqrt t)) p.curve (Icc a b)) :
    (∫ s in Real.sqrt a..Real.sqrt b, a4q G α (nU a b) s) =
      ag5 G p := by
  have hx : α (Real.sqrt a) = x := (heq ⟨le_rfl, p.ad4.le⟩).trans p.aTy
  have hy : α (Real.sqrt b) = y := (heq ⟨p.ad4.le, le_rfl⟩).trans p.aQy
  let q := eQG j5 p.akW p.ad4 α hα lB hx hy
  exact (fP7 j5 p.akW p.ad4
    α hα Subset.rfl lB hx hy).trans
      (et7 q p (fun _ ht => heq (Ioo_subset_Icc_self ht)))
theorem vFL
    (j5 : aaM.{u} n)
    (m : zH G T a b x y) (hmin : ajV m) (hc : c ∈ Ioo a b)
    (α β : ℝ → G.Point)
    (hα : Qe (𝓘(ℝ, ℝ)) (gI n) ∞ α (nU a b))
    (hβ : Qe (𝓘(ℝ, ℝ)) (gI n) ∞ β (nU a b))
    (fih : ∀ s ∈ nU a b,
      G.e9.rW (α s) = T - s ^ 2)
    (cbh : ∀ s ∈ nU a b,
      G.e9.rW (β s) = T - s ^ 2)
    (hαx : α (Real.sqrt a) = x) (hβx : β (Real.sqrt a) = x)
    (hβy : β (Real.sqrt b) = y) (hjoin : α (Real.sqrt c) = β (Real.sqrt c)) :
    ag5 G m ≤
      (∫ s in Real.sqrt a..Real.sqrt c, a4q G α (nU a b) s) +
      ∫ s in Real.sqrt c..Real.sqrt b, a4q G β (nU a b) s := by
  have hpre : nU a c ⊆ nU a b :=
    fun _ hs => ⟨hs.1, hs.2.trans (Real.sqrt_le_sqrt hc.2.le)⟩
  have htail : nU c b ⊆ nU a b :=
    fun _ hs => ⟨(Real.sqrt_le_sqrt hc.1.le).trans hs.1, hs.2⟩
  let q := eQG j5 m.akW m.ad4 β hβ cbh hβx hβy
  let p : zH G T a c x (q.curve c) :=
    eQG j5 m.akW hc.1 α (hα.mono hpre)
      (fun s hs => fih s (hpre hs)) hαx hjoin
  have hA : (∫ s in Real.sqrt a..Real.sqrt c,
      a4q G α (nU a b) s) = ag5 G p :=
    fP7 j5 m.akW hc.1 α hα hpre
      (fun s hs => fih s (hpre hs)) hαx hjoin
  have hB : (∫ s in Real.sqrt c..Real.sqrt b,
      a4q G β (nU a b) s) =
      ∫ t in c..b, a0I G q t :=
    lwD j5 (m.akW.trans hc.1.le) hc.2 β hβ htail
      (fun s hs => cbh s (htail hs))
  rw [hA, hB]
  exact jEY j5 m hmin q p hc.2
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X]
  {time : X → ℝ} {I : mO}
  (j5 : aaM.{u} n)
  (acC : avd.{u} n)
  (G : wN n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
private theorem jGj (S : ald n X time I)
    {p q : S.Point} (h : p = q) (v : S.Horizontal p) :
    (show ahC n from (h ▸ v : S.Horizontal q).val) = v.val := by
  cases h
  rfl
theorem vHn
    {T τ : ℝ} {x y : G.Point} {Z : G.Horizontal x}
    (P : aIj G T τ x y Z)
    (R : agU (atR j5 acC G Q hQ a)
      (bTs j5 acC G Q hQ a P.path)) :
    ∃ h : R.curve 0 = x,
      h ▸ R.zP 0 = (2 : ℝ) • aX8 G.e9 Q hQ a x Z := by
  have h0 : 0 ∈ nU (Q * 0) (Q * τ) := by
    simp [nU, Real.sqrt_nonneg]
  have hc : R.curve 0 = x := by
    rw [R.agrees 0 h0]
    change P.path.curve (0 ^ 2 / Q) = x
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div] using P.path.aTy
  obtain ⟨hP, hZ⟩ := P.bSZ
  have hval : (P.adZ.zP 0).val = ((2 : ℝ) • Z).val :=
    (jGj G.e9 hP (P.adZ.zP 0)).symm.trans
      (congrArg (fun V : G.Horizontal x => V.val) hZ)
  have hid := vHt j5 acC G Q hQ a P.adZ R
  rw [hval] at hid
  refine ⟨hc, Subtype.ext ?_⟩
  refine (jGj (atR j5 acC G Q hQ a).e9
    hc (R.zP 0)).trans ?_
  change (R.zP 0).val =
    (2 : ℝ) • ((Real.sqrt Q)⁻¹ • (show ahC n from Z.val))
  simpa only [Submodule.coe_smul, smul_smul, mul_comm] using hid
theorem vHs
    {T τ : ℝ} {x y : G.Point} {Z : G.Horizontal x}
    {p : zH (atR j5 acC G Q hQ a)
      (afw Q a T) (Q * 0) (Q * τ) x y}
    (R : agU (atR j5 acC G Q hQ a) p)
    (z5 : ∃ h : R.curve 0 = x,
      h ▸ R.zP 0 = (2 : ℝ) • aX8 G.e9 Q hQ a x Z)
    (R' : agU G (doG j5 acC G Q hQ a p)) :
    ∃ h : R'.curve 0 = x, h ▸ R'.zP 0 = (2 : ℝ) • Z := by
  have h0 : 0 ∈ nU 0 τ := by
    simp [nU, Real.sqrt_nonneg]
  have hc : R'.curve 0 = x := by
    rw [R'.agrees 0 h0]
    change p.curve (Q * 0 ^ 2) = x
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using p.aTy
  obtain ⟨hR, hZ⟩ := z5
  have hval : (R.zP 0).val =
      ((2 : ℝ) • aX8 G.e9 Q hQ a x Z).val :=
    (jGj (atR j5 acC G Q hQ a).e9
      hR (R.zP 0)).symm.trans
        (congrArg (fun V : (atR j5 acC G Q hQ a).Horizontal x => V.val) hZ)
  have hid := vHu j5 acC G Q hQ a R R'
  rw [hval] at hid
  refine ⟨hc, Subtype.ext ?_⟩
  refine (jGj G.e9 hc (R'.zP 0)).trans ?_
  change (R'.zP 0).val = (2 : ℝ) • Z.val
  change (R'.zP 0).val = Real.sqrt Q •
    ((2 : ℝ) • ((Real.sqrt Q)⁻¹ • (show ahC n from Z.val))) at hid
  have jg : Real.sqrt Q * (2 * (Real.sqrt Q)⁻¹) = 2 := by
    field_simp [(Real.sqrt_pos.mpr hQ).ne']
  simpa only [smul_smul, jg] using hid
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem vJf
    (j5 : aaM.{u} n) (E : acB G T x)
    (W : G.Horizontal x) {s d : ℝ} (hs : 0 < s) (hsd : s ≤ d)
    (hD : (W, s) ∈ E.domain)
    (hγ : Qe (𝓘(ℝ, ℝ)) (gI n) ∞ (E.gamma W) (Icc 0 d))
    (hdom : ∀ r ∈ Icc 0 d, (W, r) ∈ E.domain) :
    ag5 G (E.path W s hD hs) =
      ∫ r in 0..s, a4q G (E.gamma W) (Icc 0 d) r := by
  have hsub : nU 0 (s ^ 2) ⊆ Icc 0 d := by
    intro r hr
    simp only [nU, Real.sqrt_zero, Real.sqrt_sq hs.le] at hr
    exact ⟨hr.1, hr.2.trans hsd⟩
  have lB : ∀ r ∈ nU 0 (s ^ 2),
      G.e9.rW (E.gamma W r) = T - r ^ 2 :=
    fun r hr => E.clock W r (hdom r (hsub hr))
  have hx : E.gamma W (Real.sqrt 0) = x := by
    simpa only [Real.sqrt_zero] using E.bfQ W
  have hy : E.gamma W (Real.sqrt (s ^ 2)) = E.gamma W s := by
    rw [Real.sqrt_sq hs.le]
  let q := eQG j5 (le_refl 0) (sq_pos_of_pos hs)
    (E.gamma W) (hγ.mono hsub) lB hx hy
  have afT : ag5 G q = ag5 G (E.path W s hD hs) :=
    et7 q (E.path W s hD hs) (fun r hr =>
      (E.cH8 W s hD hs r (Ioo_subset_Icc_self hr)).symm)
  have hint := fP7 j5 (le_refl 0)
    (sq_pos_of_pos hs) (E.gamma W) hγ hsub lB hx hy
  rw [← afT]
  simpa only [Real.sqrt_zero, Real.sqrt_sq hs.le] using hint.symm
theorem vJg
    (j5 : aaM.{u} n) (E : acB G T x)
    (W : G.Horizontal x) {s d A : ℝ} (hs : 0 < s) (hsd : s ≤ d)
    (hD : (W, s) ∈ E.domain)
    (hγ : Qe (𝓘(ℝ, ℝ)) (gI n) ∞ (E.gamma W) (Icc 0 d))
    (hdom : ∀ r ∈ Icc 0 d, (W, r) ∈ E.domain)
    (hA : ∀ r ∈ Icc 0 d, a4q G (E.gamma W) (Icc 0 d) r ≤ A) :
    ag5 G (E.path W s hD hs) ≤ A * s := by
  rw [vJf j5 E W hs hsd hD hγ hdom]
  have hsub : Icc 0 s ⊆ Icc 0 d := fun _ hr => ⟨hr.1, hr.2.trans hsd⟩
  have hcont := (ijf j5
    (uniqueDiffOn_Icc (hs.trans_le hsd)) hγ).continuousOn
  have hi : Ja
      (a4q G (E.gamma W) (Icc 0 d)) MeasureTheory.volume 0 s :=
    (hcont.mono hsub).intervalIntegrable_of_Icc hs.le
  calc
    (∫ r in 0..s, a4q G (E.gamma W) (Icc 0 d) r) ≤
        ∫ _ in 0..s, A :=
      intervalIntegral.integral_mono_on hs.le hi intervalIntegrable_const
        (fun r hr => hA r (hsub hr))
    _ = A * s := by simp [mul_comm]
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
  {R : agU G p}
theorem ltY (j5 : aaM.{u} n)
    (V : aoo G p R) : Qd ℝ ∞ (a5G V) V.afZ := by
  have hP : IsOpen V.afZ := V.afZ_eq ▸ isOpen_Ioo
  have hab := Real.sqrt_lt_sqrt p.akW p.ad4
  have hi := jE2 hab hP (aME V)
    (b6e j5 V)
  have sO : Qd ℝ ∞
      (fun v => ∫ s in Real.sqrt a..Real.sqrt b, aME V (s, v))
      V.afZ :=
    hi.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hv => ⟨hv, hab.le, le_rfl⟩)
  exact sO.congr (fun _ hv => jE3 V hv)
theorem ltZ (V : aoo G p R)
    {s : ℝ} (hs : s ∈ nU a b) :
    Qe (𝓘(ℝ, ℝ)) (gI n) ∞ (V.wJ s) V.afZ :=
  V.azM.comp ((contMDiff_const (c := s)).prodMk contMDiff_id).contMDiffOn
    (fun _ hv => V.aA2 ⟨hs, hv⟩)
theorem lug
    (j5 : aaM.{u} n) (V : aoo G p R)
    (hfix : V.cms) {v : ℝ} (hv : v ∈ V.afZ) :
    ∃ q : zH G T a b x (V.wJ (Real.sqrt b) v),
      ag5 G q = a5G V v := by
  let α := fun s => V.wJ s v
  have hα : Qe (𝓘(ℝ, ℝ)) (gI n) ∞ α (nU a b) :=
    V.azM.comp (contMDiff_id.prodMk (contMDiff_const (c := v))).contMDiffOn
      (fun _ hs => V.aA2 ⟨hs, hv⟩)
  have lB (s : ℝ) (hs : s ∈ nU a b) :
      G.e9.rW (α s) = T - s ^ 2 := eQF V hs hv
  have hleft : α (Real.sqrt a) = x := by
    rw [show α (Real.sqrt a) = V.family a v from by
      simpa only [Real.sq_sqrt p.akW] using V.azL (Real.sqrt a)
        ⟨le_rfl, Real.sqrt_le_sqrt p.ad4.le⟩ v hv]
    exact ((V.dbI.mp hfix) v hv).trans p.aTy
  refine ⟨eQG j5 p.akW p.ad4 α hα lB hleft rfl, ?_⟩
  rw [← fP7 j5 p.akW p.ad4
    α hα Subset.rfl lB hleft rfl, jE3 V hv]
  rfl
theorem oX2
    (j5 : aaM.{u} n) (V : aoo G p R)
    (hfix : V.cms) {v : ℝ} (hv : v ∈ V.afZ)
    (hfinite : btD G T a b x (V.wJ (Real.sqrt b) v)) :
    azw G T a x (V.wJ (Real.sqrt b) v) ≤
      a5G V v / (2 * Real.sqrt b) := by
  obtain ⟨q, hq⟩ := lug j5 V hfix hv
  have hb : 0 < b := p.akW.trans_lt p.ad4
  unfold azw
  rw [eQF V ⟨Real.sqrt_le_sqrt p.ad4.le, le_rfl⟩ hv,
    Real.sq_sqrt hb.le, sub_sub_cancel]
  exact (div_le_div_of_nonneg_right (fP0 hfinite q)
    (mul_pos zero_lt_two (Real.sqrt_pos.mpr hb)).le).trans_eq (congrArg (· / (2 * Real.sqrt b)) hq)
theorem vxu
    (j5 : aaM.{u} n) (V : aoo G p R)
    (hfix : V.cms) (f : G.Point → ℝ)
    (hvalue : f (R.curve (Real.sqrt b)) = ag5 G p / (2 * Real.sqrt b))
    (kS : ∀ᶠ q in 𝓝 (R.curve (Real.sqrt b)), f q ≤ azw G T a x q)
    (hfinite : ∀ᶠ q in 𝓝 (R.curve (Real.sqrt b)),
      btD G T a (T - G.e9.rW q) x q) :
    IsLocalMin (fun v => a5G V v -
      (2 * Real.sqrt b) * f (V.wJ (Real.sqrt b) v)) 0 := by
  have hb : 0 < b := p.akW.trans_lt p.ad4
  have hc : 0 < 2 * Real.sqrt b := mul_pos zero_lt_two (Real.sqrt_pos.mpr hb)
  have hP : IsOpen V.afZ := V.afZ_eq ▸ isOpen_Ioo
  have hzero : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  have hs : Real.sqrt b ∈ nU a b :=
    ⟨Real.sqrt_le_sqrt p.ad4.le, le_rfl⟩
  have hη := ((ltZ V hs).contMDiffAt (hP.mem_nhds hzero)).continuousAt
  have iJ : ∀ᶠ v in 𝓝 (0 : ℝ),
      f (V.wJ (Real.sqrt b) v) ≤
        azw G T a x (V.wJ (Real.sqrt b) v) ∧
      btD G T a
        (T - G.e9.rW (V.wJ (Real.sqrt b) v)) x
        (V.wJ (Real.sqrt b) v) :=
    hη.tendsto.eventually (V.a0M (Real.sqrt b) ▸ kS.and hfinite)
  have o8 : a5G V 0 -
      (2 * Real.sqrt b) * f (V.wJ (Real.sqrt b) 0) = 0 := by
    rw [fh4, V.a0M, hvalue, mul_div_cancel₀ _ hc.ne', sub_self]
  filter_upwards [hP.mem_nhds hzero, iJ] with v hv bcj
  change a5G V 0 - (2 * Real.sqrt b) * f (V.wJ (Real.sqrt b) 0) ≤ _
  rw [o8]
  have hfin := bcj.2
  rw [eQF V hs hv, Real.sq_sqrt hb.le, sub_sub_cancel] at hfin
  exact sub_nonneg.mpr (by simpa only [mul_comm] using ((le_div_iff₀ hc).mp
    (bcj.1.trans (oX2 j5 V hfix hv hfin))))
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
  {R : agU G p}
theorem vBl
    (V : aoo G p R) (D : a0L V)
    {Y : ∀ s, G.Horizontal (R.curve s)}
    (EY : ahK G R.curve (nU a b) Y)
    (aaL : ∀ s ∈ nU a b, axO V s = Y s)
    {s : ℝ} (hs : s ∈ nU a b) :
    dR2 V D s = aIn R EY EY s := by
  let E' := d89 D.aD9 (fun _ _ => rfl)
    (fun r hr => heq_of_eq (aaL r hr))
  have hd := (eq_of_heq (eQO D.aD9
    (fun _ _ => rfl) (fun r hr => heq_of_eq (aaL r hr)) hs)).trans
      (eub E' EY hs
        (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4) s hs)
        ((R.smooth.mono R.adn s hs).mdifferentiableWithinAt (by simp)))
  rw [euh R V D]
  simp only [aIn, aaL s hs, hd]
theorem jEN
    (V : aoo G p R) (D : a0L V)
    {Y : ∀ s, G.Horizontal (R.curve s)}
    (EY : ahK G R.curve (nU a b) Y)
    (aaL : ∀ s ∈ nU a b, axO V s = Y s) :
    ct7 V D =
      ∫ s in Real.sqrt a..Real.sqrt b, aIn R EY EY s := by
  apply intervalIntegral.integral_congr_Ioo_of_le (Real.sqrt_le_sqrt p.ad4.le)
  intro s hs
  exact vBl V D EY aaL (Ioo_subset_Icc_self hs)
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
variable (v8 : ao8.{0} n)
  (jo : kD.{0}) (j5 : aaM.{u} n)
  (V : aoo G p R) (D : a0L V)
  (hmin : ajV p) (hfix : b1C V)
  (hzero : ct7 V D = 0)
  (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b) (η : ℝ → Qa ℝ (Fin n))
  {U : Set G.Point} (hU : IsOpen U)
  (hlift : Qe (gI n) (gI n) ∞ lift U)
  (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
  (hη : Qg ℝ ∞ η)
  (hsupport : tsupport η ⊆ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
  (hsrc : ∀ s ∈ tsupport η, R.curve s ∈ U)
  (Z : aoo G p R)
  (hZ : ∀ s v, Z.wJ s v = bI1 R b lift η (s, v))
  (EZ : ahK G R.curve (nU τ₁ τ₂)
    (axO Z))
include v8 jo j5 hmin hfix hzero hU hlift hright hη hsupport hsrc hZ EZ
theorem vBt :
    (∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
      aIn R D.aD9 EZ s) = 0 := by
  apply vBu v8 jo j5 V D hmin hzero
    (axO Z) EZ
  intro c
  obtain ⟨W, fio, hW⟩ := vzW V b lift η c j5 hfix
    hU hlift hright hη hsupport hsrc
  refine ⟨W, fio, fun s hs => ?_⟩
  exact vzH V W b lift η c Z hW hZ hU hlift hright hη
    hsupport hsrc hs
theorem vBv (iiM : b1C Z) :
    let Q := dbH
      (j5.bjb X time I G.e9 G.slices
        G.oZ G.jN G.wC) D.aD9
    (∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
      bAC G R Q s (axO Z s)) = 0 := by
  dsimp only
  let Q := dbH
    (j5.bjb X time I G.e9 G.slices
      G.oZ G.jN G.wC) D.aD9
  have hpair := vBt v8 jo j5 V D hmin hfix hzero
    b lift η hU hlift hright hη hsupport hsrc Z hZ EZ
  have hG := fh3 R Q EZ jo j5
  obtain ⟨hleft, vBw⟩ := lve Z iiM
  change (∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
    aIn R Q.extension EZ s) = 0 at hpair
  rw [hpair] at hG
  simp only [cA2, hleft, vBw, map_zero, sub_self, zero_sub] at hG
  exact (neg_eq_zero.mp hG.symm)
end PoincareMT.k6
end
section
set_option maxSynthPendingDepth 8
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.RiemannianMetric
theorem wqG
    {n : ℕ} {M : Type u} [Qc M]
    [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U) (hzero : 0 ∈ U)
    (g : ℕ → RiemannianMetric n M)
    (Φ : ℕ → Qa ℝ (Fin n) → M)
    (B : Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : Qd ℝ ∞ B U)
    (hconv : ∀ x ∈ U, Tendsto (fun k => (g k).c7 (Φ k) x)
      atTop (𝓝 (B x)))
    (hnorm : ∀ v w, B 0 v w = inner ℝ v w) :
    ∃ (ayB : RiemannianMetric n (Qa ℝ (Fin n)))
      (_D : aO ayB) (V : Set (Qa ℝ (Fin n))),
      IsOpen V ∧ 0 ∈ V ∧ V ⊆ U ∧
        ∀ x ∈ V, ayB.jd x = B x := by
  have hsymm : ∀ x ∈ U, ∀ v w, B x v w = B x w v := by
    intro x hx v w
    have heval (v w : Qa ℝ (Fin n)) :=
      ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto (B x v)).comp
        (((ContinuousLinearMap.apply ℝ
          (Qa ℝ (Fin n) →L[ℝ] ℝ) v).continuous.tendsto (B x)).comp (hconv x hx))
    exact tendsto_nhds_unique (heval v w)
      ((heval w v).congr (fun k => (g k).symm (Φ k x) _ _))
  have lZ : ∀ᶠ x in 𝓝 (0 : Qa ℝ (Fin n)), ‖B x - B 0‖ < 1 / 2 := by
    have h := ((hB.contDiffAt (hU.mem_nhds hzero)).continuousAt.sub
      (continuousAt_const (y := B 0))).norm
    exact h.eventually (Iio_mem_nhds (by simp))
  obtain ⟨W, hW, hWo, aTp⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds hzero) lZ)
  have hWU : W ⊆ U := fun x hx => (hW hx).1
  have hpos : ∀ x ∈ W, ∀ v : Qa ℝ (Fin n), v ≠ 0 → 0 < B x v v := by
    intro x hx v hv
    have hbound := ((B x - B 0) v).le_opNorm v
    have aWT := (B x - B 0).le_opNorm v
    have habs : |B x v v - ‖v‖ ^ 2| ≤ ‖B x - B 0‖ * ‖v‖ ^ 2 := by
      have h := hbound.trans (mul_le_mul_of_nonneg_right aWT (norm_nonneg v))
      simpa only [sub_apply, hnorm, real_inner_self_eq_norm_sq,
        Real.norm_eq_abs, mul_assoc, ← sq] using h
    have hsq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have cQ := mul_lt_mul_of_pos_right (hW hx).2 hsq
    have nW := (abs_le.mp habs).1
    nlinarith
  obtain ⟨ayB, D, V, hVo, aNU, hVW, heq⟩ :=
    aIZ hWo aTp B (hB.mono hWU)
      (fun x hx => hsymm x (hWU hx)) hpos
  exact ⟨ayB, D, V, hVo, aNU, hVW.trans hWU, heq⟩
end PoincareMT.RiemannianMetric
namespace PoincareMT.bY
theorem pi0
    {n : ℕ} {M : Type u} [Qc M] [T3Space M]
    [SecondCountableTopology M] [Qs M]
    [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    (hC : ai0.{u}) {K S ρ : ℝ}
    (hK : 0 < K) (hS : 0 < S) (hρ : 0 < ρ) (hρS : ρ < S / 2)
    (F : ℕ → bY n M (Iic 0))
    (hcomplete : ∀ k t, t ≤ 0 → mC ((F k).metric t))
    (yZ : ∀ k t, t ≤ 0 → ∀ x,
      ((F k).connection t).aaO x)
    (p : ℕ → M)
    (kq : ∀ k t, t ≤ 0 → ∀ x ∈ ((F k).metric 0).ball (p k) (2 * S),
      ((F k).connection t).iQ x ≤ K)
    (L : ℕ → Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    (Φ : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    (hsource : ∀ k, (Φ k).source = Metric.ball 0 S)
    (hzero : ∀ k, Φ k 0 = p k)
    (hL : ∀ k v w, ((F k).metric 0).c7
      (extChartAt (𝓡 n) (p k)).symm (extChartAt (𝓡 n) (p k) (p k))
        (L k v) (L k w) = inner ℝ v w)
    (hderiv : ∀ k, Qu (fun w => extChartAt (𝓡 n) (p k) (Φ k w))
      (L k).toContinuousLinearMap 0)
    (ow : ∀ k w, w ∈ Metric.ball 0 S →
      ((F k).metric 0).og (fun t => Φ k (t • w))
        {t : ℝ | t • w ∈ Metric.ball 0 S})
    (hdist : ∀ k w, w ∈ Metric.ball 0 S →
      ((F k).metric 0).edist (p k) (Φ k w) = ENNReal.ofReal ‖w‖) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ (ayB : RiemannianMetric n (Qa ℝ (Fin n)))
        (_D : aO ayB) (V : Set (Qa ℝ (Fin n))),
        IsOpen V ∧ 0 ∈ V ∧ V ⊆ Metric.ball 0 ρ ∧
        (∀ v w, ayB.inner 0 v w = inner ℝ v w) ∧
        (∀ m C, Qn C → C ⊆ V → TendstoUniformlyOn
          (fun k => iteratedFDeriv ℝ m
            (((F (σ k)).metric 0).c7 (Φ (σ k))))
          (iteratedFDeriv ℝ m ayB.jd) atTop C) := by
  obtain ⟨σ, hσ, B, hB, qO, hnorm⟩ :=
    piS hC hK hS hρ hρS F hcomplete
      yZ p kq L Φ hsource hzero hL hderiv ow hdist
  have lHF : (0 : Qa ℝ (Fin n)) ∈ Metric.ball 0 ρ :=
    Metric.mem_ball_self hρ
  have hconv : ∀ x ∈ Metric.ball 0 ρ, Tendsto
      (fun k => ((F (σ k)).metric 0).c7 (Φ (σ k)) x)
      atTop (𝓝 (B x)) := by
    intro x hx
    have nQ := qO 0 {x} isCompact_singleton (singleton_subset_iff.mpr hx)
    have hvalue := (ContinuousMultilinearMap.uniformContinuous_eval_const
      (0 : Fin 0 → Qa ℝ (Fin n))).comp_tendstoUniformlyOn nQ
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
      hvalue.tendsto_at (mem_singleton x)
  obtain ⟨ayB, D, V, hVo, aNU, hVρ, heq⟩ :=
    RiemannianMetric.wqG
      Metric.isOpen_ball lHF (fun k => (F (σ k)).metric 0)
      (fun k => Φ (σ k)) B hB hconv hnorm
  refine ⟨σ, hσ, ayB, D, V, hVo, aNU, hVρ, ?_, ?_⟩
  · intro v w
    exact (congrArg (fun A => A v w) (heq 0 aNU)).trans (hnorm v w)
  · intro m C a1D hCV
    exact (qO m C a1D (hCV.trans hVρ)).congr_right
      ((Poincare.Analysis.Calculus.baA hVo
        (fun x hx => (heq x hx).symm) m).mono hCV)
end PoincareMT.bY
end
section
set_option maxSynthPendingDepth 8
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bY
theorem wqx
    {n : ℕ} {M : Type u} [Qc M]
    [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    (F : ℕ → bY n M (Iic 0))
    (m5 : ∀ k t, t ≤ 0 → ∀ x : M, ∀ v : Qo (𝓡 n) x,
      0 ≤ ((F k).connection t).e4 x v v)
    (Φ : ℕ → Qa ℝ (Fin n) → M)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U) (hzero : 0 ∈ U)
    (B : ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hconv : ∀ t ≤ 0, ∀ x ∈ U, Tendsto
      (fun k => ((F k).metric t).c7 (Φ k) x) atTop (𝓝 (B (t, x))))
    (hcont : ContinuousAt (fun x => B (0, x)) 0)
    (hnorm : ∀ v w, B (0, 0) v w = inner ℝ v w) :
    (∀ t ≤ 0, ∀ x ∈ U, ∀ v w, B (t, x) v w = B (t, x) w v) ∧
    (∀ x ∈ U, ∀ v, AntitoneOn (fun t => B (t, x) v v) (Iic 0)) ∧
    ∃ V : Set (Qa ℝ (Fin n)), IsOpen V ∧ 0 ∈ V ∧ V ⊆ U ∧
      ∀ t ≤ 0, ∀ x ∈ V, ∀ v, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ B (t, x) v v := by
  have heval (t : ℝ) (ht : t ≤ 0) (x : Qa ℝ (Fin n)) (hx : x ∈ U)
      (v w : Qa ℝ (Fin n)) :
      Tendsto (fun k => ((F k).metric t).c7 (Φ k) x v w)
        atTop (𝓝 (B (t, x) v w)) :=
    ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ
        (Qa ℝ (Fin n) →L[ℝ] ℝ) v).continuous.tendsto _).comp (hconv t ht x hx))
  have hsymm : ∀ t ≤ 0, ∀ x ∈ U, ∀ v w, B (t, x) v w = B (t, x) w v := by
    intro t ht x hx v w
    exact tendsto_nhds_unique (heval t ht x hx v w)
      ((heval t ht x hx w v).congr (fun k => ((F k).metric t).symm (Φ k x) _ _))
  have hmono : ∀ x ∈ U, ∀ v, AntitoneOn (fun t => B (t, x) v v) (Iic 0) := by
    intro x hx v s hs t ht hst
    apply le_of_tendsto_of_tendsto (heval t ht x hx v v) (heval s hs x hx v v)
    apply Eventually.of_forall
    intro k
    exact (F k).jL7
      (Φ k x) (mfderiv (𝓡 n) (𝓡 n) (Φ k) x v)
      (fun r hr => m5 k r hr _ _) hs ht hst
  have lZ : ∀ᶠ x in 𝓝 (0 : Qa ℝ (Fin n)),
      ‖B (0, x) - B (0, 0)‖ < 1 / 2 := by
    have hc := hcont.eventually
      (Metric.ball_mem_nhds (B (0, 0)) (by norm_num : (0 : ℝ) < 1 / 2))
    simpa only [Metric.mem_ball, dist_eq_norm] using hc
  obtain ⟨V, hV, hVo, aNU⟩ :=
    mem_nhds_iff.mp (inter_mem (hU.mem_nhds hzero) lZ)
  have hVU : V ⊆ U := fun x hx => (hV hx).1
  refine ⟨hsymm, hmono, V, hVo, aNU, hVU, fun t ht x hx v => ?_⟩
  have hbound := ((B (0, x) - B (0, 0)) v).le_opNorm v
  have aWT := (B (0, x) - B (0, 0)).le_opNorm v
  have habs : |B (0, x) v v - ‖v‖ ^ 2| ≤
      ‖B (0, x) - B (0, 0)‖ * ‖v‖ ^ 2 := by
    have h := hbound.trans (mul_le_mul_of_nonneg_right aWT (norm_nonneg v))
    simpa only [sub_apply, hnorm, real_inner_self_eq_norm_sq,
      Real.norm_eq_abs, mul_assoc, ← sq] using h
  have cQ := mul_le_mul_of_nonneg_right (hV hx).2.le (sq_nonneg ‖v‖)
  have nW := (abs_le.mp habs).1
  have yP : (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ B (0, x) v v := by nlinarith
  exact yP.trans (hmono x (hVU hx) v ht (by simp) ht)
end PoincareMT.bY
end
section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.bY
theorem wvd
    {n : ℕ} {M : Type u} [Qc M]
    [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    [T3Space M] [SecondCountableTopology M] [Qs M]
    (hC : ai0.{u}) {K S ρ : ℝ}
    (hK : 0 < K) (hS : 0 < S) (hρ : 0 < ρ) (hρS : ρ < S / 2)
    (F : ℕ → bY n M (Iic 0))
    (hcomplete : ∀ k t, t ≤ 0 → mC ((F k).metric t))
    (yZ : ∀ k t, t ≤ 0 → ∀ x,
      ((F k).connection t).aaO x)
    (p : ℕ → M)
    (kq : ∀ k t, t ≤ 0 → ∀ x ∈ ((F k).metric 0).ball (p k) (2 * S),
      ((F k).connection t).iQ x ≤ K)
    (avF : ∀ ε > 0, ∀ᶠ k in atTop,
      ∀ x ∈ ((F k).metric 0).ball (p k) (2 * S),
        ((F k).connection 0).iQ x ≤ ε)
    (L : ℕ → Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    (Φ : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    (hsource : ∀ k, (Φ k).source = Metric.ball 0 S)
    (hzero : ∀ k, Φ k 0 = p k)
    (hL : ∀ k v w, ((F k).metric 0).c7
      (extChartAt (𝓡 n) (p k)).symm (extChartAt (𝓡 n) (p k) (p k))
        (L k v) (L k w) = inner ℝ v w)
    (hderiv : ∀ k, Qu (fun w => extChartAt (𝓡 n) (p k) (Φ k w))
      (L k).toContinuousLinearMap 0)
    (ow : ∀ k w, w ∈ Metric.ball 0 S →
      ((F k).metric 0).og (fun t => Φ k (t • w))
        {t : ℝ | t • w ∈ Metric.ball 0 S})
    (hdist : ∀ k w, w ∈ Metric.ball 0 S →
      ((F k).metric 0).edist (p k) (Φ k w) = ENNReal.ofReal ‖w‖) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ m C, Qn C → C ⊆ Metric.ball 0 ρ → TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ m
          (((F (σ k)).metric 0).c7 (Φ (σ k))))
        (iteratedFDeriv ℝ m (fun _ : Qa ℝ (Fin n) => innerSL ℝ)) atTop C := by
  obtain ⟨σ, hσ, B, _, qO, _⟩ :=
    piS hC hK hS hρ hρS F
      hcomplete yZ p kq L Φ hsource hzero hL hderiv ow hdist
  have he (k : ℕ) : Qe (𝓡 n) (𝓡 n) ∞ (Φ k) (Metric.ball 0 S) := by
    simpa only [hsource k] using (Φ k).contMDiffOn
  have hnorm (k : ℕ) (v w : Qa ℝ (Fin n)) :
      ((F k).metric 0).c7 (Φ k) 0 v w = inner ℝ v w :=
    ((F k).metric 0).bZM (p k)
      ((he k).contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hS)))
      (hzero k) (hderiv k) (hL k) v w
  have hvalue (x : Qa ℝ (Fin n)) (hx : x ∈ Metric.ball 0 ρ)
      (v w : Qa ℝ (Fin n)) :
      Tendsto (fun k => ((F (σ k)).metric 0).c7 (Φ (σ k)) x v w)
        atTop (𝓝 (B x v w)) := by
    have nQ := qO 0 {x} isCompact_singleton (singleton_subset_iff.mpr hx)
    have hz := (ContinuousMultilinearMap.uniformContinuous_eval_const
      (0 : Fin 0 → Qa ℝ (Fin n))).comp_tendstoUniformlyOn nQ
    have hconv : Tendsto
        (fun k => ((F (σ k)).metric 0).c7 (Φ (σ k)) x)
        atTop (𝓝 (B x)) := by
      simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
        hz.tendsto_at (mem_singleton x)
    exact ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto (B x v)).comp
      (((ContinuousLinearMap.apply ℝ
        (Qa ℝ (Fin n) →L[ℝ] ℝ) v).continuous.tendsto (B x)).comp hconv)
  have hB : EqOn B (fun _ : Qa ℝ (Fin n) => innerSL ℝ) (Metric.ball 0 ρ) := by
    intro x hx
    have hxn : ‖x‖ < S := by
      have hh : ‖x‖ < ρ := by simpa only [Metric.mem_ball, dist_zero_right] using hx
      linarith
    have hxS : x ∈ Metric.ball (0 : Qa ℝ (Fin n)) S := by
      simpa only [Metric.mem_ball, dist_zero_right] using hxn
    have htx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • x ∈ Metric.ball 0 S := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)).trans_lt
        (by simpa only [one_mul] using hxn)
    have hdiag (w : Qa ℝ (Fin n)) : B x w w = inner ℝ w w := by
      let err : ℝ → ℝ := fun ε =>
        let δ := (ε * ‖x‖ ^ 2) * Real.exp (max 1 (ε * ‖x‖ ^ 2)) / 6
        δ * (2 + δ) * ‖w‖ ^ 2
      have hbound (ε : ℝ) (hε : 0 < ε) : |B x w w - ‖w‖ ^ 2| ≤ err ε := by
        apply le_of_tendsto ((hvalue x hx w w).sub tendsto_const_nhds).abs
        filter_upwards [hσ.tendsto_atTop.eventually (avF ε hε)] with k hk
        exact ((F (σ k)).metric 0).nYJ
          ((F (σ k)).connection 0) (he (σ k)) (hnorm (σ k)) (ow (σ k)) hxS
          (fun t ht => hk _ (by
            change ((F (σ k)).metric 0).edist (p (σ k)) (Φ (σ k) (t • x)) <
              ENNReal.ofReal (2 * S)
            rw [hdist (σ k) (t • x) (htx t ht),
              ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)]
            have htn : ‖t • x‖ < S := by
              simpa only [Metric.mem_ball, dist_zero_right] using htx t ht
            linarith))
          (fun t ht => ((F (σ k)).metric 0).esR
            (p (σ k)) (L (σ k)) (hzero (σ k)) (hL (σ k))
            (hderiv (σ k)) (ow (σ k)) hxS ht) w
      have bZ3 : Continuous err := by dsimp [err]; fun_prop
      have helim : Tendsto (fun j : ℕ => err (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [err, zero_mul, zero_div, add_zero, mul_zero, Function.comp_def] using
          bZ3.continuousAt.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hz : |B x w w - ‖w‖ ^ 2| ≤ 0 :=
        ge_of_tendsto helim (Eventually.of_forall fun j => hbound _ (by positivity))
      rw [real_inner_self_eq_norm_sq]
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))
    have hsym (v w : Qa ℝ (Fin n)) : B x w v = B x v w := by
      apply tendsto_nhds_unique (hvalue x hx w v)
      apply (hvalue x hx v w).congr
      intro k
      exact ((F (σ k)).metric 0).symm (Φ (σ k) x) _ _
    ext v w
    have hp := hdiag (v + w)
    simp only [map_add, add_apply, inner_add_left, inner_add_right,
      hdiag, hsym, real_inner_comm w v] at hp
    rw [real_inner_comm v w] at hp
    change B x v w = inner ℝ v w
    linarith
  refine ⟨σ, hσ, ?_⟩
  intro m C hC hCρ
  apply (qO m C hC hCρ).congr_right
  intro x hx
  have iJ : B =ᶠ[𝓝 x] fun _ : Qa ℝ (Fin n) => innerSL ℝ :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (hCρ hx)) hB
  exact (iJ.iteratedFDeriv ℝ m).self_of_nhds
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Topology Manifold ContDiff Bundle
universe u
namespace PoincareMT.bY
theorem wvh
    {n : ℕ} {M : Type u} [Qc M] [T3Space M]
    [SecondCountableTopology M] [Qs M] [NoncompactSpace M]
    [Qf (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {a b D : ℝ} (hab : a < b) (hb : b ≤ 0) (x y : M)
    (hD : ((F.metric a).edist x y).toReal ≤ D) :
    (F.connection a).iQ x ≤ (n : ℝ) ^ 2 *
      ((F.connection b).aF y * Real.exp (D ^ 2 / (2 * (b - a)))) := by
  by_cases aBm : ∃ p : M, 0 < (F.connection 0).aF p
  · exact F.wpu
      hC hcomplete yZ hK hbound aBm hab hb x y hD
  have yP : ∀ z ∈ (univ : Set M), (F.connection 0).aF z ≤ 0 := by
    intro z _
    exact le_of_not_gt (fun hz => aBm ⟨z, hz⟩)
  have hflat := F.jL4
    hC hcomplete yZ hK hbound (le_refl 0) yP
    a (hab.le.trans hb) x (mem_univ x)
  have hscalar : 0 ≤ (F.connection b).aF y :=
    ((F.connection b).eay
      (hC.acO n M (F.metric b) (F.connection b)) y (yZ b hb y)).1
  exact (by simpa using hflat : (F.connection a).iQ x ≤ 0).trans
    (by positivity)
theorem wvi
    {n : ℕ} {M : ℕ → Type u} [∀ i, Qc (M i)] [∀ i, T3Space (M i)]
    [∀ i, SecondCountableTopology (M i)] [∀ i, Qs (M i)]
    [∀ i, NoncompactSpace (M i)]
    [∀ i, Qf (Qa ℝ (Fin n)) (M i)]
    [∀ i, Qi (𝓡 n) ∞ (M i)]
    (hC : ai0.{u}) (F : ∀ i, bY n (M i) (Iic 0))
    (hcomplete : ∀ i t, t ≤ 0 → mC ((F i).metric t))
    (yZ : ∀ i t, t ≤ 0 → ∀ x, ((F i).connection t).aaO x)
    (hbounded : ∀ i, ∃ K : ℝ, 0 ≤ K ∧
      ∀ t ≤ 0, ∀ x, ((F i).connection t).iQ x ≤ K)
    {a b D : ℝ} (hab : a < b) (hb : b ≤ 0)
    (y : ∀ i, M i) (B : ∀ i, Set (M i))
    (hscalar : Tendsto (fun i => ((F i).connection b).aF (y i)) atTop (𝓝 0))
    (azo : ∀ᶠ i in atTop, ∀ x ∈ B i, (((F i).metric a).edist x (y i)).toReal ≤ D) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x ∈ B i, ((F i).connection a).iQ x < ε := by
  have abE : Tendsto (fun i => (n : ℝ) ^ 2 *
      (((F i).connection b).aF (y i) * Real.exp (D ^ 2 / (2 * (b - a)))))
      atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using
      (hscalar.mul_const (Real.exp (D ^ 2 / (2 * (b - a))))).const_mul ((n : ℝ) ^ 2)
  intro ε hε
  filter_upwards [azo, abE.eventually_lt_const hε] with i hi cQ
  intro x hx
  obtain ⟨K, hK, hbound⟩ := hbounded i
  exact ((F i).wvh
    hC (hcomplete i) (yZ i) hK hbound hab hb x (y i) (hi x hx)).trans_lt cQ
end PoincareMT.bY
end
section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.bY
theorem wvc
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [NoncompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {κ : ℝ} (hκ : 0 < κ)
    (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤ (F.metric t).e6 ((F.metric t).ball x r))
    (hn : 1 ≤ n) (Q : ℝ) (hQ : 0 < Q) (t₀ : ℝ) (ht₀ : t₀ ≤ 0)
    (a : ℝ) (ha : a ≤ 0) (q : M) {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (hscalar : ∀ x ∈ ((F.aCg Q hQ t₀ ht₀).metric a).ball q (2 * r),
      ((F.aCg Q hQ t₀ ht₀).connection a).aF x ≤ A)
    (jg : (n : ℝ) ^ 2 * A ≤ r⁻¹ ^ 2) :
    let G := F.aCg Q hQ t₀ ht₀
    let ρ := RiemannianMetric.bz2 n ((n : ℝ) ^ 2 * A) r (κ * r ^ n)
    0 < ρ ∧ ρ < r ∧
      (∀ s ≤ a, ∀ x ∈ (G.metric a).ball q (2 * r),
        (G.connection s).iQ x ≤ (n : ℝ) ^ 2 * A) ∧
      ∃ L₀ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      ∃ Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞,
        Φ.source = Metric.ball 0 ρ ∧ Φ.target = (G.metric a).ball q ρ ∧ Φ 0 = q ∧
        (∀ v w, (G.metric a).c7 (extChartAt (𝓡 n) q).symm
          (extChartAt (𝓡 n) q q) (L₀ v) (L₀ w) = inner ℝ v w) ∧
        HasFDerivAt (fun w => extChartAt (𝓡 n) q (Φ w)) L₀.toContinuousLinearMap 0 ∧
        (∀ w ∈ Metric.ball 0 r,
          (G.metric a).og (fun t => Φ (t • w))
            {t : ℝ | t • w ∈ Metric.ball 0 r}) ∧
        ∀ w ∈ Metric.ball 0 ρ, (G.metric a).edist q (Φ w) = ENNReal.ofReal ‖w‖ := by
  let G := F.aCg Q hQ t₀ ht₀
  have htime (s : ℝ) (hs : s ≤ 0) : t₀ + s / Q ≤ 0 :=
    (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs hQ.le)).trans ht₀
  have aya : ∀ s ≤ a, ∀ x ∈ (G.metric a).ball q (2 * r),
      (G.connection s).iQ x ≤ (n : ℝ) ^ 2 * A := by
    intro s hs x hx
    have cgg : (G.connection s).aaO x :=
      F.cJk Q hQ t₀ _ _ _ s x
        (yZ _ (htime s (hs.trans ha)) x)
    apply ((G.connection s).b1X
      (hC.acO n M (G.metric s) (G.connection s)) x cgg).trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply le_trans _ (hscalar x hx)
    rw [dTw, dTw]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hQ.le)
    exact F.ioP hC hcomplete yZ hK hbound x
      (htime s (hs.trans ha)) (htime a ha)
      (by linarith [div_le_div_of_nonneg_right hs hQ.le])
  have cmX : mC (G.metric a) := by
    rw [cm0]
    exact cj3 _ Q hQ (hcomplete _ (htime a ha))
  have hcompact : IsCompact (closure ((G.metric a).ball q (2 * r))) := by
    let := (G.metric a).toMetricSpace
    let : ProperSpace M := (G.metric a).a0j cmX
    rw [← (G.metric a).toMetricSpace_ball]
    exact (isCompact_closedBall q (2 * r)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have z9 := F.wvO hC hcomplete
    yZ hK hbound ark Q hQ t₀ ht₀ a ha q hr
    (fun x hx => hscalar x (hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))) jg
  obtain ⟨hρ, hρr, lC⟩ :=
    (G.metric a).jnz (G.connection a) q
      hn (mul_nonneg (sq_nonneg _) hA) hr (mul_pos hκ (pow_pos hr n))
      hcompact (aya a le_rfl) z9
  exact ⟨hρ, hρr, aya, lC⟩
end PoincareMT.bY
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
namespace adL
theorem ioL
    {n : ℕ} {T' T : ℝ} {S : auw n T' T}
    (G : adL S) (hT : T' < 0 ∧ 0 < T) {K : ℝ}
    (hbound : ∀ A : ℝ, 0 < A → ∀ᶠ k in atTop,
      ∀ t ∈ Ioo T' T, ∀ x ∈ (S.flow k).awj t A,
        ((S.flow k).flow.connection t).iQ x ≤ K) :
    ∀ t ∈ Ioo T' T, ∀ x : G.f9.carrier,
      (G.m4.flow.connection t).iQ x ≤ K := by
  let : PreconnectedSpace G.f9.carrier :=
    ⟨G.f9.connected.isPreconnected⟩
  intro t ht x
  let g := G.m4.w9 t
  let A := (g.edist G.m4.base x).toReal + 1
  have hA : 0 < A := by dsimp only [A]; positivity
  have hx : x ∈ G.m4.awj t A := by
    change g.edist G.m4.base x < ENNReal.ofReal A
    rw [← ENNReal.ofReal_toReal (g.edist_ne_top G.m4.base x)]
    exact ENNReal.ofReal_lt_ofReal_iff hA |>.mpr (by dsimp only [A]; linarith)
  apply le_of_tendsto (G.gDE t ht x)
  filter_upwards [G.ahP.tendsto_atTop.eventually
    (hbound (2 * A) (by positivity)), G.lHl hT ht hx] with k hk hxk
  exact hk t ht _ hxk
end adL
namespace bY
end bY
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.awI
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
variable {M : Type u} [Qc M]
  [Qf (Qa ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  [Qv M] [Jb M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qs M]
  {K : oz 3 M} {S : afq K}
theorem zhb
    (hC : kD.{u}) (L : awI S)
    (hbound : ∀ t : ℝ, t < 0 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : L.convergence.limit.carrier.carrier,
        |(L.convergence.limit.flow.connection t).iQ x| ≤ B)
    (a b : ℝ) (hb : b < 0) (s : ℝ) (hs : s ∈ Icc a b)
    (x : L.convergence.limit.carrier.carrier) :
    ∃ Kc : Set L.convergence.limit.carrier.carrier, Qn Kc ∧
      ∀ (I : Set ℝ), IsOpen I → Convex ℝ I → s ∈ I →
      ∀ (γ : ℝ → L.convergence.limit.carrier.carrier), γ s = x →
        Qe 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ I →
        (∀ t ∈ I, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) γ t
          ((1 : ℝ →L[ℝ] ℝ).smulRight
            (-((L.convergence.limit.flow.connection t).gradient
              (fun y => L.potential (y, t)) (γ t))))) →
        ∀ t ∈ I ∩ Icc a b, γ t ∈ Kc := by
  let : Qs L.convergence.limit.carrier.carrier :=
    connectedSpace_iff_univ.mpr L.convergence.limit.carrier.connected
  obtain ⟨A, hA, hgrowth⟩ := L.zhc
    hC hbound a b hb s hs
  exact (L.convergence.limit.flow.metric s).nX1
    (L.convergence.limit.complete s (hs.2.trans_lt hb)) L.convergence.limit.base x
    hs hA.le hgrowth
end PoincareMT.awI
end
