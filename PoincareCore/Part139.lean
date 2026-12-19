/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Instances.Sign
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Order.Fin.Tuple
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.SetTheory.Cardinal.NatCard
import PoincareCore.Part130
import PoincareCore.Part132
import PoincareCore.Part133
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => DecidableEq
local notation:max "Qf" => Continuous
local notation:max "Qg" => IsCompact
local notation:max "Qh" => AddCircle
local notation:max "Qi" => EuclideanSpace
local notation:max "Qj" => ContinuousOn
local notation:max "Qk" => LocallyCompactSpace
local notation:max "Ql" => StrictMono
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := Qi Real (Fin 2)
private abbrev E3 := Qi Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
private theorem mqW
    {g : E2 → E2} {U : Set E2} (hU : IsOpen U) (hg : ContDiffOn Real ∞ g U)
    (h0 : 0 ∈ U) (hbij : Bijective (fderiv Real g 0)) :
    ∃ r > 0, closedBall (0 : E2) r ⊆ U ∧
      ∃ G : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
        ∀ x ∈ closedBall (0 : E2) r, G x = g x := by
  let L := ContinuousLinearEquiv.ofBijective (fderiv Real g 0)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have hg0 : ContDiffAt Real ∞ g 0 := hg.contDiffAt (hU.mem_nhds h0)
  have hd : HasFDerivAt g L.toContinuousLinearMap 0 :=
    (hg0.differentiableAt (by simp)).hasFDerivAt
  let Q := hg0.toOpenPartialHomeomorph g hd (by simp)
  let V := U ∩ (fderiv Real g) ⁻¹'
    range (fun B : E2 ≃L[Real] E2 => B.toContinuousLinearMap)
  have hV : IsOpen V :=
    (hg.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU
      ContinuousLinearEquiv.isOpen
  have h0V : (0 : E2) ∈ V := ⟨h0, L, rfl⟩
  have hloc : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ g V := by
    apply Poincare.emz hV
      (hg.mono inter_subset_left).contMDiffOn
    rintro x ⟨_, B, hB⟩
    rw [mfderiv_eq_fderiv, ← hB]
    exact B.bijective
  have h0Q : (0 : E2) ∈ Q.source := hg0.mem_toOpenPartialHomeomorph_source hd (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hV.inter Q.open_source).mem_nhds ⟨h0V, h0Q⟩)
  obtain ⟨G, hG⟩ := iHj hr g
    (fun x hx y hy hxy => Q.injOn (hball hx).2 (hball hy).2 hxy)
    (fun x hx => hloc ⟨x, (hball hx).1⟩)
  exact ⟨r, hr, fun x hx => (hball hx).1.1, G, hG⟩
theorem gN4
    {f : S2 → E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {v : E3} (hv : ‖v‖ = 1) (p : S2)
    (hp : mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (f q)) p = 0)
    (e : Qb E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (σ : Fin 2 → Real)
    (zF : ∀ x ∈ e.source, inner Real v (f (e x)) =
      inner Real v (f p) + ∑ i : Fin 2, σ i * x i ^ 2) :
    ∃ J : E2 ≃ₗᵢ[Real] (Real ∙ v)ᗮ, ∃ r > 0,
      closedBall (0 : E2) r ⊆ e.source ∧
      ∃ A : Diffeomorph 𝓘(Real, (Real ∙ v)ᗮ) 𝓘(Real, (Real ∙ v)ᗮ)
          (Real ∙ v)ᗮ (Real ∙ v)ᗮ ∞,
      ∃ D : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y, inner Real v (D y) = inner Real v y) ∧
        (∀ (t : Real) (x : (Real ∙ v)ᗮ),
          D (t • v + (x : E3)) = t • v + (A x : E3)) ∧
        ∀ x ∈ closedBall (0 : E2) r,
          D (f (e x)) = (J x : E3) +
            (inner Real v (f p) + ∑ i : Fin 2, σ i * x i ^ 2) • v := by
  let J : E2 ≃ₗᵢ[Real] (Real ∙ v)ᗮ :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (by
      intro heq
      simp [heq] at hv)).repr.symm
  let g : E2 → E2 := fun x => J.symm ((Real ∙ v)ᗮ.orthogonalProjectionOnto (f (e x)))
  have hg : ContDiffOn Real ∞ g e.source :=
    J.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      ((Real ∙ v)ᗮ.orthogonalProjectionOnto.contDiff.comp_contDiffOn
        (hf.contMDiff.comp_contMDiffOn he).contDiffOn)
  obtain ⟨r, hr, hrs, G, hG⟩ := mqW e.open_source hg he0
    (zI9 hf hv p hp e he0 hep he hei J)
  let H := J.toContinuousLinearEquiv.toDiffeomorph
  let A := (H.symm.trans G.symm).trans H
  let D := Poincare.Geometry.Euclidean.agE hv 0 1 one_ne_zero A
  refine ⟨J, r, hr, hrs, A, D, ?_, ?_, ?_⟩
  · intro y
    simpa [D] using
      Poincare.Geometry.Euclidean.bKP hv 0 1 one_ne_zero A y
  · intro t x
    change Poincare.Geometry.Euclidean.agE hv 0 1 one_ne_zero A _ = _
    simp [Poincare.Geometry.Euclidean.bgG,
      inner_add_right, inner_smul_right, hv,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property]
  · intro x hx
    have hA : A ((Real ∙ v)ᗮ.orthogonalProjectionOnto (f (e x))) = J x := by
      change J (G.symm (g x)) = J x
      rw [← hG x hx, G.symm_apply_apply]
    rw [show D (f (e x)) = _ from
      Poincare.Geometry.Euclidean.bgG hv 0 1 one_ne_zero A (f (e x)),
      hA, zF x (hrs hx)]
    simp only [one_mul, zero_add, add_comm]
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Reverse
private abbrev E2 := Qi Real (Fin 2)
private abbrev E3 := Qi Real (Fin 3)
open Poincare.Geometry.Euclidean
theorem qzg
    {v : E3} (c s : Real)
    (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (g : E2 → E3) {R : Real} (hR : 1 ≤ R) (retained : Set E3)
    (hmark : g '' closedBall (0 : E2) R ⊆ F '' sphere (0 : E3) 1)
    (zTY : g '' closedBall (0 : E2) R ⊆
      (g '' closedBall (0 : E2) 1) ∪ retained)
    (hstrict : ∀ y ∈ (F '' sphere (0 : E3) 1) \ (g '' closedBall (0 : E2) R),
      (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' ball 0 1)
    (hbound : ∀ y ∈ F '' closedBall (0 : E3) 1,
      (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' closedBall 0 1 ∧
      |inner Real v y - c| ≤ 2 * |s|)
    (aSe : ∀ y ∈ retained,
      (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' closedBall 0 1 →
      |inner Real v y - c| ≤ 2 * |s| →
      (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' sphere 0 1) :
    (F '' sphere (0 : E3) 1) ∩ ((g '' closedBall (0 : E2) 1) ∪ retained) =
      g '' closedBall (0 : E2) R := by
  apply Subset.antisymm
  · rintro y ⟨hyF, hyg | hyr⟩
    · exact image_mono (closedBall_subset_closedBall hR) hyg
    · by_contra hn
      have a5s := hstrict y ⟨hyF, hn⟩
      have hbounds := hbound y (image_mono sphere_subset_closedBall hyF)
      have jVL := aSe y hyr hbounds.1 hbounds.2
      obtain ⟨x, hx, hxy⟩ := a5s
      obtain ⟨z, hz, hzy⟩ := jVL
      have hxz := A.injective (hxy.trans hzy.symm)
      subst z
      exact (ne_of_lt (mem_ball_zero_iff.mp hx)) (mem_sphere_zero_iff_norm.mp hz)
  · intro y hy
    exact ⟨hmark hy, zTY hy⟩
end Poincare.Manifold.kG.Reverse
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.cob
private abbrev E2 := Qi Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
theorem zv2
    (f : S1 → S1) (p : S1)
    (hf : IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ f p) :
    ∃ q : Diffeomorph (𝓡 1) (𝓡 1) S1 S1 ∞, (q : S1 → S1) =ᶠ[𝓝 p] f := by
  obtain ⟨P, hp, hPf⟩ := hf
  let R : E2 ≃ₗᵢ[Real] E2 := (Real ∙ ((f p : E2) - (p : E2)))ᗮ.reflection
  let D := iGU R.toContinuousLinearEquiv
  have hD : D (f p) = p := by
    apply Subtype.ext
    rw [zv3]
    exact Submodule.reflection_sub (by simp)
  let d := Hemisphere.chart (norm_eq_of_mem_sphere p)
  have hd0 : d 0 = p := Subtype.ext (Hemisphere.cvM (norm_eq_of_mem_sphere p))
  let e := (d.trans P.toOpenPartialHomeomorph).trans D.toHomeomorph.toOpenPartialHomeomorph
  have he0 : (0 : Hemisphere.Plane (p : E2)) ∈ e.source := by
    refine ⟨⟨mem_univ _, ?_⟩, mem_univ _⟩
    change d 0 ∈ P.source
    rw [hd0]
    exact hp
  have he : ContMDiffOn 𝓘(Real, Hemisphere.Plane (p : E2)) (𝓡 1) ∞ e e.source :=
    D.contMDiff.comp_contMDiffOn ((P.contMDiffOn.comp
      (Hemisphere.j5c (norm_eq_of_mem_sphere p)).contMDiffOn
      inter_subset_right).mono inter_subset_left)
  have hei : ContMDiffOn (𝓡 1) 𝓘(Real, Hemisphere.Plane (p : E2)) ∞ e.symm e.target := by
    have hPi : ContMDiffOn (𝓡 1) (𝓡 1) ∞ (fun y => P.symm (D.symm y)) e.target :=
      P.symm.contMDiffOn.comp D.symm.contMDiff.contMDiffOn (fun _ hy => hy.2.1)
    exact (Hemisphere.contMDiffOn_chart_symm (norm_eq_of_mem_sphere p)).comp hPi
      (fun _ hy => hy.2.2)
  have hcenter : e 0 = d 0 := by
    change D (P (d 0)) = d 0
    rw [hd0, ← hPf hp, hD]
  obtain ⟨r, hr, L, _, _, _, dQ, _, _, _, _, aaV⟩ :=
    mpn e d he hei
      (Hemisphere.j5c (norm_eq_of_mem_sphere p)).contMDiffOn
      (Hemisphere.contMDiffOn_chart_symm (norm_eq_of_mem_sphere p))
      he0 (mem_univ _) hcenter
  let N := iGU (Hemisphere.ezq p L)
  let q := (N.trans (dQ 1).symm).trans D.symm
  have qoA : p ∈ d.target := by simpa only [hd0] using d.map_source (mem_univ 0)
  have bzI : d.symm p = 0 := by simpa only [hd0] using d.left_inv (mem_univ 0)
  have iJ : ∀ᶠ y in 𝓝 p, d.symm y ∈ ball (0 : Hemisphere.Plane (p : E2)) r := by
    have hc := d.continuousOn_symm.continuousAt (d.open_target.mem_nhds qoA)
    exact hc.preimage_mem_nhds (by rw [bzI]; exact ball_mem_nhds 0 hr)
  refine ⟨q, ?_⟩
  filter_upwards [d.open_target.mem_nhds qoA, P.open_source.mem_nhds hp, iJ]
    with y hyd hyp hyr
  have azk := ball_subset_closedBall hyr
  have aR1 := aaV (d.symm y) azk
  have heval : e (d.symm y) = D (f y) := by
    change D (P (d (d.symm y))) = D (f y)
    rw [d.right_inv hyd, ← hPf hyp]
  have hN : N y = d (L (d.symm y)) := by
    calc
      N y = N (d (d.symm y)) := congrArg N (d.right_inv hyd).symm
      _ = d (L (d.symm y)) := zv4 p L (d.symm y)
  apply D.injective
  change D (D.symm ((dQ 1).symm (N y))) = D (f y)
  rw [D.apply_symm_apply]
  apply (dQ 1).injective
  change dQ 1 ((dQ 1).symm (N y)) = dQ 1 (D (f y))
  rw [(dQ 1).apply_symm_apply, hN]
  exact (heval ▸ aR1).symm
end Poincare.Manifold.kG.cob
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qa E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] {n : ℕ}
theorem zvk
    (e : ℂ ≃ₗᵢ[ℝ] E) (o : Orientation ℝ E (Fin 2))
    {p : Polygon E (n + 4)} (hp : amq p)
    (hmid : p (Fin.last (n + 3)) =
      midpoint ℝ (p (Fin.last (n + 2)).castSucc) (p 0)) :
    ∃ d : ℝ, 0 < d ∧ d < 1 / 8 ∧
      ∀ δ : ℝ, 0 < δ → δ < d → ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ →
        (∀ s, δ ≤ |s| → ρ s = |s|) →
        (∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ) → (∀ s, |deriv ρ s| ≤ 1) →
        ∃ F : E ≃ₘ[ℝ] E,
          (∃ K : Set E, Qg K ∧ ∀ x ∉ K, F x = x) ∧
          F '' range (aL6 ρ p) =
            range (aL6 ρ (cvN p (Fin.last (n + 3)))) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by
    rw [show Module.finrank ℝ E = 2 from Fact.out]
    norm_num)
  obtain ⟨η, hη, aeF⟩ := zvE e o hp
  let B : ℝ := (∑ i : Fin (n + 4), ‖p i‖) + 1
  have hB0 : 0 < B := by
    dsimp [B]
    positivity
  have hB (i : Fin (n + 4)) : ‖p i‖ ≤ B := by
    have hi : ‖p i‖ ≤ ∑ j : Fin (n + 4), ‖p j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (p j)) (Finset.mem_univ i)
    dsimp [B]
    linarith
  let d : ℝ := min (1 / 16) (η / (6 * B))
  have hd : 0 < d := lt_min (by norm_num) (div_pos hη (by positivity))
  have aZL : d < 1 / 8 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨d, hd, aZL, ?_⟩
  intro δ hδ hδd ρ hρ htail hbound hder
  have aqC : δ < 1 / 8 := hδd.trans aZL
  have kF : δ < 1 / 2 := by linarith
  have zL : 3 * δ * B < η := by
    have hlt : δ < η / (6 * B) := hδd.trans_le (min_le_right _ _)
    have hmul := (lt_div_iff₀ (show 0 < 6 * B by positivity)).mp hlt
    nlinarith [mul_pos hδ hB0]
  let q := cvN p (Fin.last (n + 3))
  let α := aL6 ρ p
  let β := fun t => aL6 ρ q (aQK ρ (n + 4) t)
  have hα : ContDiff ℝ ∞ α :=
    mpg p hδ kF htail hbound hρ
  have hq : ContDiff ℝ ∞ (aL6 ρ q) :=
    mpg q hδ kF htail hbound hρ
  have lB := j5p (n + 4) hδ kF htail hbound hρ
  have hβ : ContDiff ℝ ∞ β := hq.comp lB
  have fqL : Periodic α (n + 4 : ℕ) := iGN ρ p
  have ezt : Periodic β (n + 4 : ℕ) := by
    intro t
    dsimp [β]
    rw [qoi ρ (show 0 < n + 4 by omega)]
    have heq : aQK ρ (n + 4) t + ((n + 4 : ℕ) : ℝ) - 1 =
        aQK ρ (n + 4) t + ((n + 3 : ℕ) : ℝ) := by push_cast; ring
    rw [heq]
    exact iGN ρ q _
  have mph (t : ℝ) (_ht : t ∈ Icc 0 ((n + 4 : ℕ) : ℝ)) :
      dist (α t) (anj p t) < η := by
    exact (mo0 p hδ kF htail hbound hB t).trans_lt (by
      nlinarith [mul_pos hδ hB0])
  have mpi (t : ℝ) (ht : t ∈ Icc 0 ((n + 4 : ℕ) : ℝ)) :
      dist (β t) (anj p t) < η :=
    (zvD p hmid hδ kF htail hbound hρ hder hB ht).trans_lt zL
  have ko : ∀ i : ℤ, ∃ ℓ : E →L[ℝ] ℝ, ∀ t : ℝ, |t - (i : ℝ)| < 3 / 4 →
      0 < ℓ (deriv α t) ∧ 0 < ℓ (deriv β t) := by
    apply zvF
      (n := n + 4) (by omega) (hα.differentiable (by simp)) (hβ.differentiable (by simp)) fqL ezt
    intro i hi hin
    exact zvG hp hmid
      hδ aqC htail hbound hρ hder i hi (by exact_mod_cast hin)
  obtain ⟨F, dWa, hF⟩ := aeF α β hα hβ fqL ezt mph mpi ko
  refine ⟨F, dWa, hF.trans ?_⟩
  have hsurj := qoj (N := n + 4) (by omega) hδ kF htail hbound hρ
  change range ((aL6 ρ q) ∘ aQK ρ (n + 4)) =
    range (aL6 ρ q)
  exact hsurj.range_comp _
end Poincare.Manifold.kG.Plane
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.abyk
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qb X V3} {L W : Set X}
    (hL : j3 e L) (hW : IsOpen W) (hconn : IsConnected (W \ L))
    {a b : X} (ha : a ∈ frontier L) (haW : a ∈ W)
    (hb : b ∈ frontier L) (hbW : b ∈ W) (hab : a ≠ b) :
    ∃ q : ℝ → X, e5 e q (Icc (0 : ℝ) 1) ∧
      InjOn q (Icc (0 : ℝ) 1) ∧ q 0 = a ∧ q 1 = b ∧
      MapsTo q (Icc (0 : ℝ) 1) W ∧
      ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ L ↔ t = 0 ∨ t = 1 := by
  classical
  let := ChartedSpace.cwj e hL.cover
  let : Qk X := ChartedSpace.locallyCompactSpace V3 X
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨qa, hqa, rfn, rfo, rfp⟩ := hL.rfq hW ha haW
  obtain ⟨qb, hqb, rfr, rfs, rft⟩ := hL.rfq hW hb hbW
  have hqa1 : qa 1 ∈ W \ L :=
    ⟨rfo hone, fun h => one_ne_zero ((rfp 1 hone).mp h)⟩
  have hqb1 : qb 1 ∈ W \ L :=
    ⟨rfs hone, fun h => one_ne_zero ((rft 1 hone).mp h)⟩
  obtain ⟨qm, hqm, hqm0, gmH, rfu⟩ :=
    OpenPartialHomeomorph.abxP e hL.compatible hL.cover
      (hW.sdiff hL.closed) hconn hqa1 hqb1
  let pa : Path a (qa 1) := Path.ofLine hqa.continuousOn rfn rfl
  let pb : Path b (qb 1) := Path.ofLine hqb.continuousOn rfr rfl
  let pm : Path (qa 1) (qb 1) := Path.ofLine hqm.continuousOn hqm0 gmH
  have hpa : e5 e pa.extend (Icc (0 : ℝ) 1) :=
    hqa.congr (fun _ ht => (pa.extend_apply ht).symm)
  have hpb : e5 e pb.extend (Icc (0 : ℝ) 1) :=
    hqb.congr (fun _ ht => (pb.extend_apply ht).symm)
  have hpm : e5 e pm.extend (Icc (0 : ℝ) 1) :=
    hqm.congr (fun _ ht => (pm.extend_apply ht).symm)
  let p : Path a b := (pa.trans pm).trans pb.symm
  have hp : e5 e p.extend (Icc (0 : ℝ) 1) :=
    (pa.trans pm).rdU hL.cover hL.compatible pb.symm
      (pa.rdU hL.cover hL.compatible pm hpa hpm)
      (pb.rdT hpb)
  have himage : p.extend '' Icc (0 : ℝ) 1 = (_root_.Set.range pa ∪ _root_.Set.range pm) ∪ _root_.Set.range pb := by
    rw [p.image_extend_of_subset subset_rfl]
    change _root_.Set.range ((pa.trans pm).trans pb.symm) = _
    rw [Path.trans_range, Path.trans_range, Path.symm_range]
  have hpW : p.extend '' Icc (0 : ℝ) 1 ⊆ W := by
    rw [himage]
    rintro y ((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · exact rfo t.property
    · exact (rfu t.property).1
    · exact rfs t.property
  have kS {y : X} (hy : y ∈ p.extend '' Icc (0 : ℝ) 1)
      (hyL : y ∈ L) : y = a ∨ y = b := by
    rw [himage] at hy
    rcases hy with ((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · left
      have ht := (rfp t t.property).mp hyL
      change qa t = a
      rw [ht, rfn]
    · exact False.elim ((rfu t.property).2 hyL)
    · right
      have ht := (rft t t.property).mp hyL
      change qb t = b
      rw [ht, rfr]
  have hI := aa2 (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hI
  have a89 : IsConnected K.space := by
    rw [hKs]
    exact isConnected_Icc zero_le_one
  have hpK : e5 e p.extend K.space := hKs.symm ▸ hp
  have hpne : p.extend 0 ≠ p.extend 1 := by
    simpa only [p.extend_zero, p.extend_one] using hab
  obtain ⟨q, hq, hqi, hq0, hq1, bg8⟩ :=
    OpenPartialHomeomorph.abyq e hL.compatible
      hL.cover K hK a89 hpK (hKs.symm.subset hzero) (hKs.symm.subset hone) hpne
  have dmQ : q 0 = a := hq0.trans p.extend_zero
  have dQi : q 1 = b := hq1.trans p.extend_one
  have d9K : q '' Icc (0 : ℝ) 1 ⊆ p.extend '' Icc (0 : ℝ) 1 := by
    simpa only [hKs] using bg8
  refine ⟨q, hq, hqi, dmQ, dQi, fun _ ht => hpW (d9K ⟨_, ht, rfl⟩), ?_⟩
  intro t ht
  constructor
  · intro hqt
    rcases kS (d9K ⟨t, ht, rfl⟩) hqt with h | h
    · exact Or.inl (hqi ht hzero (h.trans dmQ.symm))
    · exact Or.inr (hqi ht hone (h.trans dQi.symm))
  · rintro (rfl | rfl)
    · rw [dmQ]
      exact hL.closed.frontier_subset ha
    · rw [dQi]
      exact hL.closed.frontier_subset hb
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.abwm
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qb X V3} {D W : Set X}
    (hD : Qg D) (heW : j3 e W)
    (mD : ∀ x ∈ frontier D ∩ frontier W,
      ∃ B : Qb X V3,
        x ∈ B.source ∧ B x = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz V3) ∧
        (∀ y ∈ B.source, y ∈ frontier D ↔ B y 0 = 0) ∧
        ∀ y ∈ B.source, y ∈ frontier W ↔ B y 1 = 0) :
    ∃ K V : Set X, Qg K ∧ j3 e K ∧ K ⊆ W ∧
      IsOpen V ∧ frontier D ∩ W ⊆ V ∧
      K ∩ V = W ∩ V ∧
      (∀ x ∈ V, x ∈ frontier K ↔ x ∈ frontier W) ∧
      frontier D ∩ K = frontier D ∩ W ∧
      frontier D ∩ frontier K = frontier D ∩ frontier W ∧
      ∀ x ∈ frontier D ∩ frontier K,
        ∃ B : Qb X V3,
          x ∈ B.source ∧ B x = 0 ∧
          (∀ i, (e i).symm.trans B ∈ jz V3) ∧
          (∀ y ∈ B.source, y ∈ frontier D ↔ B y 0 = 0) ∧
          ∀ y ∈ B.source, y ∈ frontier K ↔ B y 1 = 0 := by
  let S := frontier D ∩ W
  have hS : Qg S :=
    (hD.of_isClosed_subset isClosed_frontier hD.isClosed.frontier_subset).inter_right heW.closed
  obtain ⟨K, V, hK, heK, hSK, hKW, hV, hSV, _, hKV, cW, _⟩ :=
    heW.mJL hS inter_subset_right isOpen_univ (subset_univ _)
  have eXW : K ⊆ W := hKW.trans inter_subset_left
  have awY : frontier D ∩ K = S := by
    apply Subset.antisymm
    · exact fun x hx => ⟨hx.1, eXW hx.2⟩
    · exact fun x hx => ⟨hx.1, hSK hx⟩
  have a80 (x : X) (hx : x ∈ V) : x ∈ frontier K ↔ x ∈ frontier W := by
    constructor
    · exact fun h => (cW.subset ⟨h, hx⟩).1
    · exact fun h => (cW.symm.subset ⟨h, hx⟩).1
  have ajN : frontier D ∩ frontier K = frontier D ∩ frontier W := by
    apply Subset.antisymm
    · intro x hx
      have hxS : x ∈ S := ⟨hx.1, eXW (heK.closed.frontier_subset hx.2)⟩
      exact ⟨hx.1, (a80 x (hSV hxS)).mp hx.2⟩
    · intro x hx
      have hxS : x ∈ S := ⟨hx.1, heW.closed.frontier_subset hx.2⟩
      exact ⟨hx.1, (a80 x (hSV hxS)).mpr hx.2⟩
  refine ⟨K, V, hK, heK, eXW, hV, hSV, hKV, a80, awY, ajN, ?_⟩
  intro x hx
  have hx' := ajN.subset hx
  have hxV := hSV (show x ∈ S from ⟨hx'.1, heW.closed.frontier_subset hx'.2⟩)
  obtain ⟨B, hxB, hBx, lV, abwn, kLW⟩ := mD x hx'
  refine ⟨B.restrOpen V hV, ⟨hxB, hxV⟩, hBx, ?_, ?_, ?_⟩
  · intro i
    exact (e i).blG B (lV i) hV
  · intro y hy
    exact abwn y hy.1
  · intro y hy
    exact (a80 y hy.2).trans (kLW y hy.1)
end PoincareMT.aY
end
section
open Set
namespace Geometry.SimplicialComplex.azB
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qe E] (T : azB E)
theorem iWO {s : Finset E}
    (_hs : s ∈ (T.marked 2).faces) (hscard : s.card = 2)
    (hsQ : s ∈ (T.marked 3).faces) :
    ∃ t ∈ (T.marked 2).faces, s ⊆ t ∧ t.card = 3 ∧
      ∀ v ∈ (T.marked 2).faces, s ⊆ v → v.card = 3 → v = t := by
  have hcount := T.abwB hsQ hscard
  rw [(T.marked 2).a7d, hscard] at hcount
  obtain ⟨t, heq⟩ := ncard_eq_one.mp hcount
  have ht : t ∈ {u : Finset E | u ∈ (T.marked 2).faces ∧ u.card = 3 ∧ s ⊆ u} :=
    heq.symm.subset rfl
  exact ⟨t, ht.1, ht.2.2, ht.2.1, fun v hv hsv hvc ↦ heq.subset ⟨hv, hvc, hsv⟩⟩
theorem iWQ {s : Finset E}
    (hs : s ∈ (T.marked 2).faces) (hscard : s.card = 2)
    (hsQ : s ∉ (T.marked 3).faces) :
    ∃ t ∈ (T.marked 2).faces, ∃ v ∈ (T.marked 2).faces,
      s ⊆ t ∧ s ⊆ v ∧ t.card = 3 ∧ v.card = 3 ∧ t ≠ v ∧
      ∀ u ∈ (T.marked 2).faces, s ⊆ u → u.card = 3 → u = t ∨ u = v := by
  have hcount := T.abwD hs hscard hsQ
  rw [(T.marked 2).a7d, hscard] at hcount
  obtain ⟨t, v, htv, heq⟩ := ncard_eq_two.mp hcount
  have ht : t ∈ {u : Finset E | u ∈ (T.marked 2).faces ∧ u.card = 3 ∧ s ⊆ u} :=
    heq.symm.subset (Or.inl rfl)
  have hv : v ∈ {u : Finset E | u ∈ (T.marked 2).faces ∧ u.card = 3 ∧ s ⊆ u} :=
    heq.symm.subset (Or.inr rfl)
  exact ⟨t, ht.1, v, hv.1, ht.2.2, hv.2.2, ht.2.1, hv.2.1, htv,
    fun u hu hsu huc ↦ heq.subset ⟨hu, huc, hsu⟩⟩
open Classical in
theorem kmr {s : Finset E} (hs : s ∈ (T.marked 3).faces)
    (hscard : s.card = 2) :
    let : Fintype (T.marked 3).faces := (T.aDd 3).fintype
    ((T.marked 3).m6 s).space = {s.centroid ℝ id} := by
  classical
  let : Fintype (T.marked 3).faces := (T.aDd 3).fintype
  apply (T.marked 3).e12 hs
  intro t ht hst
  exact (Finset.eq_of_subset_of_card_le hst (by
    rw [hscard]
    exact T.m1e ht)).symm
theorem gbp {s : Finset E} (hs : s ∈ (T.marked 2).faces)
    (hscard : s.card = 2) :
    ∃ a z : E, a ≠ z ∧
      c8 ℝ (T.ad3 s ∩ (T.marked 2).space) {a, z} ∧
      T.ak6 s ∩ (T.marked 2).space = {a, z} := by
  classical
  let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
  let : Fintype (T.marked 3).faces := (T.aDd 3).fintype
  let L := (T.marked 2).m6 s
  let B := (T.marked 3).m6 s
  let cs := s.centroid ℝ id
  have hzero : T.ad3 s ∩ (T.marked 2).space = L.space := T.fwQ s
  have lW : T.ak6 s ∩ (T.marked 2).space =
      (L.link cs).space ∪ B.space := T.abxa hs
  have hbound : ∀ v ∈ (T.marked 2).faces, v.card ≤ 2 + 1 :=
    fun _ hv ↦ T.gWv hv
  by_cases hsQ : s ∈ (T.marked 3).faces
  · obtain ⟨t, ht, hst, htc, hunique⟩ := T.iWO hs hscard hsQ
    have hpair := (T.marked 2).gRH
      hbound hs ht hscard htc hst hunique
    have hB : B.space = {cs} := T.kmr hsQ hscard
    have hne : cs ≠ t.centroid ℝ id := by
      intro he
      have heq : (⟨s, hs⟩ : (T.marked 2).faces) = ⟨t, ht⟩ :=
        (T.marked 2).aGt he
      have hst' : s = t := congrArg Subtype.val heq
      rw [hst', htc] at hscard
      omega
    refine ⟨cs, t.centroid ℝ id, hne, ?_, ?_⟩
    · rw [hzero]
      exact hpair.2.1
    · rw [lW, hpair.2.2, hB]
      ext x
      simp only [mem_union, mem_insert_iff, mem_singleton_iff]
      tauto
  · obtain ⟨t, ht, v, hv, hst, hsv, htc, hvc, htv, k9⟩ :=
      T.iWQ hs hscard hsQ
    have hpair := (T.marked 2).dgQ
      hbound hs ht hv hscard htc hvc hst hsv htv k9
    have ace := (T.marked 2).ef6
      hbound hs ht hv hscard htc hvc hst hsv k9
    have hB : B.space = ∅ :=
      (T.marked 3).bh1
        ((T.marked 2).nonempty_of_mem_faces hs) hsQ
    have hne : t.centroid ℝ id ≠ v.centroid ℝ id := by
      intro he
      have heq : (⟨t, ht⟩ : (T.marked 2).faces) = ⟨v, hv⟩ :=
        (T.marked 2).aGt he
      exact htv (congrArg Subtype.val heq)
    refine ⟨t.centroid ℝ id, v.centroid ℝ id, hne, ?_, ?_⟩
    · rw [hzero]
      exact hpair.1
    · rw [lW, ace, hB, union_empty]
theorem duT {s : Finset E}
    (hs : s ∈ (T.marked 2).faces) (hcard : s.card = 2) (hsB : s ∈ (T.marked 1).faces) :
    (T.ad3 s ∩ (T.marked 2).space) ∩ (T.marked 1).space =
      {s.centroid ℝ id} := by
  classical
  let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
  let : Fintype (T.marked 3).faces := (T.aDd 3).fintype
  rw [T.fwQ, T.kmh]
  exact T.kmr ((T.iWv hs).mp hsB) hcard
end Geometry.SimplicialComplex.azB
end
section
open Set
namespace Geometry.SimplicialComplex.azB
variable {E : Type*} [Qa E] [Qc ℝ E] [Qe E]
  (T : azB E)
def height (p : (T.marked 2).vertices) (x : E) : ℝ := (T.chart p x).2
theorem iXn (p : (T.marked 2).vertices) :
    (T.ambient.jZ p).n9 (T.height p) :=
  (T.bBx p).postcomp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap
theorem m1z (p : (T.marked 2).vertices) :
    Qj (T.height p) (T.ambient.jZ p).space :=
  (T.iXn p).continuousOn (bnr T.finite p)
theorem dZP (p : (T.marked 2).vertices)
    {s : Finset E} (hps : (p : E) ∈ s) : Qj (T.height p) (T.ad3 s) :=
  (T.m1z p).mono (T.cEk p hps)
theorem height_eq_zero_iff (p : (T.marked 2).vertices) {x : E}
    (hx : x ∈ (T.ambient.jZ p).space) (hxR : x ∈ (T.marked 0).space) :
    T.height p x = 0 ↔ x ∈ (T.marked 2).space := by
  exact ⟨fun h => (T.e3X p x hx).mpr ⟨hxR, h⟩,
    fun h => ((T.e3X p x hx).mp h).2⟩
theorem cpQ (p : (T.marked 2).vertices)
    {s : Finset E} (hps : (p : E) ∈ s) {x : E} (hx : x ∈ T.ad3 s) :
    T.height p x = 0 ↔ x ∈ (T.marked 2).space :=
  T.height_eq_zero_iff p (T.cEk p hps hx) hx.2
theorem eiR (p q : (T.marked 2).vertices)
    {s : Finset E} (hps : (p : E) ∈ s) (hqs : (q : E) ∈ s) :
    (T.ad3 s ∩ {x | 0 ≤ T.height p x} =
      T.ad3 s ∩ {x | 0 ≤ T.height q x}) ∧
    (T.ad3 s ∩ {x | T.height p x ≤ 0} =
      T.ad3 s ∩ {x | T.height q x ≤ 0}) := by
  constructor
  · ext x
    exact and_congr_right (fun hx => T.iWy p q x
      (T.cEk p hps hx) (T.cEk q hqs hx))
  · ext x
    exact and_congr_right (fun hx => T.m1f p q
      (T.cEk p hps hx) (T.cEk q hqs hx))
end Geometry.SimplicialComplex.azB
end
section
open Set
namespace Geometry.SimplicialComplex.azB
variable {E : Type*} [Qa E] [Qc ℝ E] [Qe E]
  (T : azB E)
theorem qTb :
    ∃ U : Set E, IsOpen U ∧ (T.marked 2).space ⊆ U ∧
      U ∩ (T.marked 0).space ⊆
        ⋃ p : (T.marked 2).vertices, T.ad3 {(p : E)} := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
  obtain ⟨U, hU, hSU, hUN⟩ :=
    T.ambient.f5U (T.arG 2)
  refine ⟨U, hU, hSU, ?_⟩
  rintro x ⟨hxU, hxR⟩
  have hxN := hUN ⟨hxU, zV (T.arG 0) hxR⟩
  rw [T.ambient.cVy] at hxN
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hxN
  exact mem_iUnion.mpr ⟨⟨p, hp⟩, ⟨hxp, hxR⟩⟩
theorem abwO
    {X : Type*} [Qd X] {C W S : Set X}
    {F : X → E} (hF : Qf F)
    (H : C ≃ₜ T.ambient.space) (g : E → C)
    (hW : W ⊆ interior C) (hS : S ⊆ W)
    (wD : (T.marked 0).space = F '' W)
    (awY : (T.marked 2).space = F '' S)
    (hH : ∀ x : C, (H x : E) = F x)
    (hg : ∀ z : T.ambient.space, (g z : X) = (H.symm z : X)) :
    ∃ O : Set X, IsOpen O ∧ S ⊆ O ∧ O ⊆ interior C ∧
      O ∩ W ⊆ (fun z => (g z : X)) ''
        (⋃ p : (T.marked 2).vertices, T.ad3 {(p : E)}) ∧
      ∀ x ∈ O ∩ W,
        F x ∈ (⋃ p : (T.marked 2).vertices, T.ad3 {(p : E)}) ∧
        (g (F x) : X) = x := by
  obtain ⟨U, hU, hSU, hUN⟩ := T.qTb
  let O : Set X := F ⁻¹' U ∩ interior C
  have hlocal : ∀ x ∈ O ∩ W,
      F x ∈ (⋃ p : (T.marked 2).vertices, T.ad3 {(p : E)}) ∧
      (g (F x) : X) = x := by
    rintro x ⟨xQ, hxW⟩
    have hxC : x ∈ C := interior_subset xQ.2
    refine ⟨hUN ⟨xQ.1, wD.symm.subset ⟨x, hxW, rfl⟩⟩, ?_⟩
    rw [← hH ⟨x, hxC⟩, hg (H ⟨x, hxC⟩), H.symm_apply_apply]
  refine ⟨O, (hU.preimage hF).inter isOpen_interior, ?_,
    inter_subset_right, ?_, hlocal⟩
  · intro x hxS
    exact ⟨hSU (awY.symm.subset ⟨x, hxS, rfl⟩), hW (hS hxS)⟩
  · intro x hx
    exact ⟨F x, (hlocal x hx).1, (hlocal x hx).2⟩
end Geometry.SimplicialComplex.azB
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.abyH
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qb X V3} {L : Set X}
    (hL : j3 e L) {f : ℝ → X}
    (hf : e5 e f (Icc (0 : ℝ) 1))
    (hi : InjOn f (Icc (0 : ℝ) 1)) (cW : f 1 ∈ frontier L)
    (kZ : ∀ t ∈ Ioo (0 : ℝ) 1, f t ∉ L)
    {W : Set X} (hW : IsOpen W) (hxW : f 1 ∈ W) :
    ∃ (G : Qb X V3) (A : V3 →L[ℝ] ℝ) (v : V3),
      f 1 ∈ G.source ∧ G.source ⊆ W ∧ G (f 1) = 0 ∧ A v = 1 ∧
      (∀ i, (e i).symm.trans G ∈ jz V3) ∧
      (∀ y ∈ G.source, y ∈ L ↔ 0 ≤ A (G y)) ∧
      (∀ y ∈ G.source, y ∈ frontier L ↔ A (G y) = 0) ∧
      ∀ y ∈ G.source,
        y ∈ f '' Icc (0 : ℝ) 1 ↔ ∃ r : ℝ, r ≤ 0 ∧ G y = r • v := by
  let p : Path (f 0) (f 1) := Path.ofLine hf.continuousOn rfl rfl
  have hp : e5 e p.extend (Icc (0 : ℝ) 1) :=
    hf.congr (fun _ ht => (p.extend_apply ht).symm)
  have bmt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hvalue (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : p.symm.extend t = f (1 - t) := by
    rw [p.extend_symm_apply, p.extend_apply (bmt ht)]
    rfl
  have hpi : InjOn p.symm.extend (Icc (0 : ℝ) 1) := by
    intro s hs t ht hst
    rw [hvalue s hs, hvalue t ht] at hst
    have heq := hi (bmt hs) (bmt ht) hst
    linarith
  have hp0 : p.symm.extend 0 = f 1 := p.symm.extend_zero
  have abyJ (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : p.symm.extend t ∉ L := by
    rw [hvalue t ⟨ht.1.le, ht.2.le⟩]
    exact kZ (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have himage : p.symm.extend '' Icc (0 : ℝ) 1 = f '' Icc (0 : ℝ) 1 := by
    rw [p.symm.image_extend_of_subset subset_rfl, Path.symm_range]
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.property, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  obtain ⟨G, A, v, hxG, hGW, hzero, hv, lV, kF, fq, afn⟩ :=
    hL.rfB (p.rdT hp) hpi
      (by simpa only [hp0] using cW) abyJ hW (by simpa only [hp0] using hxW)
  refine ⟨G, A, v, ?_, hGW, ?_, hv, lV, kF, fq, ?_⟩
  · simpa only [hp0] using hxG
  · simpa only [hp0] using hzero
  · intro y hy
    simpa only [himage] using afn y hy
end PoincareMT.aY
end
section
open Set Topology
namespace Geometry
abbrev buv := {s : SignType // s ≠ 0}
def abDW : buv ≃ Bool where
  toFun s := decide (s.val = 1)
  invFun b := if b then ⟨1, one_ne_zero⟩ else ⟨-1, by decide⟩
  left_inv s := by
    rcases s with ⟨s, hs⟩
    cases s with
    | zero => exact (hs rfl).elim
    | neg => rfl
    | pos => rfl
  right_inv b := by cases b <;> rfl
theorem abDX : Nat.card buv = 2 := by
  rw [Nat.card_congr abDW,
    Nat.card_eq_fintype_card, Fintype.card_bool]
variable {X E ι : Type*} [Qd X]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
private noncomputable def iX5
    (e : ι → Qb X E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (U : Set X) (i j : ι) (x : U) (v : buv) : buv := by
  classical
  exact if h : (x : X) ∈ (e i).source ∩ (e j).source then
    ⟨a8o e lV i j ⟨x, h⟩ * v.val,
      mul_ne_zero (gUr e lV i j ⟨x, h⟩) v.property⟩
  else v
private theorem gWP
    (e : ι → Qb X E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (U : Set X) (i j : ι) (x : U) (v : buv)
    (hx : (x : X) ∈ (e i).source ∩ (e j).source) :
    (iX5 e lV U i j x v).val =
      a8o e lV i j ⟨x, hx⟩ * v.val := by
  classical
  simp only [iX5, dif_pos hx]
private theorem abDY
    (e : ι → Qb X E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (U : Set X) (i j : ι) :
    Qj (fun z : U × buv => iX5 e lV U i j z.1 z.2)
      ({x : U | (x : X) ∈ (e i).source ∩ (e j).source} ×ˢ univ) := by
  let V : Set (U × buv) :=
    {x : U | (x : X) ∈ (e i).source ∩ (e j).source} ×ˢ univ
  let q : V → ((e i).source ∩ (e j).source : Set X) :=
    fun z => ⟨z.val.1, z.property.1⟩
  have hq : Qf q :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _
  have hs : Qf (fun z : V => a8o e lV i j (q z)) :=
    (kiO e lV i j).continuous.comp hq
  have hv : Qf (fun z : V => (z.val.2 : SignType)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hm : Qf (fun z : V =>
      a8o e lV i j (q z) * (z.val.2 : SignType)) :=
    (continuous_of_discreteTopology :
      Qf (fun p : SignType × SignType => p.1 * p.2)).comp (hs.prodMk hv)
  have hc : Qf (fun z : V =>
      (⟨a8o e lV i j (q z) * (z.val.2 : SignType),
        mul_ne_zero (gUr e lV i j (q z))
          z.val.2.property⟩ : buv)) := hm.subtype_mk _
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun z : V => iX5 e lV U i j z.val.1 z.val.2)
  exact hc.congr (fun z => Subtype.ext
    (gWP e lV U i j z.val.1 z.val.2 z.property.1).symm)
noncomputable def dJM
    (e : ι → Qb X E)
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (U : Set X) : FiberBundleCore ι U buv where
  baseSet i := {x : U | (x : X) ∈ (e i).source}
  isOpen_baseSet i := (e i).open_source.preimage continuous_subtype_val
  indexAt x := (hcover x).choose
  mem_baseSet_at x := (hcover x).choose_spec
  coordChange := iX5 e lV U
  coordChange_self := by
    intro i x hx v
    apply Subtype.ext
    rw [gWP e lV U i i x v ⟨hx, hx⟩,
      abyS e lV i ⟨x, hx⟩, one_mul]
  continuousOn_coordChange i j := abDY e lV U i j
  coordChange_comp := by
    intro i j k x hx v
    apply Subtype.ext
    rw [gWP e lV U j k x _ ⟨hx.1.2, hx.2⟩,
      gWP e lV U i j x v hx.1,
      gWP e lV U i k x v ⟨hx.1.1, hx.2⟩]
    simpa only [mul_assoc] using congrArg (fun s : SignType => s * v.val)
      (iSn e lV i j k x hx.1.1 hx.1.2 hx.2)
variable (e : ι → Qb X E)
  (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
  (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
  (U : Set X)
theorem abDZ (i j : ι) (x : U) (v : buv)
    (hx : (x : X) ∈ (e i).source ∩ (e j).source) :
    ((dJM e hcover lV U).coordChange i j x v).val =
      a8o e lV i j ⟨x, hx⟩ * v.val :=
  gWP e lV U i j x v hx
noncomputable def abD0 (x : U) :
    ((dJM e hcover lV U).proj ⁻¹' {x}) ≃ buv where
  toFun z := z.val.2
  invFun v := ⟨⟨x, v⟩, rfl⟩
  left_inv z := by
    apply Subtype.ext
    rcases z with ⟨⟨y, v⟩, hy⟩
    change y = x at hy
    cases hy
    rfl
  right_inv _ := rfl
theorem abDK :
    let Z := dJM e hcover lV U
    IsCoveringMap Z.proj ∧ Continuous Z.proj ∧ IsOpenMap Z.proj ∧
      Function.Surjective Z.proj ∧ ∀ x : U, Nat.card (Z.proj ⁻¹' {x}) = 2 := by
  let Z := dJM e hcover lV U
  refine ⟨FiberBundle.isCoveringMap, Z.continuous_proj, Z.isOpenMap_proj, ?_, ?_⟩
  · intro x
    exact ⟨⟨x, ⟨1, one_ne_zero⟩⟩, rfl⟩
  · intro x
    exact (Nat.card_congr (abD0 e hcover lV U x)).trans
      abDX
theorem abDV (i j : ι) (x : U)
    (hi : (x : X) ∈ (e i).source) (hj : (x : X) ∈ (e j).source)
    (v : buv) :
    let Z := dJM e hcover lV U
    ((Z.localTriv j) ((Z.localTriv i).toOpenPartialHomeomorph.symm (x, v))).1 = x ∧
      (((Z.localTriv j) ((Z.localTriv i).toOpenPartialHomeomorph.symm (x, v))).2 :
        SignType) = a8o e lV i j ⟨x, hi, hj⟩ * v.val := by
  let Z := dJM e hcover lV U
  refine ⟨rfl, ?_⟩
  change (Z.coordChange (Z.indexAt x) j x (Z.coordChange i (Z.indexAt x) x v)).val = _
  rw [Z.coordChange_comp i (Z.indexAt x) j x ⟨⟨hi, Z.mem_baseSet_at x⟩, hj⟩ v]
  exact abDZ e hcover lV U i j x v ⟨hi, hj⟩
end Geometry
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem j3.abud
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {L C W : Set X}
    (he : j3 e L) (hLC : L ⊆ C)
    (K N D : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hNK : N ≤ K) (hDK : D ≤ K)
    (H : C ≃ₜ K.space) (g : E → C) (hgc : ContinuousOn g K.space)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (F : X → E) (hFc : Continuous F) (hHF : ∀ y : C, (H y : E) = F y)
    (hN : N.space = F '' (C \ interior L)) (hD : D.space = F '' frontier L)
    (A : Set E) {h : E → ℝ} (hh : K.n9 h)
    (ae5 : ∀ v ∈ K.vertices,
      (v ∈ A → h v = 1) ∧ (v ∉ A → h v = 0))
    (ac6 : ∀ p ∈ A,
      ∃ G : OpenPartialHomeomorph X V3,
        MapsTo (fun z => (g z : X)) (K.jZ p).space G.source ∧
        (K.jZ p).n9 (fun z => G (g z)) ∧
        (∀ i, (e i).symm.trans G ∈ jz V3) ∧
        G.source ⊆ interior C ∩ W ∧
        (G.source ⊆ Lᶜ ∨ ∃ (ell : V3 →L[ℝ] ℝ) (w : V3),
          ell w = 1 ∧
          (∀ y ∈ G.source, y ∈ L ↔ 0 ≤ ell (G y)) ∧
          ∀ y ∈ G.source, y ∈ frontier L ↔ ell (G y) = 0)) :
    let R := (fun z => (g z : X)) '' (N.space ∩ {z | (1 / 2 : ℝ) ≤ h z})
    IsCompact R ∧ R ⊆ interior C ∩ W ∧
      j3 e R ∧ j3 e (L ∪ R) ∧
      frontier R = (fun z => (g z : X)) ''
        ((N.space ∩ {z | h z = (1 / 2 : ℝ)}) ∪
          (D.space ∩ {z | (1 / 2 : ℝ) ≤ h z})) ∧
      frontier (L ∪ R) = (fun z => (g z : X)) ''
        ((D.space ∩ {z | h z ≤ (1 / 2 : ℝ)}) ∪
          (N.space ∩ {z | h z = (1 / 2 : ℝ)})) := by
  have hreg : ∀ v ∈ K.vertices, h v ≠ (1 / 2 : ℝ) := by
    intro v hv
    by_cases hvA : v ∈ A
    · rw [(ae5 v hv).1 hvA]
      norm_num
    · rw [(ae5 v hv).2 hvA]
      norm_num
  have ehq : ∀ p ∈ K.vertices, p ∈ A →
      ∃ G : OpenPartialHomeomorph X V3,
        MapsTo (fun z => (g z : X)) (K.jZ p).space G.source ∧
        (K.jZ p).n9 (fun z => G (g z)) ∧
        (∀ i, (e i).symm.trans G ∈ jz V3) ∧
        G.source ⊆ interior C ∩ W ∧
        (G.source ⊆ Lᶜ ∨ ∃ (psi : V3 →ᴬ[ℝ] ℝ) (w : V3),
          psi.contLinear w = 1 ∧
          (∀ y ∈ G.source, y ∈ L ↔ 0 ≤ psi (G y)) ∧
          ∀ y ∈ G.source, y ∈ frontier L ↔ psi (G y) = 0) := by
    intro p _ hp
    obtain ⟨G, hsource, jU, lV, lU, oq⟩ := ac6 p hp
    refine ⟨G, hsource, jU, lV, lU, ?_⟩
    rcases oq with aHg | ⟨ell, w, hw, kF, cW⟩
    · exact Or.inl aHg
    · exact Or.inr ⟨ell.toContinuousAffineMap, w, hw, kF, cW⟩
  obtain ⟨hcompact, lU, hnew, hunion, cW, abue⟩ :=
    he.abtV (beta := (1 / 2 : ℝ))
      hLC K N D hK hNK hDK H g hgc hg F hFc hHF
      hN hD A hh (fun v hv => (ae5 v hv).2) ehq (by norm_num) hreg
  have hleft : LeftInvOn (fun z => (g z : X)) F C := by
    intro y hy
    have heq := hg (H ⟨y, hy⟩)
    rw [H.symm_apply_apply] at heq
    simpa only [hHF] using heq
  have a6E := abuf he.closed hLC hleft
    hN hD cW abue
  exact ⟨hcompact, lU, hnew, hunion, a6E⟩
end PoincareMT.aY
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem abug
    {E X : Type*} [Qa E] [Qc ℝ E]
    [Qd X] {L C : Set X} (hL : IsClosed L) (hLC : L ⊆ C)
    (K D : SimplicialComplex ℝ E) [Fintype D.faces] (hDK : D ≤ K)
    (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (F : X → E) (hHF : ∀ y : C, (H y : E) = F y)
    (hD : D.space = F '' frontier L)
    (U S : Fin 2 → Set X)
    (hUS : ∀ i, U i ∩ frontier L ⊆ S i)
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j))
    {i : Fin 2} {a : X} (ha : a ∈ frontier L) (haS : a ∈ S i)
    {p : E} (hpD : p ∈ D.vertices) (hp : p = F a)
    (ab8 : ∃ G : Qb X V3,
      MapsTo (fun z => (g z : X)) (K.jZ p).space G.source ∧
      (G.source ⊆ Lᶜ ∨ ∃ j : Fin 2, G.source ⊆ U j))
    {c : E → E}
    (hmarks : ∀ J : SimplicialComplex ℝ E, J ≤ K → c '' J.space = J.space) :
    c '' (D.m6 {p}).space ⊆ F '' S i ∧
      MapsTo (fun z => (g z : X)) (c '' (D.m6 {p}).space) (S i) := by
  classical
  have hgF (x : X) (hx : x ∈ C) : (g (F x) : X) = x := by
    have heq := hg (H ⟨x, hx⟩)
    rw [H.symm_apply_apply] at heq
    simpa only [hHF] using heq
  have hFg (z : K.space) : F (g z) = (z : E) := by
    calc
      F (g z) = F (H.symm z) := congrArg F (hg z)
      _ = (H (H.symm z) : E) := (hHF (H.symm z)).symm
      _ = (z : E) := by rw [H.apply_symm_apply]
  have hpK : p ∈ K.vertices := hDK hpD
  have aJo : p ∈ (K.jZ p).space := by
    apply (K.jZ p).vertices_subset_space
    exact ⟨hpK, by
      simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self p)] using
        (K.mem_vertices.mp hpK)⟩
  have hgp : (g p : X) = a := by
    rw [hp]
    exact hgF a (hLC (hL.frontier_subset ha))
  obtain ⟨G, hsource, ajQ⟩ := ab8
  have haG : a ∈ G.source := by
    have hmem := hsource aJo
    change (g p : X) ∈ G.source at hmem
    rwa [hgp] at hmem
  have hGU : G.source ⊆ U i := by
    rcases ajQ with aHg | ⟨j, hGU⟩
    · exact False.elim ((aHg haG) (hL.frontier_subset ha))
    · have haj : a ∈ S j := hUS j ⟨hGU haG, ha⟩
      have hji : j = i := by
        by_contra hne
        exact disjoint_left.mp (hdisjoint hne) haj haS
      simpa only [hji] using hGU
  have aor := K.abuh D hDK hpD hmarks
  have oL : MapsTo (fun z => (g z : X))
      (c '' (D.m6 {p}).space) (S i) := by
    intro z hz
    have hzG : (g z : X) ∈ G.source := hsource (aor hz).1
    have avH : (g z : X) ∈ frontier L := by
      obtain ⟨x, hx, hFx⟩ := hD.subset (aor hz).2
      rw [← hFx, hgF x (hLC (hL.frontier_subset hx))]
      exact hx
    exact hUS i ⟨hGU hzG, avH⟩
  refine ⟨?_, oL⟩
  intro z hz
  exact ⟨g z, oL hz, hFg ⟨z, zV hDK (aor hz).2⟩⟩
end PoincareMT.aY
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem mYm
    {E X : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qe E] [Qd X]
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {p : E} (hp : p ∈ K.vertices) (hpR : (g p : X) ∈ interior R)
    (B : Qb X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ p).space B.source)
    (n8 : (K.jZ p).n9 (fun z => B (g z))) :
    c8 V3 (K.m6 {p}).space
      ((K.m6 {p}).link p).space := by
  let J := K.aaB
  have hJs : J.space = K.space := K.azA.aaN
  let H' : R ≃ₜ J.space := H.trans (Homeomorph.setCongr hJs.symm)
  have hg' (z : J.space) : (g z : X) = (H'.symm z : X) :=
    hg ⟨z, hJs.subset z.property⟩
  have hpJ : p ∈ J.vertices := K.azA.c4S hp
  have ays : K.m6 {p} = J.jZ p :=
    K.bNp hp
  have aUu : MapsTo (fun z => (g z : X)) (J.jZ p).space B.source := by
    rw [← ays]
    intro z hz
    obtain ⟨s, hs, hzs⟩ := mem_space_iff.mp hz
    obtain ⟨t, ht, hst⟩ := K.bHa hp hs
    exact hsource ((K.jZ p).convexHull_subset_space ht (hst hzs))
  have cEy : (J.jZ p).n9 (fun z => B (g z)) := by
    rw [← ays]
    intro s hs
    obtain ⟨t, ht, hst⟩ := K.bHa hp hs
    obtain ⟨a, ha⟩ := n8 t ht
    exact ⟨a, fun _ hx => ha (hst hx)⟩
  have hball := abt4 J
    K.buk H' g hg' hpJ hpR B aUu cEy
  rwa [← ays] at hball
end PoincareMT.aY
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
private def m2S (ell : E →ᴬ[ℝ] ℝ) (n : E) : E →ᴬ[ℝ] E :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight n).toContinuousAffineMap.comp ell
def du2 (ell : E →ᴬ[ℝ] ℝ) (n n' : E)
    (B : E →ᴬ[ℝ] E) : E →ᴬ[ℝ] E :=
  B.comp (ContinuousAffineMap.id ℝ E - m2S ell n) +
    m2S ell n'
theorem m2T (ell : E →ᴬ[ℝ] ℝ) (n n' : E)
    (B : E →ᴬ[ℝ] E) (x : E) :
    du2 ell n n' B x = B (x - ell x • n) + ell x • n' := rfl
theorem m2U (ell : E →ᴬ[ℝ] ℝ) (n : E)
    (hn : ell.contLinear n = 1) (x : E) : ell (x - ell x • n) = 0 := by
  have h := ell.map_vadd x (-ell x • n)
  simp only [vadd_eq_add, map_smul, hn, smul_eq_mul, mul_one] at h
  convert h using 1 <;> simp [sub_eq_add_neg, add_comm]
theorem abB9 (ell m : E →ᴬ[ℝ] ℝ) (n n' : E)
    (B : E →ᴬ[ℝ] E) (hn : ell.contLinear n = 1) (hn' : m.contLinear n' = 1)
    (hB : ∀ x, ell x = 0 → m (B x) = 0) (x : E) :
    m (du2 ell n n' B x) = ell x := by
  rw [m2T, add_comm, ← vadd_eq_add, m.map_vadd]
  simp [map_smul, hn', hB _ (m2U ell n hn x)]
theorem m2V (ell : E →ᴬ[ℝ] ℝ) (n n' : E)
    (B : E →ᴬ[ℝ] E) {x : E} (hx : ell x = 0) :
    du2 ell n n' B x = B x := by
  simp [m2T, hx]
theorem abCa (ell : E →ᴬ[ℝ] ℝ) (n n' : E)
    (B : E →ᴬ[ℝ] E) (hn : ell.contLinear n = 1) :
    (du2 ell n n' B).contLinear n = n' := by
  simp only [du2, m2S, ContinuousAffineMap.add_contLinear,
    ContinuousAffineMap.comp_contLinear, ContinuousAffineMap.sub_contLinear,
    ContinuousLinearMap.toContinuousAffineMap_contLinear,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, hn, one_smul]
  change B.contLinear (n - n) + n' = n'
  simp
theorem abCb (b : Module.Basis (Fin 3) ℝ E)
    (ell : E →ᴬ[ℝ] ℝ) (n n' : E) (B : E →ᴬ[ℝ] E)
    (hn : ell.contLinear n = 1) (p : Fin 3 → E) (hp : ∀ i, ell (p i) = 0) :
    b.det ![B (p 1) - B (p 0), B (p 2) - B (p 0), n'] =
      LinearMap.det (du2 ell n n' B).toAffineMap.linear *
        b.det ![p 1 - p 0, p 2 - p 0, n] := by
  let F := du2 ell n n' B
  have aks (i : Fin 3) : F.toAffineMap.linear (p i - p 0) = B (p i) - B (p 0) := by
    change F.contLinear (p i -ᵥ p 0) = _
    rw [F.contLinear_map_vsub]
    change F (p i) - F (p 0) = _
    rw [m2V ell n n' B (hp i),
      m2V ell n n' B (hp 0)]
  have hnormal : F.toAffineMap.linear n = n' :=
    abCa ell n n' B hn
  have hv : F.toAffineMap.linear ∘ ![p 1 - p 0, p 2 - p 0, n] =
      ![B (p 1) - B (p 0), B (p 2) - B (p 0), n'] := by
    funext i
    fin_cases i <;> simp [aks, hnormal]
  rw [← hv, b.det_comp]
theorem abB8 (ell m : E →ᴬ[ℝ] ℝ) (n n' : E)
    (B : E →ᴬ[ℝ] E) (hn : ell.contLinear n = 1) (hn' : m.contLinear n' = 1)
    (hB : ∀ x, ell x = 0 → m (B x) = 0)
    (hi : InjOn B {x | ell x = 0}) :
    ∃ A : E ≃ᴬ[ℝ] E,
      (∀ x, A x = B (x - ell x • n) + ell x • n') ∧
      (∀ x, m (A x) = ell x) ∧
      (∀ x, ell x = 0 → A x = B x) := by
  let F := du2 ell n n' B
  have hF (x : E) : m (F x) = ell x :=
    abB9 ell m n n' B hn hn' hB x
  have hFi : Function.Injective F := by
    intro x y hxy
    have hh : ell x = ell y := (hF x).symm.trans ((congrArg m hxy).trans (hF y))
    change B (x - ell x • n) + ell x • n' = B (y - ell y • n) + ell y • n' at hxy
    rw [hh, add_left_inj] at hxy
    have hp := hi (m2U ell n hn x)
      (m2U ell n hn y) (by simpa only [hh] using hxy)
    rw [hh, sub_left_inj] at hp
    exact hp
  have hFs : Function.Surjective F := F.toAffineMap.linear_surjective_iff.mp
    (LinearMap.surjective_of_injective (F.toAffineMap.linear_injective_iff.mpr hFi))
  let e := AffineEquiv.ofBijective (φ := F.toAffineMap) ⟨hFi, hFs⟩
  let A : E ≃ᴬ[ℝ] E :=
    { e with
      continuous_toFun := F.continuous
      continuous_invFun := e.symm.toAffineMap.continuous_of_finiteDimensional }
  refine ⟨A, fun _ => rfl, hF, ?_⟩
  exact fun x hx => m2V ell n n' B hx
end Geometry
end
section
open AbstractSimplicialComplex
namespace PreAbstractSimplicialComplex.afK
variable {V : Type*} [Fintype V] (A : PreAbstractSimplicialComplex V)
open Classical in
theorem abCT (number : V ↪ ℕ)
    (p : Triangle A → Fin 3 → V) (hp : ∀ t, Function.Injective (p t))
    (himage : ∀ t, Finset.univ.image (p t) = t.val)
    (aj4 : ∀ t, Ql (number ∘ p t))
    (sigma : Triangle A → ZMod 2)
    (hcancel : ∀ t u : Triangle A, t ≠ u → ∀ s : Edge A,
      s.val ⊆ t.val → s.val ⊆ u.val →
      (sigma t + aqM number t.val s.val) +
        (sigma u + aqM number u.val s.val) = 1)
    (k9 : ∀ e : Edge A, (azV A e).card = 2)
    (d f : br4 A) (s : Edge A) (v : V)
    (hv : v ∈ s.val) (hsd : s.val ⊆ d.2.val.val) (hsf : s.val ⊆ f.2.val.val)
    (hd : cdi A p hp himage sigma d = v)
    (hf : cdi A p hp himage sigma f = v) :
    (cxd A p hp himage sigma * bKq A k9).SameCycle d f := by
  let alpha := bKq A k9
  let tau := cxd A p hp himage sigma
  let rho := tau * alpha
  by_cases he : d.2.val = f.2.val
  · have hdf := gWO A p hp himage sigma d f he (hd.trans hf.symm)
    subst f
    exact Equiv.Perm.SameCycle.rfl
  let a : br4 A := ⟨s, d.2.val, by
    simpa only [azV, Finset.mem_filter, Finset.mem_univ, true_and] using hsd⟩
  have aal : (alpha a).2.val = f.2.val := by
    have hmem : f.2.val ∈ azV A a.1 := by
      simpa only [azV, Finset.mem_filter, Finset.mem_univ, true_and] using hsf
    rw [abCU A k9 a, Finset.mem_insert, Finset.mem_singleton] at hmem
    exact (hmem.resolve_left (Ne.symm he)).symm
  rcases abCV A p hp himage sigma a v hv with epO | b0S
  · have hda : d = a := gWO A p hp himage sigma d a rfl
      (hd.trans epO)
    have abCW : (rho a).2.val = f.2.val :=
      (m3b A p hp himage sigma (alpha a)).trans aal
    have abCX : cdi A p hp himage sigma (rho a) = v :=
      (rhe A number p hp himage aj4 sigma hcancel k9 a).trans
        epO.symm
    have abCY : f = rho a := gWO A p hp himage sigma f (rho a)
      abCW.symm (hf.trans abCX.symm)
    rw [hda, abCY]
    exact Equiv.Perm.SameCycle.rfl.apply_right
  · have abCZ : cdi A p hp himage sigma (alpha a) = v :=
      (rg9 A number p hp himage aj4 sigma hcancel k9 a).1.trans
        b0S.symm
    have hfa : f = alpha a := gWO A p hp himage sigma f (alpha a)
      aal.symm (hf.trans abCZ.symm)
    have abC0 : cdi A p hp himage sigma (tau a) = v :=
      (rhc A p hp himage sigma a).trans b0S.symm
    have abC1 : d = tau a := gWO A p hp himage sigma d (tau a)
      (m3b A p hp himage sigma a).symm (hd.trans abC0.symm)
    have jD : rho (alpha a) = tau a := by
      change tau (alpha (alpha a)) = tau a
      rw [rhh A k9 a]
    rw [abC1, hfa, ← jD]
    exact Equiv.Perm.SameCycle.rfl.apply_left
end PreAbstractSimplicialComplex.afK
end
section
open Set
namespace Geometry.SimplicialComplex
theorem abxq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K N A D : SimplicialComplex ℝ E)
    [Fintype K.faces] [Fintype N.faces] [Fintype D.faces]
    (hNK : N ≤ K) (hAN : A ≤ N) (hDN : D ≤ N)
    (dht : ∀ s ∈ N.faces, (∀ v ∈ s, v ∈ A.vertices) → s ∈ A.faces)
    (iX3 : ∀ s ∈ N.faces, (∀ v ∈ s, v ∈ D.vertices) → s ∈ D.faces)
    (hcard : ∀ s ∈ A.faces, s.card ≤ 2)
    {n : ℕ} (p : Fin (n + 2) → E) (hpi : Function.Injective p)
    (am4 : A.vertices = range p)
    (u6 : ∀ i : Fin (n + 1), {p i.castSucc, p i.succ} ∈ A.faces)
    (hcover : A.space = ⋃ i : Fin (n + 1), segment ℝ (p i.castSucc) (p i.succ))
    (kS : A.space ∩ D.space = {p 0, p (Fin.last (n + 1))})
    (hball :
      let T := fun i : Fin (n + 2) =>
        ((N.m6 {p i}).link (p i)).space ∪
          (D.m6 {p i}).space
      let J := fun i : Fin (n + 1) => (N.m6 {p i.castSucc, p i.succ}).space
      let Q := fun i : Fin (n + 1) =>
        ((N.m6 {p i.castSucc, p i.succ}).link
          (({p i.castSucc, p i.succ} : Finset E).centroid ℝ id)).space
      c8 ((ℝ × ℝ) × ℝ) (N.ai9 A).space
        ((⋃ i, T i) \ ⋃ i, J i \ Q i)) :
    ∃ (h : E → ℝ) (F : E → E) (e : K.space ≃ₜ K.space),
      K.n9 h ∧
      (∀ v ∈ K.vertices, (v ∈ A.vertices → h v = 1) ∧
        (v ∉ A.vertices → h v = 0)) ∧
      MapsTo h K.space (Icc (0 : ℝ) 1) ∧
      K.aaB.n9 F ∧
      (∀ s : K.faces, F (s.val.centroid ℝ id) = s.val.br3 A.vertices) ∧
      fF F K.space ∧ InjOn F K.space ∧
      e.f8 ∧ e.symm.f8 ∧
      (∀ x : K.space, (e x : E) = F x) ∧
      (∀ L : SimplicialComplex ℝ E, L ≤ K → F '' L.space = L.space) ∧
      EqOn F id A.space ∧
      F '' (N.ai9 A).space =
        N.space ∩ {x | (1 / 2 : ℝ) ≤ h x} ∧
      c8 ((ℝ × ℝ) × ℝ) (N.space ∩ {x | (1 / 2 : ℝ) ≤ h x})
        ((N.space ∩ {x | h x = (1 / 2 : ℝ)}) ∪
          (D.space ∩ {x | (1 / 2 : ℝ) ≤ h x})) ∧
      F '' (D.m6 {p 0}).space ∪
          F '' (D.m6 {p (Fin.last (n + 1))}).space =
        D.space ∩ {x | (1 / 2 : ℝ) ≤ h x} ∧
      ∀ z ∈ A.vertices, z ∈ D.vertices →
        F '' (((N.m6 {z}).link z).space ∩
          (D.m6 {z}).space) =
        (F '' (D.m6 {z}).space) ∩ {x | h x = (1 / 2 : ℝ)} := by
  classical
  obtain ⟨h, F, G, e, hh, ae5, hbounds, hF, _, he, hei,
    akf, hval, _, hmarks, hfix, _, _⟩ :=
    K.abx2 A (hAN.trans hNK)
  have hhN : N.n9 h := fun s hs => hh s (hNK hs)
  have hFN : N.aaB.n9 F :=
    fun s hs => hF s (N.c44 hNK hs)
  have km6 (s : N.faces) :
      F (s.val.centroid ℝ id) = s.val.br3 A.vertices :=
    akf ⟨s.val, hNK s.property⟩
  have km7 : ∀ v ∈ N.vertices, (v ∈ A.vertices → h v = 1) ∧
      (v ∉ A.vertices → h v = 0) := fun v hv => ae5 v (hNK hv)
  have m3g (L : SimplicialComplex ℝ E) (hLN : L ≤ N) :
      F '' L.space = L.space := (hmarks L (hLN.trans hNK)).1
  have hinj : InjOn F K.space := by
    intro x hx y hy hxy
    have heq : e ⟨x, hx⟩ = e ⟨y, hy⟩ :=
      Subtype.ext ((hval ⟨x, hx⟩).trans (hxy.trans (hval ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (e.injective heq)
  have akw : fF F K.space := by
    simpa only [K.azA.aaN] using
      hF.afb K.buk
  have himage := N.kl3 A hFN km6 hhN km7
  have fq := N.abDu A D hAN hDN
    dht iX3 hcard p hpi am4 u6 hcover kS
    hFN hhN km6 km7 m3g
  have hpne : p 0 ≠ p (Fin.last (n + 1)) := by
    intro hEq
    have h := congrArg Fin.val (hpi hEq)
    change 0 = n + 1 at h
    omega
  have bnG := N.abuv A D hAN hDN dht hpne kS
    hFN km6 hhN km7 (hinj.mono (zV hNK)) (m3g D hDN)
  have hsub : (N.ai9 A).space ⊆ K.space := by
    intro x hx
    apply zV hNK
    exact N.azA.aaN.subset
      (zV (N.bJ4 A) hx)
  have aeF := hball.aqT akw hsub hinj
  rw [himage, fq, bnG] at aeF
  have hfinite : (A.space ∩ D.space).Finite := by
    rw [kS]
    exact (finite_singleton _).insert _
  refine ⟨h, F, e, hh, ae5, hbounds, hF, akf, akw, hinj,
    he, hei, hval, fun L hLK => (hmarks L hLK).1, hfix, himage,
    aeF, bnG, ?_⟩
  intro z hzA hzD
  exact N.abur A D hDN dht hfinite
    hFN hhN km6 km7 m3g hzA hzD
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
variable {E : Type*} [Qa E] [Qc ℝ E] [Qe E]
private abbrev z (x : E) : E × ℝ := (x, 0)
private abbrev a : E × ℝ := (0, 1)
omit [Qa E] [Qc ℝ E] [Qe E] in
private theorem zi : Function.Injective (z (E := E)) := fun _ _ h ↦ congrArg Prod.fst h
omit [Qc ℝ E] [Qe E] in
private theorem az (x : E) : a ≠ z x := fun h ↦ one_ne_zero (congrArg Prod.snd h)
variable (K L : SimplicialComplex ℝ E) (J : SimplicialComplex ℝ (E × ℝ))
  (q7 : ∀ s, s ∈ J.faces ↔
    (∃ t ∈ K.faces, s = t.image z) ∨ s = {a} ∨
      ∃ t ∈ L.faces, s = insert a (t.image z))
include q7
theorem abeC
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hLK : L ≤ K)
    (dhi : ∀ s ∈ L.faces, ∃ t ∈ L.faces, t.card = 2 ∧ s ⊆ t)
    (hne : L.space.Nonempty) (v : E) (ace : IsConnected (K.link v).space) :
    IsConnected (J.link (z v)).space := by
  let Z : E →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E 0)
  have hconv (s : Finset E) : z '' convexHull ℝ (s : Set E) =
      convexHull ℝ (s.image z : Set (E × ℝ)) := by
    have hZ : (Z.toAffineMap : E → E × ℝ) = z := by funext x; rfl
    simpa only [hZ, Finset.coe_image] using Z.toAffineMap.image_convexHull (s : Set E)
  have dgF := iTK K L J q7 hpure dhi hne
  let I := {w : E // v ≠ w ∧ ({v, w} : Finset E) ∈ L.faces}
  let F : Option I → Set (E × ℝ)
    | none => z '' (K.link v).space
    | some w => segment ℝ a (z w.val)
  have bUS (w : I) : w.val ∈ (K.link v).vertices := by
    have u6 := hLK w.property.2
    exact ⟨K.down_closed u6 (by simp) (by simp), by
      simpa only [Finset.mem_singleton] using w.property.1, u6⟩
  have hbase : IsConnected (F none) := ace.image z Z.continuous.continuousOn
  have hF (i : Option I) : IsConnected (F i) := by
    cases i with
    | none => exact hbase
    | some w => exact (convex_segment a (z w.val)).isConnected ⟨_, left_mem_segment ℝ _ _⟩
  have nZ (i : Option I) : (F i ∩ F none).Nonempty := by
    cases i with
    | none => exact hbase.nonempty.mono (by simp)
    | some w => exact ⟨z w.val, right_mem_segment ℝ _ _,
        mem_image_of_mem _ ((K.link v).vertices_subset_space (bUS w))⟩
  have hconn : IsConnected (⋃ i, F i) := by
    apply IsConnected.iUnion_of_reflTransGen hF
    intro i j
    have hi : Relation.ReflTransGen (fun i j : Option I ↦ (F i ∩ F j).Nonempty) i none :=
      Relation.ReflTransGen.single (nZ i)
    exact hi.trans (Relation.ReflTransGen.single (by
      simpa only [inter_comm] using nZ j))
  have mVR : F none ⊆ (J.link (z v)).space := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    have hsJ : s.image z ∈ (J.link (z v)).faces := by
      refine ⟨(q7 _).mpr (Or.inl ⟨s, hs.1, rfl⟩), ?_, ?_⟩
      · rintro hv
        obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp hv
        exact hs.2.1 (zi hwv ▸ hw)
      · exact (q7 _).mpr (Or.inl
          ⟨insert v s, hs.2.2, (Finset.image_insert _ _ _).symm⟩)
    exact (J.link (z v)).convexHull_subset_space hsJ
      ((hconv s).subset (mem_image_of_mem z hxs))
  have mVS (w : I) : F (some w) ⊆ (J.link (z v)).space := by
    have hsJ : ({a, z w.val} : Finset (E × ℝ)) ∈ (J.link (z v)).faces := by
      have hwL : {w.val} ∈ L.faces := L.down_closed w.property.2 (by simp) (by simp)
      refine ⟨(q7 _).mpr (Or.inr (Or.inr ⟨{w.val}, hwL, by simp⟩)), ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (he | he)
        · exact az v he.symm
        · exact w.property.1 (zi he)
      · apply (q7 _).mpr
        refine Or.inr (Or.inr ⟨{v, w.val}, w.property.2, ?_⟩)
        simp only [Finset.image_insert, Finset.image_singleton, Finset.insert_comm]
    simpa only [Finset.coe_pair, convexHull_pair] using
      (J.link (z v)).convexHull_subset_space hsJ
  have hcover : (J.link (z v)).space = ⋃ i, F i := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨s, hs, hsc, hvs, hxs⟩ :=
        (J.gU8 dgF (z v) x).mp hx
      rcases (mVW K L J q7 s).mp ⟨hs, hsc⟩ with
        ⟨u, hu, huc, rfl⟩ | ⟨u, hu, huc, rfl⟩
      · have hvu : v ∈ u := by
          obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp hvs
          exact zi hwv ▸ hw
        have he : (u.image z : Set (E × ℝ)) \ {z v} =
            ((u.erase v).image z : Set (E × ℝ)) := by
          rw [Finset.image_erase zi, Finset.coe_erase]
        rw [he, ← hconv] at hxs
        obtain ⟨y, hy, rfl⟩ := hxs
        have hyK : y ∈ (K.link v).space := by
          apply (K.gU8 hpure v y).mpr
          exact ⟨u, hu, huc, hvu, by simpa only [Finset.coe_erase] using hy⟩
        exact mem_iUnion.mpr ⟨none, mem_image_of_mem z hyK⟩
      · have hvu : v ∈ u := by
          rcases Finset.mem_insert.mp hvs with he | he
          · exact (az v he.symm).elim
          · obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp he
            exact zi hwv ▸ hw
        obtain ⟨w, hw, huw⟩ : ∃ w, v ≠ w ∧ u = {v, w} := by
          obtain ⟨w₀, w₁, hww, he⟩ := Finset.card_eq_two.mp huc
          rw [he] at hvu
          rcases Finset.mem_insert.mp hvu with hv | hv
          · exact ⟨w₁, hv ▸ hww, hv ▸ he⟩
          · have hv := Finset.mem_singleton.mp hv
            exact ⟨w₀, hv ▸ hww.symm, by simpa only [hv, Finset.pair_comm] using he⟩
        subst u
        let p : I := ⟨w, hw, hu⟩
        refine mem_iUnion.mpr ⟨some p, ?_⟩
        have he : ((insert a (({v, w} : Finset E).image z) : Finset (E × ℝ)) : Set (E × ℝ)) \
            {z v} = {a, z w} := by
          ext y
          simp only [Finset.image_insert, Finset.image_singleton, Finset.coe_insert,
            Finset.coe_singleton, mem_sdiff, mem_insert_iff, mem_singleton_iff]
          have mVU : z v ≠ z w := fun h ↦ hw (zi h)
          constructor
          · rintro ⟨h | h | h, hy⟩
            · exact Or.inl h
            · exact (hy h).elim
            · exact Or.inr h
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, az v⟩
            · exact ⟨Or.inr (Or.inr rfl), mVU.symm⟩
        simpa only [he, convexHull_pair] using hxs
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      cases i with
      | none => exact mVR hi
      | some w => exact mVS w hi
  exact hcover.symm ▸ hconn
theorem abeD (hLK : L ≤ K) :
    (J.link a).space = z '' L.space := by
  have bBw (s : Finset E) : a ∉ s.image z := by
    rintro h
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
    exact az x hx.symm
  let Z : E →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E 0)
  have hconv (s : Finset E) : z '' convexHull ℝ (s : Set E) =
      convexHull ℝ (s.image z : Set (E × ℝ)) := by
    have hZ : (Z.toAffineMap : E → E × ℝ) = z := by funext x; rfl
    simpa only [hZ, Finset.coe_image] using Z.toAffineMap.image_convexHull (s : Set E)
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    rcases (q7 (insert a s)).mp hs.2.2 with ⟨u, hu, he⟩ | he | ⟨u, hu, he⟩
    · exact (bBw u (he ▸ Finset.mem_insert_self _ _)).elim
    · obtain ⟨w, hw⟩ := J.nonempty_of_mem_faces hs.1
      have hw' : w = a := Finset.mem_singleton.mp (he ▸ Finset.mem_insert_of_mem hw)
      exact (hs.2.1 (hw' ▸ hw)).elim
    · have bSy : s = u.image z := by
        have h := congrArg (fun t : Finset (E × ℝ) ↦ t.erase a) he
        simpa only [Finset.erase_insert hs.2.1, Finset.erase_insert (bBw u)] using h
      rw [bSy, ← hconv] at hxs
      obtain ⟨y, hy, rfl⟩ := hxs
      exact mem_image_of_mem z (L.convexHull_subset_space hu hy)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    have hsJ : s.image z ∈ (J.link a).faces :=
      ⟨(q7 _).mpr (Or.inl ⟨s, hLK hs, rfl⟩), bBw s,
        (q7 _).mpr (Or.inr (Or.inr ⟨s, hs, rfl⟩))⟩
    exact (J.link a).convexHull_subset_space hsJ
      ((hconv s).subset (mem_image_of_mem z hxs))
theorem kj0
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hLK : L ≤ K)
    (dhi : ∀ s ∈ L.faces, ∃ t ∈ L.faces, t.card = 2 ∧ s ⊆ t)
    (bQU : IsConnected L.space)
    (mVV : ∀ v ∈ K.vertices, IsConnected (K.link v).space) :
    ∀ p ∈ J.vertices, IsConnected (J.link p).space := by
  intro p hp
  rcases (q7 {p}).mp hp with ⟨u, hu, he⟩ | he | ⟨u, hu, he⟩
  · obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hu
    have hpv : p = z v := (Finset.mem_singleton.mp
      (he.symm ▸ Finset.mem_image_of_mem z hv)).symm
    rw [hpv]
    exact abeC K L J q7 hpure hLK dhi
      bQU.nonempty v (mVV v (K.down_closed hu
        (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)))
  · have hpv : p = a := Finset.singleton_injective he
    rw [hpv, abeD K L J q7 hLK]
    exact bQU.image z (continuous_id.prodMk continuous_const).continuousOn
  · have hpa : p = a := (Finset.mem_singleton.mp (he.symm ▸ Finset.mem_insert_self _ _)).symm
    obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces hu
    have hpv : p = z v := (Finset.mem_singleton.mp
      (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem z hv))).symm
    exact (az v (hpa.symm.trans hpv)).elim
end PoincareMT.aY.dO.Annuli
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [Qe E] (K : SimplicialComplex ℝ E) [Fintype K.faces]
theorem q6Y
    (L : SimplicialComplex ℝ E)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t) :
    (K.aaB.auK (K.ai9 L)).space =
      ⋃ v ∈ K.vertices \ L.vertices, (K.m6 {v}).space := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨v, hv, hvL, hvs⟩ := (K.q6U L hpure).mp hs
    rw [← K.bNp hv] at hvs
    exact mem_iUnion₂.mpr ⟨v, ⟨hv, hvL⟩, (K.m6 {v}).convexHull_subset_space
      hvs hxs⟩
  · intro hx
    obtain ⟨v, ⟨hv, hvL⟩, hxv⟩ := mem_iUnion₂.mp hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hxv
    rw [K.bNp hv] at hs
    exact mem_space_iff.mpr ⟨s,
      K.iTI L hpure hv hvL hs, hxs⟩
theorem q6Z
    (L : SimplicialComplex ℝ E)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t) (v : E) :
    (K.m6 {v}).space ∩
      (K.aaB.auK (K.ai9 L)).space =
      ⋃ u ∈ K.vertices \ L.vertices, (K.m6 {v, u}).space := by
  rw [K.q6Y L hpure]
  ext x
  constructor
  · rintro ⟨hxv, hx⟩
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hx
    apply mem_iUnion₂.mpr
    refine ⟨u, hu, ?_⟩
    have h := (K.bYL {v} {u}).subset ⟨hxv, hxu⟩
    simpa only [Finset.singleton_union] using h
  · intro hx
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hx
    have h := (K.bYL {v} {u}).symm.subset
      (show x ∈ (K.m6 ({v} ∪ {u})).space by
        simpa only [Finset.singleton_union] using hxu)
    exact ⟨h.1, mem_iUnion₂.mpr ⟨u, hu, h.2⟩⟩
omit [Qe E] in
theorem q48
    (L : SimplicialComplex ℝ E) :
    ((K.ai9 L) ⊓ K.aaB.auK
      (K.ai9 L)).space =
      (K.ai9 L).space ∩
        (K.aaB.auK (K.ai9 L)).space := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact ⟨mem_space_iff.mpr ⟨s, hs.1, hxs⟩, mem_space_iff.mpr ⟨s, hs.2, hxs⟩⟩
  · intro x hx
    obtain ⟨s, hsN, hsC, hxs⟩ := K.aaB.gU6
      (K.ai9 L)
      (K.aaB.auK (K.ai9 L))
      (K.bJ4 L)
      (K.aaB.egW (K.ai9 L)) hx
    exact mem_space_iff.mpr ⟨s, ⟨hsN, hsC⟩, hxs⟩
omit [Qe E] in
private theorem q60 {s t : Finset E}
    (ht : t ∈ K.faces) (hst : s ⊆ t) :
    t.centroid ℝ id ∈ (K.m6 s).space := by
  have hv : t.centroid ℝ id ∈ K.aaB.vertices :=
    (K.cEE _).mpr ⟨t, ht, rfl⟩
  apply (K.m6 s).subset_space (s := {t.centroid ℝ id}) ?_
    (Finset.mem_singleton_self _)
  exact ⟨hv, fun x hx ↦ ⟨t, ht, hst, (Finset.mem_singleton.mp hx).symm⟩⟩
omit [Qe E] in
private theorem abea
    (hdim : ∀ t ∈ K.faces, t.card ≤ 3) {t : Finset E} (htc : t.card = 3)
    {x : E} (hx : x ∈ (K.m6 t).space) : x = t.centroid ℝ id := by
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  have am4 : (s : Set E) ⊆ {t.centroid ℝ id} := by
    intro y hy
    obtain ⟨u, hu, htu, huy⟩ := hs.2 y hy
    have cL4 : t = u := Finset.eq_of_subset_of_card_le htu (by simpa [htc] using hdim u hu)
    exact huy.symm.trans (congrArg (fun s : Finset E ↦ s.centroid ℝ id) cL4.symm)
  simpa only [convexHull_singleton, mem_singleton_iff] using convexHull_mono am4 hxs
theorem abeb
    (L : SimplicialComplex ℝ E)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (kL : ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ L.vertices) → t ∈ L.faces)
    (aIs : ∀ t ∈ L.faces, t.card ≤ 2)
    {s : Finset E} (hs : s ∈ L.faces) (hsc : s.card = 2) :
    (K.m6 s).space ∩
      (K.aaB.auK (K.ai9 L)).space =
      (fun t : Finset E ↦ t.centroid ℝ id) ''
        {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t} := by
  classical
  have hdim (t : Finset E) (ht : t ∈ K.faces) : t.card ≤ 3 := by
    obtain ⟨u, _, huc, htu⟩ := hpure t ht
    exact (Finset.card_le_card htu).trans_eq huc
  rw [K.q6Y L hpure]
  ext x
  constructor
  · rintro ⟨hxs, hx⟩
    obtain ⟨v, ⟨hvK, hvL⟩, hxv⟩ := mem_iUnion₂.mp hx
    have hvs : v ∉ s := fun hvs ↦ hvL
      (L.down_closed hs (Finset.singleton_subset_iff.mpr hvs) (Finset.singleton_nonempty _))
    have q61 := (K.bYL s {v}).subset ⟨hxs, hxv⟩
    have q62 : (s ∪ {v}).card = 3 := by
      simp only [Finset.union_singleton, Finset.card_insert_of_notMem hvs, hsc]
    have hsv : s ∪ {v} ∈ K.faces := by
      by_contra hnot
      have he := K.bh1
        (show (s ∪ {v}).Nonempty from ⟨v, by simp⟩) hnot
      exact (he ▸ q61 : x ∈ (∅ : Set E)).elim
    exact ⟨s ∪ {v}, ⟨hsv, q62, Finset.subset_union_left⟩,
      (K.abea hdim q62 q61).symm⟩
  · rintro ⟨t, ⟨ht, htc, hst⟩, rfl⟩
    obtain ⟨v, hvt, hvL⟩ : ∃ v ∈ t, v ∉ L.vertices := by
      by_contra hn
      push Not at hn
      have hc := aIs t (kL t ht hn)
      omega
    have hvK : v ∈ K.vertices := K.down_closed ht
      (Finset.singleton_subset_iff.mpr hvt) (Finset.singleton_nonempty _)
    exact ⟨K.q60 ht hst,
      mem_iUnion₂.mpr ⟨v, ⟨hvK, hvL⟩,
        K.q60 ht (Finset.singleton_subset_iff.mpr hvt)⟩⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E] [Qe E]
open Classical in
theorem q46
    (K L : SimplicialComplex ℝ E) [Fintype K.faces] (hLK : L ≤ K)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space) :
    let N := K.ai9 L
    let C := K.aaB.auK N
    C.faces.Finite ∧
      (∀ s ∈ C.faces, ∃ t ∈ C.faces, t.card = 3 ∧ s ⊆ t) ∧
      (∀ v ∈ C.vertices, IsConnected (C.link v).space) ∧
      ∀ s ∈ C.faces, s.card = 2 →
        {t : Finset E | t ∈ C.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
          if s ∈ N.faces then 1 else 2 := by
  have hdim : ∀ s ∈ K.faces, s.card ≤ 3 := by
    intro s hs
    obtain ⟨t, _, htc, hst⟩ := hpure s hs
    exact (Finset.card_le_card hst).trans_eq htc
  refine ⟨K.aaB.gSJ _
    K.buk,
    K.aaB.f7v _
      (K.eCS hpure),
    K.abdZ L hLK hpure abz, ?_⟩
  intro s hs hsc
  exact K.aaB.mLh _
    K.buk (K.bJ4 L)
    (K.eCS hpure)
    (K.abd0 L hLK hpure)
    (K.fuY hdim k9) hs hsc
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.dO
theorem q2g
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {J W : Set E} {a b u v : E}
    (hJ : c8 ℝ J {a, b}) (hW : c8 ℝ W {u, v})
    (hWJ : W ⊆ J) (hab : a ≠ b) (huv : u ≠ v)
    (rP : Disjoint W {a, b}) :
    ∃ (L R : Set E) (c d : E),
      ({c, d} : Set E) = {u, v} ∧ c ≠ d ∧
      c8 ℝ L {a, c} ∧ c8 ℝ R {d, b} ∧
      Disjoint L R ∧ (L ∪ W) ∪ R = J ∧ L ∩ W = {c} ∧ W ∩ R = {d} := by
  obtain ⟨e, he, hea, heb⟩ := hJ.aDH hab
  obtain ⟨f, hf, hval⟩ := he
  have hi : InjOn f (Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((hval ⟨x, hx⟩).trans (hxy.trans (hval ⟨y, hy⟩).symm))))
  have himage : f '' Icc (0 : ℝ) 1 = J := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hval ⟨x, hx⟩ ▸ (e ⟨x, hx⟩).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      exact (hval _).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩))
  have hf0 : f 0 = a := (hval 0).symm.trans hea
  have hf1 : f 1 = b := (hval 1).symm.trans heb
  let tu := e.symm ⟨u, hWJ (hW.1 (Or.inl rfl))⟩
  let tv := e.symm ⟨v, hWJ (hW.1 (Or.inr rfl))⟩
  have htu : f tu = u :=
    (hval tu).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
  have htv : f tv = v :=
    (hval tv).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
  have htne : (tu : ℝ) ≠ tv := by
    intro h
    exact huv (htu.symm.trans ((congrArg f h).trans htv))
  let α : ℝ := min tu tv
  let β : ℝ := max tu tv
  have hαβ : α < β := min_lt_max.mpr htne
  have hα : α ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min tu.property.1 tv.property.1, (min_le_left _ _).trans tu.property.2⟩
  have hβ : β ∈ Icc (0 : ℝ) 1 :=
    ⟨tu.property.1.trans (le_max_left _ _), max_le tu.property.2 tv.property.2⟩
  have hpair : ({f α, f β} : Set E) = {u, v} := by
    rcases le_total (tu : ℝ) tv with h | h
    · simp only [α, β, min_eq_left h, max_eq_right h, htu, htv]
    · simp only [α, β, min_eq_right h, max_eq_left h, htu, htv, pair_comm]
  have hαW : f α ∈ W := hW.1 (hpair.subset (Or.inl rfl))
  have hβW : f β ∈ W := hW.1 (hpair.subset (Or.inr rfl))
  have h0α : 0 < α := by
    by_contra h
    have heq : α = 0 := le_antisymm (le_of_not_gt h) hα.1
    exact Set.disjoint_left.mp rP hαW (by rw [heq, hf0]; exact Or.inl rfl)
  have hβ1 : β < 1 := by
    by_contra h
    have heq : β = 1 := le_antisymm hβ.2 (le_of_not_gt h)
    exact Set.disjoint_left.mp rP hβW (by rw [heq, hf1]; exact Or.inr rfl)
  have agG : Icc α β ⊆ Icc (0 : ℝ) 1 :=
    fun _ ht => ⟨hα.1.trans ht.1, ht.2.trans hβ.2⟩
  have hleft : Icc 0 α ⊆ Icc (0 : ℝ) 1 :=
    fun _ ht => ⟨ht.1, ht.2.trans hα.2⟩
  have hright : Icc β 1 ⊆ Icc (0 : ℝ) 1 :=
    fun _ ht => ⟨hβ.1.trans ht.1, ht.2⟩
  have cCD : W = f '' Icc α β := by
    have hW' : c8 ℝ W {f α, f β} := hpair.symm ▸ hW
    exact hW'.fwb hf hi hαβ agG (hWJ.trans himage.symm.subset)
  refine ⟨f '' Icc 0 α, f '' Icc β 1, f α, f β, hpair,
    fun h => hαβ.ne (hi hα hβ h), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [image_pair, hf0] using
      (aa2 h0α).aqT hf hleft hi
  · simpa only [image_pair, hf1] using
      (aa2 hβ1).aqT hf hright hi
  · apply Set.disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have heq := hi (hright hy) (hleft hx) hyx
    have hβα := hy.1.trans (heq ▸ hx.2)
    exact hαβ.not_ge hβα
  · have hcover : (Icc 0 α ∪ Icc α β) ∪ Icc β 1 = Icc (0 : ℝ) 1 := by
      rw [Icc_union_Icc_eq_Icc h0α.le hαβ.le,
        Icc_union_Icc_eq_Icc hβ.1 hβ1.le]
    rw [cCD, ← image_union, ← image_union, hcover, himage]
  · have hinter : Icc 0 α ∩ Icc α β = ({α} : Set ℝ) := by
      ext t
      constructor
      · intro ht
        exact le_antisymm ht.1.2 ht.2.1
      · rintro rfl
        exact ⟨⟨hα.1, le_rfl⟩, ⟨le_rfl, hαβ.le⟩⟩
    have hmap : f '' (Icc 0 α ∩ Icc α β) = f '' Icc 0 α ∩ f '' Icc α β :=
      image_inter_on fun x hx y hy hxy => hi (agG hx) (hleft hy) hxy
    rw [cCD, ← hmap, hinter, image_singleton]
  · have hinter : Icc α β ∩ Icc β 1 = ({β} : Set ℝ) := by
      ext t
      constructor
      · intro ht
        exact le_antisymm ht.1.2 ht.2.1
      · rintro rfl
        exact ⟨⟨hαβ.le, le_rfl⟩, ⟨le_rfl, hβ.2⟩⟩
    have hmap : f '' (Icc α β ∩ Icc β 1) = f '' Icc α β ∩ f '' Icc β 1 :=
      image_inter_on fun x hx y hy hxy => hi (hright hx) (agG hy) hxy
    rw [cCD, ← hmap, hinter, image_singleton]
end PoincareMT.aY.dO
end
section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem q3p {A ar S sr : Set P2}
    (hA : c8 P2 A ar) (hS : c8 P2 S sr)
    (nZ : (A ∩ interior S).Nonempty) (hoff : (A \ S).Nonempty) :
    (interior A ∩ sr).Nonempty := by
  have ddL : (interior A ∩ interior S).Nonempty := by
    apply (closure_inter_open_nonempty_iff isOpen_interior).mp
    rwa [hA.bJ9 rfl]
  by_contra hnot
  have hdis : Disjoint (frontier (interior S)) (interior A) := by
    rw [hS.dYC rfl]
    apply Set.disjoint_left.mpr
    exact fun z hzS hzA ↦ hnot ⟨z, hzA, hzS⟩
  have hsub := (hA.dIt rfl).isPreconnected
    |>.aTT isOpen_interior hdis ddL
  have hclosed := closure_mono hsub
  rw [hA.bJ9 rfl, hS.bJ9 rfl] at hclosed
  obtain ⟨z, hz, hno⟩ := hoff
  exact hno (hclosed hz)
theorem aa73 {T A B W : Set P2}
    (hA : Qg A) (hB : Qg B) (f2w : A.Nonempty) (eX5 : B.Nonempty)
    (hcover : A ∪ B = T) (hinter : A ∩ B = W) :
    ∃ f : P2 → ℝ, Qf f ∧
      (∀ z ∈ T, f z ≤ 0 ↔ z ∈ A) ∧
      (∀ z ∈ T, 0 ≤ f z ↔ z ∈ B) ∧
      T ∩ {z | f z = 0} = W ∧
      (∀ z ∈ A \ W, f z < 0) ∧ (∀ z ∈ B \ W, 0 < f z) := by
  let f : P2 → ℝ := fun z ↦ infDist z A - infDist z B
  have hc : Qf f := (continuous_infDist_pt A).sub (continuous_infDist_pt B)
  have hneg (z : P2) (hz : z ∈ A \ W) : f z < 0 := by
    have hno : z ∉ B := fun h ↦ hz.2 (hinter.subset ⟨hz.1, h⟩)
    have hp := (hB.isClosed.notMem_iff_infDist_pos eX5).mp hno
    dsimp [f]
    rw [infDist_zero_of_mem hz.1]
    linarith
  have hpos (z : P2) (hz : z ∈ B \ W) : 0 < f z := by
    have hno : z ∉ A := fun h ↦ hz.2 (hinter.subset ⟨h, hz.1⟩)
    have hp := (hA.isClosed.notMem_iff_infDist_pos f2w).mp hno
    dsimp [f]
    rw [infDist_zero_of_mem hz.1, sub_zero]
    exact hp
  have hleft (z : P2) (hz : z ∈ T) : f z ≤ 0 ↔ z ∈ A := by
    constructor
    · intro hf
      rcases hcover.symm.subset hz with ha | hb
      · exact ha
      · by_contra hno
        exact (not_lt_of_ge hf) (hpos z ⟨hb, fun hw ↦ hno (hinter.symm.subset hw).1⟩)
    · intro ha
      dsimp [f]
      rw [infDist_zero_of_mem ha]
      exact sub_nonpos.mpr infDist_nonneg
  have hright (z : P2) (hz : z ∈ T) : 0 ≤ f z ↔ z ∈ B := by
    constructor
    · intro hf
      rcases hcover.symm.subset hz with ha | hb
      · by_contra hno
        exact (not_lt_of_ge hf) (hneg z ⟨ha, fun hw ↦ hno (hinter.symm.subset hw).2⟩)
      · exact hb
    · intro hb
      dsimp [f]
      rw [infDist_zero_of_mem hb, sub_zero]
      exact infDist_nonneg
  refine ⟨f, hc, hleft, hright, ?_, hneg, hpos⟩
  ext z
  constructor
  · rintro ⟨hz, hf⟩
    exact hinter.subset ⟨(hleft z hz).mp hf.le, (hright z hz).mp hf.ge⟩
  · intro hz
    have hh := hinter.symm.subset hz
    refine ⟨hcover.subset (Or.inl hh.1), ?_⟩
    exact le_antisymm ((hleft _ (hcover.subset (Or.inl hh.1))).mpr hh.1)
      ((hright _ (hcover.subset (Or.inl hh.1))).mpr hh.2)
theorem q3i {S sq T tq W Z : Set P2} {a b x y : P2}
    (hS : c8 P2 S sq) (hT : c8 P2 T tq)
    (hST : S ⊆ T \ tq) (hW : c8 ℝ W {a, b})
    (hZ : c8 ℝ Z {x, y}) (hab : a ≠ b) (hxy : x ≠ y)
    (ha : a ∈ sq) (hb : b ∈ sq) (hx : x ∈ tq) (hy : y ∈ tq)
    (eBD : W \ {a, b} ⊆ S \ sq) (iSf : Z \ {x, y} ⊆ T \ tq)
    (hWS : W ⊆ S) (hZS : Z ∩ S = W) :
    ∃ A B U V u v : Set P2,
      c8 P2 A (U ∪ Z) ∧ c8 P2 B (Z ∪ V) ∧
      A ∪ B = T ∧ A ∩ B = Z ∧ A ∩ tq = U ∧ B ∩ tq = V ∧
      c8 ℝ U {x, y} ∧ c8 ℝ V {x, y} ∧
      U ∪ V = tq ∧ U ∩ V = {x, y} ∧
      c8 ℝ u {a, b} ∧ c8 ℝ v {a, b} ∧
      u ∪ v = sq ∧ u ∩ v = {a, b} ∧
      u = sq ∩ A ∧ v = sq ∩ B ∧
      c8 P2 (S ∩ A) (W ∪ u) ∧
      c8 P2 (S ∩ B) (W ∪ v) ∧
      u \ {a, b} ⊆ A \ (U ∪ Z) ∧ v \ {a, b} ⊆ B \ (Z ∪ V) := by
  obtain ⟨U, V, hU, hV, hUV, hIV⟩ := hT.b3g hx hy hxy
  obtain ⟨A, B, hA, hB, hcover, hinter, hAU, hBV⟩ :=
    hT.ciP hU hV hZ hxy hIV.subset hUV iSf
  have hAT : A ⊆ T := subset_union_left.trans hcover.subset
  have hBT : B ⊆ T := subset_union_right.trans hcover.subset
  have hZA : Z ⊆ A := fun z hz ↦ (hinter.symm.subset hz).1
  have hZB : Z ⊆ B := fun z hz ↦ (hinter.symm.subset hz).2
  have hWZ : W ⊆ Z := fun z hz ↦ (hZS.symm.subset hz).1
  have fvn : W ∩ sq = {a, b} := by
    apply Subset.antisymm
    · intro z hz
      by_contra hn
      exact (eBD ⟨hz.1, hn⟩).2 hz.2
    · rintro z (rfl | rfl)
      · exact ⟨hW.1 (Or.inl rfl), ha⟩
      · exact ⟨hW.1 (Or.inr rfl), hb⟩
  obtain ⟨f, hf, hleft, hright, hzero, hneg, hpos⟩ :=
    aa73 hA.isCompact hB.isCompact
      (hA.bnp.nonempty.mono sdiff_subset)
      (hB.bnp.nonempty.mono sdiff_subset) hcover hinter
  have mSJ : S ∩ {z | f z = 0} = W := by
    ext z
    constructor
    · intro hz
      exact hZS.subset ⟨hzero.subset ⟨(hST hz.1).1, hz.2⟩, hz.1⟩
    · intro hz
      exact ⟨hWS hz, (hzero.symm.subset (hWZ hz)).2⟩
  have gUl : sq ∩ {z | f z = 0} = {a, b} := by
    ext z
    constructor
    · intro hz
      exact fvn.subset ⟨mSJ.subset ⟨hS.1 hz.1, hz.2⟩, hz.1⟩
    · intro hz
      exact ⟨(fvn.symm.subset hz).2, (mSJ.symm.subset (hW.1 hz)).2⟩
  obtain ⟨p, hpW, cQU⟩ := hW.bnp.nonempty
  have hpS : p ∈ interior S := by
    rw [hS.aYn rfl]
    exact eBD ⟨hpW, cQU⟩
  have hxZ : x ∈ Z := hZ.1 (Or.inl rfl)
  have hxS : x ∉ S := fun hh ↦ (hST hh).2 hx
  obtain ⟨z, hzA, bZG⟩ := q3p hA hS
    ⟨p, hZA (hWZ hpW), hpS⟩ ⟨x, hZA hxZ, hxS⟩
  have abH : ∃ z ∈ sq, f z < 0 := by
    refine ⟨z, bZG, hneg z ⟨interior_subset hzA, ?_⟩⟩
    intro hzZ
    have hh := hzA
    rw [hA.aYn rfl] at hh
    exact hh.2 (Or.inr hzZ)
  obtain ⟨z, hzB, bZG⟩ := q3p hB hS
    ⟨p, hZB (hWZ hpW), hpS⟩ ⟨x, hZB hxZ, hxS⟩
  have mo : ∃ z ∈ sq, 0 < f z := by
    refine ⟨z, bZG, hpos z ⟨interior_subset hzB, ?_⟩⟩
    intro hzZ
    have hh := hzB
    rw [hB.aYn rfl] at hh
    exact hh.2 (Or.inl hzZ)
  obtain ⟨q₀, q₁, hq₀, hq₁, eZi, _⟩ := hS.b3g ha hb hab
  obtain ⟨hu, hv⟩ := gUm hq₀ hq₁ eZi f
    hf.continuousOn gUl abH mo
  obtain ⟨aec, aeB⟩ := hS.mSK f hf.continuousOn
    hW hab mSJ gUl hu hv abH mo
  let u := sq ∩ {z | f z ≤ 0}
  let v := sq ∩ {z | 0 ≤ f z}
  have aa74 : S ∩ {z | f z ≤ 0} = S ∩ A := by
    ext z
    exact and_congr_right (fun hz ↦ hleft z (hST hz).1)
  have aa75 : S ∩ {z | 0 ≤ f z} = S ∩ B := by
    ext z
    exact and_congr_right (fun hz ↦ hright z (hST hz).1)
  have hM : c8 P2 (S ∩ A) (W ∪ u) := by
    simpa only [aa74, union_comm] using aec
  have hP : c8 P2 (S ∩ B) (W ∪ v) := by
    simpa only [aa75] using aeB
  refine ⟨A, B, U, V, u, v, hA, hB, hcover, hinter, hAU, hBV,
    hU, hV, hUV, hIV, hu, hv, ?_, ?_, ?_, ?_, hM, hP, ?_, ?_⟩
  · ext z
    change (z ∈ sq ∧ f z ≤ 0) ∨ (z ∈ sq ∧ 0 ≤ f z) ↔ z ∈ sq
    constructor
    · exact fun hh ↦ hh.elim And.left And.left
    · intro hz
      exact (le_total (f z) 0).elim (fun hh ↦ Or.inl ⟨hz, hh⟩) (fun hh ↦ Or.inr ⟨hz, hh⟩)
  · ext z
    change (z ∈ sq ∧ f z ≤ 0) ∧ (z ∈ sq ∧ 0 ≤ f z) ↔ z ∈ ({a, b} : Set P2)
    constructor
    · intro hz
      exact gUl.subset ⟨hz.1.1, le_antisymm hz.1.2 hz.2.2⟩
    · intro hz
      have hh := gUl.symm.subset hz
      exact ⟨⟨hh.1, hh.2.le⟩, hh.1, hh.2.ge⟩
  · ext z
    exact and_congr_right (fun hz ↦ hleft z (hST (hS.1 hz)).1)
  · ext z
    exact and_congr_right (fun hz ↦ hright z (hST (hS.1 hz)).1)
  · rintro z ⟨hz, hnot⟩
    refine ⟨(hleft z (hST (hS.1 hz.1)).1).mp hz.2, ?_⟩
    rintro (hzU | hzZ)
    · exact (hST (hS.1 hz.1)).2 (hUV.subset (Or.inl hzU))
    · exact hnot (gUl.subset ⟨hz.1, (hzero.symm.subset hzZ).2⟩)
  · rintro z ⟨hz, hnot⟩
    refine ⟨(hright z (hST (hS.1 hz.1)).1).mp hz.2, ?_⟩
    rintro (hzZ | hzV)
    · exact hnot (gUl.subset ⟨hz.1, (hzero.symm.subset hzZ).2⟩)
    · exact (hST (hS.1 hz.1)).2 (hUV.subset (Or.inr hzV))
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.aa7f
    (U : TopologicalSpace.Opens V3) (hU : Nonempty U) {K : Set U}
    (hK : j3 (fun _ : Unit => U.openPartialHomeomorphSubtypeCoe hU) K)
    (hcompact : Qg K) :
    j3 (fun _ : Unit => OpenPartialHomeomorph.refl V3)
      ((Subtype.val : U → V3) '' K) := by
  let j := U.openPartialHomeomorphSubtypeCoe hU
  have hjs : j.source = univ := rfl
  have himage : Qg ((Subtype.val : U → V3) '' K) :=
    hcompact.image continuous_subtype_val
  refine ⟨fun _ => ⟨(), mem_univ _⟩, ?_, himage.isClosed, ?_⟩
  · intro i k
    simpa using (jz V3).id_mem
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := himage.isClosed.frontier_subset hx
    have hpre : (Subtype.val : U → V3) ⁻¹' ((Subtype.val : U → V3) '' K) = K :=
      preimage_image_eq K Subtype.val_injective
    have hopen : IsOpenMap (Subtype.val : U → V3) := U.isOpen.isOpenMap_subtype_val
    have cW := hopen.preimage_frontier_eq_frontier_preimage
      (continuous_subtype_val : Qf (Subtype.val : U → V3))
      ((Subtype.val : U → V3) '' K)
    rw [hpre] at cW
    have auv : y ∈ frontier K := cW.subset hx
    obtain ⟨ell, v, B, hv, hyB, hyzero, hB, kF⟩ := hK.halfspace y auv
    let C := j.symm.trans B
    have hyj : j y ∈ j.target := j.mapsTo (hjs.symm ▸ mem_univ y)
    have hyC : (y : V3) ∈ C.source := by
      refine ⟨hyj, ?_⟩
      change j.symm (j y) ∈ B.source
      rw [j.left_inv (hjs.symm ▸ mem_univ y)]
      exact hyB
    have hCy : C y = B y := by
      change B (j.symm (j y)) = B y
      rw [j.left_inv (hjs.symm ▸ mem_univ y)]
    refine ⟨ell, v, C, hv, hyC, hCy ▸ hyzero, ?_, ?_⟩
    · intro i
      simpa only [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans]
        using hB ()
    · intro z hz
      have hjz : ((j.symm z : U) : V3) = z := j.right_inv hz.1
      change z ∈ (Subtype.val : U → V3) '' K ↔ 0 ≤ ell (B (j.symm z))
      rw [← kF (j.symm z) hz.2]
      constructor
      · rintro ⟨w, hw, hwz⟩
        have heq : w = j.symm z := Subtype.ext (hwz.trans hjz.symm)
        exact heq ▸ hw
      · intro hzK
        exact ⟨j.symm z, hzK, hjz⟩
theorem aa3J
    (U : TopologicalSpace.Opens V3) (hU : Nonempty U) {R A : Set U} {W : Set V3}
    (hR : j3 (fun _ : Unit => U.openPartialHomeomorphSubtypeCoe hU) R)
    (hA : Qg A) (hAR : A ⊆ R) (hW : IsOpen W)
    (hAW : (Subtype.val : U → V3) '' A ⊆ W) :
    ∃ K V : Set V3, Qg K ∧
      j3 (fun _ : Unit => OpenPartialHomeomorph.refl V3) K ∧
      (Subtype.val : U → V3) '' A ⊆ K ∧
      K ⊆ ((Subtype.val : U → V3) '' R) ∩ W ∧
      IsOpen V ∧ (Subtype.val : U → V3) '' A ⊆ V ∧ V ⊆ (U : Set V3) ∩ W ∧
      K ∩ V = ((Subtype.val : U → V3) '' R) ∩ V ∧
      frontier K ∩ V = frontier ((Subtype.val : U → V3) '' R) ∩ V := by
  obtain ⟨K0, V0, hK0, aRw, hAK, hKW, hV0, hAV, hVW, hlocal, _, _⟩ :=
    hR.mJL hA hAR (hW.preimage continuous_subtype_val)
      (fun x hx => hAW (mem_image_of_mem Subtype.val hx))
  let K : Set V3 := Subtype.val '' K0
  let V : Set V3 := Subtype.val '' V0
  have hV : IsOpen V := U.isOpen.isOpenMap_subtype_val V0 hV0
  have bbJ : K ∩ V = (Subtype.val '' R) ∩ V := by
    rw [← image_inter Subtype.val_injective, hlocal, image_inter Subtype.val_injective]
  refine ⟨K, V, hK0.image continuous_subtype_val, aRw.aa7f U hU hK0,
    image_mono hAK, ?_, hV, image_mono hAV, ?_, bbJ, ?_⟩
  · rintro x ⟨y, hy, rfl⟩
    exact ⟨mem_image_of_mem Subtype.val (hKW hy).1, (hKW hy).2⟩
  · rintro x ⟨y, hy, rfl⟩
    exact ⟨y.property, hVW hy⟩
  · calc
      frontier K ∩ V = frontier (K ∩ V) ∩ V := (frontier_inter_open_inter hV).symm
      _ = frontier ((Subtype.val '' R) ∩ V) ∩ V :=
        congrArg (fun S => frontier S ∩ V) bbJ
      _ = frontier (Subtype.val '' R) ∩ V := frontier_inter_open_inter hV
end PoincareMT.aY
end
section
open Set aDv
namespace Set
variable {X : Type*} [Qa X] [Qc ℝ X]
  [FiniteDimensional ℝ X]
theorem c8.iRt {s u b c d q : Set X}
    (hs : c8 (ℝ × ℝ) s (b ∪ d))
    (hu : c8 (ℝ × ℝ) u (c ∪ d))
    (hb : c8 ℝ b q) (hc : c8 ℝ c q)
    (hd : c8 ℝ d q)
    (hbd : b ∩ d = q) (hcd : c ∩ d = q) (hsu : s ∩ u = d) :
    c8 (ℝ × ℝ) (s ∪ u) (b ∪ c) := by
  obtain ⟨B, C, hR, hL, hB, hC, hBI, hCI, htarget⟩ := mQN
  obtain ⟨e, he, heq⟩ := hd.buh khR
  obtain ⟨H, hH, hHd, hHb, hHD⟩ := hs.c42 hR
    hb hB hbd hBI e he heq
  obtain ⟨G, hG, hGd, hGc, _⟩ := hu.c42 hL
    hc hC hcd hCI e he heq
  have adq (x : s) : (x : X) ∈ u ↔
      (H x : ℝ × ℝ) ∈ convexHull ℝ (range aON) := by
    have hx : (x : X) ∈ u ↔ (x : X) ∈ d := by
      rw [← hsu]
      simp only [mem_inter_iff, x.property, true_and]
    have hy : (H x : ℝ × ℝ) ∈ segment ℝ (0, 1) (0, 0) ↔
        (H x : ℝ × ℝ) ∈ convexHull ℝ (range aON) := by
      rw [← f8L]
      simp only [mem_inter_iff, (H x).property, true_and]
    exact hx.trans ((hHD x).trans hy)
  have hagree (x : X) (hxs : x ∈ s) (hxu : x ∈ u) :
      (H ⟨x, hxs⟩ : ℝ × ℝ) = G ⟨x, hxu⟩ := by
    have hxd : x ∈ d := hsu ▸ And.intro hxs hxu
    exact (congrArg (fun y : convexHull ℝ (range atV) => (y : ℝ × ℝ))
      (hHd ⟨x, hxd⟩)).trans
      (congrArg (fun y : convexHull ℝ (range aON) => (y : ℝ × ℝ))
        (hGd ⟨x, hxd⟩)).symm
  obtain ⟨E, hE, hEH, hEG⟩ := Homeomorph.a8h H G hH hG adq hagree
  have hbs : b ⊆ s := fun _ hx => hs.1 (Or.inl hx)
  have hcu : c ⊆ u := fun _ hx => hu.1 (Or.inl hx)
  have hBR : B ⊆ convexHull ℝ (range atV) := fun _ hx => hR.1 (Or.inl hx)
  have hCL : C ⊆ convexHull ℝ (range aON) := fun _ hx => hL.1 (Or.inl hx)
  apply htarget.bnm (union_subset_union hbs hcu) E hE
  intro x
  rcases x.property with hxs | hxu
  · have hval : (E x : ℝ × ℝ) = H ⟨x, hxs⟩ := hEH ⟨x, hxs⟩
    rw [hval]
    exact (fuZ hcu hb.1 hsu hcd hxs).trans
      ((hHb ⟨x, hxs⟩).trans
        (fuZ hCL hB.1 f8L hCI
          (H ⟨x, hxs⟩).property).symm)
  · have hval : (E x : ℝ × ℝ) = G ⟨x, hxu⟩ := hEG ⟨x, hxu⟩
    rw [hval, union_comm b c, union_comm B C]
    have hus : u ∩ s = d := by rwa [inter_comm]
    have hLR : convexHull ℝ (range aON) ∩ convexHull ℝ (range atV) =
        segment ℝ (0, 1) (0, 0) := by rw [inter_comm, f8L]
    exact (fuZ hbs hc.1 hus hbd hxu).trans
      ((hGc ⟨x, hxu⟩).trans
        (fuZ hBR hC.1 hLR hBI (G ⟨x, hxu⟩).property).symm)
theorem c8.fum {s u b c d : Set X} {a z : X}
    (hs : c8 (ℝ × ℝ) s b)
    (hu : c8 (ℝ × ℝ) u c)
    (hd : c8 ℝ d {a, z}) (hdb : d ⊆ b) (hdc : d ⊆ c)
    (haz : a ≠ z) (hsu : s ∩ u = d) :
    c8 (ℝ × ℝ) (s ∪ u) ((b ∪ c) \ (d \ {a, z})) := by
  obtain ⟨b', hb', d8S, hiDb⟩ := hs.bG2 hd hdb haz
  obtain ⟨c', hc', q1I, hiDc⟩ := hu.bG2 hd hdc haz
  have hs' : c8 (ℝ × ℝ) s (b' ∪ d) := by rwa [union_comm, d8S]
  have hu' : c8 (ℝ × ℝ) u (c' ∪ d) := by rwa [union_comm, q1I]
  have hb'd : b' ∩ d = {a, z} := by rwa [inter_comm]
  have hc'd : c' ∩ d = {a, z} := by rwa [inter_comm]
  have fq : (b ∪ c) \ (d \ {a, z}) = b' ∪ c' := by
    ext x
    have q1J : x ∈ ({a, z} : Set X) → x ∈ b' := fun hx => hb'.1 hx
    have afzj : x ∈ ({a, z} : Set X) → x ∈ c' := fun hx => hc'.1 hx
    have afzk : x ∈ d → x ∈ b' → x ∈ ({a, z} : Set X) :=
      fun hx hb => hiDb.subset ⟨hx, hb⟩
    have afzl : x ∈ d → x ∈ c' → x ∈ ({a, z} : Set X) :=
      fun hx hc => hiDc.subset ⟨hx, hc⟩
    rw [← d8S, ← q1I]
    simp only [mem_sdiff, mem_union]
    tauto
  rw [fq]
  exact hs'.iRt hu' hb' hc' hd hb'd hc'd hsu
end Set
end
section
open Set Geometry aDv
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "i0" => (0 : unitInterval)
local notation "i1" => (1 : unitInterval)
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "TE" => segment ℝ ((0, 1) : P2) (0, 0)
private theorem q2y {E : Type*} [Qd E]
    {W : Set E} {a b : E} (p : I01 ≃ₜ W)
    (h0 : (p i0 : E) = a) (h1 : (p i1 : E) = b) (x : W) :
    (x : E) ∈ ({a, b} : Set E) ↔ p.symm x = i0 ∨ p.symm x = i1 := by
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (hx | hx)
    · left
      apply p.injective
      rw [p.apply_symm_apply]
      exact Subtype.ext (hx.trans h0.symm)
    · right
      apply p.injective
      rw [p.apply_symm_apply]
      exact Subtype.ext (hx.trans h1.symm)
  · rintro (hx | hx)
    · left
      have h := congrArg (fun t : I01 => (p t : E)) hx
      simpa only [p.apply_symm_apply, h0] using h
    · right
      have h := congrArg (fun t : I01 => (p t : E)) hx
      simpa only [p.apply_symm_apply, h1] using h
private theorem q2z
    {E : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E]
    {S Q W : Set E} {a b : E} (hS : c8 P2 S Q)
    (hW : c8 ℝ W {a, b}) (hWQ : W ⊆ Q) (hab : a ≠ b)
    (p : I01 ≃ₜ W) (hp : p.f8)
    (hp0 : (p i0 : E) = a) (hp1 : (p i1 : E) = b)
    {T C : Set P2} (hT : c8 P2 T (C ∪ TE))
    (hC : c8 ℝ C {(0, 1), (0, 0)})
    (hCE : C ∩ TE = {(0, 1), (0, 0)})
    (q : I01 ≃ₜ TE) (hq : q.f8)
    (hq0 : (q i0 : P2) = (0, 1)) (hq1 : (q i1 : P2) = (0, 0)) :
    ∃ (B : Set E) (H : S ≃ₜ T),
      c8 ℝ B {a, b} ∧ W ∪ B = Q ∧ W ∩ B = {a, b} ∧
      H.f8 ∧
      (∀ t : I01, (H ⟨p t, hS.1 (hWQ (p t).property)⟩ : P2) = q t) ∧
      ∀ x : S, (x : E) ∈ B ↔ (H x : P2) ∈ C := by
  obtain ⟨B, hB, hWB, aa6a⟩ := hS.bG2 hW hWQ hab
  have hS' : c8 P2 S (B ∪ W) := by rwa [union_comm, hWB]
  have hBW : B ∩ W = {a, b} := by rwa [inter_comm]
  let d : W ≃ₜ TE := p.symm.trans q
  have hd : d.f8 := hp.symm.trans hq
  have hdmem (x : W) : (x : E) ∈ ({a, b} : Set E) ↔
      (d x : P2) ∈ ({(0, 1), (0, 0)} : Set P2) := by
    change (x : E) ∈ ({a, b} : Set E) ↔
      (q (p.symm x) : P2) ∈ ({(0, 1), (0, 0)} : Set P2)
    rw [q2y p hp0 hp1 x,
      q2y q hq0 hq1 (q (p.symm x)), q.symm_apply_apply]
  obtain ⟨H, hH, hHW, hHB, _⟩ :=
    hS'.c42 hT hB hC hBW hCE d hd hdmem
  refine ⟨B, H, hB, hWB, aa6a, hH, ?_, hHB⟩
  intro t
  have h := congrArg (fun y : T => (y : P2)) (hHW (p t))
  change (H ⟨p t, _⟩ : P2) = (q (p.symm (p t)) : P2) at h
  simpa only [p.symm_apply_apply] using h
theorem khQ
    {E0 E1 F X ι : Type*}
    [Qa E0] [Qc ℝ E0] [FiniteDimensional ℝ E0]
    [Qa E1] [Qc ℝ E1] [FiniteDimensional ℝ E1]
    [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
    [Qd X] (e : ι → Qb X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {S0 Q0 W0 : Set E0} {S1 Q1 W1 : Set E1} {a0 b0 : E0} {a1 b1 : E1}
    (hS0 : c8 P2 S0 Q0) (hS1 : c8 P2 S1 Q1)
    (hW0 : c8 ℝ W0 {a0, b0}) (hW1 : c8 ℝ W1 {a1, b1})
    (bzj : W0 ⊆ Q0) (bNx : W1 ⊆ Q1) (hab0 : a0 ≠ b0) (hab1 : a1 ≠ b1)
    (p0 : I01 ≃ₜ W0) (p1 : I01 ≃ₜ W1)
    (hp0 : p0.f8) (hp1 : p1.f8)
    (bBu : (p0 i0 : E0) = a0) (bvx : (p0 i1 : E0) = b0)
    (bwh : (p1 i0 : E1) = a1) (bGo : (p1 i1 : E1) = b1)
    {f0 : E0 → X} {f1 : E1 → X}
    (hf0 : e5 e f0 S0) (hf1 : e5 e f1 S1)
    (hagree : ∀ t : I01, f0 (p0 t) = f1 (p1 t)) :
    ∃ (B0 : Set E0) (B1 : Set E1) (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL)
      (p : I01 ≃ₜ TE) (g : P2 → X),
      c8 ℝ B0 {a0, b0} ∧ c8 ℝ B1 {a1, b1} ∧
      W0 ∪ B0 = Q0 ∧ W1 ∪ B1 = Q1 ∧
      W0 ∩ B0 = {a0, b0} ∧ W1 ∩ B1 = {a1, b1} ∧
      n0.f8 ∧ n1.f8 ∧ p.f8 ∧
      (p i0 : P2) = (0, 1) ∧ (p i1 : P2) = (0, 0) ∧
      (∀ t : I01, (n0 ⟨p0 t, hS0.1 (bzj (p0 t).property)⟩ : P2) = p t) ∧
      (∀ t : I01, (n1 ⟨p1 t, hS1.1 (bNx (p1 t).property)⟩ : P2) = p t) ∧
      e5 e g (TR ∪ TL) ∧
      (∀ x : S0, g (n0 x) = f0 x) ∧ (∀ x : S1, g (n1 x) = f1 x) ∧
      g '' (TR ∪ TL) = f0 '' S0 ∪ f1 '' S1 ∧
      c8 P2 (TR ∪ TL)
        ((fun x : S0 => (n0 x : P2)) '' (Subtype.val ⁻¹' B0) ∪
         (fun x : S1 => (n1 x : P2)) '' (Subtype.val ⁻¹' B1)) ∧
      ∀ Z : Set X, (TR ∪ TL) ∩ g ⁻¹' Z =
        (fun x : S0 => (n0 x : P2)) '' {x : S0 | f0 x ∈ Z} ∪
        (fun x : S1 => (n1 x : P2)) '' {x : S1 | f1 x ∈ Z} := by
  classical
  obtain ⟨C0, C1, hR, hL, hC0, hC1, hC0E, hC1E, oL⟩ :=
    mQN
  obtain ⟨p, hp, hpzero, dn8⟩ :=
    khR.aDH (by norm_num)
  obtain ⟨B0, n0, hB0, mRm, mRn, hn0, cwT, q2A⟩ :=
    q2z hS0 hW0 bzj hab0 p0 hp0 bBu bvx
      hR hC0 hC0E p hp hpzero dn8
  obtain ⟨B1, n1, hB1, hW1B, aa6e, hn1, cwU, q2B⟩ :=
    q2z hS1 hW1 bNx hab1 p1 hp1 bwh bGo
      hL hC1 hC1E p hp hpzero dn8
  obtain ⟨r0, hr0, q2C⟩ := hn0.symm
  obtain ⟨r1, hr1, q2D⟩ := hn1.symm
  have q2E (x : S0) : r0 (n0 x) = x := by
    have h := q2C (n0 x)
    rw [n0.symm_apply_apply] at h
    exact h.symm
  have q2F (x : S1) : r1 (n1 x) = x := by
    have h := q2D (n1 x)
    rw [n1.symm_apply_apply] at h
    exact h.symm
  have hr0p (t : I01) : r0 (p t) = p0 t := by
    have h := q2E ⟨p0 t, hS0.1 (bzj (p0 t).property)⟩
    rwa [cwT t] at h
  have jqb (t : I01) : r1 (p t) = p1 t := by
    have h := q2F ⟨p1 t, hS1.1 (bNx (p1 t).property)⟩
    rwa [cwU t] at h
  have mIG (x : P2) (hxR : x ∈ TR) (hxL : x ∈ TL) :
      f0 (r0 x) = f1 (r1 x) := by
    have hxE : x ∈ TE := f8L.subset ⟨hxR, hxL⟩
    let t : I01 := p.symm ⟨x, hxE⟩
    have hpt : (p t : P2) = x := congrArg Subtype.val (p.apply_symm_apply ⟨x, hxE⟩)
    rw [← hpt, hr0p, jqb]
    exact hagree t
  let g : P2 → X := fun x => if x ∈ TR then f0 (r0 x) else f1 (r1 x)
  have hg0 (x : P2) (hx : x ∈ TR) : g x = f0 (r0 x) := by
    dsimp only [g]
    rw [if_pos hx]
  have hg1 (x : P2) (hx : x ∈ TL) : g x = f1 (r1 x) := by
    by_cases hxR : x ∈ TR
    · exact (hg0 x hxR).trans (mIG x hxR hx)
    · dsimp only [g]
      rw [if_neg hxR]
  have aYq (x : S0) : g (n0 x) = f0 x := by
    rw [hg0 _ (n0 x).property, q2E]
  have aWN (x : S1) : g (n1 x) = f1 x := by
    rw [hg1 _ (n1 x).property, q2F]
  have dPo : MapsTo r0 TR S0 := by
    intro x hx
    rw [← q2C ⟨x, hx⟩]
    exact (n0.symm ⟨x, hx⟩).property
  have fd2 : MapsTo r1 TL S1 := by
    intro x hx
    rw [← q2D ⟨x, hx⟩]
    exact (n1.symm ⟨x, hx⟩).property
  have aa6g := hr0
  have aa6h := hr1
  obtain ⟨K0, hK0, aGr, _⟩ := aa6g
  obtain ⟨K1, hK1, cVK, _⟩ := aa6h
  have cfT : e5 e g K0.space := by
    have hr : fF r0 K0.space := by simpa only [aGr] using hr0
    have hm : MapsTo r0 K0.space S0 := by simpa only [aGr] using dPo
    exact (hf0.afH K0 hK0 hr hm).congr
      (fun x hx => (hg0 x (aGr.subset hx)).symm)
  have eMt : e5 e g K1.space := by
    have hr : fF r1 K1.space := by simpa only [cVK] using hr1
    have hm : MapsTo r1 K1.space S1 := by simpa only [cVK] using fd2
    exact (hf1.afH K1 hK1 hr hm).congr
      (fun x hx => (hg1 x (cVK.subset hx)).symm)
  have hreg : e5 e g (TR ∪ TL) := by
    have h := e5.cL6 lV K0 K1 hK0 hK1 cfT eMt
    simpa only [aGr, cVK] using h
  have cJJ : (fun x : S0 => (n0 x : P2)) '' (Subtype.val ⁻¹' B0) = C0 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (q2A x).mp hx
    · intro hy
      let yR : TR := ⟨y, hR.1 (Or.inl hy)⟩
      refine ⟨n0.symm yR, (q2A _).mpr ?_, ?_⟩
      · simpa only [n0.apply_symm_apply] using hy
      · exact congrArg Subtype.val (n0.apply_symm_apply yR)
  have cJK : (fun x : S1 => (n1 x : P2)) '' (Subtype.val ⁻¹' B1) = C1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (q2B x).mp hx
    · intro hy
      let yL : TL := ⟨y, hL.1 (Or.inl hy)⟩
      refine ⟨n1.symm yL, (q2B _).mpr ?_, ?_⟩
      · simpa only [n1.apply_symm_apply] using hy
      · exact congrArg Subtype.val (n1.apply_symm_apply yL)
  refine ⟨B0, B1, n0, n1, p, g, hB0, hB1, mRm, hW1B, mRn, aa6e,
    hn0, hn1, hp, hpzero, dn8, cwT, cwU, hreg, aYq, aWN, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hxR | hxL, rfl⟩
      · exact Or.inl ⟨r0 x, dPo hxR, (hg0 x hxR).symm⟩
      · exact Or.inr ⟨r1 x, fd2 hxL, (hg1 x hxL).symm⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨n0 ⟨x, hx⟩, Or.inl (n0 ⟨x, hx⟩).property, aYq ⟨x, hx⟩⟩
      · exact ⟨n1 ⟨x, hx⟩, Or.inr (n1 ⟨x, hx⟩).property, aWN ⟨x, hx⟩⟩
  · rw [cJJ, cJK]
    exact oL
  · intro Z
    ext y
    constructor
    · rintro ⟨hyR | hyL, hyZ⟩
      · refine Or.inl ⟨n0.symm ⟨y, hyR⟩, ?_, ?_⟩
        · change f0 (n0.symm ⟨y, hyR⟩) ∈ Z
          rw [← aYq, n0.apply_symm_apply]
          exact hyZ
        · exact congrArg Subtype.val (n0.apply_symm_apply ⟨y, hyR⟩)
      · refine Or.inr ⟨n1.symm ⟨y, hyL⟩, ?_, ?_⟩
        · change f1 (n1.symm ⟨y, hyL⟩) ∈ Z
          rw [← aWN, n1.apply_symm_apply]
          exact hyZ
        · exact congrArg Subtype.val (n1.apply_symm_apply ⟨y, hyL⟩)
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · refine ⟨Or.inl (n0 x).property, ?_⟩
        change g (n0 x) ∈ Z
        rw [aYq]
        exact hx
      · refine ⟨Or.inr (n1 x).property, ?_⟩
        change g (n1 x) ∈ Z
        rw [aWN]
        exact hx
end PoincareMT.aY.dO
end
section
open Set
namespace PoincareMT.aY.dO
theorem aa5i
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S Q : Set E} (hS : c8 (ℝ × ℝ) S Q)
    (D U W : Bool → Set E) (a b : Bool → E)
    (hD : ∀ i, c8 (ℝ × ℝ) (D i) (U i ∪ W i))
    (hDS : ∀ i, D i ⊆ S)
    (hU : ∀ i, c8 ℝ (U i) {a i, b i}) (hUQ : ∀ i, U i ⊆ Q)
    (hW : ∀ i, c8 ℝ (W i) {a i, b i}) (hab : ∀ i, a i ≠ b i)
    (kZ : ∀ i, W i \ {a i, b i} ⊆ S \ Q)
    (hdisj : Disjoint (D false) (D true)) :
    let C := S \ ((D false \ W false) ∪ (D true \ W true))
    c8 (ℝ × ℝ) C (((C ∩ Q) ∪ W false) ∪ W true) ∧
      (D false ∪ D true) ∪ C = S ∧ ∀ i, D i ∩ C = W i := by
  obtain ⟨V0, _, hQV0, _, hC0, cQL, aa6u, _, cQX⟩ :=
    hS.dua (hD false) (hDS false)
      (hU false) (hUQ false) (hW false) (hab false) (kZ false)
  let C0 := S \ (D false \ W false)
  have hWD (i : Bool) : W i ⊆ D i := subset_union_right.trans (hD i).1
  have mRY : D true ⊆ C0 := by
    intro x hx
    exact ⟨hDS true hx, fun h => Set.disjoint_left.mp hdisj h.1 hx⟩
  have aa6v : U true ⊆ W false ∪ V0 := by
    intro x hx
    exact Or.inr (cQX.subset ⟨mRY ((hD true).1 (Or.inl hx)), hUQ true hx⟩)
  have aa6w : W true \ {a true, b true} ⊆ C0 \ (W false ∪ V0) := by
    intro x hx
    refine ⟨mRY (hWD true hx.1), ?_⟩
    rintro (hxW | hxV)
    · exact Set.disjoint_left.mp hdisj (hWD false hxW) (hWD true hx.1)
    · exact (kZ true hx).2 (hQV0.subset (Or.inr hxV))
  obtain ⟨V1, _, _, _, hC1, dQn, aa6x, _, cQY⟩ :=
    hC0.dua (hD true) mRY
      (hU true) aa6v (hW true) (hab true) aa6w
  let C1 := C0 \ (D true \ W true)
  have q2J : W false ⊆ C1 := by
    intro x hx
    exact ⟨hC0.1 (Or.inl hx), fun h => Set.disjoint_left.mp hdisj (hWD false hx) h.1⟩
  have hV1 : V1 = W false ∪ (C1 ∩ Q) := by
    rw [← cQY]
    ext x
    constructor
    · rintro ⟨hxC, hxW | hxV⟩
      · exact Or.inl hxW
      · exact Or.inr ⟨hxC, (cQX.symm.subset hxV).2⟩
    · rintro (hxW | ⟨hxC, hxQ⟩)
      · exact ⟨q2J hxW, Or.inl hxW⟩
      · exact ⟨hxC, Or.inr (cQX.subset ⟨hxC.1, hxQ⟩)⟩
  have aa6y : c8 (ℝ × ℝ) C1 (((C1 ∩ Q) ∪ W false) ∪ W true) := by
    simpa only [hV1, union_assoc, union_left_comm, union_comm] using hC1
  have aa6z : D false ∩ C1 = W false := by
    apply Subset.antisymm
    · exact fun x hx => aa6u.subset ⟨hx.1, hx.2.1⟩
    · exact fun x hx => ⟨hWD false hx, q2J hx⟩
  have hcover : (D false ∪ D true) ∪ C1 = S := by
    rw [union_assoc, dQn, cQL]
  have adD : C1 = S \ ((D false \ W false) ∪ (D true \ W true)) := by
    ext x
    change ((x ∈ S ∧ ¬ (x ∈ D false ∧ x ∉ W false)) ∧
      ¬ (x ∈ D true ∧ x ∉ W true)) ↔
      x ∈ S ∧ ¬ ((x ∈ D false ∧ x ∉ W false) ∨ (x ∈ D true ∧ x ∉ W true))
    tauto
  rw [← adD]
  refine ⟨aa6y, hcover, ?_⟩
  intro i
  cases i with
  | false => exact aa6z
  | true => exact aa6x
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Stage.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
variable {M ι : Type*} [Qd M]
  {e : ι → Qb M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
theorem Stage.q1B (st : Stage e S f r C)
    (G : I → st.Carrier ≃ₜ st.Carrier)
    (hG : Qf (fun z : I × st.Carrier => G z.1 z.2))
    (hzero : ∀ x, G 0 x = x)
    (anu : ∀ i j, (st.charts i).symm.trans
      ((G 1).toOpenPartialHomeomorph.trans (st.charts j)) ∈ jz V3)
    {R wS : Set M}
    (hR : ∀ t, (G t) ⁻¹' (st.projection ⁻¹' R) = st.projection ⁻¹' R)
    (hF : ∀ t, (G t) ⁻¹' (st.projection ⁻¹' wS) = st.projection ⁻¹' wS)
    {j : V2 → st.Carrier} (hj : e5 st.charts j D)
    (hji : IsEmbedding (fun x : D => j x))
    (hjR : MapsTo j D (st.projection ⁻¹' R))
    (kZ : ∀ x : D, j x ∈ frontier (st.projection ⁻¹' R) ↔ (x : V2) ∈ Q)
    (rim : C(Q, wS)) (lW : ∀ x : Q, st.projection (j x) = (rim x : M))
    {base : wS} (q : Path base (rim ajf))
    (J : Subgroup (FundamentalGroup wS base))
    (hout : q.auX (acZ.map rim.continuous) ∉ J) :
    ∃ (aWJ : C(Q, wS)) (eta : rim.Homotopy aWJ),
      e5 st.charts ((G 1) ∘ j) D ∧
      IsEmbedding (fun x : D => G 1 (j x)) ∧
      MapsTo ((G 1) ∘ j) D (st.projection ⁻¹' R) ∧
      (∀ x : D, G 1 (j x) ∈ frontier (st.projection ⁻¹' R) ↔ (x : V2) ∈ Q) ∧
      (∀ x : Q, st.projection (G 1 (j x)) = (aWJ x : M)) ∧
      (q.trans (eta.evalAt ajf)).auX
        (acZ.map aWJ.continuous) ∉ J := by
  obtain ⟨_, _, _, _, _, _, oq, _⟩ := arl (ι := Fin 2)
  obtain ⟨_, ⟨K, hK, hKD, _⟩, _⟩ := oq
  have hjK : e5 st.charts j K.space := by
    rw [hKD]
    exact hj
  have hPL : e5 st.charts ((G 1) ∘ j) D := by
    rw [← hKD]
    exact hjK.cwp K hK (G 1) st.cover anu
  have hjQ : Qf (fun x : Q => j x) :=
    hj.continuousOn.comp_continuous continuous_subtype_val
      (fun x => sphere_subset_closedBall x.property)
  have hmark (t : I) (x : Q) : st.projection (G t (j x)) ∈ wS := by
    change j x ∈ (G t) ⁻¹' (st.projection ⁻¹' wS)
    rw [hF t]
    change st.projection (j x) ∈ wS
    rw [lW x]
    exact (rim x).property
  let aWJ : C(Q, wS) :=
    ⟨fun x => ⟨st.projection (G 1 (j x)), hmark 1 x⟩,
      (st.projection.continuous.comp ((G 1).continuous.comp hjQ)).subtype_mk _⟩
  let eta : rim.Homotopy aWJ :=
    { toFun := fun z => ⟨st.projection (G z.1 (j z.2)), hmark z.1 z.2⟩
      continuous_toFun := (st.projection.continuous.comp
        (hG.comp (continuous_fst.prodMk (hjQ.comp continuous_snd)))).subtype_mk _
      map_zero_left := by
        intro x
        apply Subtype.ext
        change st.projection (G 0 (j x)) = (rim x : M)
        rw [hzero, lW x]
      map_one_left := fun _ => rfl }
  refine ⟨aWJ, eta, hPL, (G 1).isEmbedding.comp hji, ?_, ?_, fun _ => rfl, ?_⟩
  · intro x hx
    change j x ∈ (G 1) ⁻¹' (st.projection ⁻¹' R)
    rw [hR 1]
    exact hjR hx
  · intro x
    have cW : (G 1) ⁻¹' frontier (st.projection ⁻¹' R) =
        frontier (st.projection ⁻¹' R) := by
      rw [(G 1).preimage_frontier, hR 1]
    have heq := Set.ext_iff.mp cW (j x)
    exact heq.trans (kZ x)
  · rw [← eta.mOX q acZ]
    exact hout
end Geometry.aaU
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F]
omit [FiniteDimensional ℝ E] in
private theorem mYF
    (s : Finset E) (A : E →ᵃ[ℝ] ℝ) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) (hA : 0 < A x) :
    ∃ v ∈ s, 0 < A v := by
  by_contra h
  push Not at h
  have hbound : convexHull ℝ (s : Set E) ⊆ {y | A y ≤ 0} :=
    convexHull_min (fun v hv => h v hv) ((convex_Iic (0 : ℝ)).affine_preimage A)
  exact hA.not_ge (hbound hx)
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem raA
    (K : SimplicialComplex ℝ E) [Qe E]
    {f : E → F} (hf : K.n9 f)
    (B : F →ᵃ[ℝ] ℝ)
    (hG : (K.lJ.pZ.induce
      {v : K.vertices | 0 < B (f (v : E))}).Preconnected) :
    IsPreconnected ((f '' K.space) ∩ {y | 0 < B y}) := by
  classical
  let V := {v : K.vertices // 0 < B (f (v : E))}
  let G := K.lJ.pZ.induce
    {v : K.vertices | 0 < B (f (v : E))}
  let S := (f '' K.space) ∩ {y | 0 < B y}
  have hconv : Convex ℝ {y | 0 < B y} := (convex_Ioi (0 : ℝ)).affine_preimage B
  have n8 {s : Finset E} (hs : s ∈ K.faces) :
      convexHull ℝ (f '' (s : Set E)) ⊆ f '' K.space := by
    rw [← hf.image_convexHull hs]
    exact image_mono (K.convexHull_subset_space hs)
  have u6 (u v : V) (h : G.Adj u v) : JoinedIn S (f u.val) (f v.val) := by
    have he : ({(u.val : E), (v.val : E)} : Finset E) ∈ K.faces := by
      have h' := h.2
      change ({u.val, v.val} : Finset K.vertices).map
        (Function.Embedding.subtype _) ∈ K.faces at h'
      simpa only [Finset.map_insert, Finset.map_singleton,
        Function.Embedding.coe_subtype] using h'
    apply JoinedIn.of_segment_subset
    intro y hy
    refine ⟨n8 he ?_, hconv.segment_subset u.property v.property hy⟩
    simpa only [Finset.coe_insert, Finset.coe_singleton, image_pair,
      convexHull_pair] using hy
  have coW (u v : V) (p : G.Walk u v) : JoinedIn S (f u.val) (f v.val) := by
    induction p with
    | @nil u =>
      exact JoinedIn.refl
        (show f u.val ∈ S from
          ⟨mem_image_of_mem f (K.vertices_subset_space u.val.property), u.property⟩)
    | @cons u v w h p ih => exact (u6 u v h).trans ih
  have axB (y : F) (hy : y ∈ S) :
      ∃ v : V, JoinedIn S (f v.val) y := by
    obtain ⟨x, hx, rfl⟩ := hy.1
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨a, ha⟩ := hf s hs
    have hAx : 0 < (B.comp a.toAffineMap) x := by
      change 0 < B (a x)
      rw [← ha hxs]
      exact hy.2
    obtain ⟨v, hv, hvB⟩ := mYF s (B.comp a.toAffineMap) hxs hAx
    have hvf : 0 < B (f v) := by
      rw [ha (subset_convexHull ℝ _ hv)]
      exact hvB
    have hvK : v ∈ K.vertices := K.ala hs hv
    refine ⟨⟨⟨v, hvK⟩, hvf⟩, JoinedIn.of_segment_subset ?_⟩
    intro y cUZ
    refine ⟨n8 hs ((convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (mem_image_of_mem f hv))
      (hf.e3n hs Subset.rfl hxs) cUZ),
      hconv.segment_subset hvf hy.2 cUZ⟩
  by_cases hne : S.Nonempty
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨u, hux⟩ := axB x hx
    have abf : IsPathConnected S := by
      refine ⟨x, hx, ?_⟩
      intro y hy
      obtain ⟨v, hvy⟩ := axB y hy
      obtain ⟨p⟩ := hG u v
      exact hux.symm.trans ((coW u v p).trans hvy)
    exact abf.isConnected.isPreconnected
  · change IsPreconnected S
    rw [not_nonempty_iff_eq_empty.mp hne]
    exact isPreconnected_empty
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem raB
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → F} (hf : K.n9 f) (A : E →ᵃ[ℝ] ℝ) (B : F →ᵃ[ℝ] ℝ)
    (hpos : ∀ v ∈ K.vertices, 0 < A v → 0 < B (f v))
    (hneg : ∀ v ∈ K.vertices, A v < 0 → B (f v) < 0)
    (hacc : ∀ x ∈ K.space, A x = 0 → x ∈ closure (K.space ∩ {y | 0 < A y}))
    {x : E} (hx : x ∈ K.space) (hxB : B (f x) = 0) :
    f x ∈ closure ((f '' K.space) ∩ {y | 0 < B y}) := by
  classical
  have hzero (v : E) (hv : v ∈ K.vertices) (hvB : B (f v) = 0) : A v = 0 := by
    rcases lt_trichotomy (A v) 0 with hn | hz | hp
    · exact ((hneg v hv hn).ne hvB).elim
    · exact hz
    · exact ((hpos v hv hp).ne' hvB).elim
  have mo : ∃ s ∈ K.faces, x ∈ convexHull ℝ (s : Set E) ∧
      ∃ v ∈ s, 0 < B (f v) := by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    by_cases hp : ∃ v ∈ s, 0 < B (f v)
    · exact ⟨s, hs, hxs, hp⟩
    have atw (v : E) (hv : v ∈ s) : B (f v) ≤ 0 :=
      le_of_not_gt (fun h => hp ⟨v, hv, h⟩)
    obtain ⟨a, ha⟩ := hf s hs
    let C : E →ᵃ[ℝ] ℝ := (-B).comp a.toAffineMap
    have hC (v : E) (hv : v ∈ s) : 0 ≤ C v := by
      change 0 ≤ -B (a v)
      rw [← ha (subset_convexHull ℝ _ hv)]
      exact neg_nonneg.mpr (atw v hv)
    have hxC : C x = 0 := by
      change -B (a x) = 0
      rw [← ha hxs, hxB, neg_zero]
    have hxs0 := s.ciY C hC hxs hxC
    have hxA : A x = 0 := by
      have am4 : (s : Set E) ∩ {v | C v = 0} ⊆ {v | A v = 0} := by
        intro v hv
        apply hzero v (K.ala hs hv.1)
        have hvB : B (a v) = 0 := neg_eq_zero.mp hv.2
        rwa [← ha (subset_convexHull ℝ _ hv.1)] at hvB
      exact convexHull_min am4 ((convex_singleton (0 : ℝ)).affine_preimage A) hxs0
    let T : Set (Finset E) := {t | t ∈ K.faces ∧ ∃ v ∈ t, 0 < A v}
    let U : Set E := ⋃ t ∈ T, convexHull ℝ (t : Set E)
    have hT : T.Finite := hK.subset (fun _ ht => ht.1)
    have hU : IsClosed U := hT.isClosed_biUnion
      (fun t _ => t.finite_toSet.isCompact_convexHull ℝ |>.isClosed)
    have hcover : K.space ∩ {y | 0 < A y} ⊆ U := by
      intro y hy
      obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp hy.1
      exact mem_iUnion₂.mpr
        ⟨t, ⟨ht, mYF t A hyt hy.2⟩, hyt⟩
    have hxU := closure_minimal hcover hU (hacc x hx hxA)
    obtain ⟨t, ⟨ht, v, hv, hvA⟩, hxt⟩ := mem_iUnion₂.mp hxU
    exact ⟨t, ht, hxt, v, hv, hpos v (K.ala ht hv) hvA⟩
  obtain ⟨s, hs, hxs, v, hv, hvB⟩ := mo
  have n8 : convexHull ℝ (f '' (s : Set E)) ⊆ f '' K.space := by
    rw [← hf.image_convexHull hs]
    exact image_mono (K.convexHull_subset_space hs)
  have abE := (convex_convexHull ℝ (f '' (s : Set E))).eB0
    B (hf.e3n hs Subset.rfl hxs)
    (subset_convexHull ℝ _ (mem_image_of_mem f hv)) (by simpa only [hxB] using hvB)
  have h := closure_mono (inter_subset_inter_left _ n8) abE
  simpa only [hxB] using h
theorem q0H
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.vH)
    (hPi : Function.Injective P) (hPK : P.boundary ℝ = K.space)
    {f : E → F} (hf : K.n9 f) (hfi : InjOn f K.space)
    (A : E →ᵃ[ℝ] ℝ) (B : F →ᵃ[ℝ] ℝ)
    (hpos : ∀ v ∈ K.vertices, 0 < A v → 0 < B (f v))
    (hneg : ∀ v ∈ K.vertices, A v < 0 → B (f v) < 0)
    (hzero : (K.space ∩ {x | A x = 0}).ncard = 2)
    (dYj : ∃ x ∈ K.space, A x < 0) (dYk : ∃ x ∈ K.space, 0 < A x) :
    ∃ (m : ℕ) (Q : Polygon F (m + 3)) (a b : F),
      Function.Injective Q ∧ Q.vH ∧ Q.boundary ℝ = f '' K.space ∧
      a ≠ b ∧ (Q.boundary ℝ ∩ {y | B y = 0}) = {a, b} ∧
      c8 ℝ (Q.boundary ℝ ∩ {y | B y ≤ 0}) {a, b} ∧
      c8 ℝ (Q.boundary ℝ ∩ {y | 0 ≤ B y}) {a, b} ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∃ l r : Set F,
        Disjoint l r ∧ Q.boundary ℝ ∩ {y | B y ∈ Icc (-δ) δ} = l ∪ r ∧
        ∃ d₀ : Icc (-δ) δ ≃ₜ l, ∃ d₁ : Icc (-δ) δ ≃ₜ r,
          d₀.f8 ∧ d₁.f8 ∧
          (∀ t, B (d₀ t) = (t : ℝ)) ∧ (∀ t, B (d₁ t) = (t : ℝ)) ∧
          (∀ hz : (0 : ℝ) ∈ Icc (-δ) δ, (d₀ ⟨0, hz⟩ : F) = a) ∧
          (∀ hz : (0 : ℝ) ∈ Icc (-δ) δ, (d₁ ⟨0, hz⟩ : F) = b) := by
  classical
  obtain ⟨raC, dBK, a9M⟩ := P.mHf hP hPi A
    A.continuous_of_finiteDimensional.continuousOn
    (by simpa only [hPK] using hzero)
    (by simpa only [hPK] using dYj) (by simpa only [hPK] using dYk)
  rw [hPK] at raC dBK a9M
  have cs7 := K.gSF
    hK A (fun x => B (f x)) dBK.isPreconnected hpos hneg
      (fun v hv hz => (a9M v (K.vertices_subset_space hv) hz).2)
  have mYG (v : E) (hv : v ∈ K.vertices) (h : 0 < (-A) v) :
      0 < (-B) (f v) := neg_pos.mpr (hneg v hv (neg_pos.mp h))
  have raD (v : E) (hv : v ∈ K.vertices) (h : (-A) v < 0) :
      (-B) (f v) < 0 := neg_neg_of_pos (hpos v hv (neg_lt_zero.mp h))
  have raE : ∀ x ∈ K.space, (-A) x = 0 →
      x ∈ closure (K.space ∩ {y | 0 < (-A) y}) := by
    intro x hx h
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using
      (a9M x hx (neg_eq_zero.mp h)).1
  have mYH := K.gSF
    hK (-A) (fun x => (-B) (f x))
      (by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using raC.isPreconnected)
      mYG raD (fun v hv hz => raE v (K.vertices_subset_space hv) hz)
  have feC := raA K hf B cs7
  have kk3 : IsPreconnected ((f '' K.space) ∩ {y | B y < 0}) := by
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using
      raA K hf (-B) mYH
  have fui : ∀ y ∈ f '' K.space, B y = 0 →
      y ∈ closure ((f '' K.space) ∩ {z | B z < 0}) ∧
        y ∈ closure ((f '' K.space) ∩ {z | 0 < B z}) := by
    rintro _ ⟨x, hx, rfl⟩ hxB
    refine ⟨?_, raB K hK hf A B hpos hneg
      (fun z hz h => (a9M z hz h).2) hx hxB⟩
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using
      raB K hK hf (-A) (-B) mYG raD raE hx
        (by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using hxB)
  have cCE (C : E →ᵃ[ℝ] ℝ) (D : F →ᵃ[ℝ] ℝ)
      (hCD : ∀ v ∈ K.vertices, 0 < C v → 0 < D (f v))
      (hne : ∃ x ∈ K.space, 0 < C x) : ∃ y ∈ f '' K.space, 0 < D y := by
    obtain ⟨x, hx, hCx⟩ := hne
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨v, hv, hvC⟩ := mYF s C hxs hCx
    have hvK := K.ala hs hv
    exact ⟨f v, mem_image_of_mem f (K.vertices_subset_space hvK), hCD v hvK hvC⟩
  have raF := cCE A B hpos dYk
  have raG : ∃ y ∈ f '' K.space, B y < 0 := by
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using
      cCE (-A) (-B) mYG
        (by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using dYj)
  obtain ⟨m, Q, hQi, hQ, dss⟩ := P.brO hP hPi
    (hf.afb hK) hPK.subset (hfi.mono hPK.subset)
  have hQK : Q.boundary ℝ = f '' K.space := by simpa only [hPK] using dss
  have hzQ : (Q.boundary ℝ ∩ {y | B y = 0}).ncard = 2 := by
    apply Q.qU1 hQ hQi B
      B.continuous_of_finiteDimensional.continuousOn
    · simpa only [hQK] using kk3
    · simpa only [hQK] using feC
    · simpa only [hQK] using fui
    · simpa only [hQK] using raG
    · simpa only [hQK] using raF
  obtain ⟨a, b, hab, aUI⟩ := ncard_eq_two.mp hzQ
  obtain ⟨aec, aeB⟩ := Q.kk4 hQ hQi B
    B.continuous_of_finiteDimensional.continuousOn hab aUI
    (by simpa only [hQK] using raG) (by simpa only [hQK] using raF)
  refine ⟨m, Q, a, b, hQi, hQ, hQK, hab, aUI, aec, aeB, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hδε, l, r, hdisj, sW, d₀, d₁, hd₀, hd₁, h₀, h₁, cAQ, bIb⟩ :=
    Q.abmh hQ hQi B hab aUI
      (fun y hy hz => by
        have h := fui y (hQK.subset hy) hz
        simpa only [hQK] using And.intro h.2 h.1) hε
  exact ⟨δ, hδ, hδε, l, r, hdisj, sW, d₀, d₁, hd₀, hd₁, h₀, h₁, cAQ, bIb⟩
end PoincareMT.aY.dO
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "I" => Icc (0 : ℝ) 1
open Classical in
theorem abnu
    {E : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E]
    (K A Fr : SimplicialComplex ℝ E) [Fintype K.faces]
    (hAK : A ≤ K) (fwp : Fr ≤ K)
    (dht : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ A.vertices) → s ∈ A.faces)
    (mYT : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ Fr.vertices) → s ∈ Fr.faces)
    (b : I ≃ₜ A.space)
    (kS : A.space ∩ Fr.space =
      {(b ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : E),
        (b ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : E)}) :
    ∃ (n : ℕ) (p : Fin (n + 2) → E) (v : Fin (n + 2) → I)
      (t : Fin (n + 3) → I),
      Function.Injective p ∧ Ql v ∧ Ql t ∧
      v 0 = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ ∧
      v (Fin.last (n + 1)) = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ ∧
      t 0 = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ ∧
      t (Fin.last (n + 2)) = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ ∧
      (∀ i, (b (v i) : E) = p i) ∧ A.vertices = range p ∧
      (∀ i : Fin (n + 1), {p i.castSucc, p i.succ} ∈ A.faces) ∧
      A.space = ⋃ i : Fin (n + 1), segment ℝ (p i.castSucc) (p i.succ) ∧
      (∀ i : Fin (n + 1),
        v i.castSucc < t i.castSucc.succ ∧ t i.castSucc.succ < v i.succ ∧
        (b (t i.castSucc.succ) : E) =
          ({p i.castSucc, p i.succ} : Finset E).centroid ℝ id) ∧
      (∀ i : Fin (n + 1),
        (K.m6 {p i.castSucc}).space ∩
            (K.m6 {p i.succ}).space =
          (K.m6 {p i.castSucc, p i.succ}).space) ∧
      (∀ i j : Fin (n + 2), i.val + 1 < j.val →
        Disjoint (K.m6 {p i}).space
          (K.m6 {p j}).space) ∧
      (∀ i j : Fin (n + 1), i ≠ j →
        Disjoint (K.m6 {p i.castSucc, p i.succ}).space
          (K.m6 {p j.castSucc, p j.succ}).space) ∧
      ∀ i : Fin (n + 1),
        Disjoint (K.m6 {p i.castSucc, p i.succ}).space Fr.space ∧
        ∃ q ∈ ({p i.castSucc, p i.succ} : Finset E), q ∉ Fr.vertices := by
  classical
  have hA : A.faces.Finite := (Set.toFinite K.faces).subset hAK
  have hfinite : (A.space ∩ Fr.space).Finite := by
    rw [kS]
    exact (finite_singleton _).insert _
  have hzero : (b ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : E) ∈ A.vertices := by
    apply (dZA hAK fwp hfinite
      (b ⟨0, ⟨le_rfl, zero_le_one⟩⟩).property ?_).1
    exact (kS.symm.subset (mem_insert _ _)).2
  have hone : (b ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : E) ∈ A.vertices := by
    apply (dZA hAK fwp hfinite
      (b ⟨1, ⟨zero_le_one, le_rfl⟩⟩).property ?_).1
    exact (kS.symm.subset (mem_insert_of_mem _ (mem_singleton _))).2
  obtain ⟨n, p, hp, hp0, hp1, u6, hcover, aeu⟩ :=
    A.rbm hA b hzero hone
  have agu (i : Fin (n + 2)) : p i ∈ A.vertices :=
    aeu.symm.subset (mem_range_self i)
  have hpoint (i : Fin (n + 2)) : p i ∈ A.space := A.vertices_subset_space (agu i)
  have hne (i : Fin (n + 1)) : i.castSucc ≠ i.succ := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ] at hv
    omega
  have aDQ (i j : Fin (n + 1)) :
      segment ℝ (p i.castSucc) (p i.succ) ∩ segment ℝ (p j.castSucc) (p j.succ) ⊆
        convexHull ℝ (({p i.castSucc, p i.succ} : Set E) ∩
          {p j.castSucc, p j.succ}) := by
    simpa only [Finset.coe_pair, convexHull_pair] using
      A.inter_subset_convexHull (u6 i) (u6 j)
  have ae0 (i : Fin (n + 2)) :
      ∃ j : Fin (n + 1), i = j.castSucc ∨ i = j.succ := by
    by_cases hi : i.val = 0
    · exact ⟨0, Or.inl (Fin.ext hi)⟩
    · exact ⟨⟨i.val - 1, by omega⟩, Or.inr (Fin.ext (by simp; omega))⟩
  have hreal : Function.Injective (fun i : Fin (n + 2) => (i.val : ℝ)) := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective hij)
  have abnA (i j : Fin (n + 1)) :
      segment ℝ (i.castSucc.val : ℝ) i.succ.val ∩
        segment ℝ (j.castSucc.val : ℝ) j.succ.val ⊆
          convexHull ℝ (({(i.castSucc.val : ℝ), (i.succ.val : ℝ)} : Set ℝ) ∩
            {(j.castSucc.val : ℝ), (j.succ.val : ℝ)}) := by
    simpa only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using
      rbn i.val j.val
  have hsource : (⋃ i : Fin (n + 1),
      segment ℝ (i.castSucc.val : ℝ) (i.succ.val : ℝ)) = Icc 0 (n + 1 : ℝ) := by
    simpa only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using
      mYV n
  obtain ⟨f, e, _he, hfv, hef⟩ := rbo
    (fun i : Fin (n + 1) => i.castSucc) (fun i => i.succ) hne ae0
    (fun i : Fin (n + 2) => (i.val : ℝ)) p hreal hp abnA aDQ
  let gVW : Icc (0 : ℝ) (n + 1) ≃ₜ A.space :=
    (Homeomorph.setCongr hsource.symm).trans (e.trans (Homeomorph.setCongr hcover.symm))
  have hbound (i : Fin (n + 2)) : (i.val : ℝ) ∈ Icc 0 (n + 1 : ℝ) := by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    exact_mod_cast (show i.val ≤ n + 1 by omega)
  have hE (i : Fin (n + 2)) : (gVW ⟨i.val, hbound i⟩ : E) = p i :=
    (hef _).trans (hfv i)
  let gamma := gVW.trans b.symm
  let v : Fin (n + 2) → I := fun i => b.symm ⟨p i, hpoint i⟩
  have kN (i : Fin (n + 2)) : gamma ⟨i.val, hbound i⟩ = v i := by
    apply congrArg b.symm
    exact Subtype.ext (hE i)
  have hv0 : v 0 = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by
    apply b.injective
    exact Subtype.ext ((congrArg Subtype.val (b.apply_symm_apply _)).trans hp0)
  have hv1 : v (Fin.last (n + 1)) = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := by
    apply b.injective
    exact Subtype.ext ((congrArg Subtype.val (b.apply_symm_apply _)).trans hp1)
  let : Fact ((0 : ℝ) ≤ n + 1) := ⟨by positivity⟩
  have axj : gamma ⊥ = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by
    convert (kN 0).trans hv0 using 1
    congr 1
    apply Subtype.ext
    simp
  have aTx : gamma ⊤ = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := by
    convert (kN (Fin.last (n + 1))).trans hv1 using 1
    congr 1
    apply Subtype.ext
    simp
  have abnB : Ql gamma :=
    gamma.continuous.strictMono_of_inj_boundedOrder
      (by rw [axj, aTx]; exact zero_le_one) gamma.injective
  have hv : Ql v := by
    intro i j hij
    rw [← kN i, ← kN j]
    apply abnB
    change (i.val : ℝ) < j.val
    exact_mod_cast hij
  have hval (i : Fin (n + 2)) : (b (v i) : E) = p i :=
    congrArg Subtype.val (b.apply_symm_apply _)
  have abnC (i : Fin (n + 1)) :
      segment ℝ (p i.castSucc) (p i.succ) ⊆ A.space := by
    simpa only [Finset.coe_pair, convexHull_pair] using A.convexHull_subset_space (u6 i)
  let line (i : Fin (n + 1)) : I → A.space := fun x =>
    ⟨AffineMap.lineMap (p i.castSucc) (p i.succ) (x : ℝ),
      abnC i (lineMap_mem_segment ℝ _ _ x.property)⟩
  have abnD (i : Fin (n + 1)) : Qf (line i) :=
    ((ContinuousAffineMap.lineMap (p i.castSucc) (p i.succ)).continuous.comp
      continuous_subtype_val).subtype_mk _
  have abnE (i : Fin (n + 1)) : Function.Injective (line i) := by
    intro x y hxy
    exact Subtype.ext ((AffineMap.lineMap_injective ℝ (hp.ne (hne i)))
      (congrArg Subtype.val hxy))
  have hl0 (i : Fin (n + 1)) : line i ⊥ = b (v i.castSucc) := by
    apply Subtype.ext
    rw [hval]
    exact AffineMap.lineMap_apply_zero _ _
  have hl1 (i : Fin (n + 1)) : line i ⊤ = b (v i.succ) := by
    apply Subtype.ext
    rw [hval]
    exact AffineMap.lineMap_apply_one _ _
  have rbq (i : Fin (n + 1)) : Ql (b.symm ∘ line i) := by
    apply (b.symm.continuous.comp (abnD i)).strictMono_of_inj_boundedOrder
      _ (b.symm.injective.comp (abnE i))
    simp only [Function.comp_apply, hl0, hl1, b.symm_apply_apply]
    exact (hv Fin.castSucc_lt_succ).le
  let middle : I := ⟨1 / 2, by constructor <;> norm_num⟩
  let mu : Fin (n + 1) → I := fun i => b.symm (line i middle)
  have hmu (i : Fin (n + 1)) : v i.castSucc < mu i ∧ mu i < v i.succ := by
    have hlo := rbq i (a := ⊥) (b := middle)
      (show (⊥ : I) < middle by change (0 : ℝ) < 1 / 2; norm_num)
    have hhi := rbq i (a := middle) (b := ⊤)
      (show middle < (⊤ : I) by change (1 / 2 : ℝ) < 1; norm_num)
    simpa only [Function.comp_apply, hl0, hl1, b.symm_apply_apply, mu] using And.intro hlo hhi
  have abnF : Ql mu := by
    intro i j hij
    exact ((hmu i).2.trans_le (hv.monotone
      (show i.succ ≤ j.castSucc by change i.val + 1 ≤ j.val; omega))).trans (hmu j).1
  have eQh (i : Fin (n + 1)) : (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : I) < mu i := by
    rw [← hv0]
    exact (hv.monotone (Fin.zero_le _)).trans_lt (hmu i).1
  have fPE (i : Fin (n + 1)) : mu i < (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : I) := by
    rw [← hv1]
    exact (hmu i).2.trans_le (hv.monotone (Fin.le_last _))
  let tail : Fin (n + 2) → I := Fin.snoc mu ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  have htail : Ql tail := by
    change StrictMono (Fin.snoc mu (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : I))
    rw [← Fin.insertNth_last', Fin.strictMono_insertNth_iff]
    exact ⟨abnF, fun i _ => fPE i, fun i hi => False.elim
      (not_le_of_gt (Fin.castSucc_lt_last i) hi)⟩
  have fwt (i : Fin (n + 2)) : (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : I) < tail i := by
    induction i using Fin.lastCases with
    | last =>
      simpa only [tail, Fin.snoc_last] using
        (show (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : I) < ⟨1, ⟨zero_le_one, le_rfl⟩⟩
          from zero_lt_one)
    | cast i => simpa only [tail, Fin.snoc_castSucc] using eQh i
  let t : Fin (n + 3) → I := Fin.cons ⟨0, ⟨le_rfl, zero_le_one⟩⟩ tail
  have ht : Ql t := Fin.strictMono_cons.mpr ⟨fwt, htail⟩
  have ht0 : t 0 = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := Fin.cons_zero _ _
  have ht1 : t (Fin.last (n + 2)) = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := by
    change Fin.cons (α := fun _ => I) _ tail _ = _
    rw [show Fin.last (n + 2) = (Fin.last (n + 1)).succ from Fin.ext (by simp)]
    rw [Fin.cons_succ]
    exact Fin.snoc_last _ _
  have htm (i : Fin (n + 1)) : t i.castSucc.succ = mu i := by
    simp only [t, tail, Fin.cons_succ, Fin.snoc_castSucc]
  have hmid (i : Fin (n + 1)) : (b (mu i) : E) =
      ({p i.castSucc, p i.succ} : Finset E).centroid ℝ id := by
    rw [show (b (mu i) : E) = (line i middle : E) from
      congrArg Subtype.val (b.apply_symm_apply _)]
    change AffineMap.lineMap (p i.castSucc) (p i.succ) (1 / 2 : ℝ) = _
    simp only [Finset.centroid_pair, AffineMap.lineMap_apply, one_div, id_eq]
  obtain ⟨aox, _hlinks, acH, hdisjoint⟩ :=
    K.mYW A hAK dht p hp agu u6 hcover
  refine ⟨n, p, v, t, hp, hv, ht, hv0, hv1, ht0, ht1, hval, aeu,
    u6, hcover, ?_, aox, acH, hdisjoint, ?_⟩
  · intro i
    rw [htm]
    exact ⟨(hmu i).1, (hmu i).2, hmid i⟩
  · intro i
    apply K.iVq A Fr hAK fwp mYT hfinite (u6 i)
    exact Finset.card_pair (hp.ne (hne i))
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
theorem ablp
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {A Z : Set E} {v m : E}
    (b : Icc (0 : ℝ) 1 ≃ₜ A) (hb : b.f8)
    (hZ : c8 ℝ Z {v, m}) (hZA : Z ⊆ A) (hvm : v ≠ m) :
    ∃ (α β : Icc (0 : ℝ) 1) (hsub : Icc (α : ℝ) (β : ℝ) ⊆ Icc (0 : ℝ) 1)
      (axis : Icc (α : ℝ) (β : ℝ) ≃ₜ Z),
      α < β ∧ ({(b α : E), (b β : E)} : Set E) = {v, m} ∧
      axis.f8 ∧ ∀ t, (axis t : E) = (b ⟨t, hsub t.property⟩ : E) := by
  classical
  let tv := b.symm ⟨v, hZA (hZ.1 (Or.inl rfl))⟩
  let tm := b.symm ⟨m, hZA (hZ.1 (Or.inr rfl))⟩
  have htv : (b tv : E) = v := congrArg Subtype.val (b.apply_symm_apply _)
  have htm : (b tm : E) = m := congrArg Subtype.val (b.apply_symm_apply _)
  have htne : tv ≠ tm := fun heq => hvm (htv.symm.trans ((congrArg (fun t => (b t : E)) heq).trans htm))
  let α := min tv tm
  let β := max tv tm
  have hlt : α < β := min_lt_max.mpr htne
  have hsub : Icc (α : ℝ) (β : ℝ) ⊆ Icc (0 : ℝ) 1 :=
    fun _ ht => ⟨α.property.1.trans ht.1, ht.2.trans β.property.2⟩
  have rP : ({(b α : E), (b β : E)} : Set E) = {v, m} := by
    rcases le_total tv tm with h | h
    · simp only [α, β, min_eq_left h, max_eq_right h, htv, htm]
    · simp only [α, β, min_eq_right h, max_eq_left h, htv, htm, pair_comm]
  obtain ⟨f, hf, hval⟩ := hb
  have hinj : InjOn f (Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (b.injective
      (Subtype.ext ((hval ⟨x, hx⟩).trans (hxy.trans (hval ⟨y, hy⟩).symm))))
  have himage : f '' Icc (0 : ℝ) 1 = A := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hval ⟨x, hx⟩]
      exact (b ⟨x, hx⟩).property
    · intro hy
      refine ⟨b.symm ⟨y, hy⟩, (b.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hval, b.apply_symm_apply]
  have hZ' : c8 ℝ Z {f α, f β} := by
    rw [← hval α, ← hval β, rP]
    exact hZ
  have mYl : Z = f '' Icc (α : ℝ) (β : ℝ) :=
    hZ'.fwb hf hinj hlt hsub (hZA.trans himage.symm.subset)
  have ahM := aa2 (show (α : ℝ) < (β : ℝ) from hlt)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := ahM
  have hfsub : fF f (Icc (α : ℝ) (β : ℝ)) := by
    rw [← hKs]
    exact hf.restrict K hK (hKs.subset.trans hsub)
  obtain ⟨axis, mJ, eDL⟩ := hfsub.akI (hinj.mono hsub)
  let raa := axis.trans (Homeomorph.setCongr mYl.symm)
  have aEv : raa.f8 := ⟨f, hfsub, eDL⟩
  exact ⟨α, β, hsub, raa, hlt, rP, aEv,
    fun t => (eDL t).trans (hval ⟨t, hsub t.property⟩).symm⟩
end PoincareMT.aY.dO
end
section
open Set Geometry Topology unitInterval
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "I01" => Icc (0 : ℝ) 1
theorem mZA
    {E X : Type*} [Qa E] [Qc ℝ E]
    [Qd X] {f : V2 → X} {R : Set X}
    (C : Set X) (K : SimplicialComplex ℝ E) (H : C ≃ₜ K.space)
    (F : X → E) (g : E → C)
    (hH : ∀ x : C, (H x : E) = F x)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {S : Set V2} (a : I01 ≃ₜ S) (ha : a.f8)
    (hSC : MapsTo f S C) (hf : fF (F ∘ f) S)
    (hi : InjOn f S) (A B : SimplicialComplex ℝ E)
    (hA : A.space = (F ∘ f) '' S)
    (hB : ∀ z ∈ A.space, z ∈ B.space ↔ (g z : X) ∈ frontier R)
    (fq : ∀ u : I01, f (a u) ∈ frontier R ↔ u = 0 ∨ u = 1) :
    ∃ b : I01 ≃ₜ A.space, b.f8 ∧
      (∀ u : I01, (b u : E) = F (f (a u))) ∧
      (∀ u : I01, (g (b u) : X) = f (a u)) ∧
      A.space ∩ B.space = {(b 0 : E), (b 1 : E)} := by
  have hFi : InjOn (F ∘ f) S := by
    intro x hx y hy hxy
    apply hi hx hy
    have gaY : H ⟨f x, hSC hx⟩ = H ⟨f y, hSC hy⟩ := by
      apply Subtype.ext
      simpa only [hH, Function.comp_apply] using hxy
    exact congrArg Subtype.val (H.injective gaY)
  obtain ⟨q, hq, abR⟩ := hf.akI hFi
  let q' : S ≃ₜ A.space := q.trans (Homeomorph.setCongr hA.symm)
  have hq' : q'.f8 := by
    obtain ⟨t, ht, a2E⟩ := hq
    exact ⟨t, ht, a2E⟩
  let b : I01 ≃ₜ A.space := a.trans q'
  have atC (u : I01) : (b u : E) = F (f (a u)) := abR (a u)
  have hbK (u : I01) : (b u : E) ∈ K.space := by
    rw [atC, ← hH ⟨f (a u), hSC (a u).property⟩]
    exact (H ⟨f (a u), hSC (a u).property⟩).property
  have hgb (u : I01) : (g (b u) : X) = f (a u) := by
    have hh : (⟨(b u : E), hbK u⟩ : K.space) = H ⟨f (a u), hSC (a u).property⟩ :=
      Subtype.ext ((atC u).trans (hH ⟨f (a u), hSC (a u).property⟩).symm)
    rw [hg ⟨b u, hbK u⟩, hh, H.symm_apply_apply]
  refine ⟨b, ha.trans hq', atC, hgb, ?_⟩
  ext z
  constructor
  · rintro ⟨hzA, hzB⟩
    let u := b.symm ⟨z, hzA⟩
    have hu : (b u : E) = z := congrArg Subtype.val (b.apply_symm_apply ⟨z, hzA⟩)
    have huF : f (a u) ∈ frontier R := by
      rw [← hgb, hu]
      exact (hB z hzA).mp hzB
    rcases (fq u).mp huF with h0 | h1
    · exact Or.inl (hu.symm.trans (congrArg (fun v : I01 ↦ (b v : E)) h0))
    · exact Or.inr (hu.symm.trans (congrArg (fun v : I01 ↦ (b v : E)) h1))
  · rintro (rfl | rfl)
    · exact ⟨(b 0).property, (hB _ (b 0).property).mpr
        ((hgb 0).symm ▸ (fq 0).mpr (Or.inl rfl))⟩
    · exact ⟨(b 1).property, (hB _ (b 1).property).mpr
        ((hgb 1).symm ▸ (fq 1).mpr (Or.inr rfl))⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Stage.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Topology Geometry
namespace Geometry.aaU
variable {U E M ι : Type*} [Qa U] [Qc ℝ U]
  [FiniteDimensional ℝ U] [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qd M] [T2Space M]
  [Qk M]
theorem q0A
    (e : ι → Qb M E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (S : SimplicialComplex ℝ U) (hS : S.faces.Finite)
    [PathConnectedSpace S.space]
    {f : U → M} (hf : e5 e f S.space) (v0 : S.space)
    {R : Set M} (hfR : MapsTo f S.space R)
    (fq : ∀ x ∈ frontier R,
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : Qb M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∃ (r : M → ℝ) (W : Set M) (s : Finset (f '' S.space))
      (q : M → (s → ℝ × E)) (C : Set M) (t : Stage e S f r C),
      IsOpen W ∧ Qg C ∧ f '' S.space ⊆ interior C ∧ C ⊆ W ∧
      Qf r ∧
      (∀ i, k7 (r ∘ (e i).symm) (e i).target) ∧
      Qf q ∧
      (∀ i, k7 (q ∘ (e i).symm) (e i).target) ∧
      InjOn q C ∧ fF (q ∘ f) S.space ∧
      IsOpenEmbedding t.projection ∧
      ∀ y ∈ W, (y ∈ R ↔ 0 ≤ r y) ∧
        (y ∈ frontier R ↔ r y = 0) ∧ (y ∈ interior R ↔ 0 < r y) := by
  have hA : Qg (f '' S.space) :=
    (S.adC hS).image_of_continuousOn hf.continuousOn
  have hAR : f '' S.space ⊆ R := by
    rintro _ ⟨x, hx, rfl⟩
    exact hfR hx
  obtain ⟨r, W, hW, hAW, hr, aYp, j8⟩ :=
    OpenPartialHomeomorph.q0B e lV hcover hA hAR
      fq
  obtain ⟨s, q, C, _, H, hC, hAC, hCW, _, hq, akv, hHq, _⟩ :=
    OpenPartialHomeomorph.dgH e lV hcover hA hW hAW
  have bMZ : InjOn q C := by
    intro x hx y hy hxy
    have he : H ⟨x, hx⟩ = H ⟨y, hy⟩ := Subtype.ext
      ((hHq ⟨x, hx⟩).trans (hxy.trans (hHq ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective he)
  have hF : fF (q ∘ f) S.space :=
    hf.aQN S hS akv
  obtain ⟨t, ht⟩ := aa1k lV hcover hS hf v0 hAC hr aYp
  exact ⟨r, W, s, q, C, t, hW, hC, hAC, hCW, hr, aYp,
    hq, akv, bMZ, hF, ht, j8⟩
end Geometry.aaU
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [Qe E] (K : SimplicialComplex ℝ E) [Fintype K.faces]
theorem aa19
    (hbound : ∀ v ∈ K.faces, v.card ≤ 3)
    {p q : E} (hpq : p ≠ q) {t u : Finset E}
    (ht : t ∈ K.faces) (hu : u ∈ K.faces) (htc : t.card = 3) (huc : u.card = 3)
    (hpt : ({p, q} : Finset E) ⊆ t) (hpu : ({p, q} : Finset E) ⊆ u)
    (k9 : ∀ v ∈ K.faces, ({p, q} : Finset E) ⊆ v →
      v.card = 3 → v = t ∨ v = u) :
    (K.m6 {p, q}).space ∩
        (⋃ z ∈ K.vertices \ {p, q}, (K.m6 {z}).space) =
      {t.centroid ℝ id, u.centroid ℝ id} := by
  classical
  apply Subset.antisymm
  · intro x hx
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hx.2
    let s : Finset E := ({p, q} : Finset E) ∪ {z}
    have hzs : z ∉ ({p, q} : Finset E) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, mem_insert_iff,
        mem_singleton_iff] using hz.2
    have hsc : s.card = 3 := by
      change (({p, q} : Finset E) ∪ {z}).card = 3
      rw [Finset.union_singleton, Finset.card_insert_of_notMem hzs,
        Finset.card_pair hpq]
    have hxs : x ∈ (K.m6 s).space :=
      (K.bYL {p, q} {z}).subset ⟨hx.1, hxz⟩
    have hs : s ∈ K.faces := by
      by_contra hs
      have hsn : s.Nonempty := Finset.card_pos.mp (by omega)
      rw [K.bh1 hsn hs] at hxs
      exact hxs
    have hmax (v : Finset E) (hv : v ∈ K.faces) (hsv : s ⊆ v) : v = s := by
      exact (Finset.eq_of_subset_of_card_le hsv (by rw [hsc]; exact hbound v hv)).symm
    have hxc : x = s.centroid ℝ id := by
      simpa only [K.q06 hs hmax,
        mem_singleton_iff] using hxs
    rcases k9 s hs Finset.subset_union_left hsc with hst | hsu
    · exact Or.inl (hxc.trans (congrArg (fun v : Finset E => v.centroid ℝ id) hst))
    · exact Or.inr (hxc.trans (congrArg (fun v : Finset E => v.centroid ℝ id) hsu))
  · have hmark (v : Finset E) (hv : v ∈ K.faces) (hvc : v.card = 3)
        (hpv : ({p, q} : Finset E) ⊆ v) :
        v.centroid ℝ id ∈ (K.m6 {p, q}).space ∩
          (⋃ z ∈ K.vertices \ {p, q}, (K.m6 {z}).space) := by
      have eZp : ¬v ⊆ ({p, q} : Finset E) := by
        intro h
        have hcard := Finset.card_le_card h
        rw [hvc, Finset.card_pair hpq] at hcard
        omega
      obtain ⟨z, hzv, hzp⟩ := Finset.not_subset.mp eZp
      have hz : z ∈ K.vertices \ ({p, q} : Set E) := by
        refine ⟨K.ala hv hzv, ?_⟩
        simpa only [Finset.mem_insert, Finset.mem_singleton, mem_insert_iff,
          mem_singleton_iff] using hzp
      have hc : v.centroid ℝ id ∈ (K.m6 v).space :=
        (K.m6 v).vertices_subset_space
          (K.blJ hv)
      exact ⟨zV (K.a04 hpv) hc,
        mem_iUnion₂.mpr ⟨z, hz, zV
          (K.a04 (Finset.singleton_subset_iff.mpr hzv)) hc⟩⟩
    rintro x (rfl | rfl)
    · exact hmark t ht htc hpt
    · exact hmark u hu huc hpu
variable [FiniteDimensional ℝ E]
theorem aaZX
    (hbound : ∀ v ∈ K.faces, v.card ≤ 3)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {v : Finset E | v ∈ K.faces ∧ v.card = 3 ∧ e ⊆ v}.ncard = 2)
    {p q : E} (hpq : p ≠ q) (he : ({p, q} : Finset E) ∈ K.faces) :
    ∃ t ∈ K.faces, ∃ u ∈ K.faces,
      t.card = 3 ∧ u.card = 3 ∧ ({p, q} : Finset E) ⊆ t ∧
      ({p, q} : Finset E) ⊆ u ∧ t.centroid ℝ id ≠ u.centroid ℝ id ∧
      c8 ℝ (K.m6 {p, q}).space
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      ({p, q} : Finset E).centroid ℝ id ∈ (K.m6 {p, q}).space \
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      (K.m6 {p, q}).space ∩
          (⋃ z ∈ K.vertices \ {p, q}, (K.m6 {z}).space) =
        {t.centroid ℝ id, u.centroid ℝ id} := by
  obtain ⟨t, u, htu, hset⟩ := Set.ncard_eq_two.mp
    (k9 {p, q} he (Finset.card_pair hpq))
  have ht : t ∈ K.faces ∧ t.card = 3 ∧ ({p, q} : Finset E) ⊆ t := by
    apply hset.symm.subset
    exact Or.inl rfl
  have hu : u ∈ K.faces ∧ u.card = 3 ∧ ({p, q} : Finset E) ⊆ u := by
    apply hset.symm.subset
    exact Or.inr rfl
  have aJ2 (v : Finset E) (hv : v ∈ K.faces)
      (hsv : ({p, q} : Finset E) ⊆ v) (hvc : v.card = 3) : v = t ∨ v = u :=
    hset.subset ⟨hv, hvc, hsv⟩
  have aWL : t.centroid ℝ id ≠ u.centroid ℝ id := by
    intro h
    have heq : (⟨t, ht.1⟩ : K.faces) = ⟨u, hu.1⟩ := K.aGt h
    exact htu (congrArg Subtype.val heq)
  have hpair := K.dgQ
    (n := 2) hbound he ht.1 hu.1 (Finset.card_pair hpq) ht.2.1 hu.2.1
    ht.2.2 hu.2.2 htu aJ2
  exact ⟨t, ht.1, u, hu.1, ht.2.1, hu.2.1, ht.2.2, hu.2.2, aWL, hpair.1,
    hpair.2, K.aa19 hbound hpq ht.1 hu.1 ht.2.1 hu.2.1
      ht.2.2 hu.2.2 aJ2⟩
end Geometry.SimplicialComplex
end
section
attribute [local instance] Geometry.aaU.Stage.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
universe u v w z a
open Set Topology Geometry unitInterval
namespace Geometry.aaU
variable {U : Type u} {E : Type v} {M : Type w} {ι : Type z}
  [Qa U] [Qc ℝ U]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qd M]
  {e : ι → Qb M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
structure Step (s t : Stage e S f r C) where
  Cover : Type w
  [topology : Qd Cover]
  [t2 : T2Space Cover]
  [connected : ConnectedSpace Cover]
  projection : C(Cover, s.Carrier)
  covering : IsCoveringMap projection
  two : ∀ x, (projection ⁻¹' {x}).ncard = 2
  inclusion : C(t.Carrier, Cover)
  cTR : IsOpenEmbedding inclusion
  source_eq : ∀ x ∈ S.space,
    projection (inclusion (t.af8 x)) = s.af8 x
  bKi : ∀ x, t.projection x = s.projection (projection (inclusion x))
  bbv : t.Index → s.Index
  cC9 : ∀ k, (t.charts k).target ⊆ (s.charts (bbv k)).target
  ci8 : ∀ k, (t.charts k : t.Carrier → E) =
    (s.charts (bbv k)) ∘ projection ∘ inclusion
  ctO : ∀ k, EqOn
    ((projection ∘ inclusion) ∘ (t.charts k).symm)
    (s.charts (bbv k)).symm (t.charts k).target
attribute [instance] Step.topology Step.t2 Step.connected
theorem Step.bxG {s t : Stage e S f r C} (step : Step s t) (k : t.Index) :
    MapsTo (step.projection ∘ step.inclusion) (t.charts k).source
      (s.charts (step.bbv k)).source := by
  intro x hx
  have hz := (t.charts k).map_source hx
  have hi := step.ctO k hz
  have he := (s.charts (step.bbv k)).map_target (step.cC9 k hz)
  change step.projection (step.inclusion ((t.charts k).symm (t.charts k x))) =
    (s.charts (step.bbv k)).symm (t.charts k x) at hi
  rw [(t.charts k).left_inv hx] at hi
  change step.projection (step.inclusion x) ∈ (s.charts (step.bbv k)).source
  exact hi.symm ▸ he
def Reaches (s t : Stage e S f r C) : Prop :=
  Relation.ReflTransGen (fun a b => Nonempty (Step a b)) s t
theorem aa1j [FiniteDimensional ℝ U]
    (s : Stage e S f r C) (hS : S.faces.Finite)
    [SimplyConnectedSpace S.space] [LocallyPathConnectedSpace S.space]
    (v0 : S.space) (hr : Qf r)
    (aYp : ∀ i, k7 (r ∘ (e i).symm) (e i).target)
    {Y : Type a} [Qd Y] [T2Space Y] [ConnectedSpace Y]
    {p : Y → s.Carrier} (hp : IsCoveringMap p)
    (htwo : ∀ x, (p ⁻¹' {x}).ncard = 2) :
    ∃ t : Stage e S f r C, Nonempty (Step s t) := by
  obtain ⟨top, _, _, hT2, hconn, hcover, iJS⟩ := hp.q0J htwo
  let : Qd (s.Carrier × Fin 2) := top
  let : T2Space (s.Carrier × Fin 2) := hT2
  let : ConnectedSpace (s.Carrier × Fin 2) := hconn
  let p' : s.Carrier × Fin 2 → s.Carrier := Prod.fst
  let P : C(s.Carrier × Fin 2, s.Carrier) := ⟨p', hcover.continuous⟩
  let Q : C(s.Carrier × Fin 2, M) := s.projection.comp P
  obtain ⟨c, dDR, mPk, _, bW4, azf, a6y, iQY⟩ :=
    hcover.isLocalHomeomorph.iQZ
      s.charts s.cover s.compatible
  let := ChartedSpace.cwj c dDR
  let : Qk (s.Carrier × Fin 2) :=
    ChartedSpace.locallyCompactSpace E (s.Carrier × Fin 2)
  obtain ⟨g, _, hpg, hg⟩ := hcover.aa1z c
    (fun i x => (mPk i x).mpr)
    (fun k x _ => congrFun (azf k) x) S hS s.dYG
    v0 (s.af8 v0, 0) rfl
  have mPl : ∀ k, k7 ((r ∘ Q) ∘ (c k).symm) (c k).target := by
    intro k
    apply ((s.mPm aYp k.1).mono (c k).open_target (bW4 k)).congr
    intro y hy
    exact congrArg (r ∘ s.projection) (a6y k hy).symm
  obtain ⟨z, _, _, _, _, _, _, _, oW⟩ :=
    OpenPartialHomeomorph.mPn c iQY dDR
      S hS hg isOpen_univ (fun _ _ => mem_univ _) (hr.comp Q.continuous) mPl
  obtain ⟨_, hO, hAO, _, _, a, H, ha, hpos, hzero, _⟩ :=
    oW (1 / 2) (by norm_num) (by norm_num)
  let O : Set (s.Carrier × Fin 2) := {x | (1 : ℝ) / 2 < z x}
  have hA : IsPathConnected (g '' S.space) := by
    simpa only [range_domRestrict] using isPathConnected_range hg.continuousOn.domRestrict
  have abf : PathConnectedSpace O := by
    apply H.toHomotopy.mPo
    rw [ha]
    exact hA.preimage_coe hAO
  let : Qk O := hO.locallyCompactSpace
  let : PathConnectedSpace O := abf
  obtain ⟨d, g', ch3, c5a, bQl, aSG, bzI, hg', hgf, himage⟩ :=
    hg.mPp dDR iQY S hS v0 hO
      (fun x hx => hAO (mem_image_of_mem g hx))
  let j : C(O, s.Carrier × Fin 2) := ⟨Subtype.val, continuous_subtype_val⟩
  let q : C(O, M) := Q.comp j
  have hinv (k) : EqOn ((P ∘ j) ∘ (d k).symm)
      (s.charts k.1.1).symm (d k).target := by
    intro y hy
    exact (congrArg p' (bzI k hy)).trans (a6y k.1 (bQl k hy))
  have htarget (k) : (d k).target ⊆ (s.charts k.1.1).target :=
    (bQl k).trans (bW4 k.1)
  let H' : (ContinuousMap.id O).HomotopyRel a (g' '' S.space) :=
    { H.toHomotopy with prop' := fun t _ hx => H.eq_fst t (himage.subset hx) }
  let t : Stage e S f r C :=
    { Carrier := O
      Index := (s.Index × (s.Carrier × Fin 2)) × O
      charts := d
      cover := ch3
      compatible := c5a
      projection := q
      e2f := s.e2f.comp
        (hcover.isLocalHomeomorph.comp hO.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      e2g := fun x => s.e2g (p' x)
      bbv := fun k => s.bbv k.1.1
      cC9 := fun k => (htarget k).trans (s.cC9 k.1.1)
      ci8 := by
        intro k
        rw [aSG k, azf k.1, s.ci8 k.1.1]
        rfl
      ctO := by
        intro k y hy
        exact (congrArg s.projection (hinv k hy)).trans
          (s.ctO k.1.1 (htarget k hy))
      af8 := g'
      dYG := hg'
      source_eq := fun x hx =>
        (congrArg s.projection ((congrArg p' (hgf hx)).trans (hpg hx))).trans
          (s.source_eq x hx)
      endpoint := a
      deformation := H'
      ci6 := ha.trans himage.symm
      mPq := hpos
      mPr := hzero }
  refine ⟨t, ⟨{
    Cover := s.Carrier × Fin 2
    projection := P
    covering := hcover
    two := iJS
    inclusion := j
    cTR := hO.isOpenEmbedding_subtypeVal
    source_eq := fun _ hx => (congrArg p' (hgf hx)).trans (hpg hx)
    bKi := fun _ => rfl
    bbv := fun k => k.1.1
    cC9 := htarget
    ci8 := ?_
    ctO := hinv }⟩⟩
  intro k
  rw [aSG k, azf k.1]
  rfl
end Geometry.aaU
end
attribute [-instance] Geometry.aaU.Step.t2 Geometry.aaU.Step.topology Geometry.aaU.Step.connected
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {U X ι : Type*} [Qa U] [Qc ℝ U]
  [FiniteDimensional ℝ U] [Qd X] [T2Space X]
theorem j3.q0s
    {e : ι → Qb X V3} {R : Set X} (he : j3 e R)
    (D : Set U) (hD : ∃ S : SimplicialComplex ℝ U, S.faces.Finite ∧ S.space = D)
    (v₀ : D) (f : C(D, R)) (B : Set D) (hB : Qg B)
    (F : Set X) (hF : F ⊆ frontier R)
    (aRc : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F))
    (hBF : MapsTo (fun x : D => (f x : X)) B F) :
    ∃ (g : U → X) (a : C(D, R)), e5 e g D ∧
      (∀ x : D, g x = (a x : X)) ∧
      ∃ H : f.Homotopy a,
        ∀ (t : unitInterval) (x : D), x ∈ B → (H (t, x) : X) ∈ F := by
  obtain ⟨S, hS, rfl⟩ := hD
  let : Qk X := he.locallyCompactSpace
  exact OpenPartialHomeomorph.aa05
    e he.compatible he.cover he.closed he.halfspace S hS v₀ f B hB F hF aRc hBF
end PoincareMT.aY
end
section
open Set Metric Geometry
open scoped unitInterval
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
variable {E X : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qe E] [Qd X]
theorem q93 {a : V2 → E}
    (ha : fF a Q) (gamma : C(Q, X))
    (j : C(a '' Q, X))
    (hj : ∀ x : Q, j ⟨a x, mem_image_of_mem a x.property⟩ = gamma x)
    {b : X} (p : Path b (gamma ajf))
    (J : Subgroup (FundamentalGroup X b))
    (abY : p.auX (acZ.map gamma.continuous) ∉ J) :
    ∃ (K : SimplicialComplex ℝ E) (himage : K.space ⊆ a '' Q) (G : C(K.space, X)),
      K.space = (a ∘ dYL) '' Icc (0 : ℝ) 1 ∧
      (∀ x : K.space, G x = j ⟨x, himage x.property⟩) ∧
      K.faces.Finite ∧ (∀ s ∈ K.faces, s.card ≤ 2) ∧
      ∃ (v : K.vertices) (c : K.lJ.pZ.Walk v v)
        (q : Path b (G ⟨v, K.vertices_subset_space v.property⟩)),
        c.IsCycle ∧ q.auX
          ((K.bBq c).map G.continuous) ∉ J := by
  classical
  let f := a ∘ dYL
  obtain ⟨hf, oA⟩ := q1d ha
  have hclosed : f 1 = f 0 := by
    have hzero := oA (0 : unitInterval)
    have hone := oA (1 : unitInterval)
    simp only [Set.Icc.coe_zero, Path.source] at hzero
    simp only [Set.Icc.coe_one, Path.target] at hone
    exact hone.trans hzero.symm
  have kkU : f '' Icc (0 : ℝ) 1 ⊆ a '' Q := by
    rintro _ ⟨t, _, rfl⟩
    exact mem_image_of_mem a (acZ.extend t).property
  let inc : C(f '' Icc (0 : ℝ) 1, a '' Q) :=
    ⟨fun z => ⟨z, kkU z.property⟩, continuous_subtype_val.subtype_mk _⟩
  let jI : C(f '' Icc (0 : ℝ) 1, X) := j.comp inc
  have hvalue (t : unitInterval) :
      jI ⟨f t, mem_image_of_mem f t.property⟩ = gamma (acZ t) := by
    change j ⟨f t, kkU (mem_image_of_mem f t.property)⟩ = _
    have heq : (⟨f t, kkU (mem_image_of_mem f t.property)⟩ : a '' Q) =
        ⟨a (acZ t), mem_image_of_mem a (acZ t).property⟩ :=
      Subtype.ext (oA t)
    rw [heq]
    exact hj (acZ t)
  have hbase :
      jI ⟨f 0, mem_image_of_mem f (left_mem_Icc.mpr zero_le_one)⟩ =
        gamma ajf := by
    simpa only [Set.Icc.coe_zero, Path.source] using hvalue (0 : unitInterval)
  let pI := p.cast rfl hbase
  have aM0 : (Path.f7t f hf.continuousOn hclosed).map jI.continuous =
      (acZ.map gamma.continuous).cast hbase hbase := by
    apply Path.ext
    funext t
    exact hvalue t
  have alR : pI.auX
      ((Path.f7t f hf.continuousOn hclosed).map jI.continuous) =
        p.auX (acZ.map gamma.continuous) := by
    rw [aM0]
    rfl
  obtain ⟨K, oD, G, hG, hK, hdim, v, c, q, hc, hout⟩ :=
    hf.qVf hclosed jI pI J (alR.symm ▸ abY)
  have himage : K.space ⊆ a '' Q := oD.subset.trans kkU
  refine ⟨K, himage, G, oD, ?_, hK, hdim, v, c, q, hc, hout⟩
  intro x
  rw [hG x]
  rfl
end PoincareMT.aY.dO
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
noncomputable def aH1 (S : Set K.vertices) : Set E :=
  ⋃ p ∈ S, (K.m6 {p.val}).space
noncomputable def bez (S : Set K.vertices) : Set E :=
  K.aH1 S ∩ K.aH1 Sᶜ
theorem gUa (S T : Set K.vertices) :
    K.aH1 (S ∪ T) = K.aH1 S ∪ K.aH1 T := by
  ext x
  simp only [aH1, mem_iUnion, mem_union]
  aesop
theorem iRY (p : K.vertices) :
    K.aH1 {p} = (K.m6 {p.val}).space := by
  ext x
  simp [aH1]
theorem mRx : K.aH1 univ = K.space := by
  rw [← K.aa2b]
  ext x
  constructor
  · intro hx
    obtain ⟨p, _, hp⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨p.val, p.property, hp⟩
  · intro hx
    obtain ⟨p, hpK, hp⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨⟨p, hpK⟩, mem_univ _, hp⟩
theorem q0f (S : Set K.vertices) (p : K.vertices) :
    K.aH1 (insert p S) =
      (K.m6 {p.val}).space ∪ K.aH1 S := by
  rw [← singleton_union, K.gUa, K.iRY]
variable [Qe E]
theorem mRZ (p : K.vertices) :
    K.bez {p} = (K.aaB.link p.val).space := by
  rw [bez, K.iRY]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨q, hqp, hxq⟩ := mem_iUnion₂.mp hx.2
    have hpq : p.val ≠ q.val := by
      intro h
      exact hqp (mem_singleton_iff.mpr (Subtype.ext h.symm))
    have hxe := (K.c47 p.val q.val).subset ⟨hx.1, hxq⟩
    exact (K.fuC p.property q.property hpq hxe).1
  · intro x hx
    rw [K.mP2 p.property] at hx
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hx
    have hqK : q ∈ K.vertices :=
      K.ala hq.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    have hpair := (K.c47 p.val q).symm.subset hxq
    refine ⟨hpair.1, mem_iUnion₂.mpr ⟨⟨q, hqK⟩, ?_, hpair.2⟩⟩
    intro h
    exact hq.1 (congrArg Subtype.val (mem_singleton_iff.mp h))
theorem aaZ0
    {S : Set K.vertices} {p : K.vertices} (hp : p ∉ S) {I Q : Set E}
    (hinter : K.aH1 S ∩ (K.m6 {p.val}).space = I)
    (kS : I ∩ K.aH1 (insert p S)ᶜ = Q) :
    K.bez (insert p S) =
      (K.bez S ∪ (K.aaB.link p.val).space) \ (I \ Q) := by
  have hrest : Sᶜ = insert p (insert p S)ᶜ := by
    ext v
    simp only [mem_compl_iff, mem_insert_iff]
    by_cases hv : v = p
    · subst v
      tauto
    · tauto
  have abZ : ({p}ᶜ : Set K.vertices) = S ∪ (insert p S)ᶜ := by
    ext v
    simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_insert_iff]
    by_cases hv : v = p
    · subst v
      tauto
    · tauto
  rw [← K.mRZ p]
  unfold bez
  rw [hrest, abZ]
  simp only [K.q0f, K.iRY,
    K.gUa]
  ext x
  have hi : x ∈ I ↔
      x ∈ K.aH1 S ∧ x ∈ (K.m6 {p.val}).space := by
    rw [← hinter]
    rfl
  have hq : x ∈ Q ↔ x ∈ I ∧ x ∈ K.aH1 (insert p S)ᶜ := by
    rw [← kS]
    rfl
  simp only [mem_inter_iff, mem_union, mem_sdiff]
  tauto
end Geometry.SimplicialComplex
end
section
attribute [local instance] Geometry.aaU.Stage.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
variable {U E M ι : Type*}
  [Qa U] [Qc ℝ U]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qd M]
  {e : ι → Qb M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem Stage.gTz (st : Stage e S f r C)
    {R : Set M} {N : Set st.Carrier} (hN : IsClosed N)
    (hDN : st.af8 '' S.space ⊆ N) (hNR : N ⊆ st.projection ⁻¹' R)
    {u : U} (hu : u ∈ S.space) (hfu : f u ∈ frontier R) :
    st.af8 u ∈ frontier N := by
  have hx : st.af8 u ∈ frontier (st.projection ⁻¹' R) := by
    rw [st.bNu]
    change st.projection (st.af8 u) ∈ frontier R
    rw [st.source_eq u hu]
    exact hfu
  rw [hN.frontier_eq]
  exact ⟨hDN (mem_image_of_mem st.af8 hu),
    fun hint => hx.2 (interior_mono hNR hint)⟩
end Geometry.aaU
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {E X : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qe E] [Qd X]
theorem aa18
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {p : E} (hp : p ∈ K.vertices) (ah0 : (g p : X) ∉ frontier R)
    (B : Qb X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ p).space B.source)
    (n8 : (K.jZ p).n9 (fun z => B (g z)))
    (wD : B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    Nonempty ((K.aaQ {p}).space ≃ₜ Metric.sphere (0 : V3) 1) := by
  classical
  let a : E → V3 := fun z => B (g z)
  let S := K.jZ p
  have a7e : {p} ∈ K.faces := K.mem_vertices.mp hp
  have hsS : {p} ∈ S.faces := ⟨a7e, by simpa using a7e⟩
  have hpS : p ∈ S.space := S.subset_space hsS (Finset.mem_singleton_self p)
  obtain ⟨hinj, V, hV, hpV, hcase⟩ :=
    kdA K hK H g hg hp B hsource wD
  have hint : a p ∈ interior (a '' S.space) := by
    rcases hcase with lU | ⟨ell, v, hv, amm, kF, cW⟩
    · exact interior_maximal lU hV hpV
    · have hnonneg : 0 ≤ ell (a p) := kF (mem_image_of_mem a hpS)
      have hne : ell (a p) ≠ 0 := fun h => ah0 ((cW p hpS).mpr h)
      have hpos : 0 < ell (a p) := lt_of_le_of_ne hnonneg (Ne.symm hne)
      exact interior_maximal
        (fun z hz => amm ⟨hz.1, (show 0 < ell z from hz.2).le⟩)
        (hV.inter (isOpen_lt continuous_const ell.continuous)) ⟨hpV, hpos⟩
  let J := n8.afc hinj
  have hS : S.faces.Finite := hK.subset (fun _ ht => ht.1)
  have hJ : J.faces.Finite := n8.apx hinj hS
  have hpJ : a p ∈ J.vertices := by
    apply J.mem_vertices.mpr
    have hsJ := (n8.aNm hinj (S.subset_space hsS)).mpr hsS
    simpa only [Finset.image_singleton] using hsJ
  have cEc : a p ∈ interior J.space := by
    rw [n8.akX hinj]
    exact hint
  have aa8V : Nonempty
      ((J.aaQ (({p} : Finset E).image a)).space ≃ₜ Metric.sphere (0 : V3) 1) := by
    rw [Finset.image_singleton]
    exact J.aa8W hJ hpJ cEc
  obtain ⟨oq⟩ := aa8V
  have aa8X : Nonempty ((S.aaQ {p}).space ≃ₜ Metric.sphere (0 : V3) 1) :=
    ⟨(n8.q3P hinj hS hsS).trans oq⟩
  have hSl : S.aaQ {p} = K.aaQ {p} := by
    change (K.jZ p).aaQ {p} = K.aaQ {p}
    rw [← K.bUL]
    exact K.coZ (Finset.Subset.refl _)
  rwa [hSl] at aa8X
end PoincareMT.aY
end
section
open Set Geometry cwG alF bc6
namespace Set
end Set
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem cjn.abPm
    {ψ : (ℝ × ℝ) → E} {F S g : Set E} {p q : E} {A : E →ₗ[ℝ] ℝ}
    {t z : ℝ} (h : cjn ψ F S g p q A t z)
    (source : Bool × Bool → Set E)
    (ace : ∀ i : Bool, source (true, i) =
      (F ∩ S) ∩ {x | if i then A x ≤ 0 else 0 ≤ A x})
    (ju : ∀ x : ℝ × ℝ, A (ψ x) = x.1)
    (i : Bool) (ht : if i then t ≤ 0 else 0 ≤ t) :
    ψ '' (uIcc 0 t ×ˢ {0}) ⊆ source (true, i) := by
  rintro _ ⟨x, hx, rfl⟩
  apply (ace i).symm.subset
  refine ⟨h.nlz ⟨x, hx, rfl⟩, ?_⟩
  change if i then A (ψ x) ≤ 0 else 0 ≤ A (ψ x)
  rw [ju]
  have hxt : x.1 ∈ uIcc 0 t := hx.1
  cases i
  · rw [uIcc_of_le ht] at hxt
    exact hxt.1
  · rw [uIcc_of_ge ht] at hxt
    exact hxt.2
end Geometry
namespace cwG
def dZ6 (horizontal : Bool) (a : ℝ) : Set (ℝ × ℝ) :=
  if horizontal then uIcc 0 a ×ˢ {0} else {0} ×ˢ uIcc 0 a
theorem m6G (horizontal : Bool) {a r : ℝ}
    (hr : 0 ≤ r) (ha : |a| ≤ r) : dZ6 horizontal a ⊆ base r := by
  have hzero : (0 : ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr, hr⟩
  have hI : uIcc 0 a ⊆ Icc (-r) r := uIcc_subset_Icc hzero (abs_le.mp ha)
  cases horizontal
  · rintro x ⟨hx, hy⟩
    exact ⟨hx ▸ hzero, hI hy⟩
  · rintro x ⟨hx, hy⟩
    exact ⟨hI hx, hy ▸ hzero⟩
end cwG
namespace Geometry
variable {E F : Type*}
  [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F]
theorem acMC
    (ψ : Bool → (ℝ × ℝ) → E) (e : Bool → E ≃L[ℝ] F)
    (r : Bool → ℝ) (hr : ∀ j, 0 ≤ r j)
    (U : Bool → Set E) (V : Bool → Set F)
    (hU : Disjoint (U false) (U true)) (hV : Disjoint (V false) (V true))
    (hsource : ∀ j, ψ j '' base (r j) ⊆ U j)
    (htarget : ∀ j, e j '' (ψ j '' base (r j)) ⊆ V j)
    (k l : Bool) {a b : ℝ} (ha : |a| ≤ r false) (hb : |b| ≤ r true) :
    Disjoint (ψ false '' dZ6 k a) (ψ true '' dZ6 l b) ∧
      Disjoint (e false '' (ψ false '' dZ6 k a))
        (e true '' (ψ true '' dZ6 l b)) := by
  have hfalse : ψ false '' dZ6 k a ⊆ ψ false '' base (r false) :=
    image_mono (m6G k (hr false) ha)
  have aRU : ψ true '' dZ6 l b ⊆ ψ true '' base (r true) :=
    image_mono (m6G l (hr true) hb)
  exact ⟨hU.mono (hfalse.trans (hsource false)) (aRU.trans (hsource true)),
    hV.mono ((image_mono hfalse).trans (htarget false))
      ((image_mono aRU).trans (htarget true))⟩
end Geometry
end
section
open Set
namespace Set
variable {X Y : Type*}
  [Qa X] [Qc ℝ X] [FiniteDimensional ℝ X]
  [Qa Y] [Qc ℝ Y] [FiniteDimensional ℝ Y]
theorem c8.mYU
    {s : Set X} {t : Set Y} (d : Bool → Set X) (D : Bool → Set Y)
    (a c : Bool → X) (A C : Bool → Y)
    (hs : c8 ℝ s {a false, a true})
    (ht : c8 ℝ t {A false, A true})
    (hd : ∀ i, c8 ℝ (d i) {a i, c i})
    (hD : ∀ i, c8 ℝ (D i) {A i, C i})
    (hds : ∀ i, d i ⊆ s) (hDt : ∀ i, D i ⊆ t)
    (ha : a false ≠ a true) (hA : A false ≠ A true)
    (hac : ∀ i, a i ≠ c i) (hAC : ∀ i, A i ≠ C i)
    (hdis : Disjoint (d false) (d true)) (bc2 : Disjoint (D false) (D true))
    (e : ∀ i, d i ≃ₜ D i) (he : ∀ i, (e i).f8)
    (hea : ∀ i, (e i ⟨a i, (hd i).1 (Or.inl rfl)⟩ : Y) = A i)
    (hec : ∀ i, (e i ⟨c i, (hd i).1 (Or.inr rfl)⟩ : Y) = C i) :
    ∃ H : s ≃ₜ t, H.f8 ∧
      (∀ i (x : d i), H ⟨x, hds i x.property⟩ = ⟨e i x, hDt i (e i x).property⟩) ∧
      (∀ i (x : s), (x : X) ∈ d i ↔ (H x : Y) ∈ D i) ∧
      ∀ i, (H ⟨a i, hds i ((hd i).1 (Or.inl rfl))⟩ : Y) = A i := by
  have acZt : c8 ℝ (d true) {c true, a true} := by
    simpa only [pair_comm] using hd true
  have acZu : c8 ℝ (D true) {C true, A true} := by
    simpa only [pair_comm] using hD true
  obtain ⟨m, hm, _, hunion, hm₀, hm₁⟩ :=
    hs.rMj (hd false) acZt (hds false) (hds true)
      ha (hac false) (hac true).symm hdis
  obtain ⟨M, hM, _, hUnion, hM₀, hM₁⟩ :=
    ht.rMj (hD false) acZu (hDt false) (hDt true)
      hA (hAC false) (hAC true).symm bc2
  have adq (x : d false) : (x : X) ∈ d true ↔ (e false x : Y) ∈ D true :=
    iff_of_false (fun hx => disjoint_left.mp hdis x.property hx)
      (fun hx => disjoint_left.mp bc2 (e false x).property hx)
  have hagree (x : X) (hx₀ : x ∈ d false) (hx₁ : x ∈ d true) :
      (e false ⟨x, hx₀⟩ : Y) = e true ⟨x, hx₁⟩ :=
    (disjoint_left.mp hdis hx₀ hx₁).elim
  obtain ⟨E, hE, hE₀, hE₁⟩ :=
    Homeomorph.a8h (e false) (e true) (he false) (he true) adq hagree
  have kvK (i : Bool) : c i ∈ d false ∪ d true := by
    cases i with
    | false => exact Or.inl ((hd false).1 (Or.inr rfl))
    | true => exact Or.inr ((hd true).1 (Or.inr rfl))
  have hEc (i : Bool) : (E ⟨c i, kvK i⟩ : Y) = C i := by
    cases i with
    | false => exact (hE₀ ⟨c false, (hd false).1 (Or.inr rfl)⟩).trans (hec false)
    | true => exact (hE₁ ⟨c true, (hd true).1 (Or.inr rfl)⟩).trans (hec true)
  have acZv (i : Bool) (x : (d false ∪ d true : Set X)) :
      (E x : Y) = C i ↔ (x : X) = c i := by
    constructor
    · intro hx
      exact congrArg Subtype.val (E.injective (Subtype.ext (hx.trans (hEc i).symm)))
    · intro hx
      have hxeq : x = ⟨c i, kvK i⟩ := Subtype.ext hx
      simpa only [hxeq] using hEc i
  have hinter : m ∩ (d false ∪ d true) = {c false, c true} := by
    rw [inter_union_distrib_left, hm₀, hm₁, singleton_union]
  have aDG : M ∩ (D false ∪ D true) = {C false, C true} := by
    rw [inter_union_distrib_left, hM₀, hM₁, singleton_union]
  have hmem (x : (d false ∪ d true : Set X)) :
      (x : X) ∈ ({c false, c true} : Set X) ↔ (E x : Y) ∈ ({C false, C true} : Set Y) := by
    simp only [mem_insert_iff, mem_singleton_iff, acZv]
  obtain ⟨H₀, hH₀, rMo, _, _⟩ :=
    hm.dgR hM hinter aDG E hE hmem
  let H : s ≃ₜ t := (Homeomorph.setCongr hunion.symm).trans
    (H₀.trans (Homeomorph.setCongr hUnion))
  have hH : H.f8 := hH₀.setCongr hunion hUnion
  have aas (i : Bool) (x : d i) : H ⟨x, hds i x.property⟩ =
      ⟨e i x, hDt i (e i x).property⟩ := by
    apply Subtype.ext
    cases i with
    | false =>
        exact (congrArg (fun y : (M ∪ (D false ∪ D true) : Set Y) => (y : Y))
          (rMo ⟨x, Or.inl x.property⟩)).trans (hE₀ x)
    | true =>
        exact (congrArg (fun y : (M ∪ (D false ∪ D true) : Set Y) => (y : Y))
          (rMo ⟨x, Or.inr x.property⟩)).trans (hE₁ x)
  exact ⟨H, hH, aas,
    fun i => H.aH0 (e i) (hds i) (hDt i) (aas i),
    fun i => (congrArg (fun y : t => (y : Y))
      (aas i ⟨a i, (hd i).1 (Or.inl rfl)⟩)).trans (hea i)⟩
end Set
end
section
open Set
namespace Set
variable {E ι : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Nonempty ι]
theorem c8.acPY
    {d q : Set E} (hd : c8 (ℝ × ℝ) d q)
    (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0) (hdim : Module.finrank ℝ E = 3)
    (aiW : d ⊆ {x | A x = 0}) (arc : Bool → Set E) {a b : E}
    (aPM : ∀ i, c8 ℝ (arc i) {a, b})
    (acY3 : ∀ i, arc i ⊆ {x | A x = 0})
    (kS : ∀ i, arc i ∩ q ⊆ {a, b})
    (positive negative : ι → Set E)
    (ae0 : ∀ j, ∃ i : Bool, positive j ⊆ arc i ∧ negative j ⊆ arc (!i))
    (mo : ∀ j, ∃ x ∈ positive j, x ∉ ({a, b} : Set E) ∧ x ∈ d)
    (abH : ∀ j, ∃ x ∈ negative j, x ∉ ({a, b} : Set E) ∧ x ∉ d) :
    ∃ i : Bool, arc i \ {a, b} ⊆ d ∧ arc (!i) \ {a, b} ⊆ dᶜ ∧
      ∀ j, positive j ⊆ arc i ∧ negative j ⊆ arc (!i) := by
  have hconstant (i : Bool) {x y : E}
      (hx : x ∈ arc i \ {a, b}) (hy : y ∈ arc i \ {a, b}) : x ∈ d ↔ y ∈ d := by
    apply hd.rK2 A hA hdim aiW
      (aPM i).bnp.isPreconnected (sdiff_subset.trans (acY3 i))
      (disjoint_left.mpr fun z hz hzq => hz.2 (kS i ⟨hz.1, hzq⟩)) hx hy
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  obtain ⟨i, hpi, hni⟩ := ae0 j₀
  obtain ⟨x, hxp, acY4, hxd⟩ := mo j₀
  obtain ⟨y, hyn, acY5, hyd⟩ := abH j₀
  have lU : arc i \ {a, b} ⊆ d := fun z hz =>
    (hconstant i ⟨hpi hxp, acY4⟩ hz).mp hxd
  have abY : arc (!i) \ {a, b} ⊆ dᶜ := by
    intro z hz hzd
    exact hyd ((hconstant (!i) hz ⟨hni hyn, acY5⟩).mp hzd)
  refine ⟨i, lU, abY, ?_⟩
  intro j
  obtain ⟨k, hpk, hnk⟩ := ae0 j
  have hki : k = i := by
    by_contra hne
    have hk : k = !i := by
      cases i <;> cases k
      · exact (hne rfl).elim
      · rfl
      · rfl
      · exact (hne rfl).elim
    obtain ⟨z, hzp, acY6, hzd⟩ := mo j
    exact abY ⟨hk ▸ hpk hzp, acY6⟩ hzd
  subst k
  exact ⟨hpk, hnk⟩
end Set
end
section
open Set Geometry
namespace Set
theorem i4z {X : Type*}
    {b : Set X} {r u : X → ℝ} {a c : ℝ}
    (tW : ∀ x ∈ b, a ≤ r x → c < u x) :
    (b ∩ {x | a ≤ r x}) ∪ ((b ∩ {x | r x ≤ a}) ∩ {x | c ≤ u x}) =
        b ∩ {x | c ≤ u x} ∧
      (b ∩ {x | a ≤ r x}) ∩ ((b ∩ {x | r x ≤ a}) ∩ {x | c ≤ u x}) =
        b ∩ {x | r x = a} ∧
      b ∩ {x | u x = c} ⊆ (b ∩ {x | r x ≤ a}) ∩ {x | c ≤ u x} := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro (hx | hx)
      · exact ⟨hx.1, (tW x hx.1 hx.2).le⟩
      · exact ⟨hx.1.1, hx.2⟩
    · intro hx
      rcases le_total a (r x) with h | h
      · exact Or.inl ⟨hx.1, h⟩
      · exact Or.inr ⟨⟨hx.1, h⟩, hx.2⟩
  · ext x
    constructor
    · intro hx
      exact ⟨hx.1.1, le_antisymm hx.2.1.2 hx.1.2⟩
    · intro hx
      exact ⟨⟨hx.1, hx.2.ge⟩, ⟨hx.1, hx.2.le⟩, (tW x hx.1 hx.2.ge).le⟩
  · intro x hx
    refine ⟨⟨hx.1, ?_⟩, hx.2.ge⟩
    by_contra h
    have hlt := tW x hx.1 (le_of_not_ge h)
    exact (ne_of_lt hlt) hx.2.symm
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.acYW
    {d b : Set E} (hd : c8 (ℝ × ℝ) d b)
    {r u : E → ℝ} (hr : fF r d)
    (hu : fF u b) (q : b)
    (hrq : r q = 0) (huq : u q = 0)
    (hpos : ∀ x ∈ b, x ≠ q → 0 < u x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioc 0 ε, ∀ a ∈ Ioo (0 : ℝ) 2,
      (∀ x ∈ b, a ≤ r x → t * a < u x) ∧
        c8 ℝ (b ∩ {x | t * a ≤ u x}) (b ∩ {x | u x = t * a}) := by
  have hcopy := hu
  obtain ⟨J, hJ, hJb, _⟩ := hcopy
  have hrb : fF r b := by
    rw [← hJb]
    exact hr.restrict J hJ (hJb.subset.trans hd.1)
  have hn (x : E) (hx : x ∈ b) : 0 ≤ u x := by
    by_cases hxq : x = q
    · rw [hxq, huq]
    · exact (hpos x hx hxq).le
  have hz (x : E) (hx : x ∈ b) (hxu : u x = 0) : r x ≤ 0 := by
    by_cases hxq : x = q
    · rw [hxq, hrq]
    · exact False.elim ((ne_of_gt (hpos x hx hxq)) hxu)
  obtain ⟨δ, hδ, hsep⟩ := hrb.rF6 hu hn hz
  obtain ⟨η, hη, oT⟩ := hd.acZs hu q huq hpos
  let ε := min δ (η / 4)
  have hε : 0 < ε := lt_min hδ (div_pos hη (by norm_num))
  refine ⟨ε, hε, fun t ht a ha => ?_⟩
  have htδ : t ∈ Icc 0 δ := ⟨ht.1.le, ht.2.trans (min_le_left _ _)⟩
  have j8 : t * a ∈ Ioo (0 : ℝ) η := by
    refine ⟨mul_pos ht.1 ha.1, ?_⟩
    have htη : t ≤ η / 4 := ht.2.trans (min_le_right _ _)
    have hta : t * a < t * 2 := mul_lt_mul_of_pos_left ha.2 ht.1
    nlinarith
  refine ⟨fun x hx hxa => ?_, (oT (t * a) j8).2⟩
  have hxq : x ≠ q := by
    intro heq
    rw [heq, hrq] at hxa
    exact (not_le_of_gt ha.1) hxa
  exact (mul_le_mul_of_nonneg_left hxa ht.1.le).trans_lt
    (hsep t htδ x hx (hpos x hx hxq))
end Set
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.acSq
    {B T d b U : Set E} {upper : E → ℝ} (j4 : ∀ x ∈ B, 0 ≤ upper x)
    {C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T}
    (hC : C.f8) (A : E →ᵃ[ℝ] ℝ)
    (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    (hd : c8 (ℝ × ℝ) d b) (aiW : d ⊆ {x | A x = 0})
    (q : b) (hcap : d ∩ T = b) (v : E) (hv : A.linear v = 1)
    (Q : SimplicialComplex ℝ E) (hQ : Q.faces.Finite)
    (hQd : d ∩ Q.space ⊆ {(q : E)}) (hU : IsOpen U) (hdU : d ⊆ U) :
    ∃ f : E × ℝ → E, (∀ p, (C p : E) = f p) ∧
      ∃ r : E → ℝ, fF r d ∧
        (∀ x ∈ d, r x ∈ Icc 0 2 ∧ (r x = 0 ↔ x = q)) ∧
        (∃ p ∈ b, r p = 2 ∧ ∀ x ∈ d, r x = 2 ↔ x = p) ∧
        (∀ x ∈ d,
          (0 < r x → x ∈ closure (d ∩ {y | r y < r x})) ∧
            (r x < 2 → x ∈ closure (d ∩ {y | r x < r y}))) ∧
        (∀ a : ℝ, a ∈ Ioo 0 2 →
          c8 ℝ (b ∩ {x | r x ≤ a}) (b ∩ {x | r x = a})) ∧
        (∀ a : ℝ, a ∈ Ioo 0 2 →
          c8 ℝ (b ∩ {x | a ≤ r x}) (b ∩ {x | r x = a})) ∧
        ∃ g : E → ℝ, fF g T ∧ (∀ x, 0 ≤ g x) ∧
          EqOn g r d ∧ (∀ x ∈ Q.space, g x = 0) ∧ (∀ x, x ∉ U → g x = 0) ∧
          ∃ ε : ℝ, 0 < ε ∧ ∃ H : Icc (-ε) ε → E ≃ₜ E,
            (∀ (t : Icc (-ε) ε) (L : SimplicialComplex ℝ E), L.faces.Finite →
              fF (H t : E → E) L.space) ∧
            Qf (fun p : Icc (-ε) ε × E => H p.1 p.2) ∧
            Qf (fun p : Icc (-ε) ε × E => (H p.1).symm p.2) ∧
            (∀ (t : Icc (-ε) ε) (x : E), H t x = x + ((t : ℝ) * g x) • v) ∧
            ∀ t : Icc (-ε) ε,
              fF (H t : E → E) d ∧
              fF (H t : E → E) T ∧
              c8 (ℝ × ℝ) (H t '' d) (H t '' b) ∧
              ((t : ℝ) ≠ 0 → ∀ a : ℝ, a ∈ Ioo 0 2 →
                c8 ℝ ((H t '' d) ∩ {x | A x = (t : ℝ) * a})
                  ((H t '' b) ∩ {x | A x = (t : ℝ) * a})) ∧
              (∀ c : ℝ, ((H t '' d) ∩ {x | A x = c}) ∩
                  ((H t '' T) ∩ {x | A x = c}) = (H t '' b) ∩ {x | A x = c}) ∧
              ∀ c : ℝ,
                ∃ L : {x : E | x ∈ B ∧ c ∈ Icc ((t : ℝ) * g (f (x, 0)))
                    (upper x + (t : ℝ) * g (f (x, upper x)))} ≃ₜ
                    ((H t '' T) ∩ {x | A x = c} : Set E), L.f8 ∧
                  ∀ x : {x : E | x ∈ B ∧ c ∈ Icc ((t : ℝ) * g (f (x, 0)))
                      (upper x + (t : ℝ) * g (f (x, upper x)))},
                    ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
                      (p : E × ℝ).1 = (x : E) ∧ (L x : E) = H t (C p) ∧
                      ((t : ℝ) * g (f (x, 0)) = c ↔ (p : E × ℝ).2 = 0) ∧
                      (upper x + (t : ℝ) * g (f (x, upper x)) = c ↔
                        (p : E × ℝ).2 = upper x) := by
  obtain ⟨f, hf, aeh⟩ := hC
  have aXy : C.f8 := ⟨f, hf, aeh⟩
  obtain ⟨_, ⟨JT, hJT, dKC, _⟩, _⟩ := aXy.symm
  have hTc : Qg T := dKC ▸ JT.adC hJT
  obtain ⟨r, hr, hmin, hmax, ajv, acSr, aQe, fzl⟩ :=
    hd.acPK q
  obtain ⟨g, hgn, hgr, hgQ, hgU, ε₀, hε₀, H₀, hc₀, cUH, oA,
      R, hR, _, hcover, hgR, _, hPL, ahv⟩ :=
    hr.rJQ (fun x hx => (hmin x hx).1.1)
      A v hv Q hQ (fun x hx => (hmin x hx.1).2.mpr (hQd hx)) hU hdU hTc
  have hdR : d ⊆ R.space :=
    (subset_union_left.trans (subset_union_left.trans hcover)).trans interior_subset
  have hTR : T ⊆ R.space := (subset_union_right.trans hcover).trans interior_subset
  have hgT : fF g T := by
    rw [← dKC]
    exact hgR.restrict JT hJT (dKC.subset.trans hTR)
  obtain ⟨δ, hδ, ao2⟩ :=
    hf.rJR j4 C aeh A ju hgT v hv
  let ε := min ε₀ (δ / 2)
  have hε : 0 < ε := lt_min hε₀ (half_pos hδ)
  have hεle : ε ≤ ε₀ := min_le_left _ _
  have hεδ : ε < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  let embed : Icc (-ε) ε → Icc (-ε₀) ε₀ := fun t =>
    ⟨t, (neg_le_neg hεle).trans t.property.1, t.property.2.trans hεle⟩
  have aQ8 : Qf embed := continuous_subtype_val.subtype_mk _
  let H : Icc (-ε) ε → E ≃ₜ E := fun t => H₀ (embed t)
  have anh (t : Icc (-ε) ε) (x : E) : H t x = x + ((t : ℝ) * g x) • v :=
    oA (embed t) x
  have htδ (t : Icc (-ε) ε) : |(t : ℝ)| < δ :=
    (abs_le.mpr t.property).trans_lt hεδ
  have hcopy := hr
  obtain ⟨Jd, hJd, i4B, _⟩ := hcopy
  refine ⟨f, aeh, r, hr, hmin, hmax, ajv, aQe, fzl, g, hgT, hgn, hgr, hgQ, hgU,
    ε, hε, H, (fun t => ahv (embed t)), ?_, ?_, anh, fun t => ?_⟩
  · exact hc₀.comp ((aQ8.comp continuous_fst).prodMk continuous_snd)
  · exact cUH.comp ((aQ8.comp continuous_fst).prodMk continuous_snd)
  · have hHd : fF (H t : E → E) d := by
      rw [← i4B]
      exact (hPL (embed t)).restrict Jd hJd (i4B.subset.trans hdR)
    have hHT : fF (H t : E → E) T := by
      rw [← dKC]
      exact (hPL (embed t)).restrict JT hJT (dKC.subset.trans hTR)
    have e5K (x : E) (hx : x ∈ d) : A (H t x) = (t : ℝ) * r x := by
      rw [anh, hgr hx, add_comm x]
      change A (((t : ℝ) * r x) • v +ᵥ x) = (t : ℝ) * r x
      rw [A.map_vadd, map_smul, hv]
      change (t : ℝ) * r x * 1 + A x = (t : ℝ) * r x
      rw [aiW hx, mul_one, add_zero]
    refine ⟨hHd, hHT, hd.image hHd (H t).injective.injOn, ?_, ?_, ?_⟩
    · intro ht a ha
      exact hHd.acQY (H t).injective.injOn Subset.rfl hd.1 ht
        e5K (acSr a ha)
    · intro c
      have hinter : (H t '' d) ∩ (H t '' T) = H t '' b := by
        rw [← image_inter (H t).injective, hcap]
      ext x
      have hx := Set.ext_iff.mp hinter x
      simp only [mem_inter_iff] at *
      tauto
    · intro c
      obtain ⟨L, hL, hLp⟩ := ao2 t (htδ t) (H t) hHT (fun x _ => anh t x) c
      have hdomain : {x : E | x ∈ B ∧ c ∈ Icc (0 + (t : ℝ) * g (f (x, 0)))
          (upper x + (t : ℝ) * g (f (x, upper x)))} =
          {x : E | x ∈ B ∧ c ∈ Icc ((t : ℝ) * g (f (x, 0)))
            (upper x + (t : ℝ) * g (f (x, upper x)))} := by
        ext x
        simp only [zero_add]
      let G := (Homeomorph.setCongr hdomain.symm).trans
        (L.trans (Homeomorph.setCongr rfl))
      refine ⟨G, hL.setCongr hdomain rfl, fun x => ?_⟩
      obtain ⟨p, aVK, anH, dvN, jw⟩ := hLp ⟨x, hdomain.symm ▸ x.property⟩
      exact ⟨p, aVK, anH, by simpa only [zero_add] using dvN, jw⟩
end Homeomorph
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.acSK
    {B T d b U : Set E} {upper : E → ℝ} (j4 : ∀ x ∈ B, 0 ≤ upper x)
    {C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T}
    (hC : C.f8) (A : E →ᵃ[ℝ] ℝ)
    (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    (hd : c8 (ℝ × ℝ) d b) (aiW : d ⊆ {x | A x = 0})
    (hcap : d ∩ T = b) (v : E) (hv : A.linear v = 1)
    (Q : SimplicialComplex ℝ E) (hQ : Q.faces.Finite)
    (hQd : Disjoint d Q.space) (hU : IsOpen U) (hdU : d ⊆ U) :
    ∃ f : E × ℝ → E, (∀ p, (C p : E) = f p) ∧
      ∃ (r : E → ℝ) (p : E), fF r d ∧ p ∈ d \ b ∧
        (∀ x ∈ d, r x ∈ Icc (2 / 3) 1 ∧ (r x = 1 ↔ x ∈ b)) ∧
        r p = 2 / 3 ∧ (∀ x ∈ d, r x = 2 / 3 ↔ x = p) ∧
        ∃ g : E → ℝ, fF g T ∧ (∀ x, 0 ≤ g x) ∧
          EqOn g r d ∧ (∀ x ∈ Q.space, g x = 0) ∧ (∀ x, x ∉ U → g x = 0) ∧
          ∃ ε : ℝ, 0 < ε ∧ ∃ H : Icc (-ε) ε → E ≃ₜ E,
            (∀ (t : Icc (-ε) ε) (L : SimplicialComplex ℝ E), L.faces.Finite →
              fF (H t : E → E) L.space) ∧
            Qf (fun p : Icc (-ε) ε × E => H p.1 p.2) ∧
            Qf (fun p : Icc (-ε) ε × E => (H p.1).symm p.2) ∧
            (∀ (t : Icc (-ε) ε) (x : E), H t x = x + ((t : ℝ) * g x) • v) ∧
            ∀ t : Icc (-ε) ε,
              fF (H t : E → E) d ∧
              fF (H t : E → E) T ∧
              (∀ x ∈ d, A (H t x) = (t : ℝ) * r x) ∧
              c8 (ℝ × ℝ) (H t '' d) (H t '' b) ∧
              (0 < (t : ℝ) →
                (∀ c : ℝ, c < (t : ℝ) * (2 / 3) ∨ (t : ℝ) < c →
                  (H t '' d) ∩ {x | A x = c} = ∅) ∧
                (H t '' d) ∩ {x | A x = (t : ℝ) * (2 / 3)} = {H t p} ∧
                (H t '' d) ∩ {x | A x = (t : ℝ)} = H t '' b ∧
                ∀ a : ℝ, a ∈ Ioc (2 / 3) 1 →
                  c8 (ℝ × ℝ) ((H t '' d) ∩ {x | A x ≤ (t : ℝ) * a})
                    ((H t '' d) ∩ {x | A x = (t : ℝ) * a})) ∧
              (∀ c : ℝ, ((H t '' d) ∩ {x | A x = c}) ∩
                ((H t '' T) ∩ {x | A x = c}) = (H t '' b) ∩ {x | A x = c}) ∧
              ∀ c : ℝ,
                ∃ L : {x : E | x ∈ B ∧ c ∈ Icc ((t : ℝ) * g (f (x, 0)))
                    (upper x + (t : ℝ) * g (f (x, upper x)))} ≃ₜ
                    ((H t '' T) ∩ {x | A x = c} : Set E), L.f8 ∧
                  ∀ x : {x : E | x ∈ B ∧ c ∈ Icc ((t : ℝ) * g (f (x, 0)))
                      (upper x + (t : ℝ) * g (f (x, upper x)))},
                    ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
                      (p : E × ℝ).1 = (x : E) ∧ (L x : E) = H t (C p) ∧
                      ((t : ℝ) * g (f (x, 0)) = c ↔ (p : E × ℝ).2 = 0) ∧
                      (upper x + (t : ℝ) * g (f (x, upper x)) = c ↔
                        (p : E × ℝ).2 = upper x) := by
  obtain ⟨r, hr, nkS, ⟨p, hp, hpmin, bFW⟩, ao2⟩ :=
    hd.acPn
  obtain ⟨f, aeh, g, hgT, hgn, hgr, hgQ, hgU, ε, hε, H, ahv,
      hc, hci, oA, hall⟩ :=
    hC.acSL j4 A ju hd aiW hr
      (fun x hx => (by norm_num : (0 : ℝ) ≤ 2 / 3).trans (nkS x hx).1.1)
      v hv Q hQ (fun x hx => ((disjoint_left.mp hQd) hx.1 hx.2).elim) hU hdU
  refine ⟨f, aeh, r, p, hr, hp, nkS, hpmin, bFW, g, hgT, hgn,
    hgr, hgQ, hgU, ε, hε, H, ahv, hc, hci, oA, fun t => ?_⟩
  obtain ⟨hHd, hHT, ju, hball, abp⟩ := hall t
  refine ⟨hHd, hHT, ju, hball, ?_, ?_, abp⟩
  · intro ht
    exact hHd.acQS (H t).injective.injOn ht ju
      nkS hp.1 hpmin bFW ao2 hd.1
  · intro c
    have hinter : (H t '' d) ∩ (H t '' T) = H t '' b := by
      rw [← image_inter (H t).injective, hcap]
    ext x
    have hx := Set.ext_iff.mp hinter x
    simp only [mem_inter_iff] at *
    tauto
end Homeomorph
end
section
open Set Geometry
namespace wZ
theorem iSw {L d c : ℝ}
    (hL : 0 < L) (hd : 0 < d) (oT : 4 * d < L)
    (hc : (c : Qh (4 * L)) = 0) :
    fF
      (fun p : ℝ × ℝ => aen L hL ((p.1 : Qh (4 * L)), p.2))
      (Icc c (c + 4 * L) ×ˢ Icc (-d) d) := by
  let a : (ℝ × ℝ) ≃ᴬ[ℝ] (ℝ × ℝ) :=
    ContinuousAffineEquiv.constVAdd ℝ (ℝ × ℝ) (c, 0)
  have h := (cpr hd oT).b72 a.symm
  rw [ContinuousAffineEquiv.symm_symm] at h
  have himage : a '' rectangle (4 * L) d = Icc c (c + 4 * L) ×ˢ Icc (-d) d := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      change c + q.1 ∈ Icc c (c + 4 * L) ∧ 0 + q.2 ∈ Icc (-d) d
      exact ⟨by constructor <;> linarith [hq.1.1, hq.1.2], by simpa using hq.2⟩
    · intro hp
      refine ⟨(p.1 - c, p.2), ⟨?_, hp.2⟩, ?_⟩
      · constructor <;> linarith [hp.1.1, hp.1.2]
      · change (c + (p.1 - c), 0 + p.2) = p
        exact Prod.ext (by ring) (zero_add _)
  rw [← himage]
  apply h.congr
  rintro _ ⟨p, hp, rfl⟩
  simp only [Function.comp_apply, ContinuousAffineEquiv.symm_apply_apply]
  change aRz L p =
    aen L hL ((((c + p.1 : ℝ) : Qh (4 * L))), 0 + p.2)
  rw [AddCircle.coe_add, hc, zero_add, zero_add]
  exact (bBr hL
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hp.2)
      (by norm_num)) oT) hp.1).symm
theorem mTl {L d c : ℝ}
    (hL : 0 < L) (hd : 0 < d) (oT : 4 * d < L)
    (hc : (c : Qh (4 * L)) = 0) :
    fF
      (fun p : ℝ × ℝ => aen L hL ((p.1 : Qh (4 * L)), p.2))
      (Icc (c - 4 * L) (c + 4 * L) ×ˢ Icc (-d) d) := by
  have hc' : ((c - 4 * L : ℝ) : Qh (4 * L)) = 0 := by
    rw [AddCircle.coe_sub, hc, AddCircle.coe_period, sub_zero]
  have hleft := iSw hL hd oT hc'
  rw [sub_add_cancel] at hleft
  have hright := iSw hL hd oT hc
  have h := bJZ hleft hright
  rw [← union_prod, Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at h
  exact h
theorem gce {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (oT : 4 * d < L) :
    k7
      (fun p : ℝ × ℝ => aen L hL ((p.1 : Qh (4 * L)), p.2))
      (univ ×ˢ Ioo (-d) d) := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  apply k7.locality
  intro p hp
  let r : ℝ := AddCircle.equivIco (4 * L) 0 (p.1 : Qh (4 * L))
  have hr : r ∈ Ico 0 (4 * L) := by
    simpa only [zero_add] using
      (AddCircle.equivIco (4 * L) 0 (p.1 : Qh (4 * L))).property
  have nkf : (r : Qh (4 * L)) = (p.1 : Qh (4 * L)) :=
    AddCircle.coe_equivIco
  let c := p.1 - r
  have hc : (c : Qh (4 * L)) = 0 := by
    change ((p.1 - r : ℝ) : AddCircle (4 * L)) = 0
    rw [AddCircle.coe_sub, nkf, sub_self]
  let S := Icc (c - 4 * L) (c + 4 * L) ×ˢ Icc (-d) d
  have hpS : p ∈ interior S := by
    change p ∈ interior (Icc (c - 4 * L) (c + 4 * L) ×ˢ Icc (-d) d)
    rw [interior_prod_eq, interior_Icc, interior_Icc]
    exact ⟨⟨by dsimp [c]; linarith [hr.1], by dsimp [c]; linarith [hr.2]⟩, hp.2⟩
  refine ⟨interior S, hpS, ?_⟩
  have hPL := mTl hL hd oT hc
  exact hPL.c4Q
    ((isOpen_univ.prod isOpen_Ioo).inter isOpen_interior) inter_subset_right
end wZ
end
section
open Set Filter Topology
namespace aJT
theorem ac5r {a : ℕ → ℝ} (ha : StrictAnti a) (N : ℕ) :
    (⋃ i ∈ Finset.range (N + 1), shell (a (i + 1)) (a i)) = shell (a (N + 1)) (a 0) := by
  ext p
  change (p ∈ ⋃ i ∈ Finset.range (N + 1), shell (a (i + 1)) (a i)) ↔
    ‖p‖ ∈ Icc (a (N + 1)) (a 0)
  conv_rhs => rw [← ha.nj7 N]
  simp only [mem_iUnion, shell, mem_ofPred_eq]
theorem i3B {a : ℕ → ℝ} {c : ℝ}
    (ha : StrictAnti a) (hc : ∀ n, c < a n) (hlim : Tendsto a atTop (𝓝 c)) :
    (⋃ n, shell (a (n + 1)) (a n)) = {p : ℝ × ℝ | ‖p‖ ∈ Ioc c (a 0)} := by
  ext p
  change (p ∈ ⋃ n, shell (a (n + 1)) (a n)) ↔ ‖p‖ ∈ Ioc c (a 0)
  conv_rhs => rw [← ha.rH9 hc hlim]
  simp only [mem_iUnion, shell, mem_ofPred_eq]
theorem i3C {a : ℕ → ℝ} {c : ℝ}
    (ha : StrictAnti a) (hlim : Tendsto a atTop (𝓝 c))
    {p : ℝ × ℝ} (hp : ‖p‖ ∈ Ioo c (a 0)) :
    ∃ J : Finset ℕ, p ∈ interior (⋃ i ∈ J, shell (a (i + 1)) (a i)) := by
  have ae3 := hlim.eventually (isOpen_Iio.mem_nhds hp.1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ae3
  refine ⟨Finset.range (N + 1), ?_⟩
  rw [ac5r ha N]
  apply mem_interior_iff_mem_nhds.mpr
  have hopen : IsOpen {x : ℝ × ℝ | ‖x‖ ∈ Ioo (a (N + 1)) (a 0)} :=
    isOpen_Ioo.preimage continuous_norm
  apply Filter.mem_of_superset (hopen.mem_nhds ⟨hN (N + 1) (Nat.le_succ N), hp.2⟩)
  intro x hx
  exact ⟨hx.1.le, hx.2.le⟩
end aJT
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.acPB
    {s q d u w : Set E} {a b : E}
    (hs : c8 (ℝ × ℝ) s q)
    (hd : c8 (ℝ × ℝ) d (u ∪ w)) (hds : d ⊆ s)
    (hu : c8 ℝ u {a, b}) (huq : u ⊆ q)
    (hw : c8 ℝ w {a, b}) (hab : a ≠ b)
    (kZ : w \ {a, b} ⊆ s \ q)
    (g : q ≃ₜ q) (hg : g.f8)
    (hfix : ∀ x : q, (x : E) ∈ u → g x = x) :
    ∃ H : s ≃ₜ s, H.f8 ∧
      (∀ x : s, (x : E) ∈ d → H x = x) ∧
      (∀ x : q, H ⟨x, hs.1 x.property⟩ = ⟨g x, hs.1 (g x).property⟩) ∧
      ∀ x : s, (x : E) ∈ q ↔ (H x : E) ∈ q := by
  obtain ⟨v, hv, hq, huv, hc, hunion, hinter, _, _⟩ :=
    hs.dua hd hds hu huq hw hab kZ
  let c := s \ (d \ w)
  have hvq : v ⊆ q := subset_union_right.trans hq.subset
  have hmem (z : Set E) (hzu : z ⊆ u) (x : q) :
      (x : E) ∈ z ↔ (g x : E) ∈ z := by
    constructor
    · intro hx
      rw [hfix x (hzu hx)]
      exact hx
    · intro hx
      have heq : g x = x := g.injective (hfix (g x) (hzu hx))
      rwa [heq] at hx
  have af3 (x : q) : (x : E) ∈ v ↔
      (x : E) ∉ u ∨ (x : E) ∈ ({a, b} : Set E) := by
    have hcover : (x : E) ∈ u ∨ (x : E) ∈ v := hq.symm.subset x.property
    have agh : ((x : E) ∈ u ∧ (x : E) ∈ v) ↔
        (x : E) ∈ ({a, b} : Set E) := Set.ext_iff.mp huv x
    tauto
  have rJh (x : q) : (x : E) ∈ v ↔ (g x : E) ∈ v :=
    (af3 x).trans ((or_congr (not_congr (hmem u subset_rfl x))
      (hmem {a, b} hu.1 x)).trans (af3 (g x)).symm)
  let gv := g.aqz hvq hvq rJh
  have gbv := hv
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKv, _⟩, _⟩, _⟩ := gbv
  have hgv : gv.f8 := hg.aqz hvq hvq rJh K hK hKv
  have hwv : w ∩ v = {a, b} := by
    apply Subset.antisymm
    · intro x hx
      by_contra hxp
      exact (kZ ⟨hx.1, hxp⟩).2 (hvq hx.2)
    · intro x hx
      exact ⟨hw.1 hx, hv.1 hx⟩
  have acQe (x : v) (hx : (x : E) ∈ ({a, b} : Set E)) : gv x = x :=
    Subtype.ext (congrArg (fun y : q => (y : E))
      (hfix ⟨x, hvq x.property⟩ (hu.1 hx)))
  obtain ⟨ec, hec, nkq, nkr, _⟩ :=
    hc.acQf hw hwv gv hgv acQe
  have cDY := hd
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJd, _⟩, _⟩, _⟩ := cDY
  have hid : (Homeomorph.refl d).f8 :=
    ⟨id, ⟨J, hJ, hJd, J.wY (ContinuousAffineMap.id ℝ E)⟩,
      fun _ => rfl⟩
  have hagree (x : E) (hxd : x ∈ d) (hxc : x ∈ c) :
      ((Homeomorph.refl d) ⟨x, hxd⟩ : E) = (ec ⟨x, hxc⟩ : E) := by
    have hxw : x ∈ w := hinter ▸ And.intro hxd hxc
    exact (congrArg Subtype.val (nkq ⟨x, hxw⟩)).symm
  obtain ⟨H₀, hH₀, fxR, g0i⟩ := Homeomorph.a8h
    (Homeomorph.refl d) ec hid hec (fun _ => Iff.rfl) hagree
  let H : s ≃ₜ s := (Homeomorph.setCongr hunion.symm).trans
    (H₀.trans (Homeomorph.setCongr hunion))
  have hH : H.f8 := by
    obtain ⟨f, hf, hHf⟩ := hH₀
    rw [hunion] at hf
    exact ⟨f, hf, fun x => hHf ⟨x, hunion.symm ▸ x.property⟩⟩
  have i4q (x : s) (hx : (x : E) ∈ d) : H x = x :=
    Subtype.ext (fxR ⟨x, hx⟩)
  have fzg (x : q) : H ⟨x, hs.1 x.property⟩ =
      ⟨g x, hs.1 (g x).property⟩ := by
    apply Subtype.ext
    rcases hq.symm.subset x.property with hxu | hxv
    · exact (congrArg Subtype.val
        (i4q ⟨x, hs.1 x.property⟩ (hd.1 (Or.inl hxu)))).trans
          (congrArg Subtype.val (hfix x hxu)).symm
    · exact (g0i ⟨x, hc.1 (Or.inr hxv)⟩).trans
        (congrArg Subtype.val (nkr ⟨x, hxv⟩))
  exact ⟨H, hH, i4q, fzg,
    H.aH0 g hs.1 hs.1 fzg⟩
end Set
end
section
open Set Geometry
namespace Set
variable {X Y : Type*}
  [Qa X] [Qc ℝ X] [FiniteDimensional ℝ X]
  [Qa Y] [Qc ℝ Y] [FiniteDimensional ℝ Y]
theorem c8.rIY
    {s q d u w : Set X} {t r D U W : Set Y} {a b : X} {A B : Y}
    (hs : c8 (ℝ × ℝ) s q)
    (ht : c8 (ℝ × ℝ) t r)
    (hd : c8 (ℝ × ℝ) d (u ∪ w)) (hds : d ⊆ s)
    (hD : c8 (ℝ × ℝ) D (U ∪ W)) (hDt : D ⊆ t)
    (hu : c8 ℝ u {a, b}) (huq : u ⊆ q)
    (hw : c8 ℝ w {a, b}) (hab : a ≠ b)
    (kZ : w \ {a, b} ⊆ s \ q)
    (hU : c8 ℝ U {A, B}) (hUr : U ⊆ r)
    (hW : c8 ℝ W {A, B}) (hAB : A ≠ B)
    (bwM : W \ {A, B} ⊆ t \ r)
    (e : d ≃ₜ D) (he : e.f8)
    (dvy : ∀ x : d, (x : X) ∈ u ↔ (e x : Y) ∈ U)
    (c56 : ∀ x : d, (x : X) ∈ w ↔ (e x : Y) ∈ W) :
    ∃ H : s ≃ₜ t, H.f8 ∧
      (∀ x : d, H ⟨x, hds x.property⟩ = ⟨e x, hDt (e x).property⟩) ∧
      (∀ x : s, (x : X) ∈ d ↔ (H x : Y) ∈ D) ∧
      (∀ x : s, (x : X) ∈ s \ (d \ w) ↔ (H x : Y) ∈ t \ (D \ W)) ∧
      ∀ x : s, (x : X) ∈ q ↔ (H x : Y) ∈ r := by
  obtain ⟨v, hv, hq, huv, hc, hunion, hinter, o9, geA⟩ :=
    hs.dua hd hds hu huq hw hab kZ
  obtain ⟨V, hV, hr, hUV, hC, hUnion, aDG, hOuter, daO⟩ :=
    ht.dua hD hDt hU hUr hW hAB bwM
  let c := s \ (d \ w)
  let C := t \ (D \ W)
  have hvq : v ⊆ q := subset_union_right.trans hq.subset
  have hVr : V ⊆ r := subset_union_right.trans hr.subset
  have kS (z : Set X) (hz : {a, b} ⊆ z) (hzq : z ⊆ q) :
      z ∩ w = {a, b} := by
    apply Subset.antisymm
    · intro x hx
      by_contra hxp
      exact (kZ ⟨hx.2, hxp⟩).2 (hzq hx.1)
    · intro x hx
      exact ⟨hz hx, hw.1 hx⟩
  have cJ4 (Z : Set Y) (hZ : {A, B} ⊆ Z) (hZr : Z ⊆ r) :
      Z ∩ W = {A, B} := by
    apply Subset.antisymm
    · intro x hx
      by_contra hxp
      exact (bwM ⟨hx.2, hxp⟩).2 (hZr hx.1)
    · intro x hx
      exact ⟨hZ hx, hW.1 hx⟩
  have huw := kS u hu.1 huq
  have hvw := kS v hv.1 hvq
  have hUW := cJ4 U hU.1 hUr
  have hVW := cJ4 V hV.1 hVr
  have hwd : w ⊆ d := subset_union_right.trans hd.1
  have hWD : W ⊆ D := subset_union_right.trans hD.1
  let ew := e.aqz hwd hWD c56
  have e47 := hw
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKw, _⟩, _⟩, _⟩ := e47
  have hew : ew.f8 := he.aqz hwd hWD c56 K hK hKw
  have rP (x : w) : (x : X) ∈ ({a, b} : Set X) ↔
      (ew x : Y) ∈ ({A, B} : Set Y) := by
    have hx : (x : X) ∈ ({a, b} : Set X) ↔ (x : X) ∈ u := by
      rw [← huw]
      simp only [mem_inter_iff, x.property, and_true]
    have hy : (ew x : Y) ∈ U ↔ (ew x : Y) ∈ ({A, B} : Set Y) := by
      rw [← hUW]
      simp only [mem_inter_iff, (ew x).property, and_true]
    exact hx.trans ((dvy ⟨x, hwd x.property⟩).trans hy)
  have hcvw : c8 (ℝ × ℝ) c (v ∪ w) := by
    simpa only [union_comm] using hc
  have hCVW : c8 (ℝ × ℝ) C (V ∪ W) := by
    simpa only [union_comm] using hC
  obtain ⟨ec, hec, nkq, nkr, afBP⟩ :=
    hcvw.c42 hCVW hv hV hvw hVW ew hew rP
  have adq (x : d) : (x : X) ∈ c ↔ (e x : Y) ∈ C := by
    have hx : (x : X) ∈ c ↔ (x : X) ∈ w := by
      rw [← hinter]
      simp only [c, mem_inter_iff, x.property, true_and]
    have hy : (e x : Y) ∈ W ↔ (e x : Y) ∈ C := by
      rw [← aDG]
      simp only [C, mem_inter_iff, (e x).property, true_and]
    exact hx.trans ((c56 x).trans hy)
  have hagree (x : X) (hxd : x ∈ d) (hxc : x ∈ c) :
      (e ⟨x, hxd⟩ : Y) = (ec ⟨x, hxc⟩ : Y) := by
    have hxw : x ∈ w := hinter ▸ And.intro hxd hxc
    exact (congrArg (fun y : C => (y : Y)) (nkq ⟨x, hxw⟩)).symm
  obtain ⟨H₀, hH₀, fxR, g0i⟩ :=
    Homeomorph.a8h e ec he hec adq hagree
  let H : s ≃ₜ t := (Homeomorph.setCongr hunion.symm).trans
    (H₀.trans (Homeomorph.setCongr hUnion))
  have hH : H.f8 := by
    obtain ⟨f, hf, hHf⟩ := hH₀
    rw [hunion] at hf
    exact ⟨f, hf, fun x => hHf ⟨x, hunion.symm ▸ x.property⟩⟩
  have aas (x : d) : H ⟨x, hds x.property⟩ = ⟨e x, hDt (e x).property⟩ :=
    Subtype.ext (fxR x)
  have hcs : c ⊆ s := subset_union_right.trans hunion.subset
  have hCt : C ⊆ t := subset_union_right.trans hUnion.subset
  have rIZ (x : c) : H ⟨x, hcs x.property⟩ =
      ⟨ec x, hCt (ec x).property⟩ := Subtype.ext (g0i x)
  refine ⟨H, hH, aas, H.aH0 e hds hDt aas,
    H.aH0 ec hcs hCt rIZ, ?_⟩
  intro x
  rcases hunion.symm.subset x.property with hxd | hxc
  · have hx : (x : X) ∈ q ↔ (x : X) ∈ u := by
      rw [← o9]
      simp only [mem_inter_iff, hxd, true_and]
    have hy : (e ⟨x, hxd⟩ : Y) ∈ U ↔ (e ⟨x, hxd⟩ : Y) ∈ r := by
      rw [← hOuter]
      simp only [mem_inter_iff, (e ⟨x, hxd⟩).property, true_and]
    rw [congrArg (fun y : t => (y : Y)) (aas ⟨x, hxd⟩)]
    exact hx.trans ((dvy ⟨x, hxd⟩).trans hy)
  · have hx : (x : X) ∈ q ↔ (x : X) ∈ v := by
      rw [← geA]
      simp only [mem_inter_iff, hxc, true_and]
    have hy : (ec ⟨x, hxc⟩ : Y) ∈ V ↔ (ec ⟨x, hxc⟩ : Y) ∈ r := by
      rw [← daO]
      exact and_iff_right (ec ⟨x, hxc⟩).property
    rw [congrArg (fun y : t => (y : Y)) (rIZ ⟨x, hxc⟩)]
    exact hx.trans ((nkr ⟨x, hxc⟩).trans hy)
end Set
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem acLN
    {S s s' T T' : Set E} {A : E → ℝ} (hA : Qf A)
    (hs : IsClosed s) (hs' : IsClosed s') (hunion : s ∪ s' = S)
    (j8 : s ∩ s' ⊆ {x | A x = 0}) {t u : ℝ}
    (acNU : ∀ c ∈ Ioo (0 : ℝ) t,
      asa (S ∩ {x | A x = c}))
    (eEj : ∀ c ∈ Ioo (-u) (0 : ℝ),
      asa (S ∩ {x | A x = c}))
    (acNV : ∀ c ∈ Ioo (0 : ℝ) t,
      aP9 (T ∩ {x | A x = c}) 0)
    (acNW : ∀ c ∈ Ioo (-u) (0 : ℝ),
      aP9 (T' ∩ {x | A x = c}) 0)
    (nka : ∀ c : ℝ, c < 0 ∨ t ≤ c →
      ∃ F : (s ∩ {x | A x = c} : Set E) ≃ₜ (T ∩ {x | A x = c} : Set E),
        F.f8)
    (nkb : ∀ c : ℝ, 0 < c ∨ c ≤ -u →
      ∃ F : (s' ∩ {x | A x = c} : Set E) ≃ₜ (T' ∩ {x | A x = c} : Set E),
        F.f8) :
    ∀ c : ℝ, c ≠ 0 →
      (aP9 (T ∩ {x | A x = c}) 0 ∧
        aP9 (T' ∩ {x | A x = c}) 0) ∨
      ((∃ F : (s ∩ {x | A x = c} : Set E) ≃ₜ (T ∩ {x | A x = c} : Set E),
          F.f8) ∧
        (∃ F : (s' ∩ {x | A x = c} : Set E) ≃ₜ (T' ∩ {x | A x = c} : Set E),
          F.f8)) := by
  intro c hc
  by_cases hpos : 0 < c
  · by_cases hct : c < t
    · refine Or.inl ⟨acNV c ⟨hpos, hct⟩, ?_⟩
      obtain ⟨F, hF⟩ := nkb c (Or.inl hpos)
      have hreg := ((acNU c ⟨hpos, hct⟩).nj2
        hs hs' hA hunion j8 hc).2
      exact (hreg.mK6 F hF).dIe
    · exact Or.inr ⟨nka c (Or.inr (not_lt.mp hct)),
        nkb c (Or.inl hpos)⟩
  · have hneg : c < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc
    by_cases hcu : -u < c
    · refine Or.inl ⟨?_, acNW c ⟨hcu, hneg⟩⟩
      obtain ⟨F, hF⟩ := nka c (Or.inl hneg)
      have hreg := ((eEj c ⟨hcu, hneg⟩).nj2
        hs hs' hA hunion j8 hc).1
      exact (hreg.mK6 F hF).dIe
    · exact Or.inr ⟨nka c (Or.inl hneg),
        nkb c (Or.inr (not_lt.mp hcu))⟩
end Set
end
section
open Set Geometry
namespace aJT
theorem rFR {a b : ℝ} (hab : a < b) (r : ℝ) :
    aZl a b a b r = r := by
  unfold aZl
  rw [div_self (sub_ne_zero.mpr hab.ne'), one_mul]
  ring
theorem niM {a b c d : ℝ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d) :
    ∃ H : shell a b ≃ₜ shell c d, H.f8 ∧
      (∀ x : shell a b,
        ‖(H x : ℝ × ℝ)‖ = aZl a b c d ‖(x : ℝ × ℝ)‖ ∧
        (‖(x : ℝ × ℝ)‖ = a → (H x : ℝ × ℝ) = (c / a) • (x : ℝ × ℝ)) ∧
        (‖(x : ℝ × ℝ)‖ = b → (H x : ℝ × ℝ) = (d / b) • (x : ℝ × ℝ))) ∧
      (a = c → b = d → ∀ x : shell a b, (H x : ℝ × ℝ) = x) := by
  by_cases aap : a = c ∧ b = d
  · obtain ⟨hac, hbd⟩ := aap
    subst c
    subst d
    obtain ⟨e, ⟨_, ⟨K, hK, hKS, _⟩, _⟩, _⟩ := iQh ha hab ha hab
    have href : (Homeomorph.refl (shell a b)).f8 :=
      ⟨id, ⟨K, hK, hKS, K.wY (ContinuousAffineMap.id ℝ (ℝ × ℝ))⟩,
        fun _ => rfl⟩
    refine ⟨Homeomorph.refl _, href, ?_, fun _ _ _ => rfl⟩
    intro x
    change ‖(x : ℝ × ℝ)‖ = aZl a b a b ‖(x : ℝ × ℝ)‖ ∧ _
    rw [rFR hab]
    exact ⟨rfl, fun _ => by simp [div_self ha.ne'],
      fun _ => by simp [div_self (ha.trans hab).ne']⟩
  · obtain ⟨H, hH, z4⟩ := iQh ha hab hc hcd
    exact ⟨H, hH, z4, fun h₁ h₂ => False.elim (aap ⟨h₁, h₂⟩)⟩
end aJT
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qe E]
theorem acJH
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    {p : E} (hp : p ∈ K.vertices) (hconn : IsConnected (K.link p).space)
    (A : E →ᵃ[ℝ] ℝ)
    (hpres : aP9 (K.space ∩ {x | A x = A p}) 0)
    (ajv : p ∈ closure ((K.space ∩ {x | A x = A p}) \ {p}) →
      p ∈ closure (K.space ∩ {x | A x < A p}) ∧
        p ∈ closure (K.space ∩ {x | A p < A x})) :
    IsPreconnected ((K.link p).space ∩ {x | A x < A p}) ∧
      IsPreconnected ((K.link p).space ∩ {x | A p < A x}) ∧
      ∀ x ∈ (K.link p).space, A x = A p →
        x ∈ closure ((K.link p).space ∩ {y | A y < A p}) ∧
          x ∈ closure ((K.link p).space ∩ {y | A p < A y}) := by
  classical
  let e : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-p)
  have hep : e p = 0 := by change -p + p = 0; exact neg_add_cancel p
  have ju (x : E) : A.linear (e x) = A x - A p := by
    change A.linear (-p + x) = A x - A p
    simpa only [vsub_eq_sub, sub_eq_add_neg, add_comm] using A.linearMap_vsub x p
  let hf := K.wY e.toContinuousAffineMap
  let J := hf.afc e.injective.injOn
  have hJ : J.faces.Finite := hf.apx e.injective.injOn hK
  have a1w : J.space = e '' K.space := hf.akX e.injective.injOn
  have hpJ : (0 : E) ∈ J.vertices := by
    rw [hf.aTS e.injective.injOn]
    exact ⟨p, hp, hep⟩
  have dgF : ∀ s ∈ J.faces, ∃ t ∈ J.faces, t.card = 3 ∧ s ⊆ t := by
    have h := hf.koK e.injective.injOn (fun s hs => by
      obtain ⟨t, ht, htc, hst⟩ := hpure s hs
      exact ⟨t, ht, hst, htc⟩)
    intro s hs
    obtain ⟨t, ht, hst, htc⟩ := h s hs
    exact ⟨t, ht, htc, hst⟩
  have iZ1 : ∀ s ∈ J.faces, s.card = 2 →
      {t : Finset E | t ∈ J.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2 :=
    hf.ni5 e.injective.injOn k9
  have a2e : (J.link 0).space = e '' (K.link p).space := by
    have h := hf.blI e.injective.injOn hp
    change (J.link (e p)).space = e '' (K.link p).space at h
    simpa only [hep] using h
  have iXx : IsConnected (J.link 0).space := by
    rw [a2e]
    exact hconn.image e e.continuous.continuousOn
  have acJI := (J.link 0).bns
    (bGT hJ 0) iXx
  have himage (s : Set E) (V : Set ℝ) :
      e '' (s ∩ (fun x => A x - A p) ⁻¹' V) = (e '' s) ∩ A.linear ⁻¹' V := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx.1, rfl⟩, by simpa only [mem_preimage, ju] using hx.2⟩
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, by simpa only [mem_preimage, ju] using hy⟩, rfl⟩
  have eZr : e '' (K.space ∩ {x | A x = A p}) =
      J.space ∩ {x | A.linear x = 0} := by
    have h := himage K.space {0}
    rw [← a1w] at h
    change e '' (K.space ∩ {x | A x - A p = 0}) = J.space ∩ {x | A.linear x = 0} at h
    simpa only [sub_eq_zero] using h
  have bHC : e '' ((K.space ∩ {x | A x = A p}) \ {p}) =
      (J.space ∩ {x | A.linear x = 0}) \ {0} := by
    rw [image_sdiff e.injective, eZr, image_singleton, hep]
  have acJJ : aP9 (J.space ∩ {x | A.linear x = 0}) 0 := by
    rw [← eZr]
    exact hpres.affine_image e.toContinuousAffineMap.toAffineMap e.injective
  have acJK : (0 : E) ∈ closure ((J.space ∩ {x | A.linear x = 0}) \ {0}) →
      (0 : E) ∈ closure (J.space ∩ {x | A.linear x < 0}) ∧
        (0 : E) ∈ closure (J.space ∩ {x | 0 < A.linear x}) := by
    intro ni6
    have ni7 : e p ∈ e '' closure ((K.space ∩ {x | A x = A p}) \ {p}) := by
      change e p ∈ e.toHomeomorph '' closure ((K.space ∩ {x | A x = A p}) \ {p})
      rw [e.toHomeomorph.image_closure]
      change e p ∈ closure (e '' ((K.space ∩ {x | A x = A p}) \ {p}))
      rw [bHC, hep]
      exact ni6
    obtain ⟨x, hx, hxp⟩ := ni7
    obtain ⟨hneg, hpos⟩ := ajv (e.injective hxp ▸ hx)
    constructor
    · change (0 : E) ∈ closure (J.space ∩ A.linear ⁻¹' Iio 0)
      rw [a1w, ← himage K.space (Iio 0)]
      apply image_closure_subset_closure_image e.continuous
      refine ⟨p, ?_, hep⟩
      change p ∈ closure (K.space ∩ {x | A x - A p < 0})
      simpa only [sub_neg] using hneg
    · change (0 : E) ∈ closure (J.space ∩ A.linear ⁻¹' Ioi 0)
      rw [a1w, ← himage K.space (Ioi 0)]
      apply image_closure_subset_closure_image e.continuous
      refine ⟨p, ?_, hep⟩
      change p ∈ closure (K.space ∩ {x | 0 < A x - A p})
      simpa only [sub_pos] using hpos
  obtain ⟨hn, hpos, hz⟩ := J.acJL hJ dgF iZ1 hpJ acJI
    A.linear acJJ acJK
  have rGs : e '' ((K.link p).space ∩ {x | A x < A p}) =
      (J.link 0).space ∩ {x | A.linear x < 0} := by
    have h := himage (K.link p).space (Iio 0)
    rw [← a2e] at h
    change e '' ((K.link p).space ∩ {x | A x - A p < 0}) =
      (J.link 0).space ∩ {x | A.linear x < 0} at h
    simpa only [sub_neg] using h
  have aSN : e '' ((K.link p).space ∩ {x | A p < A x}) =
      (J.link 0).space ∩ {x | 0 < A.linear x} := by
    have h := himage (K.link p).space (Ioi 0)
    rw [← a2e] at h
    change e '' ((K.link p).space ∩ {x | 0 < A x - A p}) =
      (J.link 0).space ∩ {x | 0 < A.linear x} at h
    simpa only [sub_pos] using h
  have wL (T : Set E) : e.symm '' (e '' T) = T := by
    rw [image_image]
    exact (image_congr (fun x _ => e.symm_apply_apply x)).trans (image_id T)
  have rGt := hn.image e.symm e.symm.continuous.continuousOn
  have kfq := hpos.image e.symm e.symm.continuous.continuousOn
  rw [← rGs, wL] at rGt
  rw [← aSN, wL] at kfq
  refine ⟨rGt, kfq, ?_⟩
  intro x hx hxA
  have hex : e x ∈ (J.link 0).space := a2e.symm.subset ⟨x, hx, rfl⟩
  have ga2 : A.linear (e x) = 0 := by rw [ju, hxA, sub_self]
  obtain ⟨hxneg, hxpos⟩ := hz (e x) hex ga2
  constructor
  · have h : x ∈ closure (e.symm '' ((J.link 0).space ∩ {y | A.linear y < 0})) :=
      image_closure_subset_closure_image e.symm.continuous
        ⟨e x, hxneg, e.symm_apply_apply x⟩
    rwa [← rGs, wL] at h
  · have h : x ∈ closure (e.symm '' ((J.link 0).space ∩ {y | 0 < A.linear y})) :=
      image_closure_subset_closure_image e.symm.continuous
        ⟨e x, hxpos, e.symm_apply_apply x⟩
    rwa [← aSN, wL] at h
end Geometry.SimplicialComplex
end
section
open Set alF
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem acLd
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    {s : Finset E} (hs : s ∈ K.faces) (hcard : s.card = 3)
    {a p : E} (ha : a ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (f : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E) (hfzero : f 0 = a)
    {r : ℝ} (hr : 0 < r)
    (awY : ∀ x ∈ box r, f x ∈ K.space ↔ x.2 = 0)
    (e : E ≃L[ℝ] ((ℝ × ℝ) × ℝ))
    (hlast : ∀ x : (ℝ × ℝ) × ℝ, (e (f x)).2 = x.2)
    (ψ : (ℝ × ℝ) → E) (hψ : Qf ψ) (aV4 : ψ 0 = p)
    (acQB : ∀ x : ℝ × ℝ, (e (ψ x)).2 = x.2)
    (A : E →ₗ[ℝ] ℝ) (hA : A ≠ 0) (hdim : Module.finrank ℝ E = 3)
    (ju : ∀ x, A (f x) = x.1.1) (dJW : ∀ x, A (ψ x) = x.1)
    {d : Set E} (hd : c8 (ℝ × ℝ) d (K.space ∩ {x | A x = 0}))
    (aiW : d ⊆ {x | A x = 0})
    (as2 : ∀ x ∈ box r, x.1.1 = 0 → (f x ∈ d ↔ 0 ≤ x.2)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧
      ∀ z : ℝ, |z| ≤ δ → (ψ (0, z) ∈ d ↔ 0 ≤ z) := by
  let u : ℝ → E := fun z => f ((0, 0), z)
  let v : ℝ → E := fun z => ψ (0, z)
  have hu : Qf u := f.continuous.comp (continuous_const.prodMk continuous_id)
  have hv : Qf v := hψ.comp (continuous_const.prodMk continuous_id)
  have hu0 : u 0 = a := hfzero
  have hv0 : v 0 = p := aV4
  let C : E →ₗ[ℝ] ℝ := (LinearMap.snd ℝ (ℝ × ℝ) ℝ).comp e.toLinearMap
  have adH : ∀ x : E, x ∈ affineSpan ℝ (s : Set E) ↔ C x = 0 :=
    K.rG6
      hK hbound hs hcard ha f hfzero hr awY e hlast
  obtain ⟨ε, hε, aeF⟩ :=
    K.acQC hK hbound hs hcard u v hu hv
      (hu0.symm ▸ ha) (hv0.symm ▸ hp) C adH
      (fun z => hlast ((0, 0), z)) (fun z => acQB (0, z))
      hd A.toAffineMap hA hdim aiW inter_subset_left
      (fun z => ju ((0, 0), z)) (fun z => dJW (0, z))
  let δ := min ε r / 2
  have hmin : 0 < min ε r := lt_min hε hr
  have hδ : 0 < δ := half_pos hmin
  have hδε : δ < ε := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hδr : δ ≤ r := (half_lt_self hmin).le.trans (min_le_right _ _)
  refine ⟨δ, hδ, hδr, ?_⟩
  intro z hz
  by_cases hz0 : z = 0
  · subst z
    have hpK : p ∈ K.space := K.convexHull_subset_space hs (intrinsicInterior_subset hp)
    have hpA : A p = 0 := by
      have h := dJW (0 : ℝ × ℝ)
      change A (ψ 0) = 0 at h
      rwa [aV4] at h
    have hpd : ψ (0, (0 : ℝ)) ∈ d := by
      change ψ 0 ∈ d
      rw [aV4]
      exact hd.1 ⟨hpK, hpA⟩
    exact ⟨fun _ => le_rfl, fun _ => hpd⟩
  · have gvR : ((0, 0), z) ∈ box r := by
      exact ⟨⟨⟨neg_nonpos.mpr hr.le, hr.le⟩, neg_nonpos.mpr hr.le, hr.le⟩,
        abs_le.mp (hz.trans hδr)⟩
    exact (aeF z (hz.trans_lt hδε) hz0).symm.trans
      (as2 ((0, 0), z) gvR rfl)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem acJy
    {S s s' b d : Set E} {A : E → ℝ} (hA : Qf A)
    (hs : IsClosed s) (hs' : IsClosed s')
    (hunion : s ∪ s' = S) (hinter : s ∩ s' ⊆ {x | A x = 0})
    (hb : Qg b) {t : ℝ} (ht : 0 < t) (H : E → E) (p : E)
    (l7 : ∀ c ∈ Ioo (0 : ℝ) t,
      asa (S ∩ {x | A x = c}))
    (ai4 : (H '' d) ∩ {x | A x = t * (2 / 3)} = {H p})
    (hempty : ∀ c : ℝ, c < t * (2 / 3) ∨ t < c → (H '' d) ∩ {x | A x = c} = ∅)
    (a5d : ∀ a : ℝ, a ∈ Ioc (2 / 3) 1 →
      c8 (ℝ × ℝ) ((H '' d) ∩ {x | A x ≤ t * a})
        ((H '' d) ∩ {x | A x = t * a}))
    (nW : ∀ c ∈ Ioo (0 : ℝ) t,
      ∃ (Z : Set E) (f : E → E) (X Y : Set E),
        fF f Z ∧ InjOn f Z ∧ b ⊆ Z ∧
        s ∩ {x | A x = c} = (f '' b) ∪ X ∧ Disjoint (f '' b) X ∧
        (H '' (s ∪ d)) ∩ {x | A x = c} = ((H '' d) ∩ {x | A x = c}) ∪ Y ∧
        Disjoint ((H '' d) ∩ {x | A x = c}) Y ∧ ∃ F : X ≃ₜ Y, F.f8) :
    ∀ c ∈ Ioo (0 : ℝ) t,
      aP9 ((H '' (s ∪ d)) ∩ {x | A x = c}) 0 ∧
        (c ≠ t * (2 / 3) →
          asa ((H '' (s ∪ d)) ∩ {x | A x = c})) := by
  intro c hc
  have j8 := ((l7 c hc).nj2 hs hs' hA hunion hinter hc.1.ne').1
  obtain ⟨Z, f, X, Y, hf, _, hbZ, hsource, hsep, htarget, e5R, F, hF⟩ := nW c hc
  have idV : IsClosed (f '' b) :=
    (hb.image_of_continuousOn (hf.continuousOn.mono hbZ)).isClosed
  rw [hsource] at j8
  have hY := j8.acMn idV hsep F hF
  rw [htarget]
  rcases lt_trichotomy c (t * (2 / 3)) with hbelow | heq | habove
  · have l7 := hY.rH3 (Or.inl (hempty c (Or.inl hbelow))) e5R
    exact ⟨l7.dIe, fun _ => l7⟩
  · refine ⟨?_, fun hne => (hne heq).elim⟩
    obtain ⟨m, n, P, hP, hcover, hpair⟩ := hY
    apply acM1 n P hP hpair hcover
      (Or.inl ?_) e5R
    rw [heq, ai4]
    exact subsingleton_singleton
  · have hratio : c / t ∈ Ioc (2 / 3) 1 := by
      constructor
      · apply (lt_div_iff₀ ht).mpr
        nlinarith
      · exact (div_le_one ht).mpr hc.2.le
    have htc : t * (c / t) = c := by field_simp [ht.ne']
    have hball : c8 (ℝ × ℝ) ((H '' d) ∩ {x | A x ≤ c})
        ((H '' d) ∩ {x | A x = c}) := by
      simpa only [htc] using a5d (c / t) hratio
    have l7 := hY.rH3 (Or.inr ⟨_, hball⟩) e5R
    exact ⟨l7.dIe, fun _ => l7⟩
end Set
end
section
open Set Geometry alF
namespace Polygon
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}
theorem abHP
    (P : Polygon E (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) (t : Fin (n + 3) → ℝ)
    (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1)
    (S : Set E) (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0)
    (hdim : Module.finrank ℝ E = 3) (c : ℝ)
    (adi : P.boundary ℝ = S ∩ {x | A x = c})
    {d : Set E} (hd : c8 (ℝ × ℝ) d (P.boundary ℝ))
    (aiW : d ⊆ {x | A x = c})
    (W : Fin (n + 3) → Set E) {R : ℝ} (hR : 0 < R)
    (f : Fin (n + 3) → ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E)
    (hf : ∀ i, f i 0 = P.atc t i ∧ f i '' box R ⊆ W i ∧
      (∀ x, A (f i x) = c + x.1.1) ∧
      ∀ x ∈ box R, f i x ∈ S ↔ x.2 = 0)
    (hdisj : Pairwise fun i j => Disjoint (f i '' box R) (f j '' box R))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (g : Fin (n + 3) → ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E),
      r ∈ Ioo 0 ε ∧ r ≤ R ∧
      (∀ i,
        g i 0 = P.atc t i ∧
        (∀ a, g i '' box a = f i '' box a) ∧
        g i '' box r ⊆ W i ∧
        P.atc t i ∈ interior (g i '' box r) ∧
        (∀ x, A (g i x) = c + x.1.1) ∧
        (∀ x ∈ box r, g i x ∈ S ↔ x.2 = 0) ∧
        (∀ x ∈ box r,
          (g i x ∈ P.aT2 t i ↔ x.1.1 = 0 ∧ x.2 = 0 ∧ 0 ≤ x.1.2) ∧
          (g i x ∈ P.aT2 t ((finRotate (n + 3)).symm i) ↔
            x.1.1 = 0 ∧ x.2 = 0 ∧ x.1.2 ≤ 0)) ∧
        ∀ x ∈ box r, x.1.1 = 0 → (g i x ∈ d ↔ 0 ≤ x.2)) ∧
      Pairwise fun i j => Disjoint (g i '' box r) (g j '' box r) := by
  classical
  obtain ⟨r, k, hr, hrR, hk, acRz⟩ :=
    P.acRA hP hinj t ht S A c adi W hR f hf hdisj hε
  have hd' : c8 (ℝ × ℝ) d (S ∩ {x | A x = c}) := adi ▸ hd
  have hlocal (i : Fin (n + 3)) :
      ∃ g : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E,
        (g = k i ∨ g = cjC.toContinuousAffineEquiv.trans (k i)) ∧
        g 0 = k i 0 ∧ (∀ a, g '' box a = k i '' box a) ∧
        (∀ x, A (g x) = c + x.1.1) ∧
        (∀ x ∈ box r, g x ∈ S ↔ x.2 = 0) ∧
        ∀ x ∈ box r, x.1.1 = 0 → (g x ∈ d ↔ 0 ≤ x.2) := by
    obtain ⟨_, _, _, _, _, ju, awY, _⟩ := hk i
    exact (k i).acPH hr.1 A hA hdim
      ju awY hd' aiW
  choose g m8N aLD ax9 b7m acRB acRC using hlocal
  refine ⟨r, g, hr, hrR, ?_, ?_⟩
  · intro i
    obtain ⟨_, bIa, aMM, hkW, ne6, _, _, rJJ⟩ := hk i
    refine ⟨(aLD i).trans bIa, fun a => (ax9 i a).trans (aMM a),
      ?_, ?_, b7m i, acRB i, ?_, acRC i⟩
    · rw [ax9 i r]
      exact hkW
    · rw [ax9 i r]
      exact ne6
    · intro x hx
      rcases m8N i with aap | bmt
      · rw [aap]
        exact rJJ x hx
      · rw [bmt]
        change
          (k i (cjC x) ∈ P.aT2 t i ↔
            x.1.1 = 0 ∧ x.2 = 0 ∧ 0 ≤ x.1.2) ∧
          (k i (cjC x) ∈ P.aT2 t ((finRotate (n + 3)).symm i) ↔
            x.1.1 = 0 ∧ x.2 = 0 ∧ x.1.2 ≤ 0)
        simpa only [ktZ, neg_eq_zero] using
          rJJ (cjC x) ((kt0 r x).mpr hx)
  · intro i j hij
    rw [ax9 i r, ax9 j r]
    exact acRz hij
end Polygon
end
section
open Set unitInterval
namespace Geometry.SimplicialComplex
theorem abBC
    {E X V ι κ : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qe E] [Qd X] [Nonempty X]
    [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V] [Finite κ]
    (e : ι → Qb X V)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    (K : SimplicialComplex ℝ E) (a b : κ → K.vertices)
    (hab : ∀ k, (a k : E) ≠ b k)
    (u6 : ∀ k, {(a k : E), (b k : E)} ∈ K.faces)
    (hinj : Function.Injective (fun k => ({(a k : E), (b k : E)} : Finset E)))
    (f : E → X) (p : K.vertices → C(I, X)) (H : κ → C(I × I, X))
    (j6 : ∀ k t, H k (t, 0) = p (a k) t ∧ H k (t, 1) = p (b k) t)
    (hstart : ∀ k (s : I), H k (0, s) = f (AffineMap.lineMap (a k : E) (b k : E) (s : ℝ)))
    (q : κ → ℝ → X) (hfinal : ∀ k s, H k (1, s) = q k s)
    (hq : ∀ k, e5 e (q k) (Icc 0 1)) :
    ∃ (T : SimplicialComplex ℝ E) (G : C(I × T.space, X)) (g : E → X),
      T.faces.Finite ∧ T ≤ K ∧
      T.space = ⋃ k, segment ℝ (a k : E) (b k : E) ∧
      (∀ k (t s : I) (hx : AffineMap.lineMap (a k : E) (b k : E) (s : ℝ) ∈ T.space),
        G (t, ⟨AffineMap.lineMap (a k : E) (b k : E) (s : ℝ), hx⟩) = H k (t, s)) ∧
      (∀ x : T.space, G (0, x) = f x) ∧
      (∀ x : T.space, G (1, x) = g x) ∧ e5 e g T.space := by
  classical
  choose J l D hJ hJK hJS hla hlb w8 hmap hinv hD hD0 hD1 hPL using
    fun k => K.acIr (hab k) (u6 k) (H k) (hq k) (hfinal k)
  have mD : ∀ i j, ∀ s ∈ (J i).faces, ∀ t ∈ (J j).faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ t) := by
    intro i j s hs t ht
    exact K.inter_subset_convexHull (hJK i hs) (hJK j ht)
  let T := c4y J mD
  have hT : T.faces.Finite := kc3 J mD hJ
  have hJT : ∀ k, J k ≤ T := kcO J mD
  have hTK : T ≤ K := by
    intro s hs
    obtain ⟨k, hk⟩ := mem_iUnion.mp hs
    exact hJK k hk
  have hTS : T.space = ⋃ k, (J k).space := eBK J mD
  have agu (k : κ) (t : I) (x : (J k).space) (v : K.vertices)
      (hxv : (x : E) = v) (hv : v = a k ∨ v = b k) : D k (t, x) = p v t := by
    rcases hv with rfl | rfl
    · exact (hD k t x 0 (by simpa using hxv)).trans (j6 k t).1
    · exact (hD k t x 1 (by simpa using hxv)).trans (j6 k t).2
  have hagree : ∀ i j (t : I) (x : E) (hi : x ∈ (J i).space) (hj : x ∈ (J j).space),
      D i (t, ⟨x, hi⟩) = D j (t, ⟨x, hj⟩) := by
    intro i j t x hi hj
    by_cases hij : i = j
    · subst j
      rfl
    have aqI : ({(a i : E), (b i : E)} : Finset E) ≠ {(a j : E), (b j : E)} :=
      fun h => hij (hinj h)
    have hx := K.rgG (u6 i) (u6 j) aqI
      (show x ∈ segment ℝ (a i : E) (b i : E) ∩ segment ℝ (a j : E) (b j : E) from
        ⟨(hJS i).subset hi, (hJS j).subset hj⟩)
    have hxK : x ∈ K.vertices := by
      rcases hx.1 with rfl | rfl
      · exact (a i).property
      · exact (b i).property
    let v : K.vertices := ⟨x, hxK⟩
    have hvi : v = a i ∨ v = b i := hx.1.imp Subtype.ext Subtype.ext
    have hvj : v = a j ∨ v = b j := hx.2.imp Subtype.ext Subtype.ext
    exact (agu i t ⟨x, hi⟩ v rfl hvi).trans (agu j t ⟨x, hj⟩ v rfl hvj).symm
  obtain ⟨G, g, hG, hG1, hg, abw⟩ :=
    T.rgu e hcover lV hT J hJT
      hTS.subset D hagree (fun k => q k ∘ l k) hPL hD1
  refine ⟨T, G, g, hT, hTK, ?_, ?_, ?_, hG1, abw⟩
  · simpa only [hJS] using hTS
  · intro k t s hx
    have hxs : AffineMap.lineMap (a k : E) (b k : E) (s : ℝ) ∈ (J k).space :=
      (hJS k).symm.subset (lineMap_mem_segment ℝ _ _ s.property)
    exact (hG k t ⟨_, hxs⟩).trans (hD k t ⟨_, hxs⟩ s rfl)
  · intro x
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hTS.subset x.property)
    exact (hG k 0 ⟨x, hk⟩).trans (hD0 k f (hstart k) ⟨x, hk⟩)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Polygon
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qe E] {n : ℕ}
theorem abHz
    {ι : Type*} [Finite ι] [Nonempty ι]
    (P : Polygon E n) (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    (hPK : P.boundary ℝ ⊆ K.space)
    (U : Fin n → Set E) (hU : ∀ i, IsOpen (U i)) (hPU : ∀ i, P i ∈ U i)
    (c : E ≃L[ℝ] (ι → ℝ)) :
    let e := fun i => ContinuousAffineEquiv.constVAdd ℝ E (-P i)
    let K0 := fun i =>
      (K.wY (e i).toContinuousAffineMap).afc (e i).injective.injOn
    ∃ (M : Fin n → SimplicialComplex ℝ E) (C : Fin n → Set E)
      (L : Fin n → (ι ⊕ ι) → E →ₗ[ℝ] ℝ) (J : Fin n → SimplicialComplex ℝ E),
      ∀ i, (K0 i).faces.Finite ∧ (K0 i).space = e i '' K.space ∧
      (∀ s ∈ (K0 i).faces, s.card ≤ 3) ∧
      (M i).faces.Finite ∧ (M i).space = (K0 i).space ∧ (0 : E) ∈ (M i).vertices ∧
      (∀ s ∈ (M i).faces, ∃ t ∈ (M i).faces, t.card = 3 ∧ s ⊆ t) ∧
      (∀ s ∈ (M i).faces, s.card = 2 →
        {t : Finset E | t ∈ (M i).faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2) ∧
      ((M i).link 0).lJ.pZ.Connected ∧
      IsCompact (C i) ∧ Convex ℝ (C i) ∧ (0 : E) ∈ interior (C i) ∧ C i ⊆ e i '' U i ∧
      Disjoint (C i) ((M i).link 0).space ∧
      (M i).space ∩ C i = ((M i).jZ 0).space ∩ C i ∧
      (∀ s ∈ (K0 i).faces, (convexHull ℝ (s : Set E) ∩ C i).Nonempty →
        (0 : E) ∈ convexHull ℝ (s : Set E)) ∧
      (∀ j, L i j ≠ 0) ∧ C i = {x | ∀ j, L i j x ≤ 1} ∧
      (J i).faces.Finite ∧ (J i).space = frontier (C i) ∧
      IsCompact ((e i).symm '' C i) ∧ Convex ℝ ((e i).symm '' C i) ∧
      P i ∈ interior ((e i).symm '' C i) ∧ (e i).symm '' C i ⊆ U i ∧
      ∀ s ∈ K.faces, (convexHull ℝ (s : Set E) ∩ ((e i).symm '' C i)).Nonempty →
        P i ∈ convexHull ℝ (s : Set E) := by
  have hbody (i : Fin n) := K.rlb
    hK hpure k9 abz (hPK (P.aWK i))
    (ContinuousAffineEquiv.constVAdd ℝ E (-P i))
    (by change -P i + P i = 0; exact neg_add_cancel (P i)) (hU i) (hPU i) c
  choose M C L J ad5 using hbody
  exact ⟨M, C, L, J, ad5⟩
end Polygon
end
section
open Set Geometry
namespace AffineMap
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem acUb (A : E →ᵃ[ℝ] ℝ)
    {s : Finset E} {q : E} (hAq : A q = 0) {β : ℝ} (hβ : 0 < β)
    {S : Set (E × ℝ)} {T : Set E} (H : S ≃ₜ T) (hH : H.f8)
    (apj : (q ∉ s ∧ T = convexHull ℝ (s : Set E) ∩ {x | A x ∈ Icc 0 β}) ∨
      ∃ u v : E, (s : Set E) = insert q {u, v} ∧ A u < 0 ∧ β < A v ∧
        q ≠ A.aHA u v ∧ S = aKz.cdE q (A.aHA u v) β ∧
        T = convexHull ℝ (insert q ({A.aHA u v,
          A.as1 (A.aHA u v) v β} : Set E)) ∧
        ∀ p : S, (H p : E) = (p : E × ℝ).1 +
          (p : E × ℝ).2 • A.bBC (A.aHA u v) v)
    (hsource : (q ∉ s ∧ S = (convexHull ℝ (s : Set E) ∩ {x | A x = 0}) ×ˢ Icc 0 β) ∨
      ∃ w : E, q ∈ s ∧ q ≠ w ∧ w ∈ convexHull ℝ ((s : Set E) \ {q}) ∧
        (convexHull ℝ (s : Set E) ∩ {x | A x = 0} = segment ℝ q w) ∧
        S = aKz.cdE q w β)
    (ju : ∀ p, A (H p) = (p : E × ℝ).2) :
    ∃ (R : Set E) (J : SimplicialComplex ℝ E), J.faces.Finite ∧ J.space = R ∧
      T ∪ R = convexHull ℝ (s : Set E) ∩ {x | A x ∈ Icc 0 β} ∧
      R ∩ {x | A x = 0} ⊆ {q} ∧
      (∀ e : Finset E, e.card = 2 → e ⊆ s → q ∉ e →
        ∀ x ∈ R ∩ convexHull ℝ (e : Set E), A x = β) ∧
      (q ∉ s → ∀ c ∈ Ioo 0 β, R ∩ {x | A x = c} = ∅) ∧
      (q ∈ s → ∀ c ∈ Ioc 0 β, R ∩ {x | A x = c} =
        homothety q (c / β) '' (convexHull ℝ (s : Set E) ∩ {x | A x = β})) ∧
      (q ∈ s → ∀ c ∈ Ioc 0 β, (T ∩ R) ∩ {x | A x = c} =
        homothety q (c / β) '' (convexHull ℝ ((s : Set E) \ {q}) ∩ {x | A x = β})) ∧
      ∀ a : E →ᴬ[ℝ] ℝ,
        (∀ x ∈ convexHull ℝ (s : Set E) ∩ {x | A x = 0}, a x ∈ Icc 0 β) →
        S = {p : E × ℝ | p.1 ∈ convexHull ℝ (s : Set E) ∩ {x | A x = 0} ∧
          p.2 ∈ Icc 0 (a p.1)} →
        ∀ p : S, (H p : E) ∈ R ↔ (p : E × ℝ).2 = a (p : E × ℝ).1 := by
  classical
  rcases apj with ⟨hqs, hT⟩ | ⟨u, v, hs, hu, hβv, hqw, hS, hT, oA⟩
  · have hS : S = (convexHull ℝ (s : Set E) ∩ {x | A x = 0}) ×ˢ Icc 0 β := by
      rcases hsource with ⟨_, hS⟩ | ⟨w, hq, _⟩
      · exact hS
      · exact (hqs hq).elim
    obtain ⟨f, ⟨L, hL, hLT, _⟩, _⟩ := hH.symm
    obtain ⟨J, hJ, hJs⟩ := L.co9 hL A β
    refine ⟨T ∩ {x | A x = β}, J, hJ, by simpa only [hLT] using hJs,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [union_eq_self_of_subset_right inter_subset_left, hT]
    · intro x hx
      exact (hβ.ne' (hx.1.2.symm.trans hx.2)).elim
    · intro e _ _ _ x hx
      exact hx.1.2
    · intro _ c hc
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hc.2.ne (hx.2.symm.trans hx.1.2)
    · intro hq
      exact (hqs hq).elim
    · intro hq
      exact (hqs hq).elim
    · intro a aHQ dG7 p
      have hp : (p : E × ℝ).1 ∈ convexHull ℝ (s : Set E) ∩ {x | A x = 0} :=
        (hS.subset p.property).1
      have htop : ((p : E × ℝ).1, β) ∈ S := hS.symm.subset ⟨hp, hβ.le, le_rfl⟩
      have ha : a (p : E × ℝ).1 = β :=
        le_antisymm (aHQ _ hp).2
          (show ((p : E × ℝ).1, β) ∈ {p : E × ℝ |
            p.1 ∈ convexHull ℝ (s : Set E) ∩ {x | A x = 0} ∧ p.2 ∈ Icc 0 (a p.1)}
            from dG7.subset htop).2.2
      change ((H p : E) ∈ T ∧ A (H p) = β) ↔ _
      rw [ju, ha]
      exact and_iff_right (H p).property
  · let w := A.aHA u v
    let R := convexHull ℝ (insert q ({A.as1 w v β, A.as1 q v β} : Set E))
    have hv : 0 < A v := hβ.trans hβv
    have hw : A w = 0 := A.e0W (hu.trans hv).ne
    have hwv : A v ≠ A w := by rw [hw]; exact hv.ne'
    have hqv : A v ≠ A q := by rw [hAq]; exact hv.ne'
    have rKp : A (A.as1 w v β) = β := A.fy9 hwv β
    have acUc : A (A.as1 q v β) = β := A.fy9 hqv β
    obtain ⟨G, hG, _, _⟩ := A.acUd hqw hAq hw hβ hβv
    obtain ⟨f, ⟨J, hJ, hJR, _⟩, _⟩ := hG.symm
    have hunion : T ∪ R = convexHull ℝ (s : Set E) ∩ {x | A x ∈ Icc 0 β} := by
      rw [hT, hs]
      exact (A.rHj hAq hu hβ hβv hqw).1
    have hzero : R ∩ {x | A x = 0} = {q} :=
      A.nlc hAq
        (by rwa [rKp]) (by rwa [acUc])
    refine ⟨R, J, hJ, hJR, hunion, hzero.subset, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he hes hqe x hx
      have hsfin : s = {q, u, v} := Finset.coe_injective (by simpa using hs)
      rw [hsfin] at hes
      rcases Finset.nkY he hes with heq | heq | heq
      · exact (hqe (by rw [heq]; simp)).elim
      · exact (hqe (by rw [heq]; simp)).elim
      · have hxuv : x ∈ R ∩ segment ℝ u v := by
          simpa only [heq, Finset.coe_pair, convexHull_pair] using hx
        have hxval : x = A.as1 w v β :=
          mem_singleton_iff.mp
            ((A.rGL hAq hu hβ hβv hqw).subset hxuv)
        rw [hxval, rKp]
    · intro hqs
      exact (hqs (by change q ∈ (s : Set E); rw [hs]; exact mem_insert _ _)).elim
    · intro _ c hc
      have acUe : R ∩ {x | A x = β} =
          convexHull ℝ (s : Set E) ∩ {x | A x = β} := by
        ext x
        constructor
        · intro hx
          exact ⟨((hunion.subset (Or.inr hx.1)).1), hx.2⟩
        · intro hx
          have fPK : x ∈ T ∪ R := hunion.symm.subset
            ⟨hx.1, by change A x ∈ Icc 0 β; rw [hx.2]; exact ⟨hβ.le, le_rfl⟩⟩
          refine ⟨?_, hx.2⟩
          rcases fPK with hxT | hxR
          · rw [hT, ← A.i4E q w v hw hβ] at hxT
            obtain ⟨p, hp, rfl⟩ := hxT
            have hp2 : p.2 = β :=
              (A.fy5 hAq hw hv.ne' p).symm.trans hx.2
            exact (A.rJ4 hqw hAq hw hβ hβv hp).mpr
              (le_antisymm hp.2.2 (by nlinarith [hp.1.2]))
          · exact hxR
      have acUf : R ∩ {x | A x = β} =
          segment ℝ (A.as1 w v β) (A.as1 q v β) := by
        simpa [hβ.ne'] using
          A.rJr hAq hw hβ hβv ⟨hβ.le, le_rfl⟩
      rw [← acUe, acUf]
      exact A.rJr hAq hw hβ hβv ⟨hc.1.le, hc.2⟩
    · intro _ c hc
      have huq : u ≠ q := fun h => hu.ne (h ▸ hAq)
      have hvq : v ≠ q := fun h => hv.ne' (h ▸ hAq)
      have hremove : (s : Set E) \ {q} = {u, v} := by
        rw [hs]
        ext x
        simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨hx, hxq⟩
          exact hx.resolve_left hxq
        · intro hx
          exact ⟨Or.inr hx, by rcases hx with rfl | rfl <;> assumption⟩
      rw [hT, hremove, convexHull_pair]
      exact A.acLO hAq hu hβ hβv hqw
        ⟨hc.1.le, hc.2⟩
    · intro a aHQ dG7 p
      have adi : convexHull ℝ (s : Set E) ∩ {x | A x = 0} = segment ℝ q w := by
        rw [hs]
        exact A.f6A hAq hu hv
      have rKq : q ∈ convexHull ℝ (s : Set E) ∩ {x | A x = 0} :=
        adi.symm.subset (left_mem_segment ℝ q w)
      have acUg : w ∈ convexHull ℝ (s : Set E) ∩ {x | A x = 0} :=
        adi.symm.subset (right_mem_segment ℝ q w)
      have e14 : (q, a q) ∈ S := dG7.symm.subset ⟨rKq, (aHQ q rKq).1, le_rfl⟩
      have haq : a q = 0 :=
        (aKz.rIw hqw hβ).mp (hS.subset e14)
      have exw : (w, β) ∈ S := by
        rw [hS]
        apply (aKz.e5T hβ).mpr
        exact ⟨1, ⟨zero_le_one, le_rfl⟩, (lineMap_apply_one q w).symm,
          hβ.le, by simp⟩
      have haw : a w = β := le_antisymm (aHQ w acUg).2
        (show (w, β) ∈ {p : E × ℝ |
          p.1 ∈ convexHull ℝ (s : Set E) ∩ {x | A x = 0} ∧ p.2 ∈ Icc 0 (a p.1)}
          from dG7.subset exw).2.2
      rw [oA]
      exact A.acTD hqw hAq hw hβ hβv a.toAffineMap haq haw
        (hS.subset p.property)
end AffineMap
end
section
open Set Geometry unitInterval
namespace OpenPartialHomeomorph
theorem abgt
    {M E D ι : Type*} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    (e : ι → OpenPartialHomeomorph M E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    (S : SimplicialComplex ℝ D) (hS : S.faces.Finite)
    {f : D → M} (hf : e5 e f S.space)
    {W R : Set M} (hW : IsOpen W) (hfW : MapsTo f S.space W)
    (hfR : MapsTo f S.space R) (hR : IsClosed R)
    {r : M → ℝ} (hr : Continuous r)
    (aYp : ∀ i, k7 (r ∘ (e i).symm) (e i).target)
    (j8 : ∀ x ∈ W, x ∈ R ↔ 0 ≤ r x)
    (hzero : ∀ x ∈ W, x ∈ frontier R ↔ r x = 0)
    (fq : ∀ x ∈ frontier R,
      ∃ (psi : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
        psi.contLinear v = 1 ∧ x ∈ B.source ∧ psi (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ psi (B y)) :
    ∃ (z : M → ℝ) (t : ℝ), t ∈ Ioo (1 / 3 : ℝ) (2 / 3 : ℝ) ∧
      Continuous z ∧ (∀ x ∈ f '' S.space, z x = 1) ∧
      let P : Set M := {x | t ≤ z x}
      let N : Set M := {x | x ∈ R ∧ t ≤ z x}
      IsCompact P ∧ IsCompact N ∧ f '' S.space ⊆ interior P ∧
        f '' S.space ⊆ N ∧ N ⊆ W ∧
        (∃ T : C(I × N, M), (∀ p, T p ∈ N) ∧
          (∀ x : N, T (0, x) = (x : M)) ∧
          (∀ x : N, T (1, x) ∈ f '' S.space) ∧
          (∀ (tau : I) (x : N), (x : M) ∈ f '' S.space → T (tau, x) = (x : M)) ∧
          ∀ (tau : I) (x : N), (x : M) ∈ frontier R → T (tau, x) ∈ frontier R) ∧
        (∀ x ∈ frontier N,
          ∃ (psi : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
            psi.contLinear v = 1 ∧ x ∈ B.source ∧ psi (B x) = 0 ∧
            (∀ i, (e i).symm.trans B ∈ jz E) ∧
            ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ psi (B y)) ∧
        ∀ x ∈ frontier R, z x = t →
          ∃ (psi eta : E →ᴬ[ℝ] ℝ) (u v : E) (B : OpenPartialHomeomorph M E),
            psi.contLinear u = 1 ∧ psi.contLinear v = 0 ∧ eta.contLinear v = 1 ∧
            x ∈ B.source ∧ psi (B x) = 0 ∧ eta (B x) = 0 ∧
            (∀ i, (e i).symm.trans B ∈ jz E) ∧
            (∀ y ∈ B.source, y ∈ N ↔ 0 ≤ psi (B y)) ∧
            (∀ y ∈ B.source,
              (y ∈ frontier R ∧ t ≤ z y) ↔ (psi (B y) = 0 ∧ 0 ≤ eta (B y))) ∧
            ∀ y ∈ B.source,
              (z y = t ∧ y ∈ R) ↔ (psi (B y) = 0 ∧ eta (B y) ≤ 0) := by
  classical
  let A : Set M := f '' S.space
  have hA : IsCompact A := (S.adC hS).image_of_continuousOn hf.continuousOn
  have hAW : A ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    exact hfW hx
  have hAR : A ⊆ R := by
    rintro _ ⟨x, hx, rfl⟩
    exact hfR hx
  obtain ⟨s, G, C, K, H, hC, hAC, hCW, hK, hG, anu, hGr, _, hHG, _⟩ :=
    mW4 e lV hcover hr aYp hA hW hAW
  let ell : ((s → ℝ × E) × ℝ) →ᵃ[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (s → ℝ × E) ℝ).toContinuousAffineMap.toAffineMap
  have gfz (x : M) : ell (G x) = r x := hGr x
  let n := hK.toFinset.sup Finset.card
  have hn (b : Finset ((s → ℝ × E) × ℝ)) (hb : b ∈ K.faces) : b.card ≤ n + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hb)).trans (Nat.le_succ n)
  obtain ⟨L, hL, hLK, _, nlF⟩ := K.i4S hK hn ell
  let H' : C ≃ₜ L.space := H.trans (Homeomorph.setCongr hLK.aaN.symm)
  have hHG' (x : C) : (H' x : (s → ℝ × E) × ℝ) = G x := hHG x
  have hGf : fF (G ∘ f) S.space :=
    hf.aQN S hS anu
  obtain ⟨J, hJ, hJs⟩ := hGf.a9z
  have hJA : J.space = G '' A := hJs.trans (image_image G f S.space).symm
  have eNF (x : M) (hx : x ∈ C) : x ∈ R ↔ 0 ≤ ell (G x) := by
    rw [gfz]
    exact j8 x (hCW hx)
  have cac (x : M) (hx : x ∈ C) : x ∈ frontier R ↔ ell (G x) = 0 := by
    rw [gfz]
    exact hzero x (hCW hx)
  obtain ⟨z, t, ht, hz, hzA, hP, hN, hAP, hAN, hNC, hT, cW, aij⟩ :=
    acWN e lV hcover hC hAC hAR
      L J hL hJ H' G hG anu hHG' hJA ell nlF hR eNF cac fq
  exact ⟨z, t, ht, hz, hzA, hP, hN, hAP, hAN,
    hNC.trans (interior_subset.trans hCW), hT, cW, aij⟩
end OpenPartialHomeomorph
end
section
open Set
namespace wZ
theorem nke {L s t : ℝ}
    (ht : 4 * |t| < L) (hs : s ∈ Icc 0 L) :
    coordinate L s t ∈ Icc t (L - t) := by
  rw [← fxE ht]
  exact mem_image_of_mem _ hs
theorem rId {L d : ℝ} (oT : 4 * d < L)
    {p q : ℝ × ℝ} (hp : p ∈ rectangle L d) (hq : q ∈ rectangle L d)
    (i j : Fin 4) (he : bNI L i (aZk L p) =
      bNI L j (aZk L q)) : p.2 = q.2 := by
  have htp : 4 * |p.2| < L :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hp.2) (by norm_num)) oT
  have htq : 4 * |q.2| < L :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hq.2) (by norm_num)) oT
  have hu := nke htp hp.1
  have hv := nke htq hq.1
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  fin_cases i <;> fin_cases j <;> dsimp [bNI, aZk] at h₁ h₂ <;>
    linarith [hu.1, hu.2, hv.1, hv.2, hp.2.1, hp.2.2, hq.2.1, hq.2.2]
theorem rIe {L s t : ℝ}
    (ht : 4 * |t| < L) (hs : s ∈ Icc 0 L) :
    coordinate L s t = t ↔ s = 0 := by
  have hL : 0 ≤ L := by linarith [abs_nonneg t]
  constructor
  · intro h
    apply (gcb ht).injOn hs ⟨le_rfl, hL⟩
    change coordinate L s t = coordinate L 0 t
    rw [(bHg ht).1]
    exact h
  · rintro rfl
    exact (bHg ht).1
theorem rIf {L s t : ℝ}
    (ht : 4 * |t| < L) (hs : s ∈ Icc 0 L) :
    coordinate L s t = L - t ↔ s = L := by
  have hL : 0 ≤ L := by linarith [abs_nonneg t]
  constructor
  · intro h
    apply (gcb ht).injOn hs ⟨hL, le_rfl⟩
    change coordinate L s t = coordinate L L t
    rw [(bHg ht).2]
    exact h
  · rintro rfl
    exact (bHg ht).2
end wZ
end
section
open Set Metric Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [Qe E]
  {ι κ : Type*} [Finite ι] [Nonempty ι] [Finite κ]
theorem acQl
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hz : (0 : E) ∈ K.vertices) (hint : (0 : E) ∈ interior K.space)
    (c : E ≃L[ℝ] (ι → ℝ)) (A : κ → E →ₗ[ℝ] ℝ)
    (hA : ∀ j, (K.link 0).aTV (A j).toAffineMap)
    (mo : ∃ v : E, ∀ j, 0 < A j v) :
    c8 E
      ((K.jZ 0).space ∩ {x | ∀ j, 0 ≤ A j x})
      {x | x ∈ (K.jZ 0).space ∧ (∀ j, 0 ≤ A j x) ∧
        (x ∈ (K.link 0).space ∨ ∃ j, A j x = 0)} := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  obtain ⟨C, _, H, hC, hcv, hC0, _, _, hH, fq, hmarks⟩ :=
    K.kuU hK hz hint c
  obtain ⟨v, hv⟩ := mo
  have hnonzero (j : κ) : A j ≠ 0 := by
    intro he
    have h := hv j
    rw [he, LinearMap.zero_apply] at h
    exact lt_irrefl _ h
  let Q : Set E := {x | ∀ j, 0 ≤ A j x}
  have fpG : IsClosed Q := by
    change IsClosed {x | ∀ j, 0 ≤ A j x}
    simp only [ofPred_forall]
    exact isClosed_iInter fun j =>
      isClosed_le continuous_const (A j).continuous_of_finiteDimensional
  have bNr : Convex ℝ Q := by
    change Convex ℝ {x | ∀ j, 0 ≤ A j x}
    simp only [ofPred_forall]
    exact convex_iInter fun j => (convex_Ici (0 : ℝ)).linear_preimage (A j)
  have bCh : interior Q = {x | ∀ j, 0 < A j x} := by
    have h := eCy
      (fun j => -(A j).toAffineMap) (fun j => by simpa using hnonzero j)
    simpa only [Q, AffineMap.coe_neg, Pi.neg_apply, LinearMap.coe_toAffineMap,
      neg_nonpos, neg_lt_zero] using h
  let T := C ∩ Q
  have hT : Qg T := hC.inter_right fpG
  have bO7 : interior T = interior C ∩ {x | ∀ j, 0 < A j x} := by
    change interior (C ∩ Q) = _
    rw [interior_inter, bCh]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hC0
  let r := ε / (‖v‖ + 1)
  have hr : 0 < r := div_pos hε (by positivity)
  have hrv : r * ‖v‖ < ε := by
    change ε / (‖v‖ + 1) * ‖v‖ < ε
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  have hwC : r • v ∈ interior C := by
    apply hball
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact hrv
  have hne : (interior T).Nonempty := by
    refine ⟨r • v, bO7.symm.subset ⟨hwC, ?_⟩⟩
    intro j
    simpa only [map_smul, smul_eq_mul] using mul_pos hr (hv j)
  obtain ⟨g, ⟨J, hJ, hJC, hg⟩, hginv⟩ := hH.symm
  have fdV : fF g C := ⟨J, hJ, hJC, hg⟩
  let F : Finset (E →ᵃ[ℝ] ℝ) := Finset.univ.image (fun j => -(A j).toAffineMap)
  have hF : {x | ∀ f ∈ F, f x ≤ 0} = Q := by
    ext x
    simp only [F, Q, mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, AffineMap.coe_neg, Pi.neg_apply,
      LinearMap.coe_toAffineMap, neg_nonpos]
  obtain ⟨R, hR, hRs⟩ := J.bKa hJ F
  have hRT : R.space = T := by simpa only [hJC, hF] using hRs
  have gve : c8 E T (frontier T) :=
    dtb hT (hcv.inter bNr) hne R hR hRT
  have aEK (x : E) (hx : x ∈ C) : g x ∈ (K.jZ 0).space := by
    rw [← hginv ⟨x, hx⟩]
    exact (H.symm ⟨x, hx⟩).property
  have yI (x : E) (hx : x ∈ C) : (H ⟨g x, aEK x hx⟩ : E) = x := by
    have he : (⟨g x, aEK x hx⟩ : (K.jZ 0).space) = H.symm ⟨x, hx⟩ :=
      Subtype.ext (hginv ⟨x, hx⟩).symm
    rw [he, H.apply_symm_apply]
  have wL (y : (K.jZ 0).space) : g (H y) = y := by
    rw [← hginv (H y), H.symm_apply_apply]
  have hginj : InjOn g C := by
    intro x hx y hy hxy
    have he : H.symm ⟨x, hx⟩ = H.symm ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [hginv] using hxy
    exact congrArg Subtype.val (H.symm.injective he)
  have hsource : g '' T = (K.jZ 0).space ∩ Q := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨aEK x hx.1, ?_⟩
      intro j
      have h := (hmarks (A j) (hA j) ⟨g x, aEK x hx.1⟩).2
      rw [yI x hx.1] at h
      exact h.mp (hx.2 j)
    · intro hy
      refine ⟨H ⟨y, hy.1⟩, ⟨(H ⟨y, hy.1⟩).property, ?_⟩, wL ⟨y, hy.1⟩⟩
      intro j
      exact ((hmarks (A j) (hA j) ⟨y, hy.1⟩).2).mpr (hy.2 j)
  have cW (x : E) : x ∈ frontier T ↔
      x ∈ T ∧ (x ∈ frontier C ∨ ∃ j, A j x = 0) := by
    rw [frontier, hT.isClosed.closure_eq, bO7]
    change (x ∈ T ∧ ¬(x ∈ interior C ∧ ∀ j, 0 < A j x)) ↔ _
    constructor
    · rintro ⟨hx, hn⟩
      refine ⟨hx, ?_⟩
      by_cases hi : x ∈ interior C
      · right
        obtain ⟨j, hj⟩ := not_forall.mp (fun h => hn ⟨hi, h⟩)
        exact ⟨j, le_antisymm (not_lt.mp hj) (hx.2 j)⟩
      · left
        rw [frontier, hC.isClosed.closure_eq]
        exact ⟨hx.1, hi⟩
    · rintro ⟨hx, hb | ⟨j, hj⟩⟩
      · exact ⟨hx, fun hi => hb.2 hi.1⟩
      · refine ⟨hx, fun hi => ?_⟩
        have h := hi.2 j
        rw [hj] at h
        exact lt_irrefl _ h
  have lW : g '' frontier T =
      {x | x ∈ (K.jZ 0).space ∧ (∀ j, 0 ≤ A j x) ∧
        (x ∈ (K.link 0).space ∨ ∃ j, A j x = 0)} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hxT, cD9⟩ := (cW x).mp hx
      have hy := hsource.subset (mem_image_of_mem g hxT)
      refine ⟨hy.1, hy.2, ?_⟩
      rcases cD9 with hxC | ⟨j, hj⟩
      · left
        apply (fq ⟨g x, aEK x hxT.1⟩).mpr
        rwa [yI x hxT.1]
      · right
        refine ⟨j, ?_⟩
        have h := (hmarks (A j) (hA j) ⟨g x, aEK x hxT.1⟩).1
        rw [yI x hxT.1] at h
        exact h.mp hj
    · rintro ⟨hyS, hyQ, hyb⟩
      let z : (K.jZ 0).space := ⟨y, hyS⟩
      refine ⟨H z, (cW _).mpr ⟨⟨(H z).property, ?_⟩, ?_⟩, wL z⟩
      · intro j
        exact ((hmarks (A j) (hA j) z).2).mpr (hyQ j)
      · rcases hyb with hyb | ⟨j, hj⟩
        · exact Or.inl ((fq z).mp hyb)
        · exact Or.inr ⟨j, ((hmarks (A j) (hA j) z).1).mpr hj⟩
  have akj := gve.aqT fdV (show T ⊆ C from inter_subset_left) hginj
  simpa only [hsource, lW] using akj
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Set
local notation "I" => Icc (0 : ℝ) 1
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
private theorem rOc
    {q U : Set E} {a b : E} (hU : c8 ℝ U {a, b})
    (hab : a ≠ b) (hUq : U ⊆ q) (f : E × ℝ → E)
    (hf : fF f (q ×ˢ I)) (hi : InjOn f (q ×ˢ I))
    (hzero : ∀ x ∈ q, f (x, 0) = x) :
    c8 (ℝ × ℝ) (f '' (U ×ˢ I))
        (U ∪ ((f '' ({a, b} ×ˢ I)) ∪ (f '' (U ×ˢ {1})))) ∧
      c8 ℝ ((f '' ({a, b} ×ˢ I)) ∪ (f '' (U ×ˢ {1}))) {a, b} ∧
      c8 ℝ (f '' (U ×ˢ {1})) {f (a, 1), f (b, 1)} ∧
      c8 ℝ ((f '' ({a, b} ×ˢ I)) ∪ U) {f (a, 1), f (b, 1)} := by
  have afm := hU.prod (aa2 (show (0 : ℝ) < 1 from zero_lt_one))
  have hsub : U ×ˢ I ⊆ q ×ˢ I := prod_mono hUq Subset.rfl
  have ha : a ∈ q := hUq (hU.1 (Or.inl rfl))
  have hb : b ∈ q := hUq (hU.1 (Or.inr rfl))
  have acR : f '' (U ×ˢ ({0} : Set ℝ)) = U := by
    ext x
    constructor
    · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      change t = 0 at ht
      rw [ht, hzero y (hUq hy)]
      exact hy
    · intro hx
      exact ⟨(x, 0), ⟨hx, rfl⟩, hzero x (hUq hx)⟩
  have hfalse := hU.m3z hab (show (0 : ℝ) < 1 from zero_lt_one) false
  have aRU := hU.m3z hab (show (0 : ℝ) < 1 from zero_lt_one) true
  dsimp only at hfalse aRU
  simp only [Bool.false_eq_true, if_false, if_true] at hfalse aRU
  have kH (j : Bool) :
      ({a, b} ×ˢ I) ∪ (U ×ˢ {if j then 0 else 1}) ⊆ q ×ˢ I := by
    rintro x (hx | hx)
    · exact ⟨hUq (hU.1 hx.1), hx.2⟩
    · refine ⟨hUq hx.1, ?_⟩
      have ht : x.2 = if j then 0 else 1 := hx.2
      rw [ht]
      cases j <;> exact ⟨by norm_num, by norm_num⟩
  have htop : U ×ˢ ({1} : Set ℝ) ⊆ q ×ˢ I := by
    intro x hx
    refine ⟨hUq hx.1, ?_⟩
    rw [show x.2 = 1 from hx.2]
    exact ⟨zero_le_one, le_rfl⟩
  have hball := afm.aqT hf hsub hi
  rw [← hfalse.2.2.1, image_union, acR, image_union] at hball
  have nW := hfalse.2.1.aqT hf (kH false) hi
  have apz := aRU.2.1.aqT hf (kH true) hi
  have ac4X := aRU.1.aqT hf htop hi
  refine ⟨hball, ?_, ?_, ?_⟩
  · simpa only [image_union, image_pair, hzero a ha, hzero b hb] using nW
  · simpa only [image_pair] using ac4X
  · simpa only [image_union, acR, image_pair] using apz
theorem c8.acP5
    {s q : Set E} (hs : c8 (ℝ × ℝ) s q)
    {a b : E} (ha : a ∈ q) (hb : b ∈ q) (hab : a ≠ b)
    (f : E × ℝ → E) (hf : fF f (q ×ˢ I))
    (hi : InjOn f (q ×ˢ I)) (lU : MapsTo f (q ×ˢ I) s)
    (hzero : ∀ x ∈ q, f (x, 0) = x)
    (kZ : ∀ x ∈ q ×ˢ I, f x ∈ q ↔ x.2 = 0) :
    c8 (ℝ × ℝ)
      (s \ ((f '' (q ×ˢ I)) \ (f '' (q ×ˢ {1})))) (f '' (q ×ˢ {1})) := by
  obtain ⟨U, V, hU, hV, hUV, hIV⟩ := hs.b3g ha hb hab
  have hUq : U ⊆ q := subset_union_left.trans hUV.subset
  have hVq : V ⊆ q := subset_union_right.trans hUV.subset
  let A := f '' (U ×ˢ I)
  let B := f '' (V ×ˢ I)
  let L := f '' ({a, b} ×ˢ I)
  let T := f '' (U ×ˢ ({1} : Set ℝ))
  let Z := f '' (V ×ˢ ({1} : Set ℝ))
  let W := L ∪ T
  let C := s \ (A \ W)
  let J := ({f (a, 1), f (b, 1)} : Set E)
  have ecB : U ×ˢ I ⊆ q ×ˢ I := prod_mono hUq Subset.rfl
  have fXW : V ×ˢ I ⊆ q ×ˢ I := prod_mono hVq Subset.rfl
  have cqG : ({a, b} : Set E) ×ˢ I ⊆ q ×ˢ I :=
    prod_mono (by rintro x (rfl | rfl) <;> assumption) Subset.rfl
  have gfI {X : Set E} (hXq : X ⊆ q) :
      X ×ˢ ({1} : Set ℝ) ⊆ q ×ˢ I := by
    intro x hx
    exact ⟨hXq hx.1, by rw [show x.2 = 1 from hx.2]; exact ⟨zero_le_one, le_rfl⟩⟩
  have hA := rOc hU hab hUq f hf hi hzero
  have hB := rOc hV hab hVq f hf hi hzero
  have hAs : A ⊆ s := by rintro x ⟨y, hy, rfl⟩; exact lU (ecB hy)
  have hBs : B ⊆ s := by rintro x ⟨y, hy, rfl⟩; exact lU (fXW hy)
  have eBD : W \ {a, b} ⊆ s \ q := by
    intro x hx
    have hxA : x ∈ A := hA.1.1 (Or.inr hx.1)
    refine ⟨hAs hxA, ?_⟩
    intro hxq
    obtain ⟨y, hy, rfl⟩ := hxA
    have hy0 := (kZ y (ecB hy)).mp hxq
    have hval : f y = y.1 := by
      rw [← Prod.eta y, hy0, hzero y.1 (hUq hy.1)]
    rcases hx.1 with hxL | hxT
    · obtain ⟨z, hz, hzf⟩ := hxL
      have he := hi (cqG hz) (ecB hy) hzf
      have cRA : y.1 ∈ ({a, b} : Set E) := he ▸ hz.1
      exact hx.2 (hval.symm ▸ cRA)
    · obtain ⟨z, hz, hzf⟩ := hxT
      have he := hi (gfI hUq hz) (ecB hy) hzf
      have hy1 : y.2 = 1 := by simpa only [he, mem_singleton_iff] using hz.2
      exact zero_ne_one (hy0.symm.trans hy1)
  have fO := hs.nkv hA.1 hAs hU hV hA.2.1 hab
    hIV.subset hUV eBD
  have hC : c8 (ℝ × ℝ) C (W ∪ V) := fO.1
  have hAC : A ∪ C = s := fO.2.1
  have rOd : A ∩ C = W := fO.2.2.1
  have hAB : A ∩ B = L := by
    rw [← hi.image_inter ecB fXW]
    apply congrArg (Set.image f)
    ext x
    change (x.1 ∈ U ∧ x.2 ∈ I) ∧ (x.1 ∈ V ∧ x.2 ∈ I) ↔
      x.1 ∈ ({a, b} : Set E) ∧ x.2 ∈ I
    have he := Set.ext_iff.mp hIV x.1
    change (x.1 ∈ U ∧ x.1 ∈ V) ↔ x.1 ∈ ({a, b} : Set E) at he
    tauto
  have hBC : B ⊆ C := by
    intro x hx
    refine ⟨hBs hx, ?_⟩
    rintro ⟨hxA, hxW⟩
    exact hxW (Or.inl (hAB.subset ⟨hxA, hx⟩))
  have hLT : L ∩ T = J := by
    rw [← hi.image_inter cqG (gfI hUq)]
    have he : (({a, b} : Set E) ×ˢ I) ∩ (U ×ˢ ({1} : Set ℝ)) =
        ({(a, 1), (b, 1)} : Set (E × ℝ)) := by
      ext x
      constructor
      · rintro ⟨hx, hy⟩
        rcases hx.1 with hxa | hxb
        · exact Or.inl (Prod.ext hxa hy.2)
        · exact Or.inr (Prod.ext hxb hy.2)
      · rintro (rfl | rfl)
        · exact ⟨⟨Or.inl rfl, zero_le_one, le_rfl⟩, hU.1 (Or.inl rfl), rfl⟩
        · exact ⟨⟨Or.inr rfl, zero_le_one, le_rfl⟩, hU.1 (Or.inr rfl), rfl⟩
    rw [he, image_pair]
  have hZT : Z ∩ T = J := by
    rw [← hi.image_inter (gfI hVq) (gfI hUq)]
    have he : (V ×ˢ ({1} : Set ℝ)) ∩ (U ×ˢ ({1} : Set ℝ)) =
        ({(a, 1), (b, 1)} : Set (E × ℝ)) := by
      ext x
      constructor
      · rintro ⟨hx, hy⟩
        rcases hIV.subset ⟨hy.1, hx.1⟩ with hxa | hxb
        · exact Or.inl (Prod.ext hxa hx.2)
        · exact Or.inr (Prod.ext hxb hx.2)
      · rintro (rfl | rfl)
        · exact ⟨⟨hV.1 (Or.inl rfl), rfl⟩, hU.1 (Or.inl rfl), rfl⟩
        · exact ⟨⟨hV.1 (Or.inr rfl), rfl⟩, hU.1 (Or.inr rfl), rfl⟩
    rw [he, image_pair]
  have hLZ : L ∩ Z ⊆ J := by
    rintro x ⟨⟨y, hy, rfl⟩, z, hz, hzy⟩
    have he := hi (gfI hVq hz) (cqG hy) hzy
    have hy1 : y.2 = 1 := by simpa only [he, mem_singleton_iff] using hz.2
    rcases hy.1 with hya | hyb
    · exact Or.inl (congrArg f (Prod.ext hya hy1))
    · exact Or.inr (congrArg f (Prod.ext hyb hy1))
  have eBA {x : E} (hx : x ∈ T ∪ Z) : x ∉ q := by
    rcases hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := hx
      intro hq
      have h0 := (kZ y (gfI hUq hy)).mp hq
      exact zero_ne_one (h0.symm.trans hy.2)
    · obtain ⟨y, hy, rfl⟩ := hx
      intro hq
      have h0 := (kZ y (gfI hVq hy)).mp hq
      exact zero_ne_one (h0.symm.trans hy.2)
  have dWT : c8 (ℝ × ℝ) B ((L ∪ V) ∪ Z) := by
    have he : V ∪ (L ∪ Z) = (L ∪ V) ∪ Z := by
      ext x
      simp only [mem_union]
      tauto
    exact he ▸ hB.1
  have afB9 : L ∪ V ⊆ W ∪ V := by
    rintro x (hx | hx)
    · exact Or.inl (Or.inl hx)
    · exact Or.inr hx
  have hU1T : (L ∪ V) ∩ T ⊆ J := by
    rintro x ⟨hx | hx, hxT⟩
    · exact hLT.subset ⟨hx, hxT⟩
    · exact False.elim (eBA (Or.inl hxT) (hVq hx))
  have lW : (L ∪ V) ∪ T = W ∪ V := by
    ext x
    simp only [W, mem_union]
    tauto
  have hab1 : f (a, 1) ≠ f (b, 1) := by
    intro he
    exact hab (congrArg Prod.fst (hi ⟨ha, zero_le_one, le_rfl⟩
      ⟨hb, zero_le_one, le_rfl⟩ he))
  have iSf : Z \ J ⊆ C \ (W ∪ V) := by
    intro x hx
    have hxB : x ∈ B := dWT.1 (Or.inr hx.1)
    refine ⟨hBC hxB, ?_⟩
    rintro ((hxL | hxT) | hxV)
    · exact hx.2 (hLZ ⟨hxL, hx.1⟩)
    · exact hx.2 (hZT.subset ⟨hx.1, hxT⟩)
    · exact eBA (Or.inr hx.1) (hVq hxV)
  have kJ := hC.nkv dWT hBC hB.2.2.2 hA.2.2.1
    hB.2.2.1 hab1 hU1T lW iSf
  let C' := C \ (B \ Z)
  have hC' : c8 (ℝ × ℝ) C' (Z ∪ T) := kJ.1
  have hBC' : B ∪ C' = C := kJ.2.1
  have eYl : B ∩ C' = Z := kJ.2.2.1
  have hTC' : T ⊆ C' := by
    intro x hx
    refine ⟨rOd.symm.subset (Or.inr hx) |>.2, ?_⟩
    rintro ⟨hxB, hxZ⟩
    have hxL := hAB.subset ⟨hA.1.1 (Or.inr (Or.inr hx)), hxB⟩
    have hxJ := hLT.subset ⟨hxL, hx⟩
    exact hxZ (hZT.symm.subset hxJ).1
  have hUnion : (A ∪ B) ∪ C' = s := by rw [union_assoc, hBC', hAC]
  have aDG : (A ∪ B) ∩ C' = T ∪ Z := by
    apply Subset.antisymm
    · rintro x ⟨hx | hx, hxC'⟩
      · have hxW := rOd.subset ⟨hx, hxC'.1⟩
        rcases hxW with hxL | hxT
        · exact Or.inr (eYl.subset ⟨hAB.symm.subset hxL |>.2, hxC'⟩)
        · exact Or.inl hxT
      · exact Or.inr (eYl.subset ⟨hx, hxC'⟩)
    · rintro x (hx | hx)
      · exact ⟨Or.inl (hA.1.1 (Or.inr (Or.inr hx))), hTC' hx⟩
      · exact ⟨Or.inr (dWT.1 (Or.inr hx)), eYl.symm.subset hx |>.2⟩
  have sW : A ∪ B = f '' (q ×ˢ I) := by
    rw [← image_union, ← union_prod, hUV]
  have htop : T ∪ Z = f '' (q ×ˢ ({1} : Set ℝ)) := by
    rw [← image_union, ← union_prod, hUV]
  have adD : C' = s \ ((A ∪ B) \ (T ∪ Z)) := by
    ext x
    have hu := Set.ext_iff.mp hUnion x
    have hi' := Set.ext_iff.mp aDG x
    change ((x ∈ A ∨ x ∈ B) ∨ x ∈ C') ↔ x ∈ s at hu
    change ((x ∈ A ∨ x ∈ B) ∧ x ∈ C') ↔ x ∈ T ∪ Z at hi'
    change x ∈ C' ↔ x ∈ s ∧ ¬ (x ∈ A ∪ B ∧ x ∉ T ∪ Z)
    simp only [mem_union] at hi' ⊢
    tauto
  have hpair : c8 (ℝ × ℝ) C' (T ∪ Z) := by
    simpa only [union_comm] using hC'
  rwa [adD, sW, htop] at hpair
end Set
end
section
open Set Geometry cwG
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem acPX
    {ψ : (ℝ × ℝ) → E} {F S g : Set E} {p q : E} {A : E →ₗ[ℝ] ℝ}
    {t r : ℝ} (hinj : Function.Injective ψ) (aV4 : ψ 0 = p) (hr : 0 < r)
    (aec : cjn ψ F S g p q A t (-r))
    (aeB : cjn ψ F S g p q A t r)
    (arc : Bool × Bool → Set E)
    (aPM : ∀ i, c8 ℝ (arc i) {p, q}) (hpq : p ≠ q)
    (cxh : Pairwise (fun i j => arc i ∩ arc j = {p, q}))
    (duH : arc (false, false) ∪ arc (false, true) = F ∩ {x | A x = 0}) :
    ∃ j : Bool,
      ψ '' ({0} ×ˢ uIcc 0 (-r)) ⊆ arc (false, j) ∧
      ψ '' ({0} ×ˢ uIcc 0 r) ⊆ arc (false, !j) := by
  let d : Bool → Set E := fun i => if i then ψ '' ({0} ×ˢ uIcc 0 r)
    else ψ '' ({0} ×ˢ uIcc 0 (-r))
  let c : Bool → E := fun i => ψ (0, if i then r else -r)
  have hd (i : Bool) : c8 ℝ (d i) {p, c i} := by
    cases i
    · exact aec.vertical
    · exact aeB.vertical
  have hc (i : Bool) : c i ≠ p := by
    cases i
    · exact fun h => aec.iZf.2 (Or.inl h)
    · exact fun h => aeB.iZf.2 (Or.inl h)
  have hcover (i : Bool) : d i ⊆ ⋃ j, arc (false, j) := by
    have hdF : d i ⊆ F ∩ {x | A x = 0} := by
      cases i
      · exact aec.nly
      · exact aeB.nly
    intro x hx
    rcases duH.symm.subset (hdF hx) with hleft | hright
    · exact mem_iUnion.mpr ⟨false, hleft⟩
    · exact mem_iUnion.mpr ⟨true, hright⟩
  have aso (i : Bool) : q ∉ d i := by
    cases i
    · exact aec.i4r
    · exact aeB.i4r
  have hpair : Pairwise (fun i j => arc (false, i) ∩ arc (false, j) = {p, q}) := by
    intro i j hij
    exact cxh (fun h => hij (congrArg Prod.snd h))
  have hinter : d false ∩ d true = {p} :=
    (acVV hinj aV4 hr.le).1
  exact q3E (fun i => arc (false, i)) d c
    (fun i => aPM (false, i)) hpq hpair hd hc hcover aso hinter
theorem cjn.abPu
    {ψ : (ℝ × ℝ) → E} {F S g : Set E} {p q : E} {A : E →ₗ[ℝ] ℝ}
    {t z : ℝ} (h : cjn ψ F S g p q A t z)
    (arc D : Bool × Bool → Set E)
    (aPM : Pairwise (fun i j => arc i ∩ arc j = {p, q}))
    (hD : ∀ i, c8 (ℝ × ℝ) (D i)
      (arc (false, i.2) ∪ arc (true, i.1)))
    (hcover : F ⊆ ⋃ i, D i) (r7 : g = ⋃ i, arc i)
    (hpair : Pairwise (fun i j => D i ∩ D j ⊆ ⋃ k, arc k))
    (kS : ∀ i, D i ∩ (⋃ j, arc j) = arc (false, i.2) ∪ arc (true, i.1))
    (ace : ∀ i : Bool, arc (true, i) =
      (F ∩ S) ∩ {x | if i then A x ≤ 0 else 0 ≤ A x})
    (ju : A (ψ (t, 0)) = t) (k : Bool × Bool)
    (ht : if k.1 then t ≤ 0 else 0 ≤ t)
    (hz : ψ (0, z) ∈ arc (false, k.2)) :
    ψ '' (uIcc 0 t ×ˢ uIcc 0 z) ⊆ D k ∧
      ψ '' aZg 0 t 0 z ⊆ arc (false, k.2) ∪ arc (true, k.1) ∧
      (ψ '' aZg t 0 z 0) \ {ψ (0, z), ψ (t, 0)} ⊆
        D k \ (arc (false, k.2) ∪ arc (true, k.1)) := by
  have ac44 : (ψ '' (uIcc 0 t ×ˢ uIcc 0 z)) ∩ (⋃ j, arc j) =
      ψ '' aZg 0 t 0 z := by
    rw [← r7]
    exact h.gXv
  have aPC : ψ (t, 0) ∈ arc (true, k.1) := by
    apply (ace k.1).symm.subset
    refine ⟨h.nlz h.koq.1.1, ?_⟩
    change if k.1 then A (ψ (t, 0)) ≤ 0 else 0 ≤ A (ψ (t, 0))
    rwa [ju]
  exact h.disk.ac45 arc D aPM
    (fun i => (hD i).isCompact.isClosed) (h.c1g.trans hcover)
    hpair kS ac44 h.kou k
    ⟨ψ (0, z), ⟨(0, z), ⟨left_mem_uIcc, right_mem_uIcc⟩, rfl⟩,
      hz, h.iZf.2⟩
    ⟨ψ (t, 0), ⟨(t, 0), ⟨right_mem_uIcc, left_mem_uIcc⟩, rfl⟩,
      aPC, h.koq.2⟩
end Geometry
end
section
open Set Geometry
namespace Set
variable {X : Type*} [Qa X] [Qc ℝ X]
  [FiniteDimensional ℝ X]
theorem c8.rJ9
    {B O s C b c d e q : Set (X × ℝ)} {D : Set X}
    (hdim : Module.finrank ℝ X = 3)
    (hB : c8 ((ℝ × ℝ) × ℝ) B (c ∪ d))
    (hO : c8 ((ℝ × ℝ) × ℝ) O (c ∪ d))
    (hs : c8 ((ℝ × ℝ) × ℝ) s (b ∪ d))
    (hC : c8 ((ℝ × ℝ) × ℝ) C (b ∪ e))
    (hb : c8 (ℝ × ℝ) b q)
    (hc : c8 (ℝ × ℝ) c q)
    (hd : c8 (ℝ × ℝ) d q)
    (he : c8 (ℝ × ℝ) e q)
    (hbd : b ∩ d = q) (hbe : b ∩ e = q) (hcd : c ∩ d = q)
    (hsC : s ∩ C = b) (hsB : s ⊆ B) (hCB : C ⊆ B)
    (hBO : B ∩ O = c ∪ d) (hsO : s ∩ O = d) (hCO : C ∩ O ⊆ q)
    (cBq : B ⊆ frontier (D ×ˢ Icc (-1 : ℝ) 1))
    (acTX : O ⊆ frontier (D ×ˢ Icc (-1 : ℝ) 1))
    (rKa : s ∪ C ⊆ interior D ×ˢ {(1 : ℝ)}) :
    c8 ((ℝ × ℝ) × ℝ) (closure (B \ s)) (b ∪ c) := by
  let P := s ∪ C
  let S := frontier (D ×ˢ Icc (-1 : ℝ) 1)
  have hPB : P ⊆ B := union_subset hsB hCB
  have hPS : P ⊆ S := hPB.trans cBq
  have hPO : P ∩ O = d := by
    apply Subset.antisymm
    · rintro x ⟨hxP, xQ⟩
      rcases hxP with hxs | hxC
      · exact hsO.subset ⟨hxs, xQ⟩
      · exact hd.1 (hCO ⟨hxC, xQ⟩)
    · intro x hx
      have hh := hsO.symm.subset hx
      exact ⟨Or.inl hh.1, hh.2⟩
  have hPc : P ∩ c ⊆ e := by
    rintro x ⟨hxP, hxc⟩
    have hxd : x ∈ d := hPO.subset ⟨hxP, hO.1 (Or.inl hxc)⟩
    exact he.1 (hcd.subset ⟨hxc, hxd⟩)
  have hs' : c8 ((ℝ × ℝ) × ℝ) s (d ∪ b) := by
    simpa only [union_comm] using hs
  have hC' : c8 ((ℝ × ℝ) × ℝ) C (e ∪ b) := by
    simpa only [union_comm] using hC
  have hdb : d ∩ b = q := (inter_comm _ _).trans hbd
  have heb : e ∩ b = q := (inter_comm _ _).trans hbe
  have hde : d ∩ e = q := by
    apply Subset.antisymm
    · rintro x ⟨hxd, hxe⟩
      have hxb := hsC.subset ⟨hs.1 (Or.inr hxd), hC.1 (Or.inr hxe)⟩
      exact hbd.subset ⟨hxb, hxd⟩
    · exact subset_inter hd.1 he.1
  have hP : c8 ((ℝ × ℝ) × ℝ) P (d ∪ e) :=
    hs'.gbU hC' hd he hb hdb heb hsC
  have hP' : c8 ((ℝ × ℝ) × ℝ) P (e ∪ d) := by
    simpa only [union_comm] using hP
  have hW : c8 ((ℝ × ℝ) × ℝ) (P ∪ O) (e ∪ c) :=
    hP'.gbU hO he hc hd
      ((inter_comm _ _).trans hde) hcd hPO
  have eEg : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ X := by
    simp [Module.finrank_prod, hdim]
  let j : B → S := fun x => ⟨x, cBq x.property⟩
  have hj : Qf j := continuous_subtype_val.subtype_mk _
  have hint (x : B) (hx : (x : X × ℝ) ∈ P \ e) :
      x ∈ interior ((Subtype.val : B → X × ℝ) ⁻¹' P) := by
    have hxD : (x : X × ℝ).1 ∈ interior D := (rKa hx.1).1
    have ci3 : (x : X × ℝ).2 = 1 := (rKa hx.1).2
    by_cases hxd : (x : X × ℝ) ∈ d
    · have hxc : (x : X × ℝ) ∉ c := fun hc' => hx.2 (he.1 (hcd.subset ⟨hc', hxd⟩))
      have hxW : j x ∈ interior ((Subtype.val : S → X × ℝ) ⁻¹' (P ∪ O)) :=
        hW.rKb eEg (union_subset hPS acTX)
          (j x) ⟨Or.inl hx.1, fun h => h.elim hx.2 hxc⟩ hxD ci3
      let V := interior ((Subtype.val : S → X × ℝ) ⁻¹' (P ∪ O)) \
        (Subtype.val : S → X × ℝ) ⁻¹' c
      have hV : IsOpen V := isOpen_interior.sdiff
        (hc.isCompact.isClosed.preimage continuous_subtype_val)
      have hsub : j ⁻¹' V ⊆ (Subtype.val : B → X × ℝ) ⁻¹' P := by
        intro y hy
        rcases interior_subset hy.1 with hyP | hyO
        · exact hyP
        · rcases hBO.subset ⟨y.property, hyO⟩ with hyc | hyd
          · exact (hy.2 hyc).elim
          · exact Or.inl (hs.1 (Or.inr hyd))
      exact interior_maximal hsub (hV.preimage hj) ⟨hxW, hxc⟩
    · have hxP : j x ∈ interior ((Subtype.val : S → X × ℝ) ⁻¹' P) :=
        hP.rKb eEg hPS (j x)
          ⟨hx.1, fun h => h.elim hxd hx.2⟩ hxD ci3
      exact preimage_interior_subset_interior_preimage hj hxP
  exact hB.acSs hs hC hb hd he hbd hbe hsC hsB hCB hPc hint
end Set
end
section
open Set
namespace Polygon
local notation "V" => (ℝ × ℝ)
local notation "Z" => (Set.preimage (Prod.snd : (ℝ × ℝ) → ℝ) ({0} : Set ℝ))
theorem aaxg
    {ι : Type*} [Finite ι] [Nonempty ι]
    (n : ι → ℕ) (P : ∀ i, Polygon V (n i + 3))
    (p : ∀ i, Fin (n i + 2) → V)
    (hP : ∀ i, (P i).vH)
    (hi : ∀ i, Function.Injective (P i))
    (hup : ∀ i j, 0 ≤ (P i j).2)
    (hp : ∀ i, Function.Injective (p i))
    (hinter : ∀ i (r s : Fin (n i + 1)),
      segment ℝ ((p i) r.castSucc) ((p i) r.succ) ∩
          segment ℝ ((p i) s.castSucc) ((p i) s.succ) ⊆
        convexHull ℝ
          (({(p i) r.castSucc, (p i) r.succ} : Set V) ∩
            {(p i) s.castSucc, (p i) s.succ}))
    (fq : ∀ i,
      (P i).boundary ℝ = auJ (p i) ∪
        segment ℝ ((p i) 0) ((p i) (Fin.last (n i + 1))))
    (mJ : ∀ i,
      auJ (p i) ∩ Z =
        {((p i) 0), (p i) (Fin.last (n i + 1))})
    (hdis : Pairwise fun i j => Disjoint (auJ (p i)) (auJ (p j))) :
    ∃ i, c8 V (closure (P i).inside) ((P i).boundary ℝ) ∧
      closure (P i).inside ∩ Z =
        segment ℝ ((p i) 0) ((p i) (Fin.last (n i + 1))) ∧
      closure (P i).inside ∩ (⋃ j, (P j).boundary ℝ) = (P i).boundary ℝ ∧
      Disjoint (P i).inside (⋃ j, (P j).boundary ℝ) := by
  have hA : ∀ i, c8 ℝ (auJ (p i))
      {((p i) 0), (p i) (Fin.last (n i + 1))} := by
    intro i
    exact Set.ftg (p i) (hp i) (hinter i)
  exact aapc n P hP hi hup
    (fun i => auJ (p i))
    (fun i => (p i) 0) (fun i => (p i) (Fin.last (n i + 1)))
    hA fq mJ hdis
end Polygon
end
section
open Set Geometry
namespace Polygon
local notation "V" => (ℝ × ℝ)
local notation "Z" => (Set.preimage (Prod.snd : (ℝ × ℝ) → ℝ) ({0} : Set ℝ))
theorem mHr {n : ℕ} (P : Polygon V (n + 3))
    (hP : P.vH) (hi : Function.Injective P)
    (hup : ∀ i, 0 ≤ (P i).2) {A B D : Set V} {u v a b q : V}
    (fq : P.boundary ℝ = A ∪ segment ℝ u v)
    (hA : c8 ℝ A {u, v}) (hAz : A ∩ Z = {u, v})
    (hB : c8 ℝ B {a, b})
    (aCk : B ∩ frontier D = {a, b}) (hBD : B ⊆ D)
    (dfm : ∀ z ∈ D, 0 ≤ z.2) (bJ2 : D ∩ Z ⊆ frontier D)
    (cEd : closure P.inside ⊆ D) (hAB : Disjoint A B)
    (hqB : q ∈ B) (hq0 : q.2 = 0) (hq : q.1 ∈ Ioo u.1 v.1) :
    B \ {a, b} ⊆ P.inside ∧ B ⊆ closure P.inside ∧
      a ∈ segment ℝ u v ∧ b ∈ segment ℝ u v := by
  have hu : u ∈ A ∩ Z := hAz.symm.subset (by simp)
  have hv : v ∈ A ∩ Z := hAz.symm.subset (by simp)
  have hqA : q ∉ A := fun h => disjoint_left.mp hAB h hqB
  obtain ⟨δ, hδ, afm⟩ := P.qQk hP hi hup
    fq hA.isCompact.isClosed hu.2 hv.2 hq0 hq hqA
  let U := Ioo (q.1 - δ) (q.1 + δ) ×ˢ Ioo (-δ) δ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hqU : q ∈ U := by
    exact ⟨⟨by linarith, by linarith⟩,
      by rw [hq0]; exact ⟨neg_lt_zero.mpr hδ, hδ⟩⟩
  have bH5 : q ∈ closure (B \ {a, b}) := by rw [hB.closure_sdiff]; exact hqB
  obtain ⟨z, hzU, hzB⟩ := mem_closure_iff.mp bH5 U hU hqU
  have hzpos : 0 < z.2 := lt_of_le_of_ne (dfm z (hBD hzB.1)) (by
    intro heq
    exact hzB.2 (aCk.subset ⟨hzB.1, bJ2 ⟨hBD hzB.1, heq.symm⟩⟩))
  have hzI : z ∈ P.inside := afm ⟨hzU.1, hzpos, hzU.2.2⟩
  have kO : Disjoint (frontier P.inside) (B \ {a, b}) := by
    rw [P.aDc hP hi]
    apply disjoint_left.mpr
    intro x hxP hxB
    rcases fq ▸ hxP with hxA | aPP
    · exact disjoint_left.mp hAB hxA hxB.1
    · exact hxB.2 (aCk.subset ⟨hxB.1, bJ2
        ⟨hBD hxB.1, coQ hu.2 hv.2 aPP⟩⟩)
  have lU : B \ {a, b} ⊆ P.inside :=
    hB.bnp.isPreconnected.aTT
      (P.aP6 hP hi) kO ⟨z, hzB, hzI⟩
  have bLN : B ⊆ closure P.inside := by
    rw [← hB.closure_sdiff]
    exact closure_mono lU
  have rP (x : V) (hx : x ∈ ({a, b} : Set V)) : x ∈ segment ℝ u v := by
    have hxB := hB.1 hx
    have hxF := (aCk.symm.subset hx).2
    have an3 := bLN hxB
    have hxnot : x ∉ P.inside := by
      intro hxi
      have aga : x ∈ interior D :=
        interior_maximal (subset_closure.trans cEd) (P.aP6 hP hi) hxi
      exact disjoint_left.mp disjoint_interior_frontier aga hxF
    rw [closure_eq_self_union_frontier, P.aDc hP hi] at an3
    rcases fq ▸ an3.resolve_left hxnot with hxA | aPP
    · exact (disjoint_left.mp hAB hxA hxB).elim
    · exact aPP
  exact ⟨lU, bLN, rP a (by simp), rP b (by simp)⟩
theorem aayz
    {κ : Type*} (B : κ → Set V) {D : Set V}
    (hBD : ∀ k, B k ⊆ D) (hdis : Pairwise fun k l => Disjoint (B k) (B l))
    (alR : ∀ k,
      (∃ a b, c8 ℝ (B k) {a, b} ∧ B k ∩ frontier D = {a, b}) ∨
        B k ⊆ interior D)
    (dfm : ∀ z ∈ D, 0 ≤ z.2) (bJ2 : D ∩ Z ⊆ frontier D)
    (n : {k : κ // (B k ∩ frontier D).Nonempty ∧ B k ∩ frontier D ⊆ Z} → ℕ)
    (P : ∀ i : {k : κ // (B k ∩ frontier D).Nonempty ∧ B k ∩ frontier D ⊆ Z},
      Polygon V (n i + 3))
    (u v : {k : κ // (B k ∩ frontier D).Nonempty ∧ B k ∩ frontier D ⊆ Z} → V)
    (hP : ∀ i, (P i).vH) (hi : ∀ i, Function.Injective (P i))
    (hup : ∀ i j, 0 ≤ (P i j).2)
    (fq : ∀ i, (P i).boundary ℝ = B i.val ∪ segment ℝ (u i) (v i))
    (hA : ∀ i, c8 ℝ (B i.val) {u i, v i})
    (hAz : ∀ i, B i.val ∩ Z = {u i, v i})
    (cEd : ∀ i, closure (P i).inside ⊆ D)
    (i : {k : κ // (B k ∩ frontier D).Nonempty ∧ B k ∩ frontier D ⊆ Z})
    (huv : (u i).1 < (v i).1)
    (hinner : Disjoint (P i).inside (⋃ j, (P j).boundary ℝ)) :
    (⋃ k, B k) ∩ segment ℝ (u i) (v i) = {u i, v i} := by
  have hu : u i ∈ B i.val ∩ Z := (hAz i).symm.subset (by simp)
  have hv : v i ∈ B i.val ∩ Z := (hAz i).symm.subset (by simp)
  apply Subset.antisymm
  · rintro q ⟨hqB, ce7⟩
    obtain ⟨k, hqk⟩ := mem_iUnion.mp hqB
    have hq0 : q.2 = 0 := coQ hu.2 hv.2 ce7
    by_cases hki : k = i.val
    · subst k
      exact (hAz i).subset ⟨hqk, hq0⟩
    have hAB : Disjoint (B i.val) (B k) := hdis (Ne.symm hki)
    have mHs : q ≠ u i := fun h => disjoint_left.mp hAB (h.symm ▸ hu.1) hqk
    have mHt : q ≠ v i := fun h => disjoint_left.mp hAB (h.symm ▸ hv.1) hqk
    have fti : q.1 ∈ Icc (u i).1 (v i).1 := by
      rw [ef3 hu.2 hv.2 huv.le] at ce7
      exact ce7.1
    have f6H : q.1 ∈ Ioo (u i).1 (v i).1 := by
      refine ⟨lt_of_le_of_ne fti.1 ?_, lt_of_le_of_ne fti.2 ?_⟩
      · exact fun h => mHs (Prod.ext h.symm (hq0.trans hu.2.symm))
      · exact fun h => mHt (Prod.ext h (hq0.trans hv.2.symm))
    rcases alR k with ⟨a, b, hball, cW⟩ | hint
    · obtain ⟨lU, _, ha, hb⟩ := (P i).mHr
        (hP i) (hi i) (hup i) (fq i) (hA i) (hAz i)
        hball cW (hBD k) dfm bJ2 (cEd i) hAB hqk hq0 f6H
      have hret : (B k ∩ frontier D).Nonempty ∧ B k ∩ frontier D ⊆ Z := by
        rw [cW]
        refine ⟨⟨a, by simp⟩, ?_⟩
        intro z hz
        rcases hz with rfl | hz
        · exact coQ hu.2 hv.2 ha
        · have hz' : z = b := hz
          subst z
          exact coQ hu.2 hv.2 hb
      let j : {k : κ // (B k ∩ frontier D).Nonempty ∧ B k ∩ frontier D ⊆ Z} := ⟨k, hret⟩
      obtain ⟨z, hz⟩ := hball.sdiff_nonempty
      have hzP : z ∈ (P j).boundary ℝ := (fq j).symm.subset (Or.inl hz.1)
      exact (disjoint_left.mp hinner (lU hz) (mem_iUnion.mpr ⟨j, hzP⟩)).elim
    · exact (disjoint_left.mp disjoint_interior_frontier (hint hqk)
        (bJ2 ⟨hBD k hqk, hq0⟩)).elim
  · intro q hq
    rcases hq with rfl | hq
    · exact ⟨mem_iUnion.mpr ⟨i.val, hu.1⟩, left_mem_segment ℝ _ _⟩
    · have hq' : q = v i := hq
      subst q
      exact ⟨mem_iUnion.mpr ⟨i.val, hv.1⟩, right_mem_segment ℝ _ _⟩
end Polygon
namespace PoincareMT.aY
open aDv
local notation "V" => (ℝ × ℝ)
local notation "Δ" => (convexHull ℝ (range atV))
local notation "Z" => (Set.preimage (Prod.snd : (ℝ × ℝ) → ℝ) ({0} : Set ℝ))
private theorem aayA : intrinsicFrontier ℝ Δ = frontier Δ := by
  let b : AffineBasis (Fin 3) ℝ V := ⟨atV, ciL,
    ciL.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by simp [Module.finrank_prod])⟩
  have hi : intrinsicInterior ℝ Δ = interior Δ :=
    Subset.antisymm (fun _ hx => b.eBW hx)
      interior_subset_intrinsicInterior
  rw [← closure_sdiff_intrinsicInterior, hi, frontier]
private theorem mHu : Δ ∩ Z = segment ℝ (0, 0) (1, 0) := by
  rw [Polygon.ef3 rfl rfl (by norm_num : (0 : ℝ) ≤ 1)]
  ext z
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_prod, mem_Icc]
  rw [b7C]
  constructor
  · rintro ⟨⟨h0, _, h1⟩, hz⟩
    exact ⟨⟨h0, by simpa only [hz, add_zero] using h1⟩, hz⟩
  · rintro ⟨⟨h0, h1⟩, hz⟩
    exact ⟨⟨h0, by simpa only [hz] using (le_refl (0 : ℝ)),
      by simpa only [hz, add_zero] using h1⟩, hz⟩
private theorem aayB : Δ ∩ Z ⊆ frontier Δ := by
  rw [mHu, atV.dgk ciL]
  intro x hx
  apply mem_iUnion.mpr
  refine ⟨(0 : Fin 3), ?_⟩
  simpa [Polygon.edgeSet, Polygon.aq4, atV, affineSegment_eq_segment] using hx
theorem fsX
    {E : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E]
    (F : V →ᴬ[ℝ] E) (R : E →ᴬ[ℝ] V) (hRF : Function.LeftInverse R F)
    {T : Set E} (n8 : F '' Δ = T) {x : E} (hx : x ∈ T) :
    R x ∈ frontier Δ ↔ x ∈ intrinsicFrontier ℝ T := by
  have cW : intrinsicFrontier ℝ T = F '' frontier Δ := by
    rw [← n8]
    change intrinsicFrontier ℝ (F.toAffineMap '' Δ) = F.toAffineMap '' frontier Δ
    rw [F.toAffineMap.dtp _ hRF.injective.injOn,
      aayA]
  obtain ⟨z, hz, rfl⟩ := n8.symm.subset hx
  rw [hRF z, cW]
  exact (hRF.injective.mem_set_image).symm
theorem aaub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (G : SimplicialComplex ℝ E) (hG : G.faces.Finite)
    (hdim : ∀ s ∈ G.faces, s.card ≤ 2)
    (t : Finset E) (ht : t.Nonempty) (hind : AffineIndependent ℝ ((↑) : t → E))
    (hsub : G.space ⊆ convexHull ℝ (t : Set E))
    (hfinite : (G.space ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set E))).Finite)
    (hinterior : ∀ v : G.vertices, (v : E) ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set E)) →
      (G.lJ.pZ.neighborSet v).ncard = 2)
    (ayC : ∀ v : G.vertices, (v : E) ∉ intrinsicInterior ℝ (convexHull ℝ (t : Set E)) →
      (G.lJ.pZ.neighborSet v).ncard = 1)
    (F : V →ᴬ[ℝ] E) (R : E →ᴬ[ℝ] V) (hRF : Function.LeftInverse R F)
    (n8 : F '' Δ = convexHull ℝ (t : Set E)) (base : Set E)
    (hbase : F '' segment ℝ (0, 0) (1, 0) = base) :
    let I := {C : G.lJ.pZ.ConnectedComponent //
      (∃ v : C, (G.lJ.pZ.neighborSet v.val).ncard = 1) ∧
      Subtype.val '' {v : G.vertices | v ∈ C.supp ∧
          (G.lJ.pZ.neighborSet v).ncard = 1} ⊆ base}
    ∀ (n : I → ℕ) (P : ∀ i, Polygon V (n i + 3)) (u v : I → V),
      (∀ i, (P i).vH) → (∀ i, Function.Injective (P i)) →
      (∀ i j, 0 ≤ (P i j).2) →
      (∀ i, (P i).boundary ℝ =
        R '' i.val.toSimpleGraph.akK (fun v => (v.val : E)) ∪
          segment ℝ (u i) (v i)) →
      (∀ i, c8 ℝ
        (R '' i.val.toSimpleGraph.akK (fun v => (v.val : E))) {u i, v i}) →
      (∀ i, (R '' i.val.toSimpleGraph.akK (fun v => (v.val : E))) ∩ Z =
        {u i, v i}) →
      (∀ i, closure (P i).inside ⊆ Δ) →
      ∀ i, (u i).1 < (v i).1 →
        Disjoint (P i).inside (⋃ j, (P j).boundary ℝ) →
        (R '' G.space) ∩ segment ℝ (u i) (v i) = {u i, v i} := by
  classical
  intro I n P u v hP hi hup fq hA hAz cEd i huv hinner
  let κ := G.lJ.pZ.ConnectedComponent
  let C : κ → Set E := fun k => k.toSimpleGraph.akK (fun v => (v.val : E))
  let B : κ → Set V := fun k => R '' C k
  obtain ⟨hcover, hdis, ctp⟩ :=
    G.kcZ hG hdim t ht hind hsub hfinite hinterior ayC
  have hCG (k : κ) : C k ⊆ G.space :=
    fun x hx => hcover.symm.subset (mem_iUnion.mpr ⟨k, hx⟩)
  have hFR (x : E) (hx : x ∈ convexHull ℝ (t : Set E)) : F (R x) = x := by
    obtain ⟨z, _, rfl⟩ := n8.symm.subset hx
    rw [hRF z]
  have hRi : InjOn R G.space := by
    intro x hx y hy hxy
    have hh := congrArg F hxy
    rwa [hFR x (hsub hx), hFR y (hsub hy)] at hh
  have hRΔ (x : E) (hx : x ∈ convexHull ℝ (t : Set E)) : R x ∈ Δ := by
    obtain ⟨z, hz, rfl⟩ := n8.symm.subset hx
    rwa [hRF z]
  have hBD (k : κ) : B k ⊆ Δ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hRΔ x (hsub (hCG k hx))
  have avM : Pairwise fun k l => Disjoint (B k) (B l) := by
    intro k l hkl
    apply disjoint_left.mpr
    rintro z ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
    have he := hRi (hCG k hx) (hCG l hy) (hxz.trans hyz.symm)
    exact disjoint_left.mp (hdis hkl) hx (he.symm ▸ hy)
  have aCk (k : κ) : B k ∩ frontier Δ =
      R '' (C k ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set E))) := by
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      exact ⟨x, ⟨hx, (fsX F R hRF n8
        (hsub (hCG k hx))).mp hz⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hf⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (fsX F R hRF n8
        (hsub (hCG k hx))).mpr hf⟩
  have ddM (x : E) (hx : x ∈ convexHull ℝ (t : Set E)) : R x ∈ Z ↔ x ∈ base := by
    constructor
    · intro hz
      exact hbase.subset ⟨R x, mHu.subset ⟨hRΔ x hx, hz⟩, hFR x hx⟩
    · intro brx
      obtain ⟨z, hz, rfl⟩ := hbase.symm.subset brx
      rw [hRF z]
      exact (mHu.symm.subset hz).2
  have ae0 (k : κ) := G.iNi
    hdim t ht hind hsub hfinite hinterior ayC k
  have hret (k : κ) :
      ((B k ∩ frontier Δ).Nonempty ∧ B k ∩ frontier Δ ⊆ Z) ↔
        (∃ v : k, (G.lJ.pZ.neighborSet v.val).ncard = 1) ∧
        Subtype.val '' {v : G.vertices | v ∈ k.supp ∧
          (G.lJ.pZ.neighborSet v).ncard = 1} ⊆ base := by
    constructor
    · rintro ⟨⟨z, hz⟩, mJ⟩
      obtain ⟨x, hx, _⟩ := (aCk k).subset hz
      obtain ⟨w, hw, _⟩ := (ae0 k).subset hx
      refine ⟨⟨⟨w, hw.1⟩, hw.2⟩, ?_⟩
      intro x hx
      have hxc := (ae0 k).symm.subset hx
      exact (ddM x (hsub (hCG k hxc.1))).mp
        (mJ ((aCk k).symm.subset ⟨x, hxc, rfl⟩))
    · rintro ⟨⟨w, hw⟩, b0P⟩
      have hwf := (ae0 k).symm.subset ⟨w.val, ⟨w.property, hw⟩, rfl⟩
      refine ⟨⟨R (w.val : E), (aCk k).symm.subset ⟨w.val, hwf, rfl⟩⟩, ?_⟩
      intro z hz
      obtain ⟨x, hx, rfl⟩ := (aCk k).subset hz
      exact (ddM x (hsub (hCG k hx.1))).mpr (b0P ((ae0 k).subset hx))
  let J := {k : κ // (B k ∩ frontier Δ).Nonempty ∧ B k ∩ frontier Δ ⊆ Z}
  let e : J ≃ I := Equiv.subtypeEquivRight hret
  have alR (k : κ) :
      (∃ a b, c8 ℝ (B k) {a, b} ∧ B k ∩ frontier Δ = {a, b}) ∨
        B k ⊆ interior Δ := by
    rcases ctp k with ⟨m, f, _, hball, lW, _⟩ | ⟨m, Q, _, _, hQ, hQi⟩
    · left
      have bkM := (lW ▸ hball).affine_image R (hRi.mono (hCG k))
      refine ⟨R ((f 0).val : E), R ((f (Fin.last (m + 1))).val : E), ?_, ?_⟩
      · simpa only [image_insert_eq, image_singleton] using bkM
      · rw [aCk k, lW, image_insert_eq, image_singleton]
    · right
      rintro _ ⟨x, hx, rfl⟩
      have hxi := hQi (hQ.symm.subset hx)
      by_contra hnot
      have hxf := (fsX F R hRF n8
        (hsub (hCG k hx))).mp ⟨subset_closure (hRΔ x (hsub (hCG k hx))), hnot⟩
      rw [← intrinsicClosure_sdiff_intrinsicInterior] at hxf
      exact hxf.2 hxi
  have c8L : Disjoint (P (e (e.symm i))).inside (⋃ j : J, (P (e j)).boundary ℝ) := by
    rw [e.apply_symm_apply]
    exact hinner.mono_right (iUnion_subset fun j => subset_iUnion
      (fun k : I => (P k).boundary ℝ) (e j))
  have akj := Polygon.aayz B hBD avM alR
    (fun z hz => ((b7C z).mp hz).2.1) aayB
    (fun j : J => n (e j)) (fun j => P (e j)) (fun j => u (e j)) (fun j => v (e j))
    (fun j => hP (e j)) (fun j => hi (e j)) (fun j => hup (e j))
    (fun j => fq (e j)) (fun j => hA (e j)) (fun j => hAz (e j))
    (fun j => cEd (e j)) (e.symm i) (by simpa only [e.apply_symm_apply] using huv) c8L
  have dfV : (⋃ k, B k) = R '' G.space := by
    rw [hcover, image_iUnion]
  simpa only [dfV, e.apply_symm_apply] using akj
end PoincareMT.aY
end
section
open Set Geometry Geometry.dgc
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem aaLt
    {X E F ι κ : Type*} [Qd X] [Fintype κ]
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
    {e : ι → Qb X V3} {R B : Set X}
    (N : SimplicialComplex ℝ E) (hN : N.faces.Finite)
    (c : E × ℝ → X) (hc : e5 e c (N.space ×ˢ I))
    (hci : InjOn c (N.space ×ˢ I)) (hcR : MapsTo c (N.space ×ˢ I) R)
    (HB : N.space ≃ₜ B)
    (hc0 : ∀ x : N.space, c ((x : E), 0) = HB x)
    (f : X → F)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hfi : InjOn f R) (K : SimplicialComplex ℝ F) (hK : K.faces.Finite)
    (H : R ≃ₜ K.space) (hH : ∀ x : R, (H x : F) = f x)
    {δ : ℝ} (hδ : δ ≤ 1)
    (hopen : ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      IsOpen ((Subtype.val : R → X) ⁻¹' (c '' (N.space ×ˢ Ico 0 ε)))) :
    ∃ (g : (F × (κ → ℝ)) × ℝ → F × (κ → ℝ))
      (G : ((lift '' (f '' B)) ×ˢ I : Set ((F × (κ → ℝ)) × ℝ)) ≃ₜ
        g '' ((lift '' (f '' B)) ×ˢ I)),
      G.f8 ∧ (∀ z, (G z : F × (κ → ℝ)) = g z) ∧
      MapsTo g ((lift '' (f '' B)) ×ˢ I) (lift '' K.space) ∧
      (∀ x ∈ lift '' (f '' B), g (x, 0) = x) ∧
      (∀ z ∈ (lift '' (f '' B)) ×ˢ I, g z ∈ lift '' (f '' B) ↔ z.2 = 0) ∧
      (∀ (x : N.space) (r : I),
        g (lift (f (HB x)), (r : ℝ)) = lift (f (c ((x : E), (r : ℝ))))) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ δ →
        IsOpen ((Subtype.val : (lift '' K.space : Set (F × (κ → ℝ))) → F × (κ → ℝ)) ⁻¹'
          (g '' ((lift '' (f '' B)) ×ˢ Ico 0 ε))) := by
  classical
  let L : F →ᴬ[ℝ] F × (κ → ℝ) :=
    (ContinuousAffineMap.id ℝ F).prod (ContinuousAffineMap.const ℝ F 0)
  have hL : fF L K.space :=
    ⟨K, hK, rfl, K.wY L⟩
  obtain ⟨HL, hHL, hHLv⟩ := hL.akI
    (fun _ _ _ _ h => congrArg Prod.fst h)
  let cg8 : R ≃ₜ (lift '' K.space : Set (F × (κ → ℝ))) := H.trans HL
  let flift : X → F × (κ → ℝ) := fun x => lift (f x)
  have fE0 : ∀ i, k7 (flift ∘ (e i).symm) (e i).target := by
    intro i
    exact (hf i).prod_mk (adV
      (ContinuousAffineMap.const ℝ V3 (0 : κ → ℝ)) (e i).open_target)
  have aaLz : InjOn flift R := fun x hx y hy h => hfi hx hy (congrArg Prod.fst h)
  have joD (x : R) : (cg8 x : F × (κ → ℝ)) = flift x := by
    change (HL (H x) : F × (κ → ℝ)) = _
    rw [hHLv, hH]
    rfl
  obtain ⟨D, hD, hD0, hDx, bLP⟩ := aaqv
    N hN c hc hci hcR flift fE0 aaLz cg8 joD hδ hopen
  have hbase : (fun x => flift (c (x, 0))) '' N.space =
      (lift '' (f '' B) : Set (F × (κ → ℝ))) := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      change flift (c (x, 0)) ∈ lift '' (f '' B)
      rw [hc0 ⟨x, hx⟩]
      exact mem_image_of_mem lift (mem_image_of_mem f (HB ⟨x, hx⟩).property)
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      let y := HB.symm ⟨x, hx⟩
      refine ⟨y, y.property, ?_⟩
      change flift (c ((y : E), 0)) = flift x
      rw [hc0 y]
      exact congrArg flift (congrArg Subtype.val (HB.apply_symm_apply ⟨x, hx⟩))
  let D' := (Homeomorph.setCongr (congrArg (fun A : Set (F × (κ → ℝ)) => A ×ˢ I)
    hbase.symm)).trans D
  have hD' : D'.f8 := hD.setCongr (congrArg (fun A : Set (F × (κ → ℝ)) => A ×ˢ I)
    hbase) rfl
  have hD'0 (x : (lift '' (f '' B) : Set (F × (κ → ℝ)))) :
      (D' ⟨((x : F × (κ → ℝ)), 0), ⟨x.property, le_rfl, zero_le_one⟩⟩ : F × (κ → ℝ)) = x :=
    hD0 ⟨x, hbase.symm.subset x.property⟩
  obtain ⟨g, G, hG, hGv, hgs, hg0, hgB, hgD, hgJ⟩ := hD'.aaLB hD'0
  refine ⟨g, G, hG, hGv, ?_, hg0, hgB, ?_, ?_⟩
  · intro z hz
    have hmem := hgs.subset (mem_image_of_mem g hz)
    obtain ⟨w, hw, hweq⟩ := hmem
    rw [← hweq]
    change flift (c w) ∈ lift '' K.space
    exact joD ⟨c w, hcR hw⟩ ▸ (cg8 ⟨c w, hcR hw⟩).property
  · intro x r
    have hp : lift (f (HB x)) ∈ (lift '' (f '' B) : Set (F × (κ → ℝ))) :=
      mem_image_of_mem lift (mem_image_of_mem f (HB x).property)
    rw [hgD ⟨(lift (f (HB x)), (r : ℝ)), ⟨hp, r.property⟩⟩]
    change (D ⟨(flift (HB x), (r : ℝ)), _⟩ : F × (κ → ℝ)) = _
    have hv := hDx x r
    simpa only [hc0 x] using hv
  · intro ε hε hεδ
    have ht : I ∩ Iio ε = Ico 0 ε := by
      ext r
      exact ⟨fun h => ⟨h.1.1, h.2⟩,
        fun h => ⟨⟨h.1, h.2.le.trans (hεδ.trans hδ)⟩, h.2⟩⟩
    rw [← ht, hgJ]
    have heq : (fun z => (D' z : F × (κ → ℝ))) '' {z | (z : (F × (κ → ℝ)) × ℝ).2 ∈ Iio ε} =
        (fun z => (D z : F × (κ → ℝ))) '' {z | (z : (F × (κ → ℝ)) × ℝ).2 < ε} := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, ⟨hbase.symm.subset z.property.1, z.property.2⟩⟩, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, ⟨hbase.subset z.property.1, z.property.2⟩⟩, hz, rfl⟩
    rw [heq]
    exact bLP ε hε hεδ
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace Set
local notation "V3" => (Fin 3 → ℝ)
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.mNL
    {d q a r : Set E} (hd : c8 V3 d q)
    (ha : c8 V3 a r) (had : a ⊆ d) :
    IsOpen ((Subtype.val : d → E) ⁻¹' (a \ r)) := by
  obtain ⟨e, he, _⟩ := hd.aXz (ContinuousLinearEquiv.refl ℝ V3)
  obtain ⟨f, hf, hval⟩ := he
  have hfi : InjOn f d := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((hval ⟨x, hx⟩).trans (hxy.trans (hval ⟨y, hy⟩).symm))))
  have hfa := ha.aqT hf had hfi
  have hopen : IsOpen ((f '' a) \ (f '' r)) := by
    rw [← hfa.aYn rfl]
    exact isOpen_interior
  have heq : (fun x : d => (e x : V3)) ⁻¹' ((f '' a) \ (f '' r)) =
      (Subtype.val : d → E) ⁻¹' (a \ r) := by
    ext x
    have hm (s : Set E) (hs : s ⊆ d) : (e x : V3) ∈ f '' s ↔ (x : E) ∈ s := by
      rw [hval x]
      constructor
      · rintro ⟨y, hy, hyx⟩
        exact hfi (hs hy) x.property hyx ▸ hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    exact and_congr (hm a had) (not_congr (hm r (ha.1.trans had)))
  rw [← heq]
  exact hopen.preimage (continuous_subtype_val.comp e.continuous)
theorem c8.qZL
    {b d q a r : Set E} (hb : c8 V3 b q)
    (hd : c8 V3 d q) (hinter : b ∩ d = q)
    (ha : c8 V3 a r) (had : a ⊆ d \ q) :
    IsOpen ((Subtype.val : (b ∪ d : Set E) → E) ⁻¹' (a \ r)) := by
  obtain ⟨U, hU, hUd⟩ := isOpen_induced_iff.mp
    (hd.mNL ha (had.trans sdiff_subset))
  have heq : (Subtype.val : (b ∪ d : Set E) → E) ⁻¹' (U \ b) =
      (Subtype.val : (b ∪ d : Set E) → E) ⁻¹' (a \ r) := by
    ext x
    constructor
    · rintro ⟨hxU, hxb⟩
      have hxd : (x : E) ∈ d := x.property.resolve_left hxb
      exact (Set.ext_iff.mp hUd ⟨x, hxd⟩).mp hxU
    · intro hx
      have hxd := (had hx.1).1
      refine ⟨(Set.ext_iff.mp hUd ⟨x, hxd⟩).mpr hx, ?_⟩
      intro hxb
      exact (had hx.1).2 (hinter ▸ And.intro hxb hxd)
  rw [← heq]
  exact (hU.sdiff hb.isCompact.isClosed).preimage continuous_subtype_val
open Geometry.aSp
end Set
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
theorem aakN
    (T : P3 ≃ᴬ[ℝ] V3)
    {D rim : Set (ℝ × ℝ)} (hD : c8 (ℝ × ℝ) D rim)
    (e : D ≃ₜ D) (he : e.f8)
    (hfix : ∀ x : D, (x : ℝ × ℝ) ∈ rim → e x = x)
    {r : ℝ} (hr : 0 < r) :
    ∃ G : V3 ≃ₜ V3,
      G.toOpenPartialHomeomorph ∈ jz V3 ∧
      (∀ x : D, G (T ((x : ℝ × ℝ), 0)) = T ((e x : ℝ × ℝ), 0)) ∧
      (∀ y ∉ interior (T '' (D ×ˢ Icc (-r) r)), G y = y) ∧
      ∀ (K : SimplicialComplex ℝ V3), K.faces.Finite →
        fF (G : V3 → V3) K.space := by
  obtain ⟨H, hH, a92, auH, _⟩ :=
    hD.aakX e he hfix hr
  let S := D ×ˢ Icc (-r) r
  let bd := (rim ×ˢ Icc (-r) r) ∪ (D ×ˢ {-r, r})
  have hS : c8 P3 S bd :=
    hD.prod (aa2 (show -r < r by linarith))
  have hC := hS.affine_image T.toContinuousAffineMap T.injective.injOn
  have aay6 := hS
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := aay6
  have hT : fF (T : P3 → V3) S :=
    ⟨K, hK, hKs, K.wY T.toContinuousAffineMap⟩
  obtain ⟨J, hJ, aPL⟩ := hT.akI T.injective.injOn
  have cU0 (x : T '' S) : (J.symm x : P3) = T.symm x := by
    apply T.injective
    rw [T.apply_symm_apply]
    have h := aPL (J.symm x)
    rw [J.apply_symm_apply] at h
    exact h.symm
  let P := J.symm.trans (H.trans J)
  have hP : P.f8 := hJ.symm.trans (hH.trans hJ)
  have ba3 (x : T '' S) (hx : (x : V3) ∈ T '' bd) : P x = x := by
    have hy : (J.symm x : P3) ∈ bd := by
      obtain ⟨y, hy, hxy⟩ := hx
      rw [cU0, ← hxy, T.symm_apply_apply]
      exact hy
    have fq : (J.symm x : P3).1 ∈ rim ∨
        (J.symm x : P3).2 = -r ∨ (J.symm x : P3).2 = r := by
      rcases hy with hy | hy
      · exact Or.inl hy.1
      · exact Or.inr (by simpa only [mem_insert_iff, mem_singleton_iff] using hy.2)
    change J (H (J.symm x)) = x
    rw [auH _ fq, J.apply_symm_apply]
  obtain ⟨G, hGC, anQ, kdO, anu⟩ :=
    hC.aay7 (by simp [Module.finrank_prod]) P hP ba3
  refine ⟨G, anu, ?_, anQ, kdO⟩
  intro x
  let z : S := ⟨((x : ℝ × ℝ), 0), x.property, by linarith, hr.le⟩
  let y : T '' S := ⟨T z, z, z.property, rfl⟩
  have hy : J.symm y = z := by
    apply Subtype.ext
    rw [cU0]
    exact T.symm_apply_apply z
  have hval : (P y : V3) = T ((e x : ℝ × ℝ), 0) := by
    change (J (H (J.symm y)) : V3) = _
    rw [aPL, hy]
    change T (H z : P3) = _
    rw [a92 x]
  exact (hGC y).trans hval
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aayN
    {E X : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qd X]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {s a : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (ha : a ∈ K.faces) (ha3 : a.card ≤ 3) (hne : a ≠ s)
    (Q : Qb X V3) (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    {x : V3} (hx : x ∈ convexHull ℝ (A '' (s : Set E)))
    (hxa : Q.symm x ∈ g '' convexHull ℝ (a : Set E)) :
    x ∈ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E))) := by
  have hAi : InjOn A (convexHull ℝ (s : Set E)) := by
    intro u hu v hv heq
    exact hgi (K.convexHull_subset_space hs hu) (K.convexHull_subset_space hs hv)
      (Q.injOn (hmap hu) (hmap hv) ((hA hu).trans (heq.trans (hA hv).symm)))
  obtain ⟨u, hu, rfl⟩ := (A.toAffineMap.image_convexHull (s : Set E)).symm.subset hx
  have hQu : Q.symm (A u) = g u := by rw [← hA hu]; exact Q.left_inv (hmap hu)
  change Q.symm (A u) ∈ _ at hxa
  rw [hQu] at hxa
  obtain ⟨v, hv, heq⟩ := hxa
  have hvu : v = u := hgi (K.convexHull_subset_space ha hv)
    (K.convexHull_subset_space hs hu) heq
  have huint : u ∉ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
    intro hint
    have hsub := K.aIr hs ha hint (hvu ▸ hv)
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have etN : u ∈ intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) := by
    rw [← intrinsicClosure_sdiff_intrinsicInterior]
    exact ⟨subset_intrinsicClosure hu, huint⟩
  have cLJ := A.toAffineMap.bYI
    (convex_convexHull ℝ _) (K.nonempty_of_mem_faces hs).to_set.convexHull hAi
  change A.toAffineMap u ∈ intrinsicFrontier ℝ (convexHull ℝ (A.toAffineMap '' (s : Set E)))
  rw [← A.toAffineMap.image_convexHull]
  rw [A.toAffineMap.dtp _ cLJ]
  exact mem_image_of_mem A etN
theorem qOO
    {E X : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qd X] [T2Space X]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hgc : Qj g K.space) (hgi : InjOn g K.space)
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (Q : Qb X V3) (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    (J : SimplicialComplex ℝ V3) (hJ : J.faces.Finite) (hJQ : J.space ⊆ Q.target)
    {Z : Set V3} (hZ : IsClosed Z)
    (cW : frontier J.space ⊆ Z)
    (fq : intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E))) ⊆ Z) :
    ∃ C : Set V3, IsClosed C ∧ Z ⊆ C ∧ frontier J.space ⊆ C ∧
      (J.space ∩ Q.symm ⁻¹' (⋃ a ∈ K.faces, ⋃ (_ : a.card ≤ 3), ⋃ (_ : a ≠ s),
        g '' convexHull ℝ (a : Set E))) ⊆ C ∧
      C ∩ convexHull ℝ (A '' (s : Set E)) = Z ∩ convexHull ℝ (A '' (s : Set E)) := by
  classical
  let F : Set X := ⋃ a ∈ K.faces, ⋃ (_ : a.card ≤ 3), ⋃ (_ : a ≠ s),
    g '' convexHull ℝ (a : Set E)
  have hF : IsClosed F := hK.isClosed_biUnion fun a ha => isClosed_iUnion_of_finite
    fun _ => isClosed_iUnion_of_finite fun _ =>
      ((a.finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn
        (hgc.mono (K.convexHull_subset_space ha))).isClosed
  let C := Z ∪ (J.space ∩ Q.symm ⁻¹' F)
  have hC : IsClosed C := hZ.union ((Q.symm.continuousOn.mono hJQ).preimage_isClosed_of_isClosed
    (J.adC hJ).isClosed hF)
  refine ⟨C, hC, subset_union_left, cW.trans subset_union_left, subset_union_right, ?_⟩
  ext x
  constructor
  · rintro ⟨hxC, hxt⟩
    rcases hxC with hxZ | hxF
    · exact ⟨hxZ, hxt⟩
    · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hxF.2
      obtain ⟨ha3, hxa⟩ := mem_iUnion.mp hxa
      obtain ⟨hne, hxa⟩ := mem_iUnion.mp hxa
      exact ⟨fq (aayN
        K g hgi hs hs3 ha ha3 hne Q A hmap hA hxt hxa), hxt⟩
  · exact fun hx => ⟨Or.inl hx.1, hx.2⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E X ι : Type*} [Qa E] [Qc ℝ E]
  [Qe E] [Qd X] [T2Space X]
local notation "V3" => (Fin 3 → ℝ)
private theorem aaoA
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {p q x : E} (hpq : p ≠ q) (he : ({p, q} : Finset E) ∈ K.faces)
    (hx : x ∈ openSegment ℝ p q) :
    x ∈ intrinsicInterior ℝ (convexHull ℝ (({p, q} : Finset E) : Set E)) := by
  have hxh : x ∈ convexHull ℝ (({p, q} : Finset E) : Set E) := by
    simpa only [Finset.coe_pair, convexHull_pair] using
      openSegment_subset_segment ℝ p q hx
  obtain ⟨a, ha, hxa⟩ :=
    K.aYl hK (K.convexHull_subset_space he hxh)
  have hsub : a ⊆ {p, q} := K.aIr ha he hxa hxh
  have heq : a = {p, q} := by
    by_contra hne
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    have hpair : ({p, q} : Finset E).card = 2 := by simp [hpq]
    have hpos := (K.nonempty_of_mem_faces ha).card_pos
    have hcard : a.card = 1 := by omega
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
    have hxz : x = z := by
      simpa only [hz, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff]
        using intrinsicInterior_subset hxa
    have hzp : z = p ∨ z = q := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        hsub (hz.symm ▸ Finset.mem_singleton_self z)
    rcases hzp with h | h
    · exact hpq ((left_mem_openSegment_iff).mp ((hxz.trans h) ▸ hx))
    · exact hpq ((right_mem_openSegment_iff).mp ((hxz.trans h) ▸ hx))
  exact heq ▸ hxa
theorem qME
    (K M : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hMK : M ≤ K)
    (g : E → X) (hgc : Qj g K.space) (hgi : InjOn g K.space)
    (Z : Set X) (hZ : IsClosed Z)
    (hmark : ∀ x ∈ K.space, g x ∈ Z ↔ x ∈ M.space)
    (p q : E) (hpq : p ≠ q) (cwk : ({p, q} : Finset E) ∈ K.faces)
    (iMo : ({p, q} : Finset E) ∉ M.faces) :
    ∃ U : Set X, IsOpen U ∧ MapsTo g (openSegment ℝ p q) U ∧
      Disjoint U Z ∧ Disjoint U (g '' K.vertices) ∧
      ∀ a ∈ K.faces, a.card = 2 → a ≠ {p, q} →
        Disjoint U (g '' convexHull ℝ (a : Set E)) := by
  classical
  let T : Set (Finset E) := {a | a ∈ K.faces ∧ a.card = 2 ∧ a ≠ {p, q}}
  have hT : T.Finite := hK.subset (fun _ ha => ha.1)
  have hV : K.vertices.Finite := by
    rw [K.vertices_eq]
    exact hK.biUnion (fun a _ => a.finite_toSet)
  let C := (g '' K.vertices) ∪ ⋃ a ∈ T, g '' convexHull ℝ (a : Set E)
  have hC : Qg C := (hV.image g).isCompact.union
    (hT.isCompact_biUnion fun a ha =>
      (a.finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn
        (hgc.mono (K.convexHull_subset_space ha.1)))
  have acW : segment ℝ p q ⊆ K.space := by
    simpa only [Finset.coe_pair, convexHull_pair] using K.convexHull_subset_space cwk
  let U := Zᶜ ∩ Cᶜ
  refine ⟨U, hZ.isOpen_compl.inter hC.isClosed.isOpen_compl, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hxK := acW (openSegment_subset_segment ℝ p q hx)
    have hxi := aaoA K hK hpq cwk hx
    refine ⟨?_, ?_⟩
    · intro hxZ
      obtain ⟨a, ha, hxa⟩ := mem_space_iff.mp ((hmark x hxK).mp hxZ)
      have hsub := K.aIr cwk (hMK ha) hxi hxa
      exact iMo (M.down_closed ha hsub (Finset.insert_nonempty _ _))
    · intro hxC
      rcases hxC with ⟨y, hy, hgy⟩ | hxC
      · have hyx := hgi (K.vertices_subset_space hy) hxK hgy
        have hxv : x ∈ K.vertices := hyx ▸ hy
        have hxp : x = p ∨ x = q := by
          simpa only [Finset.mem_insert, Finset.mem_singleton] using
            (K.vertex_mem_convexHull_iff hxv cwk).mp (intrinsicInterior_subset hxi)
        rcases hxp with rfl | rfl
        · exact hpq (left_mem_openSegment_iff.mp hx)
        · exact hpq (right_mem_openSegment_iff.mp hx)
      · obtain ⟨a, ha, y, hy, hgy⟩ := mem_iUnion₂.mp hxC
        have hyx := hgi (K.convexHull_subset_space ha.1 hy) hxK hgy
        have hsub := K.aIr cwk ha.1 hxi (hyx ▸ hy)
        have hcard : a.card ≤ ({p, q} : Finset E).card := by simp [ha.2.1, hpq]
        exact ha.2.2 (Finset.eq_of_subset_of_card_le hsub hcard).symm
  · exact disjoint_left.mpr (fun _ hx hz => hx.1 hz)
  · exact disjoint_left.mpr (fun _ hx hv => hx.2 (Or.inl hv))
  · intro a ha hac hne
    exact disjoint_left.mpr fun _ hx hy =>
      hx.2 (Or.inr (mem_iUnion₂.mpr ⟨a, ⟨ha, hac, hne⟩, hy⟩))
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qd X] [T2Space X]
theorem mDR
    {e : ι → Qb X V3} {R D : Set X}
    (hR : Qg R) (he : j3 e R) (hDR : D ⊆ R)
    (b : adW e D (frontier D)) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3))
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 3 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : R ≃ₜ K.space) (g : (s → ℝ × V3) → R),
      Qf F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧
      (∀ a, A a ≤ K ∧ (A a).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A a).vertices) → t ∈ (A a).faces) ∧
      K.space = F '' R ∧ (A 0).space = F '' frontier R ∧
      (A 1).space = F '' D ∧ (A 2).space = F '' frontier D ∧
      (∀ x : R, (H x : s → ℝ × V3) = F x) ∧
      Qj g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      e5 e (fun z => (g z : X)) K.space ∧
      (∀ t ∈ K.faces, ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 4) ∧
      ∀ p ∈ K.vertices, ∃ B : Qb X V3,
        MapsTo (fun z => (g z : X)) (K.jZ p).space B.source ∧
        (∀ i, (e i).symm.trans B ∈ jz V3) ∧
        (K.jZ p).n9 (fun z => B (g z)) ∧
        (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) := by
  classical
  obtain ⟨s, F, K, A, H, g, hFc, hF, hK, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, abw, ac6⟩ := qMJ hR he hDR b
  have hpure : ∀ t ∈ K.faces, ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 4 :=
    gQW K hK H g hg (by
      intro p hp
      obtain ⟨B, hsource, _, n8, wD⟩ := ac6 p hp
      exact ⟨B, hsource, n8, wD⟩)
  exact ⟨s, F, K, A, H, g, hFc, hF, hK, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, abw, hpure, ac6⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qe E]
omit [FiniteDimensional ℝ E] in
theorem aaMt
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ s ∈ K.faces, s.card ≤ 2)
    (A B : E →ᵃ[ℝ] ℝ)
    (hpos : ∀ v ∈ K.vertices, 0 < A v → 0 < B v)
    (hneg : ∀ v ∈ K.vertices, A v < 0 → B v < 0)
    (hzero : ∀ v ∈ K.vertices, A v = 0 →
      v ∈ closure (K.space ∩ {x | A x < 0}) ∧
        v ∈ closure (K.space ∩ {x | 0 < A x}))
    (alO : ∀ s ∈ K.faces, s.card = 2 → ∃ v ∈ s, A v ≠ 0)
    {x : E} (hx : x ∈ K.space) (hxB : B x = 0) :
    x ∈ closure (K.space ∩ {y | B y < 0}) ∧
      x ∈ closure (K.space ∩ {y | 0 < B y}) := by
  have bx7 (v : E) (hv : v ∈ K.vertices) (hvB : B v = 0) : A v = 0 := by
    rcases lt_trichotomy (A v) 0 with hn | hz | hp
    · exact False.elim ((hneg v hv hn).ne hvB)
    · exact hz
    · exact False.elim ((hpos v hv hp).ne' hvB)
  have aaMu (s : Finset E) (hs : s ∈ K.faces)
      (hxs : x ∈ convexHull ℝ (s : Set E))
      (dYj : ∃ v ∈ s, B v < 0) (dYk : ∃ v ∈ s, 0 < B v) :
      x ∈ closure (K.space ∩ {y | B y < 0}) ∧
        x ∈ closure (K.space ∩ {y | 0 < B y}) := by
    obtain ⟨v, hv, hvB⟩ := dYj
    obtain ⟨w, hw, hwB⟩ := dYk
    have hn := (convex_convexHull ℝ (s : Set E)).egv B
      hxs (subset_convexHull ℝ _ hv) (hxB.symm ▸ hvB)
    have hp := (convex_convexHull ℝ (s : Set E)).eB0 B
      hxs (subset_convexHull ℝ _ hw) (hxB.symm ▸ hwB)
    rw [hxB] at hn hp
    exact ⟨closure_mono (inter_subset_inter_left _ (K.convexHull_subset_space hs)) hn,
      closure_mono (inter_subset_inter_left _ (K.convexHull_subset_space hs)) hp⟩
  by_cases hxv : x ∈ K.vertices
  · obtain ⟨hn, hp⟩ := hzero x hxv (bx7 x hxv hxB)
    obtain ⟨v, hxv', hvA⟩ := K.kdz
      hK A ⟨x, hxv⟩ (bx7 x hxv hxB) hp
    obtain ⟨w, hxw, hwA⟩ := K.kdz
      hK (-A) ⟨x, hxv⟩ (by simpa using congrArg Neg.neg (bx7 x hxv hxB))
      (by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using hn)
    have u6 {v : K.vertices} (ha : K.lJ.pZ.Adj ⟨x, hxv⟩ v) :
        ({x, (v : E)} : Finset E) ∈ K.faces := by
      have h := ha.2
      change ({(⟨x, hxv⟩ : K.vertices), v} : Finset K.vertices).map
        (Function.Embedding.subtype _) ∈ K.faces at h
      simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype] using h
    have hn' := (convex_segment x (w : E)).egv B
      (left_mem_segment ℝ x (w : E)) (right_mem_segment ℝ x (w : E))
      (hxB.symm ▸ hneg w w.property (by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using hwA))
    have hp' := (convex_segment x (v : E)).eB0 B
      (left_mem_segment ℝ x (v : E)) (right_mem_segment ℝ x (v : E))
      (hxB.symm ▸ hpos v v.property hvA)
    rw [hxB] at hn' hp'
    have acW (v : K.vertices) (ha : K.lJ.pZ.Adj ⟨x, hxv⟩ v) :
        segment ℝ x (v : E) ⊆ K.space := by
      simpa only [Finset.coe_pair, convexHull_pair] using K.convexHull_subset_space (u6 ha)
    exact ⟨closure_mono (inter_subset_inter_left _ (acW w hxw)) hn',
      closure_mono (inter_subset_inter_left _ (acW v hxv')) hp'⟩
  · obtain ⟨s, hs, hxs⟩ := K.aYl hK hx
    have hs2 : s.card = 2 := by
      have hlo := Finset.card_pos.mpr (K.nonempty_of_mem_faces hs)
      have hhi := hbound s hs
      have hne : s.card ≠ 1 := by
        intro h
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h
        have hxv' : x = v := by
          simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using
            intrinsicInterior_subset hxs
        exact hxv (hxv'.symm ▸ hs)
      omega
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hs2
    have hxu : x ≠ u := fun h => hxv (h.symm ▸ K.ala hs (by simp))
    have hxv' : x ≠ v := fun h => hxv (h.symm ▸ K.ala hs (by simp))
    have aPP : x ∈ openSegment ℝ u v := mem_openSegment_of_ne_left_right
      hxu.symm hxv'.symm (by simpa only [Finset.coe_pair, convexHull_pair] using
        intrinsicInterior_subset hxs)
    obtain ⟨t, ht, htx⟩ := (openSegment_eq_image_lineMap ℝ u v).symm ▸ aPP
    have djW : (1 - t) * B u + t * B v = 0 := by
      rw [← htx, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring] at hxB
      exact hxB
    have hnonzero : B u ≠ 0 ∨ B v ≠ 0 := by
      by_contra! h
      obtain ⟨z, hz, hzA⟩ := alO {u, v} hs (by simp [huv])
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hz :
        z = u ∨ z = v) with hzu | hzv
      · exact hzA (hzu ▸ bx7 u (K.ala hs (by simp)) h.1)
      · exact hzA (hzv ▸ bx7 v (K.ala hs (by simp)) h.2)
    have hsign : (B u < 0 ∧ 0 < B v) ∨ (B v < 0 ∧ 0 < B u) := by
      have ht0 := ht.1
      have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
      rcases lt_trichotomy (B u) 0 with hu | hu | hu
      · left
        refine ⟨hu, ?_⟩
        have hleft := mul_neg_of_pos_of_neg ht1 hu
        nlinarith
      · exfalso
        have hv : B v = 0 := by
          rw [hu, mul_zero, zero_add] at djW
          exact (mul_eq_zero.mp djW).resolve_left ht0.ne'
        exact hnonzero.elim (fun h => h hu) (fun h => h hv)
      · right
        refine ⟨?_, hu⟩
        have hleft := mul_pos ht1 hu
        nlinarith
    apply aaMu {u, v} hs (intrinsicInterior_subset hxs)
    · rcases hsign with h | h
      · exact ⟨u, by simp, h.1⟩
      · exact ⟨v, by simp, h.1⟩
    · rcases hsign with h | h
      · exact ⟨v, by simp, h.2⟩
      · exact ⟨u, by simp, h.2⟩
theorem aaMq
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ s ∈ K.faces, s.card ≤ 2)
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) (hPK : P.boundary ℝ = K.space)
    (A B : E →ᵃ[ℝ] ℝ)
    (hn : IsPreconnected (K.space ∩ {x | A x < 0}))
    (hp : IsPreconnected (K.space ∩ {x | 0 < A x}))
    (hpos : ∀ v ∈ K.vertices, 0 < A v → 0 < B v)
    (hneg : ∀ v ∈ K.vertices, A v < 0 → B v < 0)
    (hzero : ∀ v ∈ K.vertices, A v = 0 →
      v ∈ closure (K.space ∩ {x | A x < 0}) ∧
        v ∈ closure (K.space ∩ {x | 0 < A x}))
    (alO : ∀ s ∈ K.faces, s.card = 2 → ∃ v ∈ s, A v ≠ 0)
    (dYj : ∃ v ∈ K.vertices, A v < 0)
    (dYk : ∃ v ∈ K.vertices, 0 < A v) :
    (K.space ∩ {x | B x = 0}).ncard = 2 := by
  have hpg := K.gSF hK A B hp
    hpos hneg (fun v hv hz => (hzero v hv hz).2)
  have hng := K.gSF hK (-A) (-B)
    (by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using hn)
    (by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using hneg)
    (by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_lt_zero] using hpos)
    (by intro v hv hz
        simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using
          (hzero v hv (neg_eq_zero.mp hz)).1)
  have hnB := K.kfn (-B) hng
  have hpB := K.kfn B hpg
  rw [← hPK]
  apply P.qU1 hP hinj B
    B.continuous_of_finiteDimensional.continuousOn
  · simpa only [hPK, AffineMap.coe_neg, Pi.neg_apply, neg_pos] using hnB
  · simpa only [hPK] using hpB
  · intro x hx hxB
    simpa only [hPK] using K.aaMt
      hK hbound A B hpos hneg hzero alO (hPK.subset hx) hxB
  · obtain ⟨v, hv, hvA⟩ := dYj
    exact ⟨v, hPK.symm.subset (K.vertices_subset_space hv), hneg v hv hvA⟩
  · obtain ⟨v, hv, hvA⟩ := dYk
    exact ⟨v, hPK.symm.subset (K.vertices_subset_space hv), hpos v hv hvA⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  (K L : SimplicialComplex ℝ E) [Fintype K.faces]
local notation "I" => Icc (0 : ℝ) 1
structure cwo where
  map : Finset E → ℝ → E
  afd : ∀ s ∈ L.faces, s.card = 3 → fF (map s) I
  injective : ∀ s ∈ L.faces, s.card = 3 → InjOn (map s) I
  image_eq : ∀ s ∈ L.faces, s.card = 3 → map s '' I = (K.m6 s).space
  central : ∀ s ∈ L.faces, s.card = 3 → map s 0 = s.centroid ℝ id
  boundary : ∀ s ∈ L.faces, s.card = 3 → ∀ r ∈ I, map s r ∈ L.space ↔ r = 0
  formula : ∀ s ∈ L.faces, s.card = 3 → ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4 ∧
    ∀ r ∈ I, map s r = AffineMap.lineMap (s.centroid ℝ id) (t.centroid ℝ id) r
theorem mEJ [Finite L.faces] (hLK : L ≤ K)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
    (fq : ∀ s ∈ L.faces, ∃ t ∈ L.faces, s ⊆ t ∧ t.card = 3)
    (bGX : ∀ s ∈ L.faces, s.card = 3 →
      {t | t ∈ K.faces ∧ t.card = 4 ∧ s ⊆ t}.ncard = 1) :
    Nonempty (cwo K L) := by
  classical
  let S := {s : Finset E // s ∈ L.faces ∧ s.card = 3}
  have hex (s : S) : ∃ f : ℝ → E, fF f I ∧ InjOn f I ∧
      f '' I = (K.m6 s).space ∧ f 0 = s.val.centroid ℝ id ∧
      (∀ r ∈ I, f r ∈ L.space ↔ r = 0) ∧
      ∃ t ∈ K.faces, s.val ⊆ t ∧ t.card = 4 ∧ ∀ r ∈ I,
        f r = AffineMap.lineMap (s.val.centroid ℝ id) (t.centroid ℝ id) r := by
    obtain ⟨t, ht, hst, htc, J, hJ, hval, kZ⟩ :=
      K.qPN L hLK hpure fq bGX
        s.property.1 s.property.2
    obtain ⟨f, hf, hJf⟩ := hJ
    have oA (r : ℝ) (hr : r ∈ I) :
        f r = AffineMap.lineMap (s.val.centroid ℝ id) (t.centroid ℝ id) r :=
      (hJf ⟨r, hr⟩).symm.trans (hval ⟨r, hr⟩)
    refine ⟨f, hf, ?_, ?_, ?_, ?_, t, ht, hst, htc, oA⟩
    · intro r hr q hq he
      have he' : J ⟨r, hr⟩ = J ⟨q, hq⟩ := by
        apply Subtype.ext
        exact (hJf ⟨r, hr⟩).trans (he.trans (hJf ⟨q, hq⟩).symm)
      exact congrArg Subtype.val (J.injective he')
    · ext y
      constructor
      · rintro ⟨r, hr, rfl⟩
        rw [← hJf ⟨r, hr⟩]
        exact (J ⟨r, hr⟩).property
      · intro hy
        refine ⟨J.symm ⟨y, hy⟩, (J.symm ⟨y, hy⟩).property, ?_⟩
        rw [← hJf, J.apply_symm_apply]
    · simpa only [AffineMap.lineMap_apply_zero] using oA 0 ⟨le_rfl, zero_le_one⟩
    · intro r hr
      rw [← hJf ⟨r, hr⟩]
      exact kZ ⟨r, hr⟩
  choose F hF hi him h0 hb oA using hex
  let f : Finset E → ℝ → E := fun s =>
    if h : s ∈ L.faces ∧ s.card = 3 then F ⟨s, h⟩ else fun _ => 0
  have hval (s : S) : f s = F s := by
    simp only [f, dif_pos s.property]
    rfl
  refine ⟨⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact hF ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact hi ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact him ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact h0 ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact hb ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact oA ⟨s, hs, hc⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V" => (ℝ × ℝ)
local notation "Z" => (Prod.snd : V → ℝ) ⁻¹' ({0} : Set ℝ)
theorem mDT {W : Set V} {a b : V}
    (hW : c8 ℝ W {a, b}) (hab : a ≠ b)
    (hup : ∀ x ∈ W, 0 ≤ x.2) (mJ : W ∩ Z = {a, b}) :
    ∃ (n : ℕ) (P : Polygon V (n + 3)),
      P.vH ∧ Function.Injective P ∧
      (∀ i, 0 ≤ (P i).2) ∧ P.boundary ℝ = W ∪ segment ℝ a b ∧
      c8 V (closure P.inside) (W ∪ segment ℝ a b) ∧
      Qg (closure P.inside) ∧
      closure P.inside ∩ Z = segment ℝ a b ∧
      ∀ C : Set V, Convex ℝ C → W ⊆ C → closure P.inside ⊆ C := by
  obtain ⟨n, p, hp, hp0, hp1, hpW, hinter, _⟩ :=
    hW.qPQ hab
  obtain ⟨P, hP, hi, hPu, fq⟩ :=
    Polygon.qPM (n := n + 2) p hp hinter
      (by simpa only [hpW, hp0, hp1] using mJ)
      (fun i => hup _ (hpW ▸ Polygon.dtn p i))
  have hbd : P.boundary ℝ = W ∪ segment ℝ a b := by
    simpa only [hpW, hp0, hp1] using fq
  refine ⟨n + 2, P, hP, hi, hPu, hbd, ?_, P.iNp hP hi,
    P.kcf hP hi hPu hbd mJ, ?_⟩
  · rw [← hbd]
    exact P.aK1 hP hi
  · intro C hC hWC
    apply P.c4B hP hi hC
    rintro _ ⟨i, rfl⟩
    rcases hbd ▸ P.aWK i with hx | hx
    · exact hWC hx
    · exact hC.segment_subset (hWC (hW.1 (by simp))) (hWC (hW.1 (by simp))) hx
end PoincareMT.aY
end
section
set_option autoImplicit true
noncomputable section
open Set Geometry Metric
namespace PoincareMT.aY
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem mK8
    (K : SimplicialComplex ℝ E) {D C : Set E}
    (hD : IsClosed D) (hC : IsClosed C) (hdis : Disjoint D C)
    (hcover : K.space ⊆ D ∪ C) {s : Finset E} (hs : s ∈ K.faces)
    (nZ : (convexHull ℝ (s : Set E) ∩ D).Nonempty) :
    convexHull ℝ (s : Set E) ⊆ D := by
  intro x hx
  by_contra hn
  have hxC := (hcover (SimplicialComplex.convexHull_subset_space hs hx)).resolve_left hn
  obtain ⟨y, _, hyD, hyC⟩ := isPreconnected_closed_iff.mp
    (convex_convexHull ℝ (s : Set E)).isPreconnected D C hD hC
      ((SimplicialComplex.convexHull_subset_space hs).trans hcover) nZ ⟨x, hx, hxC⟩
  exact disjoint_left.mp hdis hyD hyC
theorem aaMX
    (K : SimplicialComplex ℝ E) {D C : Set E}
    (hD : IsClosed D) (hC : IsClosed C) (hdis : Disjoint D C)
    (hcover : K.space = D ∪ C) :
    (K.ayT D).space = D := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs.1
    exact mK8 K hD hC hdis hcover.subset hs.1
      ⟨v, subset_convexHull ℝ (s : Set E) hv, hs.2 v hv⟩ hxs
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp
      (hcover.symm.subset (Or.inl hx))
    have hall := mK8 K hD hC hdis hcover.subset hs ⟨x, hxs, hx⟩
    exact SimplicialComplex.mem_space_iff.mpr
      ⟨s, ⟨hs, fun v hv => hall (subset_convexHull ℝ (s : Set E) hv)⟩, hxs⟩
theorem qVb
    (K : SimplicialComplex ℝ E) {D C : Set E}
    (hD : IsClosed D) (hC : IsClosed C) (hdis : Disjoint D C)
    (hcover : K.space ⊆ D ∪ C) {s t : Finset E}
    (hs : s ∈ (K.ayT D).faces) (ht : t ∈ K.faces) (hst : s ⊆ t) :
    t ∈ (K.ayT D).faces := by
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs.1
  have hall := mK8 K hD hC hdis hcover ht
    ⟨v, subset_convexHull ℝ (t : Set E) (hst hv), hs.2 v hv⟩
  exact ⟨ht, fun w hw => hall (subset_convexHull ℝ (t : Set E) hw)⟩
theorem aaMY
    [Qe E]
    (K : SimplicialComplex ℝ E) {D C : Set E}
    (hD : IsClosed D) (hC : IsClosed C) (hdis : Disjoint D C)
    (hcover : K.space ⊆ D ∪ C) {v : E}
    (hv : v ∈ (K.ayT D).vertices) :
    (K.ayT D).link v = K.link v := by
  classical
  apply SimplicialComplex.ext
  ext s
  change (s ∈ (K.ayT D).faces ∧ v ∉ s ∧
      insert v s ∈ (K.ayT D).faces) ↔
    (s ∈ K.faces ∧ v ∉ s ∧ insert v s ∈ K.faces)
  constructor
  · exact fun h => ⟨h.1.1, h.2.1, h.2.2.1⟩
  · intro h
    have aPA := qVb K hD hC hdis hcover hv h.2.2
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
    exact ⟨(K.ayT D).down_closed aPA (Finset.subset_insert _ _)
      (K.nonempty_of_mem_faces h.1), h.2.1, aPA⟩
def ciZ {ι : Type*} [Fintype ι] [Unique ι] :
    Bool ≃ₜ sphere (0 : ι → ℝ) 1 := by
  let f : Bool → sphere (0 : ι → ℝ) 1 := fun side =>
    ⟨fun _ => if side then (1 : ℝ) else -1, by
      rw [mem_sphere_zero_iff_norm, pi_norm_const, Real.norm_eq_abs]
      cases side <;> norm_num⟩
  have hf : Qf f := continuous_of_discreteTopology
  have hfi : Function.Injective f := by
    intro a b hab
    have h := congrArg (fun z : sphere (0 : ι → ℝ) 1 => z.val default) hab
    cases a <;> cases b
    · rfl
    · change (-1 : ℝ) = 1 at h
      linarith
    · change (1 : ℝ) = -1 at h
      linarith
    · rfl
  have hfs : Function.Surjective f := by
    intro x
    have hconst : x.val = fun _ => x.val default := by
      funext k
      exact congrArg x.val (Subsingleton.elim _ _)
    have hn : |x.val default| = 1 := by
      have h := mem_sphere_zero_iff_norm.mp x.property
      rw [hconst, pi_norm_const, Real.norm_eq_abs] at h
      exact h
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hn with h | h
    · refine ⟨true, Subtype.ext ?_⟩
      change (fun _ => (1 : ℝ)) = x.val
      rw [hconst, h]
    · refine ⟨false, Subtype.ext ?_⟩
      change (fun _ => (-1 : ℝ)) = x.val
      rw [hconst, h]
  exact (hf.isClosedEmbedding hfi).isEmbedding.toHomeomorphOfSurjective hfs
theorem f7s {ι : Type*} [Fintype ι] [Unique ι] (side : Bool) :
    (ciZ (ι := ι) side : ι → ℝ) =
      fun _ => if side then 1 else -1 := rfl
def aaMZ {ι κ Y : Type*}
    [Fintype ι] [Unique ι] [Fintype κ] [Qd Y]
    (P : (sphere (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) (3 / 2)) ≃ₜ Y) :
    (Bool × closedBall (0 : κ → ℝ) (3 / 2)) ≃ₜ Y :=
  (ciZ.prodCongr (Homeomorph.refl _)).trans
    ((Homeomorph.Set.prod _ _).symm.trans P)
theorem aaM0
    [Qe E] {A : Type*} [Qd A] [CompactSpace A]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (P : (Bool × A) ≃ₜ K.space) :
    ∃ (J : Bool → SimplicialComplex ℝ E) (H : ∀ side, A ≃ₜ (J side).space),
      (∀ side, (J side).faces.Finite ∧ J side ≤ K) ∧
      (∀ side x, (H side x : E) = (P (side, x) : E)) ∧
      Disjoint (J false).space (J true).space ∧
      (J false).space ∪ (J true).space = K.space ∧
      (∀ side s t, s ∈ (J side).faces → t ∈ K.faces → s ⊆ t → t ∈ (J side).faces) ∧
      ∀ side v, v ∈ (J side).vertices → (J side).link v = K.link v := by
  let f (side : Bool) : A → E := fun x => (P (side, x) : E)
  let D (side : Bool) : Set E := range (f side)
  have hf (side) : Qf (f side) := continuous_subtype_val.comp
    (P.continuous.comp (continuous_const.prodMk continuous_id))
  have hfi (side) : Function.Injective (f side) := by
    intro x y hxy
    exact congrArg Prod.snd (P.injective (Subtype.ext hxy))
  have hD (side) : IsClosed (D side) := (isCompact_range (hf side)).isClosed
  have hdis : Disjoint (D false) (D true) := by
    apply disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have h := congrArg Prod.fst (P.injective (Subtype.ext hy))
    cases h
  have hcover : K.space = D false ∪ D true := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨⟨side, x⟩, hx⟩ := P.surjective ⟨z, hz⟩
      cases side
      · exact Or.inl ⟨x, congrArg Subtype.val hx⟩
      · exact Or.inr ⟨x, congrArg Subtype.val hx⟩
    · rintro z (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> exact (P (_, x)).property
  have mK9 (side) : Disjoint (D side) (D (!side)) := by
    cases side
    · exact hdis
    · exact hdis.symm
  have mLa (side) : K.space = D side ∪ D (!side) := by
    cases side
    · exact hcover
    · exact hcover.trans (union_comm _ _)
  let J (side) := K.ayT (D side)
  have hJs (side) : (J side).space = D side :=
    aaMX K (hD side) (hD (!side)) (mK9 side)
      (mLa side)
  let Q (side) : A ≃ₜ D side :=
    (hf side).isClosedEmbedding (hfi side) |>.toHomeomorph
  let H (side) : A ≃ₜ (J side).space := (Q side).trans (Homeomorph.setCongr (hJs side).symm)
  refine ⟨J, H, fun side => ⟨K.bUR _ hK, K.ciX _⟩,
    fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · rw [hJs false, hJs true]
    exact hdis
  · rw [hJs false, hJs true]
    exact hcover.symm
  · intro side s t hs ht hst
    exact qVb K (hD side) (hD (!side)) (mK9 side)
      (mLa side).subset hs ht hst
  · intro side v hv
    exact aaMY K (hD side) (hD (!side)) (mK9 side)
      (mLa side).subset hv
theorem aaM1
    [Qe E] {ι κ : Type*} [Fintype ι] [Unique ι] [Fintype κ]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (P : (sphere (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) (3 / 2)) ≃ₜ K.space) :
    ∃ (J : Bool → SimplicialComplex ℝ E)
      (H : ∀ side, closedBall (0 : κ → ℝ) (3 / 2) ≃ₜ (J side).space),
      (∀ side, (J side).faces.Finite ∧ J side ≤ K ∧ ContractibleSpace (J side).space) ∧
      (∀ side x, (H side x : E) =
        (P ⟨((ciZ (ι := ι) side : ι → ℝ), (x : κ → ℝ)),
          (ciZ (ι := ι) side).property, x.property⟩ : E)) ∧
      Disjoint (J false).space (J true).space ∧
      (J false).space ∪ (J true).space = K.space ∧
      (∀ side s t, s ∈ (J side).faces → t ∈ K.faces → s ⊆ t → t ∈ (J side).faces) ∧
      ∀ side v, v ∈ (J side).vertices → (J side).link v = K.link v := by
  let : CompactSpace (closedBall (0 : κ → ℝ) (3 / 2)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : ContractibleSpace (closedBall (0 : κ → ℝ) (3 / 2)) :=
    (convex_closedBall (0 : κ → ℝ) (3 / 2)).contractibleSpace
      ⟨0, mem_closedBall_self (by norm_num)⟩
  obtain ⟨J, H, hJ, hH, hdis, hcover, k9, abz⟩ :=
    aaM0 K hK (aaMZ P)
  exact ⟨J, H, fun side => ⟨(hJ side).1, (hJ side).2, (H side).symm.contractibleSpace⟩,
    hH, hdis, hcover, k9, abz⟩
end PoincareMT.aY
end
end
section
set_option autoImplicit true
noncomputable section
open Set Metric amA
namespace PoincareMT.aY
variable {κ : Type*} [Fintype κ] [Unique κ]
def qV5 :
    Icc (0 : ℝ) 1 ≃ₜ closedBall (0 : κ → ℝ) (3 / 2) where
  toFun t := ⟨fun _ => 3 * (t : ℝ) - 3 / 2, by
    rw [mem_closedBall_zero_iff, pi_norm_const, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [t.property.1, t.property.2]⟩
  invFun x := ⟨(x.val default + 3 / 2) / 3, by
    have hn := abs_le.mp ((norm_le_pi_norm x.val default).trans
      (mem_closedBall_zero_iff.mp x.property))
    constructor <;> linarith [hn.1, hn.2]⟩
  left_inv t := by
    apply Subtype.ext
    change (3 * (t : ℝ) - 3 / 2 + 3 / 2) / 3 = t
    ring
  right_inv x := by
    apply Subtype.ext
    funext k
    change 3 * ((x.val default + 3 / 2) / 3) - 3 / 2 = x.val k
    rw [show default = k from Subsingleton.elim _ _]
    ring
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (((continuous_apply default).comp continuous_subtype_val).add
      continuous_const).div_const 3
def gSL {ι Y : Type*} [Fintype ι] [Qd Y]
    (P : (sphere (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) (3 / 2)) ≃ₜ Y) :
    (sphere (0 : ι → ℝ) 1 × Icc (0 : ℝ) 1) ≃ₜ Y :=
  ((Homeomorph.refl _).prodCongr qV5).trans
    ((Homeomorph.Set.prod _ _).symm.trans P)
theorem aaPu {ι Y : Type*} [Fintype ι] [Qd Y]
    (P : (sphere (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) (3 / 2)) ≃ₜ Y)
    (z : sphere (0 : ι → ℝ) 1 × Icc (0 : ℝ) 1) :
    gSL P z = P ⟨((z.1 : ι → ℝ), fun _ => 3 * (z.2 : ℝ) - 3 / 2),
      z.1.property, (qV5 z.2).property⟩ := rfl
theorem aaNi
    {ι Y B : Type*} [Fintype ι] [Qd Y] [Qd B]
    (P : (sphere (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) (3 / 2)) ≃ₜ Y)
    (e : sphere (0 : ι → ℝ) 1 ≃ₜ B) (i : C(B, Y))
    (hmark : ∀ x : sphere (0 : ι → ℝ) 1,
      P ⟨((x : ι → ℝ), fun _ => -(3 / 2 : ℝ)), x.property, by
        rw [mem_closedBall_zero_iff, pi_norm_const, Real.norm_eq_abs]
        norm_num⟩ = i (e x)) (b : B) :
    Function.Surjective (FundamentalGroup.map i b) ∧
      ∃ c : Qb (B × Ico (0 : ℝ) 1) Y,
        c.source = univ ∧ ∀ a, c (aeM a) = i a := by
  have hbase (x : sphere (0 : ι → ℝ) 1) :
      gSL P (x, ⟨0, by norm_num⟩) = i (e x) := by
    rw [aaPu]
    convert hmark x using 1
    simp
  exact ⟨aaOU (gSL P) e i hbase b,
    aaOV (gSL P) e i hbase b⟩
end PoincareMT.aY
end
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
private theorem aaM4
    {U : Set P2} {n : ℕ} (P : Polygon P2 (n + 3))
    (hP : P.vH) (hi : Function.Injective P)
    (hPU : closure P.inside ⊆ U) :
    (P.e1F.map (continuous_inclusion
      ((P.kfu hP hi).1.trans hPU))).Homotopic
      (Path.refl _) := by
  obtain ⟨H, _⟩ := P.qVe hP hi
  let : ContractibleSpace (closedBall (0 : P2) 1) := contractibleSpace_closedBall zero_le_one
  let : ContractibleSpace (closure P.inside) := H.contractibleSpace
  let rho := P.e1F.map (continuous_inclusion (P.kfu hP hi).1)
  have hn : rho.Homotopic (Path.refl _) := SimplyConnectedSpace.paths_homotopic _ _
  exact hn.map (ContinuousMap.inclusion hPU)
private theorem aaM5
    {U : Set P2} (am5 : ∀ (n : ℕ) (P : Polygon P2 (n + 3)),
      P.vH → Function.Injective P → P.boundary ℝ ⊆ U → closure P.inside ⊆ U)
    (K : SimplicialComplex ℝ P2) (hKU : K.space ⊆ U)
    {v : K.vertices} (w : K.lJ.pZ.Walk v v) (hw : w.IsCycle) :
    ((K.bBq w).map (continuous_inclusion hKU)).Homotopic
      (Path.refl _) := by
  classical
  obtain ⟨n, P, hlen, hv, hb, hi, hP, _, hPK⟩ := K.kfv w hw
  have acM := (K.iPq
    w P hlen hv hb hPK).map (ContinuousMap.inclusion hKU)
  have hn := aaM4 P hP hi (am5 n P hP hi (hPK.trans hKU))
  apply acM.symm.trans
  have hbase : (inclusion hKU ⟨v, K.vertices_subset_space v.property⟩ : U) =
      inclusion ((P.kfu hP hi).1.trans
        (am5 n P hP hi (hPK.trans hKU))) ⟨P 0, P.aWK 0⟩ :=
    Subtype.ext hb.symm
  have hn' := hn.pathCast hbase hbase
  have hr : (Path.refl _).cast hbase hbase = Path.refl _ := by
    apply Path.ext
    funext t
    exact hbase.symm
  rw [hr] at hn'
  exact hn'
theorem aaM6
    {U : Set P2} (am5 : ∀ (n : ℕ) (P : Polygon P2 (n + 3)),
      P.vH → Function.Injective P → P.boundary ℝ ⊆ U → closure P.inside ⊆ U)
    {f : ℝ → P2} (hf : fF f (Icc (0 : ℝ) 1))
    (hc : f 1 = f 0) (hm : MapsTo f (Icc (0 : ℝ) 1) U) :
    ((Path.f7t f hf.continuousOn hc).map
      (continuous_inclusion (mapsTo_iff_image_subset.mp hm))).Homotopic (Path.refl _) := by
  classical
  let j : C(f '' Icc (0 : ℝ) 1, U) := ContinuousMap.inclusion (mapsTo_iff_image_subset.mp hm)
  let b := j ⟨f 0, mem_image_of_mem f (left_mem_Icc.mpr zero_le_one)⟩
  let rho := (Path.f7t f hf.continuousOn hc).map j.continuous
  by_contra hn
  have hout : (Path.refl b).auX rho ∉ (⊥ : Subgroup (FundamentalGroup U b)) := by
    intro hm
    apply hn
    have hh : (((Path.refl b).trans rho).trans (Path.refl b).symm).Homotopic
        (Path.refl b) := Path.Homotopic.Quotient.eq.mp (Subgroup.mem_bot.mp hm)
    exact ((Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans rho)).symm.trans hh
  obtain ⟨K, btX, G, hG, _, _, v, w, q, hw, hout⟩ :=
    hf.qVf hc j (Path.refl b) ⊥ hout
  have hKU : K.space ⊆ U := btX.subset.trans (mapsTo_iff_image_subset.mp hm)
  have aQ4 : G = ContinuousMap.inclusion hKU := by
    apply ContinuousMap.ext
    intro x
    exact hG x
  subst G
  have aag := aaM5 am5 K hKU w hw
  apply hout
  rw [Subgroup.mem_bot]
  have heq : q.auX _ = q.auX (Path.refl _) :=
    congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr
      (((Path.Homotopic.refl q).hcomp aag).hcomp (Path.Homotopic.refl q.symm)))
  exact heq.trans (q.qVg)
theorem aaM7
    {E : Type*} [Qa E] [Qc ℝ E]
    {U : Set E} (hU : IsOpen U) {x : U} (p : Path x x) :
    ∃ (f : ℝ → E) (_hf : fF f (Icc (0 : ℝ) 1)),
      f 0 = x ∧ f 1 = x ∧
      ∀ t ∈ Icc (0 : ℝ) 1, segment ℝ (p.extend t : E) (f t) ⊆ U := by
  classical
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K₀, hK₀, qVh, _⟩, _⟩, _⟩ :=
    aa2 (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨K, hK, iPr, hPK⟩ := K₀.e1E hK₀ {0, 1} (by
    rw [qVh]
    intro t ht
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl <;> norm_num)
  have hKI : K.space = Icc (0 : ℝ) 1 := iPr.aaN.trans qVh
  let f : ℝ → E := fun t => (p.extend t : E)
  have hfc : Qf f := continuous_subtype_val.comp p.continuous_extend
  have himage : Qg (f '' K.space) := (K.adC hK).image hfc
  obtain ⟨eps, oQ, hthick⟩ := himage.exists_thickening_subset_open hU (by
    rintro _ ⟨t, _, rfl⟩
    exact (p.extend t).property)
  have hempty : fF f ∅ := by
    refine ⟨⊥, Set.finite_empty, SimplicialComplex.space_bot, ?_⟩
    intro s hs
    exact (Set.notMem_empty s hs).elim
  obtain ⟨g, J, hJ, hJK, hg, hgv, _, zL⟩ :=
    K.mLc hK hfc.continuousOn (empty_subset _) hempty oQ
  have hg0 : g 0 = x := by
    rw [hgv (hJK.c4S (hPK (by simp)))]
    exact congrArg Subtype.val p.extend_zero
  have hg1 : g 1 = x := by
    rw [hgv (hJK.c4S (hPK (by simp)))]
    exact congrArg Subtype.val p.extend_one
  refine ⟨g, ⟨J, hJ, hJK.aaN.trans hKI, hg⟩, hg0, hg1, ?_⟩
  intro t ht z hz
  have hball : segment ℝ (f t) (g t) ⊆ ball (f t) eps :=
    (convex_ball (f t) eps).segment_subset (mem_ball_self oQ)
      (by simpa only [mem_ball, dist_eq_norm] using zL t (hKI.symm ▸ ht))
  exact hthick (mem_thickening_iff.mpr
    ⟨f t, mem_image_of_mem f (hKI.symm ▸ ht), hball hz⟩)
theorem aaM8
    {U : Set P2} (hU : IsOpen U)
    (am5 : ∀ (n : ℕ) (P : Polygon P2 (n + 3)),
      P.vH → Function.Injective P → P.boundary ℝ ⊆ U → closure P.inside ⊆ U)
    {x : U} (p : Path x x) : p.Homotopic (Path.refl x) := by
  obtain ⟨f, hf, hf0, hf1, acW⟩ := aaM7 hU p
  have hm : MapsTo f (Icc (0 : ℝ) 1) U := fun t ht =>
    acW t ht (right_mem_segment ℝ _ _)
  let q : Path x x := {
    toFun := fun t => ⟨f t, hm t.property⟩
    continuous_toFun := hf.continuousOn.domRestrict.subtype_mk _
    source' := Subtype.ext hf0
    target' := Subtype.ext hf1 }
  have hpq : p.Homotopic q := by
    refine ⟨{
      toFun := fun z => ⟨AffineMap.lineMap (p z.2 : P2) (q z.2 : P2) (z.1 : ℝ), ?_⟩
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · apply acW z.2 z.2.property
      rw [Path.extend_apply p z.2.property]
      exact lineMap_mem_segment ℝ (p z.2 : P2) (q z.2 : P2) z.1.property
    · apply Continuous.subtype_mk
      dsimp only [AffineMap.lineMap_apply]
      fun_prop
    · intro t; apply Subtype.ext; simp
    · intro t; apply Subtype.ext; simp
    · intro t a ha
      rcases ha with rfl | rfl <;> apply Subtype.ext <;> simp
  have aag := aaM6 am5 hf (hf1.trans hf0.symm) hm
  have hbase : x = (⟨f 0, hm (left_mem_Icc.mpr zero_le_one)⟩ : U) := Subtype.ext hf0.symm
  have hcast := aag.pathCast hbase hbase
  have heq : ((Path.refl _).cast hbase hbase) = Path.refl x := by
    apply Path.ext; funext t; exact hbase.symm
  rw [heq] at hcast
  exact hpq.trans hcast
theorem aaM9
    {U : Set P2} (hb : Bornology.IsBounded U) (hc : IsPreconnected Uᶜ)
    {n : ℕ} (P : Polygon P2 (n + 3)) (hP : P.vH)
    (hi : Function.Injective P) (hPU : P.boundary ℝ ⊆ U) : closure P.inside ⊆ U := by
  have nZ : (Uᶜ ∩ P.outside).Nonempty := by
    by_contra hn
    have hsub : Uᶜ ⊆ closure P.inside := by
      rw [P.dgE hP hi]
      intro x hx hxo
      exact hn ⟨x, hx, hxo⟩
    have hbound := hb.union ((P.iNp hP hi).isBounded.subset hsub)
    rw [union_compl_self] at hbound
    exact NormedSpace.unbounded_univ ℝ P2 hbound
  have hout : Uᶜ ⊆ P.outside := P.aaNa hc
    (fun x hx hxP => hx (hPU hxP)) nZ
  intro x hx
  by_contra hxU
  exact (P.dgE hP hi ▸ hx) (hout hxU)
theorem aaNb
    {U : Set P2} (hU : IsOpen U) (hconn : IsConnected U)
    (hb : Bornology.IsBounded U) (hc : IsPreconnected Uᶜ) : IsSimplyConnected U := by
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨isPathConnected_iff_pathConnectedSpace.mp
    (hU.isConnected_iff_isPathConnected.mp hconn), ?_⟩
  intro x p
  exact aaM8 hU
    (fun _ P hP hi hPU => aaM9 hb hc P hP hi hPU) p
theorem aaNc
    {U : Set (Qi ℝ (Fin 2))} (hU : IsOpen U) (hconn : IsConnected U)
    (hb : Bornology.IsBounded U) (hc : IsPreconnected Uᶜ) : IsSimplyConnected U := by
  let a : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] P2 := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have haU : IsOpen (a '' U) := a.toHomeomorph.isOpenMap _ hU
  have hac : IsConnected (a '' U) := hconn.image a a.continuous.continuousOn
  have hab : Bornology.IsBounded (a '' U) :=
    (hb.isCompact_closure.image a.continuous).isBounded.subset (image_mono subset_closure)
  have gDd : IsPreconnected (a '' U)ᶜ := by
    change IsPreconnected (a.toHomeomorph '' U)ᶜ
    rw [← a.toHomeomorph.image_compl]
    exact hc.image a a.continuous.continuousOn
  exact a.toHomeomorph.isSimplyConnected_image.mp
    (aaNb haU hac hab gDd)
theorem qTB
    {U V S : Set (Qi ℝ (Fin 2))}
    (hU : IsOpen U) (hconn : IsConnected U) (hb : Bornology.IsBounded U)
    (aNL : IsConnected V) (hdis : Disjoint U V)
    (hcover : U ∪ V = Sᶜ) (ctW : frontier V = S) : IsSimplyConnected U := by
  have f7f : closure V = Uᶜ :=
    e1v
      (hcover.symm.trans (union_comm _ _)) hdis.symm ctW
  exact aaNc hU hconn hb
    (f7f ▸ aNL.closure.isPreconnected)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
private theorem aaF1
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {C q W K : Set E} {a b : E}
    (hC : c8 (ℝ × ℝ) C q)
    (hW : c8 ℝ W {a,b}) (ha : a ∈ q) (hb : b ∈ q) (hab : a ≠ b)
    (kZ : W \ {a,b} ⊆ C \ q) (hK : IsPreconnected K)
    (hKC : K ⊆ C) (hKW : Disjoint K W) :
    ∃ A B U V : Set E,
      c8 (ℝ × ℝ) A (U ∪ W) ∧
      c8 (ℝ × ℝ) B (V ∪ W) ∧
      c8 ℝ U {a,b} ∧ c8 ℝ V {a,b} ∧
      A ∪ B = C ∧ A ∩ B = W ∧ A ∩ q = U ∧ B ∩ q = V ∧ Disjoint A K := by
  obtain ⟨U,V,hU,hV,hUq,hUV⟩ := hC.b3g ha hb hab
  obtain ⟨A,B,hA,hB,hAB,cpd,hAq,hBq⟩ :=
    hC.ciP hU hV hW hab hUV.subset hUq kZ
  have hB' : c8 (ℝ × ℝ) B (V ∪ W) := by simpa only [union_comm] using hB
  rcases dO.bUP hK hA.isCompact.isClosed
      hB.isCompact.isClosed (hKC.trans hAB.symm.subset) cpd hKW with hKA | hKB
  · refine ⟨B,A,V,U,hB',hA,hV,hU,(union_comm _ _).trans hAB,
      (inter_comm _ _).trans cpd,hBq,hAq,?_⟩
    exact disjoint_left.mpr (fun x hxB hxK => disjoint_left.mp hKW hxK
      (cpd.subset ⟨hKA hxK,hxB⟩))
  · refine ⟨A,B,U,V,hA,hB',hU,hV,hAB,cpd,hAq,hBq,?_⟩
    exact disjoint_left.mpr (fun x hxA hxK => disjoint_left.mp hKW hxK
      (cpd.subset ⟨hxA,hKB hxK⟩))
theorem qR2
    {E ι : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (I : Finset ι) (W : ι → Set E) (a b : ι → E)
    (hW : ∀ i ∈ I, c8 ℝ (W i) {a i,b i})
    (hab : ∀ i ∈ I, a i ≠ b i)
    (hdis : (I : Set ι).Pairwise fun i j => Disjoint (W i) (W j))
    {C q K : Set E} (hC : c8 (ℝ × ℝ) C q)
    (ha : ∀ i ∈ I, a i ∈ q) (hb : ∀ i ∈ I, b i ∈ q)
    (kZ : ∀ i ∈ I, W i \ {a i,b i} ⊆ C \ q)
    (hK : IsPreconnected K) (hKC : K ⊆ C)
    (hKW : ∀ i ∈ I, Disjoint K (W i)) (hne : I.Nonempty) :
    ∃ i ∈ I, ∃ A U : Set E,
      c8 (ℝ × ℝ) A (U ∪ W i) ∧
      c8 ℝ U {a i,b i} ∧
      A ⊆ C ∧ A ∩ q = U ∧ Disjoint A K ∧
      ∀ j ∈ I, j ≠ i → Disjoint A (W j) := by
  classical
  induction I using Finset.strongInductionOn generalizing C q K with
  | _ I ih =>
    obtain ⟨i,hi⟩ := hne
    obtain ⟨A,B,U,V,hA,hB,hU,hV,hAB,cpd,hAq,hBq,hAK⟩ :=
      aaF1 hC (hW i hi) (ha i hi) (hb i hi) (hab i hi)
        (kZ i hi) hK hKC (hKW i hi)
    have hAC : A ⊆ C := subset_union_left.trans hAB.subset
    have hBC : B ⊆ C := subset_union_right.trans hAB.subset
    have hWC (j : ι) (hj : j ∈ I) : W j ⊆ C := by
      intro x hx
      by_cases hm : x ∈ ({a j,b j} : Set E)
      · exact hC.1 (by rcases hm with rfl | rfl; exact ha j hj; exact hb j hj)
      · exact (kZ j hj ⟨hx,hm⟩).1
    have kH (j : ι) (hj : j ∈ I) (hji : j ≠ i) : W j ⊆ A ∨ W j ⊆ B :=
      dO.bUP (hW j hj).isConnected.isPreconnected
        hA.isCompact.isClosed hB.isCompact.isClosed ((hWC j hj).trans hAB.symm.subset)
        cpd (hdis hj hi hji)
    let J := I.filter (fun j => j ≠ i ∧ W j ⊆ A)
    have hJI : J ⊆ I := Finset.filter_subset _ _
    have mJl : i ∉ J := by simp [J]
    have hJlt : J ⊂ I := Finset.ssubset_iff_subset_ne.mpr
      ⟨hJI,fun h => mJl (h.symm ▸ hi)⟩
    have hout (j : ι) (hj : j ∈ I) (hji : j ≠ i) (hjJ : j ∉ J) : Disjoint A (W j) := by
      have hnA : ¬ W j ⊆ A := fun h => hjJ (Finset.mem_filter.mpr ⟨hj,hji,h⟩)
      have hjB : W j ⊆ B := (kH j hj hji).resolve_left hnA
      exact disjoint_left.mpr (fun x hxA hxW => disjoint_left.mp (hdis hi hj hji.symm)
        (cpd.subset ⟨hxA,hjB hxW⟩) hxW)
    by_cases hJe : J.Nonempty
    · have hJA (j : ι) (hj : j ∈ J) : W j ⊆ A := (Finset.mem_filter.mp hj).2.2
      have bWx (j : ι) (hj : j ∈ J) : j ≠ i := (Finset.mem_filter.mp hj).2.1
      have hJU (j : ι) (hj : j ∈ J) : {a j,b j} ⊆ U := by
        intro x hx
        apply hAq.subset
        refine ⟨hJA j hj ((hW j (hJI hj)).1 hx),?_⟩
        rcases hx with rfl | rfl
        · exact ha j (hJI hj)
        · exact hb j (hJI hj)
      have aaF3 (j : ι) (hj : j ∈ J) : W j \ {a j,b j} ⊆ A \ (U ∪ W i) := by
        intro x hx
        refine ⟨hJA j hj hx.1,?_⟩
        rintro (hxU | eB9)
        · exact (kZ j (hJI hj) hx).2 (hAq.symm.subset hxU).2
        · exact disjoint_left.mp (hdis (hJI hj) hi (bWx j hj)) hx.1 eB9
      obtain ⟨k,hk,Q,T,hQ,hT,hQA,hQT,hQW,kO⟩ := ih J hJlt
        (fun j hj => hW j (hJI hj)) (fun j hj => hab j (hJI hj))
        (hdis.mono hJI) hA
        (fun j hj => Or.inl (hJU j hj (by simp)))
        (fun j hj => Or.inl (hJU j hj (by simp))) aaF3
        (hW i hi).isConnected.isPreconnected (fun _ hx => hA.1 (Or.inr hx))
        (fun j hj => hdis hi (hJI hj) (bWx j hj).symm) hJe
      have hTq : Q ∩ q = T := by
        rw [←hQT]
        ext x
        constructor
        · exact fun hx => ⟨hx.1,Or.inl (hAq.subset ⟨hQA hx.1,hx.2⟩)⟩
        · rintro ⟨hxQ,hxU | hxW⟩
          · exact ⟨hxQ,(hAq.symm.subset hxU).2⟩
          · exact (disjoint_left.mp hQW hxQ hxW).elim
      refine ⟨k,hJI hk,Q,T,hQ,hT,hQA.trans hAC,hTq,hAK.mono_left hQA,?_⟩
      intro j hj hjk
      by_cases hji : j = i
      · subst j
        exact hQW
      by_cases hjJ : j ∈ J
      · exact kO j hjJ hjk
      · exact (hout j hj hji hjJ).mono_left hQA
    · refine ⟨i,hi,A,U,hA,hU,hAC,hAq,hAK,?_⟩
      intro j hj hji
      exact hout j hj hji (fun hjJ => hJe ⟨j,hjJ⟩)
theorem aaF4
    {E ι : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (I : Finset ι) (W : ι → Set E) (a b : ι → E)
    (hW : ∀ i ∈ I, c8 ℝ (W i) {a i,b i})
    (hab : ∀ i ∈ I, a i ≠ b i)
    (hdis : (I : Set ι).Pairwise fun i j => Disjoint (W i) (W j))
    {C q : Set E} (hC : c8 (ℝ × ℝ) C q)
    (ha : ∀ i ∈ I, a i ∈ q) (hb : ∀ i ∈ I, b i ∈ q)
    (kZ : ∀ i ∈ I, W i \ {a i,b i} ⊆ C \ q) (hne : I.Nonempty) :
    ∃ i ∈ I, ∃ A U : Set E,
      c8 (ℝ × ℝ) A (U ∪ W i) ∧
      c8 ℝ U {a i,b i} ∧ A ⊆ C ∧ A ∩ q = U ∧
      U ∩ W i = {a i,b i} ∧ A ∩ (⋃ j ∈ I, W j) = W i ∧
      Disjoint (A \ (U ∪ W i)) (⋃ j ∈ I, W j) := by
  obtain ⟨i,hi,A,U,hA,hU,hAC,hAq,_,kO⟩ :=
    qR2 I W a b hW hab hdis hC ha hb kZ
      isPreconnected_empty (empty_subset C) (fun _ _ => empty_disjoint _) hne
  have hUW : U ∩ W i = {a i,b i} := by
    apply Subset.antisymm
    · intro x hx
      by_contra hn
      exact (kZ i hi ⟨hx.2,hn⟩).2 (hAq.symm.subset hx.1).2
    · exact fun x hx => ⟨hU.1 hx,(hW i hi).1 hx⟩
  have kS : A ∩ (⋃ j ∈ I, W j) = W i := by
    apply Subset.antisymm
    · rintro x ⟨hxA,hx⟩
      obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hx
      by_cases hji : j = i
      · simpa only [hji] using hxj
      · exact (disjoint_left.mp (kO j hj hji) hxA hxj).elim
    · exact fun x hx => ⟨hA.1 (Or.inr hx),mem_iUnion₂.mpr ⟨i,hi,hx⟩⟩
  refine ⟨i,hi,A,U,hA,hU,hAC,hAq,hUW,kS,?_⟩
  exact disjoint_left.mpr (fun x hx hy => hx.2 (Or.inr (kS.subset ⟨hx.1,hy⟩)))
end PoincareMT.aY
end
section
set_option maxHeartbeats 1000000
open Set Geometry Topology
namespace PoincareMT.aY
theorem qT4
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (P : Polygon E (n+3)) (hP : P.vH)
    (hPi : Function.Injective P) {U : Set E} {a b : E}
    (hU : c8 ℝ U {a,b}) (hUP : U ⊆ P.boundary ℝ) (hab : a ≠ b) :
    ∃ V : Set E,c8 ℝ V {a,b} ∧
      U ∪ V = P.boundary ℝ ∧ U ∩ V = {a,b} ∧
      V = P.boundary ℝ \ (U \ {a,b}) := by
  obtain ⟨V,W,hV,hW,hcover,hinter⟩ := P.e1m hP hPi
    (hUP (hU.1 (Or.inl rfl))) (hUP (hU.1 (Or.inr rfl))) hab
  have hsub : U \ {a,b} ⊆ V ∪ W := sdiff_subset.trans (hUP.trans hcover.symm.subset)
  have kH : U ⊆ V ∨ U ⊆ W := by
    by_cases hs : U \ {a,b} ⊆ V
    · exact Or.inl (fun x hx => by
        by_cases he : x ∈ ({a,b}:Set E)
        · exact hV.1 he
        · exact hs ⟨hx,he⟩)
    · right
      obtain ⟨x,hx,hxV⟩ := not_subset.mp hs
      have hxW := (hsub hx).resolve_left hxV
      intro y hy
      by_cases he : y ∈ ({a,b}:Set E)
      · exact hW.1 he
      · by_contra hyW
        have hyV := (hsub ⟨hy,he⟩).resolve_right hyW
        obtain ⟨z,hz,mKm⟩ := isPreconnected_closed_iff.mp hU.bnp.isPreconnected
          V W hV.isCompact.isClosed hW.isCompact.isClosed hsub
          ⟨y,⟨hy,he⟩,hyV⟩ ⟨x,hx,hxW⟩
        exact hz.2 (hinter.subset mKm)
  have ax8 {V : Set E} (hV : c8 ℝ V {a,b})
      (hc : U ∪ V = P.boundary ℝ) (hi : U ∩ V = {a,b}) :
      V = P.boundary ℝ \ (U \ {a,b}) := by
    ext x
    constructor
    · intro hx
      refine ⟨hc.subset (Or.inr hx),?_⟩
      exact fun h => h.2 (hi.subset ⟨h.1,hx⟩)
    · intro hx
      rcases hc.symm.subset hx.1 with hxU | hxV
      · exact hV.1 (by by_contra hn; exact hx.2 ⟨hxU,hn⟩)
      · exact hxV
  rcases kH with hs | hs
  · have heq := hU.ftW hV hs hab
    have hc : U ∪ W = P.boundary ℝ := heq.symm ▸ hcover
    have hi : U ∩ W = {a,b} := heq.symm ▸ hinter
    exact ⟨W,hW,hc,hi,ax8 hW hc hi⟩
  · have heq := hU.ftW hW hs hab
    have hc : U ∪ V = P.boundary ℝ := by rw [heq,union_comm]; exact hcover
    have hi : U ∩ V = {a,b} := by rw [heq,inter_comm]; exact hinter
    exact ⟨V,hV,hc,hi,ax8 hV hc hi⟩
theorem aaJd
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qe E] (v : Fin 4 → E) (hvi : Function.Injective v) (D : Fin 4 → Set E)
    (hD : ∀ i,c8 ℝ (D i) {v i,v (finRotate 4 i)})
    (hinter : ∀ i j,i ≠ j → D i ∩ D j ⊆
      ({v i,v (finRotate 4 i)} : Set E) ∩ {v j,v (finRotate 4 j)}) :
    ∃ G : SimplicialComplex ℝ E,G.faces.Finite ∧ G.space = ⋃ i,D i ∧
      (∀ s ∈ G.faces,s.card ≤ 2) ∧
      (∀ x : G.vertices,(G.lJ.pZ.neighborSet x).ncard = 2) ∧
      ∃ n,∃ P : Polygon E (n+3),Function.Injective P ∧ P.vH ∧
        P.boundary ℝ = G.space := by
  classical
  let R : Fin 4 → Set E := fun i => {v i,v (finRotate 4 i)}
  have j6 : ∀ p ∈ ⋃ i,R i,{i | p ∈ R i}.ncard = 2 := by
    intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    have hex : ∃ j,p = v j := by
      rcases hi with h | h
      · exact ⟨i,h⟩
      · exact ⟨finRotate 4 i,h⟩
    obtain ⟨j,rfl⟩ := hex
    have heq : {i | v j ∈ R i} = {j,(finRotate 4).symm j} := by
      ext i
      simp only [R,mem_ofPred_eq,mem_insert_iff,mem_singleton_iff,hvi.eq_iff]
      constructor
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr ((finRotate 4).symm_apply_eq.mpr h).symm
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr ((finRotate 4).apply_symm_apply j).symm
    have hn : j ≠ (finRotate 4).symm j := by fin_cases j <;> decide
    rw [heq]
    exact ncard_pair hn
  obtain ⟨G,hG,hGs,dtg,_⟩ := mKn D R hD
  have hdeg := mKo D R hD hinter j6 G hG dtg hGs
  have h01 : IsConnected (D 0 ∪ D 1) := (hD 0).isConnected.union
    ⟨v 1,by simpa using (hD 0).1 (Or.inr rfl),(hD 1).1 (Or.inl rfl)⟩ (hD 1).isConnected
  have h012 : IsConnected ((D 0 ∪ D 1) ∪ D 2) := h01.union
    ⟨v 2,Or.inr (by simpa using (hD 1).1 (Or.inr rfl)),(hD 2).1 (Or.inl rfl)⟩ (hD 2).isConnected
  have hall : IsConnected (((D 0 ∪ D 1) ∪ D 2) ∪ D 3) := h012.union
    ⟨v 3,Or.inr (by simpa using (hD 2).1 (Or.inr rfl)),(hD 3).1 (Or.inl rfl)⟩ (hD 3).isConnected
  have hunion : ((D 0 ∪ D 1) ∪ D 2) ∪ D 3 = ⋃ i,D i := by
    ext x
    simp only [mem_union,mem_iUnion]
    constructor
    · rintro (((h | h) | h) | h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
      · exact ⟨3,h⟩
    · rintro ⟨i,hi⟩
      fin_cases i
      · exact Or.inl (Or.inl (Or.inl hi))
      · exact Or.inl (Or.inl (Or.inr hi))
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
  have hconn : IsConnected G.space := hGs.symm ▸ (hunion ▸ hall)
  have hpure : ∀ s ∈ G.faces,∃ t ∈ G.faces,t.card = 2 ∧ s ⊆ t := by
    intro s hs
    by_cases htwo : s.card = 2
    · exact ⟨s,hs,htwo,Subset.rfl⟩
    have hone : s.card = 1 := by
      have := dtg s hs
      have := Finset.card_pos.mpr (G.nonempty_of_mem_faces hs)
      omega
    obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp hone
    let v : G.vertices := ⟨a,hs⟩
    have hne : (G.lJ.pZ.neighborSet v).Nonempty := by
      by_contra hn
      have hz := not_nonempty_iff_eq_empty.mp hn
      have hh := hdeg v
      rw [hz,ncard_empty] at hh
      omega
    obtain ⟨w,hw⟩ := hne
    have hne' : a ≠ (w : E) := fun h => hw.1 (Subtype.ext h)
    have u6 := hw.2
    change ({v,w} : Finset G.vertices).map (Function.Embedding.subtype _) ∈ G.faces at u6
    have ht : ({a,(w:E)} : Finset E) ∈ G.faces := by
      simpa only [Finset.map_insert,Finset.map_singleton,Function.Embedding.coe_subtype] using u6
    exact ⟨{a,(w:E)},ht,by simp [hne'],by simp⟩
  obtain ⟨n,P,hPi,hP,hPG⟩ := G.iNZ hG hpure
    (G.bns hG hconn) hdeg
  exact ⟨G,hG,hGs,dtg,hdeg,n,P,hPi,hP,hPG⟩
theorem aaJe
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qe E] {n m : ℕ} (P : Polygon E (n+3)) (Q : Polygon E (m+3))
    (hP : P.vH) (hPi : Function.Injective P)
    (hQ : Q.vH) (hQi : Function.Injective Q)
    (hPQ : Disjoint (P.boundary ℝ) (Q.boundary ℝ))
    (v : Fin 4 → E) (hvi : Function.Injective v) (U V W Z : Set E)
    (hU : c8 ℝ U {v 0,v 1})
    (hV : c8 ℝ V {v 2,v 3})
    (hW : c8 ℝ W {v 1,v 2})
    (hZ : c8 ℝ Z {v 3,v 0})
    (hUP : U ⊆ P.boundary ℝ) (hVQ : V ⊆ Q.boundary ℝ)
    (hWO : W ∩ (P.boundary ℝ ∪ Q.boundary ℝ) = {v 1,v 2})
    (hZO : Z ∩ (P.boundary ℝ ∪ Q.boundary ℝ) = {v 3,v 0})
    (hWZ : Disjoint W Z) :
    ∃ G : SimplicialComplex ℝ E,G.faces.Finite ∧
      G.space = ((P.boundary ℝ ∪ Q.boundary ℝ) \
        ((U \ {v 0,v 1}) ∪ (V \ {v 2,v 3}))) ∪ (W ∪ Z) ∧
      (∀ s ∈ G.faces,s.card ≤ 2) ∧
      (∀ x : G.vertices,(G.lJ.pZ.neighborSet x).ncard = 2) ∧
      ∃ k,∃ L : Polygon E (k+3),Function.Injective L ∧ L.vH ∧
        L.boundary ℝ = G.space := by
  classical
  obtain ⟨A,hA,hUA,hUAi,hAe⟩ := qT4
    P hP hPi hU hUP (hvi.ne (by decide))
  obtain ⟨B,hB,hVB,hVBi,hBe⟩ := qT4
    Q hQ hQi hV hVQ (hvi.ne (by decide))
  have hAP : A ⊆ P.boundary ℝ := fun x hx => hUA.subset (Or.inr hx)
  have hBQ : B ⊆ Q.boundary ℝ := fun x hx => hVB.subset (Or.inr hx)
  have h0P := hUP (hU.1 (Or.inl rfl))
  have h1P := hUP (hU.1 (Or.inr rfl))
  have h2Q := hVQ (hV.1 (Or.inl rfl))
  have h3Q := hVQ (hV.1 (Or.inr rfl))
  have hAW : A ∩ W ⊆ {v 1} := by
    rintro x ⟨hxA,hxW⟩
    rcases hWO.subset ⟨hxW,Or.inl (hAP hxA)⟩ with h | h
    · exact h
    · exact (disjoint_left.mp hPQ (hAP hxA) (h ▸ h2Q)).elim
  have hAZ : A ∩ Z ⊆ {v 0} := by
    rintro x ⟨hxA,hxZ⟩
    rcases hZO.subset ⟨hxZ,Or.inl (hAP hxA)⟩ with h | h
    · exact (disjoint_left.mp hPQ (hAP hxA) (h ▸ h3Q)).elim
    · exact h
  have hBW : B ∩ W ⊆ {v 2} := by
    rintro x ⟨hxB,hxW⟩
    rcases hWO.subset ⟨hxW,Or.inr (hBQ hxB)⟩ with h | h
    · exact (disjoint_left.mp hPQ (h ▸ h1P) (hBQ hxB)).elim
    · exact h
  have hBZ : B ∩ Z ⊆ {v 3} := by
    rintro x ⟨hxB,hxZ⟩
    rcases hZO.subset ⟨hxZ,Or.inr (hBQ hxB)⟩ with h | h
    · exact h
    · exact (disjoint_left.mp hPQ (h ▸ h0P) (hBQ hxB)).elim
  have hAB : Disjoint A B := hPQ.mono hAP hBQ
  let D : Fin 4 → Set E := ![A,W,B,Z]
  have hD : ∀ i,c8 ℝ (D i) {v i,v (finRotate 4 i)} := by
    intro i
    fin_cases i <;> simpa [D] using (by assumption : c8 ℝ _ _)
  have hinter : ∀ i j,i ≠ j → D i ∩ D j ⊆
      ({v i,v (finRotate 4 i)} : Set E) ∩ {v j,v (finRotate 4 j)} := by
    intro i j hij x hx
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · have he : x = v 1 := hAW hx
      simp [he]
    · exact (disjoint_left.mp hAB hx.1 hx.2).elim
    · have he : x = v 0 := hAZ hx
      simp [he]
    · have he : x = v 1 := hAW ⟨hx.2,hx.1⟩
      simp [he]
    · exact (hij rfl).elim
    · have he : x = v 2 := hBW ⟨hx.2,hx.1⟩
      simp [he]
    · exact (disjoint_left.mp hWZ hx.1 hx.2).elim
    · exact (disjoint_left.mp hAB hx.2 hx.1).elim
    · have he : x = v 2 := hBW hx
      simp [he]
    · exact (hij rfl).elim
    · have he : x = v 3 := hBZ hx
      simp [he]
    · have he : x = v 0 := hAZ ⟨hx.2,hx.1⟩
      simp [he]
    · exact (disjoint_left.mp hWZ hx.2 hx.1).elim
    · have he : x = v 3 := hBZ ⟨hx.2,hx.1⟩
      simp [he]
    · exact (hij rfl).elim
  obtain ⟨G,hG,hGs,hdim,hdeg,k,L,hLi,hL,hLG⟩ :=
    aaJd v hvi D hD hinter
  have oD : (⋃ i,D i) = ((P.boundary ℝ ∪ Q.boundary ℝ) \
      ((U \ {v 0,v 1}) ∪ (V \ {v 2,v 3}))) ∪ (W ∪ Z) := by
    have hUV : Disjoint U V := hPQ.mono hUP hVQ
    have hPV : Disjoint (P.boundary ℝ) V := hPQ.mono_right hVQ
    have hQU : Disjoint (Q.boundary ℝ) U := hPQ.symm.mono_right hUP
    have hDu : (⋃ i,D i) = A ∪ W ∪ B ∪ Z := by
      ext x
      simp only [mem_iUnion,mem_union]
      constructor
      · rintro ⟨i,hi⟩
        fin_cases i
        · exact Or.inl (Or.inl (Or.inl hi))
        · exact Or.inl (Or.inl (Or.inr hi))
        · exact Or.inl (Or.inr hi)
        · exact Or.inr hi
      · rintro (((h | h) | h) | h)
        · exact ⟨0,h⟩
        · exact ⟨1,h⟩
        · exact ⟨2,h⟩
        · exact ⟨3,h⟩
    rw [hDu]
    rw [hAe,hBe]
    ext x
    simp only [mem_union,mem_sdiff,mem_insert_iff,mem_singleton_iff]
    have hpv : x ∈ P.boundary ℝ → x ∈ V → False := fun hp hv => disjoint_left.mp hPV hp hv
    have hqu : x ∈ Q.boundary ℝ → x ∈ U → False := fun hq hu => disjoint_left.mp hQU hq hu
    tauto
  exact ⟨G,hG,hGs.trans oD,hdim,hdeg,k,L,hLi,hL,hLG⟩
theorem aaJf
    {X I : Type*} [Qd X] [Finite I]
    (C : I → Set X) (hclosed : ∀ i,IsClosed (C i))
    (hconn : ∀ i,IsConnected (C i))
    (hdis : Pairwise fun i j => Disjoint (C i) (C j))
    (i j : I) (hij : i ≠ j) {Q : Set X} (hQc : IsClosed Q)
    (hQ : IsConnected Q)
    (bQP : ∀ k,k ≠ i → k ≠ j → Disjoint Q (C k)) :
    Nat.card (ConnectedComponents ↥(Q ∪ ⋃ k : {k : I // k ≠ i ∧ k ≠ j},C k)) + 1 =
      Nat.card (ConnectedComponents ↥(⋃ k,C k)) := by
  classical
  let J := {k : I // k ≠ i ∧ k ≠ j}
  let N : Option J → Set X
    | none => Q
    | some k => C k
  have hNc : ∀ k,IsClosed (N k) := by
    rintro (_ | k)
    · exact hQc
    · exact hclosed k
  have cb2 : ∀ k,IsConnected (N k) := by
    rintro (_ | k)
    · exact hQ
    · exact hconn k
  have hNd : Pairwise fun k l => Disjoint (N k) (N l) := by
    rintro (_ | k) (_ | l) hkl
    · exact (hkl rfl).elim
    · exact bQP l l.property.1 l.property.2
    · exact (bQP k k.property.1 k.property.2).symm
    · exact hdis (fun h => hkl (congrArg some (Subtype.ext h)))
  have dqw : (⋃ k,N k) = Q ∪ ⋃ k : J,C k := by
    rw [iUnion_option]
  rw [Poincare.Topology.eAG
    N hNc cb2 hNd dqw,
    Poincare.Topology.eAG
      C hclosed hconn hdis rfl,Finite.card_option]
  let _ := Fintype.ofFinite I
  have htwo : Nat.card {k : I // k = i ∨ k = j} = 2 := by
    change ({k : I | k = i ∨ k = j} : Set I).ncard = 2
    convert ncard_pair hij using 1
    congr 1
  have hcount : Nat.card J = Nat.card I - 2 := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    simpa only [not_or,ne_eq,← Nat.card_eq_fintype_card,htwo] using
      Fintype.card_subtype_compl (fun k : I => k = i ∨ k = j)
  have hle : 2 ≤ Nat.card I := by
    rw [← htwo,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_le _
  omega
theorem aaJg
    {E I : Type*} [Qa E] [Qc ℝ E] [Finite I]
    (n : I → ℕ) (P : ∀ k,Polygon E (n k+3))
    (hP : ∀ k,Function.Injective (P k) ∧ (P k).vH)
    (hdis : Pairwise fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ))
    (i j : I) {m : ℕ} (Q : Polygon E (m+3))
    (hQi : Function.Injective Q) (hQ : Q.vH)
    (bQP : ∀ k,k ≠ i → k ≠ j → Disjoint (Q.boundary ℝ) ((P k).boundary ℝ)) :
    asa
      (Q.boundary ℝ ∪ ⋃ k : {k : I // k ≠ i ∧ k ≠ j},(P k).boundary ℝ) := by
  have hrest : asa
      (⋃ k : {k : I // k ≠ i ∧ k ≠ j},(P k).boundary ℝ) := by
    exact egz
      (fun k : {k : I // k ≠ i ∧ k ≠ j} => n k) (fun k => P k)
      (fun k => hP k) rfl (fun (k l : {k : I // k ≠ i ∧ k ≠ j}) hkl =>
        hdis (fun h => hkl (Subtype.ext h)))
  exact hrest.qT5 Q hQi hQ (disjoint_iUnion_right.mpr
    (fun k => bQP k k.property.1 k.property.2))
theorem aaJh
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qe E] {S : Set E} (hS : asa S) :
    ∃ G : SimplicialComplex ℝ E,G.faces.Finite ∧ G.space = S ∧
      (∀ s ∈ G.faces,s.card ≤ 2) ∧
      ∀ x : G.vertices,(G.lJ.pZ.neighborSet x).ncard = 2 := by
  classical
  obtain ⟨m,n,P,hP,hcover,hdis⟩ := hS
  have hex (i : Fin m) := (P i).e1m (hP i).2 (hP i).1
    ((P i).aWK 0) ((P i).aWK 1)
    ((hP i).1.ne (by norm_num))
  choose A B hA hB hAB cpd using hex
  let D : Fin m × Bool → Set E := fun k => if k.2 then B k.1 else A k.1
  let R : Fin m × Bool → Set E := fun k => {(P k.1) 0,(P k.1) 1}
  have hD (k : Fin m × Bool) : c8 ℝ (D k) (R k) := by
    rcases k with ⟨i,b⟩
    cases b
    · exact hA i
    · exact hB i
  have hDP (k : Fin m × Bool) : D k ⊆ (P k.1).boundary ℝ := by
    rcases k with ⟨i,b⟩
    cases b
    · exact fun x hx => (hAB i).subset (Or.inl hx)
    · exact fun x hx => (hAB i).subset (Or.inr hx)
  have hRP (k : Fin m × Bool) : R k ⊆ (P k.1).boundary ℝ := (hD k).1.trans (hDP k)
  have hinter : ∀ i j,i ≠ j → D i ∩ D j ⊆ R i ∩ R j := by
    rintro ⟨i,b⟩ ⟨j,c⟩ hij x ⟨hx,hy⟩
    by_cases he : i = j
    · subst j
      have hr : x ∈ ({(P i) 0,(P i) 1} : Set E) := by
        cases b <;> cases c
        · exact (hij rfl).elim
        · exact (cpd i).subset ⟨hx,hy⟩
        · exact (cpd i).subset ⟨hy,hx⟩
        · exact (hij rfl).elim
      exact ⟨hr,hr⟩
    · exact (disjoint_left.mp (hdis he) (hDP ⟨i,b⟩ hx) (hDP ⟨j,c⟩ hy)).elim
  have j6 : ∀ p ∈ ⋃ i,R i,{i | p ∈ R i}.ncard = 2 := by
    intro p hp
    obtain ⟨⟨i,b⟩,hi⟩ := mem_iUnion.mp hp
    have heq : {k | p ∈ R k} = {(i,false),(i,true)} := by
      ext ⟨j,c⟩
      constructor
      · intro hj
        have hji : j = i := by
          by_contra h
          exact disjoint_left.mp (hdis h) (hRP ⟨j,c⟩ hj) (hRP ⟨i,b⟩ hi)
        subst j
        cases c <;> simp
      · intro hj
        rcases hj with h | h <;> cases h <;> exact hi
    rw [heq]
    exact ncard_pair (by simp)
  have hDs : (⋃ k,D k) = S := by
    rw [hcover]
    ext x
    constructor
    · intro hx
      obtain ⟨k,hk⟩ := mem_iUnion.mp hx
      exact mem_iUnion_of_mem k.1 (hDP k hk)
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      rcases (hAB i).symm.subset hi with ha | hb
      · exact mem_iUnion_of_mem (i,false) ha
      · exact mem_iUnion_of_mem (i,true) hb
  obtain ⟨G,hG,hGs,hdim,_⟩ := mKn D R hD
  exact ⟨G,hG,hGs.trans hDs,hdim,
    mKo D R hD hinter j6 G hG hdim hGs⟩
theorem aaIM
    {E I : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qe E] [Finite I]
    (n : I → ℕ) (P : ∀ k,Polygon E (n k+3))
    (hP : ∀ k,Function.Injective (P k) ∧ (P k).vH)
    (hdis : Pairwise fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ))
    (i j : I) (hij : i ≠ j) (v : Fin 4 → E) (hvi : Function.Injective v)
    (U V W Z : Set E)
    (hU : c8 ℝ U {v 0,v 1})
    (hV : c8 ℝ V {v 2,v 3})
    (hW : c8 ℝ W {v 1,v 2})
    (hZ : c8 ℝ Z {v 3,v 0})
    (hUP : U ⊆ (P i).boundary ℝ) (hVQ : V ⊆ (P j).boundary ℝ)
    (hWO : W ∩ (⋃ k,(P k).boundary ℝ) = {v 1,v 2})
    (hZO : Z ∩ (⋃ k,(P k).boundary ℝ) = {v 3,v 0})
    (hWZ : Disjoint W Z) :
    ∃ G : SimplicialComplex ℝ E,G.faces.Finite ∧
      G.space = ((⋃ k,(P k).boundary ℝ) \
        ((U \ {v 0,v 1}) ∪ (V \ {v 2,v 3}))) ∪ (W ∪ Z) ∧
      asa G.space ∧
      (∀ s ∈ G.faces,s.card ≤ 2) ∧
      (∀ x : G.vertices,(G.lJ.pZ.neighborSet x).ncard = 2) ∧
      Nat.card (ConnectedComponents G.space) + 1 =
        Nat.card (ConnectedComponents ↥(⋃ k,(P k).boundary ℝ)) := by
  classical
  let C : I → Set E := fun k => (P k).boundary ℝ
  have h0P : v 0 ∈ C i := hUP (hU.1 (Or.inl rfl))
  have h1P : v 1 ∈ C i := hUP (hU.1 (Or.inr rfl))
  have h2Q : v 2 ∈ C j := hVQ (hV.1 (Or.inl rfl))
  have h3Q : v 3 ∈ C j := hVQ (hV.1 (Or.inr rfl))
  have qT6 : C i ∪ C j ⊆ ⋃ k,C k := union_subset
    (subset_iUnion _ i) (subset_iUnion _ j)
  have hWO' : W ∩ (C i ∪ C j) = {v 1,v 2} := by
    apply Subset.antisymm ((inter_subset_inter_right W qT6).trans hWO.subset)
    rintro x (rfl | rfl)
    · exact ⟨hW.1 (Or.inl rfl),Or.inl h1P⟩
    · exact ⟨hW.1 (Or.inr rfl),Or.inr h2Q⟩
  have hZO' : Z ∩ (C i ∪ C j) = {v 3,v 0} := by
    apply Subset.antisymm ((inter_subset_inter_right Z qT6).trans hZO.subset)
    rintro x (rfl | rfl)
    · exact ⟨hZ.1 (Or.inl rfl),Or.inr h3Q⟩
    · exact ⟨hZ.1 (Or.inr rfl),Or.inl h0P⟩
  obtain ⟨H,hH,hHs,_,_,k,L,hLi,hL,hLH⟩ := aaJe
    (P i) (P j) (hP i).2 (hP i).1 (hP j).2 (hP j).1 (hdis hij)
    v hvi U V W Z hU hV hW hZ hUP hVQ hWO' hZO' hWZ
  let T : Set E := ⋃ k : {k : I // k ≠ i ∧ k ≠ j},C k
  let A : Set E := (U \ {v 0,v 1}) ∪ (V \ {v 2,v 3})
  have qT7 : L.boundary ℝ = ((C i ∪ C j) \ A) ∪ (W ∪ Z) := hLH.trans hHs
  have kH (l : I) (hli : l ≠ i) (hlj : l ≠ j) : Disjoint (W ∪ Z) (C l) := by
    apply disjoint_left.mpr
    rintro x (hxW | hxZ) hxl
    · rcases hWO.subset ⟨hxW,mem_iUnion_of_mem l hxl⟩ with h | h
      · exact disjoint_left.mp (hdis hli) hxl (h ▸ h1P)
      · exact disjoint_left.mp (hdis hlj) hxl (h ▸ h2Q)
    · rcases hZO.subset ⟨hxZ,mem_iUnion_of_mem l hxl⟩ with h | h
      · exact disjoint_left.mp (hdis hlj) hxl (h ▸ h3Q)
      · exact disjoint_left.mp (hdis hli) hxl (h ▸ h0P)
  have cpg (l : I) (hli : l ≠ i) (hlj : l ≠ j) : Disjoint (L.boundary ℝ) (C l) := by
    rw [qT7]
    exact ((hdis hli).symm.union_left (hdis hlj).symm).mono_left sdiff_subset |>.union_left
      (kH l hli hlj)
  have hpres : asa (L.boundary ℝ ∪ T) :=
    aaJg n P hP hdis i j L hLi hL cpg
  have oL : (⋃ k,C k) = (C i ∪ C j) ∪ T := by
    ext x
    constructor
    · intro hx
      obtain ⟨l,hl⟩ := mem_iUnion.mp hx
      by_cases hli : l = i
      · exact Or.inl (Or.inl (hli ▸ hl))
      by_cases hlj : l = j
      · exact Or.inl (Or.inr (hlj ▸ hl))
      · exact Or.inr (mem_iUnion_of_mem ⟨l,hli,hlj⟩ hl)
    · rintro ((hx | hx) | hx)
      · exact mem_iUnion_of_mem i hx
      · exact mem_iUnion_of_mem j hx
      · obtain ⟨l,hl⟩ := mem_iUnion.mp hx
        exact mem_iUnion_of_mem l.val hl
  have hTA : Disjoint T A := by
    apply disjoint_left.mpr
    intro x hx hxa
    obtain ⟨l,hl⟩ := mem_iUnion.mp hx
    rcases hxa with hu | hv
    · exact disjoint_left.mp (hdis l.property.1) hl (hUP hu.1)
    · exact disjoint_left.mp (hdis l.property.2) hl (hVQ hv.1)
  have hnew : L.boundary ℝ ∪ T = ((⋃ k,C k) \ A) ∪ (W ∪ Z) := by
    rw [qT7,oL]
    ext x
    have hta : x ∈ T → x ∉ A := fun ht => disjoint_left.mp hTA ht
    simp only [mem_union,mem_sdiff]
    tauto
  have hconn (l : I) : IsConnected (C l) := by
    obtain ⟨e⟩ := (P l).blL (hP l).2 (hP l).1
    exact isConnected_iff_connectedSpace.mpr (e.connectedSpace_iff.mpr inferInstance)
  have bQU : IsConnected (L.boundary ℝ) := by
    obtain ⟨e⟩ := L.blL hL hLi
    exact isConnected_iff_connectedSpace.mpr (e.connectedSpace_iff.mpr inferInstance)
  have hcount := aaJf C
    (fun l => (P l).isClosed_boundary) hconn hdis i j hij L.isClosed_boundary bQU cpg
  obtain ⟨G,hG,hGs,hdim,hdeg⟩ := aaJh hpres
  exact ⟨G,hG,hGs.trans hnew,hGs.symm ▸ hpres,hdim,hdeg,hGs.symm ▸ hcount⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "Half" => Set.prod (Set.prod I I) (Icc (0 : ℝ) 1)
local notation "Minus" => Set.prod (Set.prod (Icc (-1 : ℝ) 0) I) (Icc (0 : ℝ) 1)
local notation "Plus" => Set.prod (Set.prod (Icc (0 : ℝ) 1) I) (Icc (0 : ℝ) 1)
local notation "Base" => Set.prod (Set.prod ({0} : Set ℝ) I) (Icc (0 : ℝ) 1)
theorem aaDD
    {X ι : Type*} [Qd X]
    {e : ι → Qb X V3} {E W S F Q : Set X}
    (he : ∀ i j,(e i).symm.trans (e j) ∈ jz V3)
    {u v : C3 → X}
    (hu : e5 e u Minus) (hui : InjOn u Minus)
    (hv : e5 e v Plus) (hvi : InjOn v Plus)
    (huE : u '' Minus ⊆ E) (hvE : ∀ z ∈ Plus,v z ∈ E ↔ z.1.1 = 0)
    (huv : EqOn u v Base)
    (c4J : ∀ z ∈ Minus,u z ∈ W ∧ (u z ∈ S ↔ z.2 = 0) ∧
      (u z ∈ F ↔ z.1.1 = 0) ∧ (u z ∈ Q ↔ z.1.2 ≤ 0))
    (cVk : ∀ z ∈ Plus,v z ∈ W ∧ (v z ∈ S ↔ z.2 = 0) ∧
      (v z ∈ F ↔ z.1.1 = 0) ∧ (v z ∈ Q ↔ z.1.2 ≤ 0)) :
    ∃ f : C3 → X,
      e5 e f Half ∧ InjOn f Half ∧
      EqOn f u Minus ∧ EqOn f v Plus ∧ f 0 = u 0 ∧
      ∀ z ∈ Half,f z ∈ W ∧ (f z ∈ S ↔ z.2 = 0) ∧
        (f z ∈ F ↔ z.1.1 = 0) ∧ (f z ∈ Q ↔ z.1.2 ≤ 0) := by
  have hI := aa2 (by norm_num : (-1 : ℝ) < 1)
  have hP := aa2 (by norm_num : (0 : ℝ) < 1)
  have hM := aa2 (by norm_num : (-1 : ℝ) < 0)
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := (hM.prod hI).prod hP
  obtain ⟨_,_,_,_,_,_,⟨_,⟨L,hL,hLs,_⟩,_⟩,_⟩ := (hP.prod hI).prod hP
  change K.space = Minus at hKs
  change L.space = Plus at hLs
  have nZ : Minus ∩ Plus = Base := by
    ext z
    constructor
    · rintro ⟨hm,hp⟩
      exact ⟨⟨le_antisymm hm.1.1.2 hp.1.1.1,hm.1.2⟩,hm.2⟩
    · intro h
      exact ⟨⟨⟨by rw [h.1.1]; norm_num,h.1.2⟩,h.2⟩,
        ⟨⟨by rw [h.1.1]; norm_num,h.1.2⟩,h.2⟩⟩
  have aqU : Minus ∪ Plus = Half := by
    ext z
    constructor
    · rintro (h | h)
      · exact ⟨⟨⟨h.1.1.1,by linarith [h.1.1.2]⟩,h.1.2⟩,h.2⟩
      · exact ⟨⟨⟨by linarith [h.1.1.1],h.1.1.2⟩,h.1.2⟩,h.2⟩
    · intro h
      by_cases hz : z.1.1 ≤ 0
      · exact Or.inl ⟨⟨⟨h.1.1.1,hz⟩,h.1.2⟩,h.2⟩
      · exact Or.inr ⟨⟨⟨(lt_of_not_ge hz).le,h.1.1.2⟩,h.1.2⟩,h.2⟩
  obtain ⟨f,hf,hfu,hfv⟩ := _root_.dO.bJ8 he K L hK hL
    (hKs.symm ▸ hu) (hLs.symm ▸ hv)
    (fun z hz hz' => huv (nZ.subset ⟨hKs.subset hz,hLs.subset hz'⟩))
  have hf' : e5 e f Half := by simpa only [hKs,hLs,aqU] using hf
  have hfu' : EqOn f u Minus := hKs ▸ hfu
  have hfv' : EqOn f v Plus := hLs ▸ hfv
  have mD (z w : C3) (hz : z ∈ Minus) (hw : w ∈ Plus) (heq : f z = f w) : z = w := by
    have iOq : u z = v w := (hfu' hz).symm.trans (heq.trans (hfv' hw))
    have hw0 := (hvE w hw).mp (iOq ▸ huE ⟨z,hz,rfl⟩)
    have hwM : w ∈ Minus := ⟨⟨by rw [hw0]; norm_num,hw.1.2⟩,hw.2⟩
    exact hui hz hwM (iOq.trans (huv ⟨⟨hw0,hw.1.2⟩,hw.2⟩).symm)
  have hfi : InjOn f Half := by
    intro z hz w hw heq
    rcases aqU.symm.subset hz with hz | hz <;> rcases aqU.symm.subset hw with hw | hw
    · exact hui hz hw ((hfu' hz).symm.trans (heq.trans (hfu' hw)))
    · exact mD z w hz hw heq
    · exact (mD w z hw hz heq.symm).symm
    · exact hvi hz hw ((hfv' hz).symm.trans (heq.trans (hfv' hw)))
  refine ⟨f,hf',hfi,hfu',hfv',hfu' ⟨⟨by norm_num,by norm_num⟩,by norm_num⟩,?_⟩
  intro z hz
  rcases aqU.symm.subset hz with hz | hz
  · rw [hfu' hz]
    exact c4J z hz
  · rw [hfv' hz]
    exact cVk z hz
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
private theorem qSl
    {X E T ι : Type*} [Qd X]
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qa T] [Qc ℝ T] [FiniteDimensional ℝ T]
    {e : ι → Qb X V3}
    (he : ∀ i j,(e i).symm.trans (e j) ∈ jz V3)
    {D : Set E} {j : E → X} (hj : e5 e j D) (hji : InjOn j D)
    (k : X → E) (hkc : Qj k (j '' D))
    (hright : ∀ x ∈ j '' D,j (k x)=x) (hkD : MapsTo k (j '' D) D)
    {W : Set T} {u v : T} {p : T → X}
      (hW : c8 ℝ W {u,v}) (hp : e5 e p W)
      (hpi : InjOn p W) (hpD : p '' W ⊆ j '' D) :
      fF (k ∘ p) W ∧ InjOn (k ∘ p) W := by
    have heq (x : T) (hx : x ∈ W) : j (k (p x)) = p x := hright _ (hpD ⟨x,hx,rfl⟩)
    constructor
    · obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKW,_⟩,_⟩,_⟩ := hW
      rw [←hKW]
      apply hj.a4T he hji K hK
        ((hkc.comp hp.continuousOn (fun x hx => hpD ⟨x,hx,rfl⟩)).mono hKW.subset)
        (fun x hx => hkD (hpD ⟨x,hKW.subset hx,rfl⟩))
      exact (hp.restrict_finite K hK hKW.subset).congr
        (fun x hx => (heq x (hKW.subset hx)).symm)
    · intro x hx y hy hh
      exact hpi hx hy ((heq x hx).symm.trans ((congrArg j hh).trans (heq y hy)))
theorem aaEC
    {X E F G ι : Type*} [Qd X] [T2Space X]
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
    [Qa G] [Qc ℝ G] [FiniteDimensional ℝ G]
    {e : ι → Qb X V3}
    (he : ∀ i j,(e i).symm.trans (e j) ∈ jz V3)
    {D r : Set E} {U : Set F} {V : Set G} {a b : F} {c d : G}
    {j : E → X} {f : F → X} {g : G → X}
    (hD : c8 P2 D r)
    (hU : c8 ℝ U {a,b}) (hV : c8 ℝ V {c,d})
    (hj : e5 e j D) (hji : InjOn j D)
    (hf : e5 e f U) (hfi : InjOn f U)
    (hg : e5 e g V) (hgi : InjOn g V)
    (hab : a ≠ b) (h0 : f a = g c) (h1 : f b = g d)
    (lW : j '' r = f '' U ∪ g '' V)
    (hinter : f '' U ∩ g '' V = {f a,f b}) :
    ∃ A B : Set E, ∃ x y : E,
      c8 ℝ A {x,y} ∧ c8 ℝ B {x,y} ∧
      A ∪ B = r ∧ A ∩ B = {x,y} ∧ x ≠ y ∧
      j '' A = f '' U ∧ j '' B = g '' V ∧ j x = f a ∧ j y = f b := by
  classical
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD.isCompact
  have hje := (hj.continuousOn.domRestrict.isClosedEmbedding
    (fun x y hh => Subtype.ext (hji x.property y.property hh))).isEmbedding
  obtain ⟨k,hkc,hleft,hright,hkD⟩ := hje.dth
  have hfD : f '' U ⊆ j '' D := fun x hx =>
    image_mono hD.1 (lW.symm.subset (Or.inl hx))
  have hgD : g '' V ⊆ j '' D := fun x hx =>
    image_mono hD.1 (lW.symm.subset (Or.inr hx))
  have hfK := qSl he hj hji k hkc hright hkD hU hf hfi hfD
  have hgK := qSl he hj hji k hkc hright hkD hV hg hgi hgD
  let A := (k ∘ f) '' U
  let B := (k ∘ g) '' V
  have hA := hU.image hfK.1 hfK.2
  have hB := hV.image hgK.1 hgK.2
  simp only [image_insert_eq,image_singleton,Function.comp_apply] at hA hB
  rw [←h0,←h1] at hB
  have hjA : j '' A = f '' U := by
    rw [←image_comp]
    exact image_congr (fun x hx => hright _ (hfD ⟨x,hx,rfl⟩))
  have hjB : j '' B = g '' V := by
    rw [←image_comp]
    exact image_congr (fun x hx => hright _ (hgD ⟨x,hx,rfl⟩))
  have hAD : A ⊆ D := by rintro _ ⟨x,hx,rfl⟩; exact hkD (hfD ⟨x,hx,rfl⟩)
  have hBD : B ⊆ D := by rintro _ ⟨x,hx,rfl⟩; exact hkD (hgD ⟨x,hx,rfl⟩)
  have hFA : j (k (f a)) = f a := hright _ (hfD ⟨a,hU.1 (by simp),rfl⟩)
  have hFB : j (k (f b)) = f b := hright _ (hfD ⟨b,hU.1 (by simp),rfl⟩)
  refine ⟨A,B,k (f a),k (f b),hA,hB,?_,?_,?_,hjA,hjB,hFA,hFB⟩
  · apply Subset.antisymm
    · intro x hx
      have hxD : x ∈ D := hx.elim (fun h => hAD h) (fun h => hBD h)
      have hxj : j x ∈ j '' r := by
        rw [lW]
        exact hx.elim (fun h => Or.inl (hjA.subset ⟨x,h,rfl⟩))
          (fun h => Or.inr (hjB.subset ⟨x,h,rfl⟩))
      obtain ⟨y,hy,hh⟩ := hxj
      exact hji (hD.1 hy) hxD hh ▸ hy
    · intro x hx
      rcases lW.subset (mem_image_of_mem j hx) with hxf | hxg
      · obtain ⟨y,hy,hh⟩ := hjA.symm.subset hxf
        exact Or.inl (hji (hAD hy) (hD.1 hx) hh ▸ hy)
      · obtain ⟨y,hy,hh⟩ := hjB.symm.subset hxg
        exact Or.inr (hji (hBD hy) (hD.1 hx) hh ▸ hy)
  · apply Subset.antisymm
    · intro x hx
      have hh := hinter.subset ⟨hjA.subset ⟨x,hx.1,rfl⟩,hjB.subset ⟨x,hx.2,rfl⟩⟩
      simp only [mem_insert_iff,mem_singleton_iff] at hh ⊢
      rcases hh with hh | hh
      · exact Or.inl ((hleft _ (hAD hx.1)).symm.trans (congrArg k hh))
      · exact Or.inr ((hleft _ (hAD hx.1)).symm.trans (congrArg k hh))
    · intro x hx
      exact ⟨hA.1 hx,hB.1 hx⟩
  · intro hh
    exact hab (hfi (hU.1 (by simp)) (hU.1 (by simp))
      (hFA.symm.trans ((congrArg j hh).trans hFB)))
end PoincareMT.aY
end
section
open Set Geometry Metric
namespace Geometry
theorem e5.qRJ
    {E V X Y ι κ : Type*}
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
    [Qd X] [Qd Y]
    {e : ι → Qb X V} {d : κ → Qb Y V}
    {f : E → X} (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hf : e5 e f K.space) (M : Qb X Y)
    (hmap : MapsTo f K.space M.source) (hcover : ∀ y, ∃ j, y ∈ (d j).source)
    (hM : ∀ i j, (e i).symm.trans (M.trans (d j)) ∈ jz V) :
    e5 d (M ∘ f) K.space := by
  have hcont : Qj (M ∘ f) K.space :=
    M.continuousOn.comp hf.continuousOn hmap
  refine ⟨hcont,?_⟩
  intro x
  obtain ⟨i,J,U,_,_,hU,hxU,hUJ,hfJ,aae⟩ := hf.coordinates x
  obtain ⟨j,hxj⟩ := hcover (M (f x))
  let O : Set K.space := U ∩ (fun y => M (f y)) ⁻¹' (d j).source
  have hO : IsOpen O := hU.inter ((d j).open_source.preimage hcont.domRestrict)
  obtain ⟨L,W,hL,hLK,hW,hxW,hWL,hLO⟩ :=
    K.a7f hK x hO ⟨hxU,hxj⟩
  have hLV (y : E) (hy : y ∈ L.space) : (⟨y,hLK hy⟩ : K.space) ∈ U :=
    (hLO (show (⟨y,hLK hy⟩ : K.space) ∈ Subtype.val ⁻¹' L.space from hy)).1
  have hLj (y : E) (hy : y ∈ L.space) : M (f y) ∈ (d j).source :=
    (hLO (show (⟨y,hLK hy⟩ : K.space) ∈ Subtype.val ⁻¹' L.space from hy)).2
  have hLJ : L.space ⊆ J.space := by
    intro y hy
    exact hUJ ⟨⟨y,hLK hy⟩,hLV y hy,rfl⟩
  let T := (e i).symm.trans (M.trans (d j))
  have hmaps : MapsTo ((e i) ∘ f) L.space T.source := by
    intro y hy
    have hfi : f y ∈ (e i).source := hfJ (hLJ hy)
    refine ⟨(e i).map_source hfi,?_⟩
    change (e i).symm (e i (f y)) ∈ M.source ∧
      M ((e i).symm (e i (f y))) ∈ (d j).source
    rw [(e i).left_inv hfi]
    exact ⟨hmap (hLK hy),hLj y hy⟩
  refine ⟨j,L,W,hL,hLK,hW,hxW,hWL,fun y hy => hLj y hy,?_⟩
  apply ((hM i j).1.afH
    (aae.restrict L hL hLJ) hmaps).congr
  intro y hy
  change d j (M ((e i).symm (e i (f y)))) = d j (M (f y))
  rw [(e i).left_inv (hfJ (hLJ hy))]
end Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem oG.mIH
    {X Y ι κ : Type*} [Qd X] [Qd Y]
    {e : ι → Qb X V3} {d : κ → Qb Y V3}
    {S : Set X} (s : oG e S) (M : Qb X Y)
    (hS : S ⊆ M.source) (hcover : ∀ y, ∃ j, y ∈ (d j).source)
    (hM : ∀ i j, (e i).symm.trans (M.trans (d j)) ∈ jz V3) :
    Nonempty (oG d (M '' S)) := by
  obtain ⟨_,_,_,_,_,_,⟨_,⟨B,hB,hBs,_⟩,_⟩,_⟩ :=
    (arl : c8 V3
      (closedBall (0 : V3) 1) (sphere (0 : V3) 1))
  let K := B.aVZ (closedBall (0 : V3) 1)
  have hK : K.faces.Finite := B.a8i _ hB
  have hKs : K.space = sphere (0 : V3) 1 := by
    rw [B.a8j isClosed_closedBall (convex_closedBall _ _)
      ⟨0,ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hBs,
      frontier_closedBall _ one_ne_zero]
  have am5 : e5 e s.map K.space := hKs.symm ▸ s.afd
  have hmap : MapsTo s.map K.space M.source := by
    intro x hx
    rw [s.map_eq ⟨x,hKs.subset hx⟩]
    exact hS (s.parametrization ⟨x,hKs.subset hx⟩).property
  refine ⟨{
    parametrization := s.parametrization.trans (M.homeomorphOfImageSubsetSource hS rfl)
    map := M ∘ s.map
    map_eq := ?_
    afd := ?_ }⟩
  · intro x
    change M (s.map x) = M (s.parametrization x)
    rw [s.map_eq]
  · simpa only [hKs] using am5.qRJ K hK M hmap hcover hM
theorem adW.mIH
    {X Y ι κ : Type*} [Qd X] [Qd Y]
    {e : ι → Qb X V3} {d : κ → Qb Y V3}
    {D S : Set X} (b : adW e D S) (M : Qb X Y)
    (hD : D ⊆ M.source) (hcover : ∀ y, ∃ j, y ∈ (d j).source)
    (hM : ∀ i j, (e i).symm.trans (M.trans (d j)) ∈ jz V3) :
    Nonempty (adW d (M '' D) (M '' S)) := by
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ :=
    (arl : c8 V3
      (closedBall (0 : V3) 1) (sphere (0 : V3) 1))
  have am5 : e5 e b.map K.space := hKs.symm ▸ b.afd
  have hmap : MapsTo b.map K.space M.source := by
    intro x hx
    rw [b.map_eq ⟨x,hKs.subset hx⟩]
    exact hD (b.parametrization ⟨x,hKs.subset hx⟩).property
  refine ⟨{
    aoY := image_mono b.aoY
    parametrization := b.parametrization.trans (M.homeomorphOfImageSubsetSource hD rfl)
    map := M ∘ b.map
    map_eq := ?_
    afd := ?_
    aBy := ?_ }⟩
  · intro x
    change M (b.map x) = M (b.parametrization x)
    rw [b.map_eq]
  · simpa only [hKs] using am5.qRJ K hK M hmap hcover hM
  · intro x
    change M (b.parametrization x) ∈ M '' S ↔ _
    rw [←b.aBy x]
    constructor
    · rintro ⟨y,hy,heq⟩
      exact (M.injOn (hD (b.aoY hy)) (hD (b.parametrization x).property) heq) ▸ hy
    · intro hx
      exact mem_image_of_mem M hx
theorem alo.aaCR
    {X Y ι κ : Type*} [Qd X] [Qd Y]
    {e : ι → Qb X V3} {d : κ → Qb Y V3}
    {R : Set X} {T : Set Y} (hT : alo d T) (he : j3 e R)
    (M : Qb X Y) (hTM : T ⊆ M.target)
    (hR : R ⊆ M.source) (wD : M.IsImage R T)
    (hM : ∀ i j, (e i).symm.trans (M.trans (d j)) ∈ jz V3) :
    alo e R := by
  refine ⟨he,?_⟩
  intro S hS hs
  obtain ⟨s⟩ := hs
  have hSM : S ⊆ M.source := hS.trans (interior_subset.trans hR)
  have hs' := s.mIH M hSM hT.1.cover hM
  have hST : M '' S ⊆ interior T := by
    rintro y ⟨x,hx,rfl⟩
    exact (wD.interior.apply_mem_iff (hSM hx)).mpr (hS hx)
  obtain ⟨D,hDT,⟨b⟩⟩ := hT.2 _ hST hs'
  have hrev (j : κ) (i : ι) : (d j).symm.trans (M.symm.trans (e i)) ∈
      jz V3 := by
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm,OpenPartialHomeomorph.trans_assoc] using
      (jz V3).symm (hM i j)
  have hDM : D ⊆ M.symm.source := hDT.trans hTM
  have hball := b.mIH M.symm hDM he.cover hrev
  have hcancel : M.symm '' (M '' S) = S := by
    rw [image_image]
    exact (show EqOn (M.symm ∘ M) id S from fun _ hx => M.left_inv (hSM hx)).image_eq_self
  rw [hcancel] at hball
  refine ⟨M.symm '' D,?_,hball⟩
  rintro x ⟨y,hy,rfl⟩
  apply (wD.apply_mem_iff (M.map_target (hDM hy))).mp
  rw [M.right_inv (hDM hy)]
  exact hDT hy
theorem alo.qNE
    {X Y ι κ : Type*} [Qd X] [Qd Y]
    {e : ι → Qb X V3} {d : κ → Qb Y V3}
    {R : Set X} {T : Set Y} (hT : alo d T) (he : j3 e R)
    (M : Qb X Y)
    (hR : R ⊆ M.source) (himage : M '' R = T)
    (hM : ∀ i j, (e i).symm.trans (M.trans (d j)) ∈ jz V3) :
    alo e R := by
  have hTM : T ⊆ M.target := by
    rw [←himage]
    rintro y ⟨x,hx,rfl⟩
    exact M.map_source (hR hx)
  apply hT.aaCR he M hTM hR _ hM
  intro x hx
  rw [←himage]
  constructor
  · rintro ⟨y,hy,heq⟩
    exact M.injOn (hR hy) hx heq ▸ hy
  · intro hxR
    exact mem_image_of_mem M hxR
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.aaCJ
    {X ι κ : Type*} [Qd X]
    (e : ι → Qb X V3)
    (a : κ → Qb X V3) {R E O : Set X}
    (he : j3 e R) (ha : j3 a E)
    (hO : IsOpen O) (cW : frontier R ⊆ O)
    (r : ι → κ) (hret : ∀ i, a (r i) = (e i).restrOpen O hO) :
    j3 a R ∧
      aIT e a (ContinuousMap.id R) ((Subtype.val : R → X) ⁻¹' O) ∧
      aIT a e (ContinuousMap.id R) ((Subtype.val : R → X) ⁻¹' O) ∧
      aIT e a (ContinuousMap.id (univ : Set X))
        ((Subtype.val : ↥(univ : Set X) → X) ⁻¹' O) ∧
      aIT a e (ContinuousMap.id (univ : Set X))
        ((Subtype.val : ↥(univ : Set X) → X) ⁻¹' O) := by
  let old := fun i => (e i).restrOpen O hO
  have mD (i : ι) (j : κ) :
      ((e i).restrOpen O hO).symm.trans (a j) ∈ jz V3 := by
    rw [← hret i]
    exact ha.compatible (r i) j
  have arT (c d : Qb X V3)
      (h : c.symm.trans d ∈ jz V3) :
      (c.restrOpen O hO).symm.trans (d.restrOpen O hO) ∈ jz V3 := by
    apply (amL _).mpr
    exact h.1.mono ((c.restrOpen O hO).symm.trans (d.restrOpen O hO)).open_source
      (fun _ hx => ⟨hx.1.1, hx.2.1⟩)
  have haR : j3 a R := by
    refine ⟨ha.cover, ha.compatible, he.closed, ?_⟩
    intro x hx
    obtain ⟨ell, v, B, hv, hxB, hzero, hB, kF⟩ := he.halfspace x hx
    refine ⟨ell, v, B.restrOpen O hO, hv, ⟨hxB, cW hx⟩, hzero, ?_, ?_⟩
    · intro j
      apply iOk old
      · intro y hy
        obtain ⟨i, hi⟩ := he.cover y
        exact ⟨i, hi, hy.2.2⟩
      · intro i
        exact mD i j
      · intro i
        exact arT _ _ (hB i)
    · intro y hy
      exact kF y hy.1
  obtain ⟨yI, ano⟩ :=
    ked e a he haR hO mD
  have heU : j3 e (univ : Set X) := by
    refine ⟨he.cover, he.compatible, isClosed_univ, ?_⟩
    simp only [frontier_univ, mem_empty_iff_false, forall_false, implies_true]
  have haU : j3 a (univ : Set X) := by
    refine ⟨ha.cover, ha.compatible, isClosed_univ, ?_⟩
    simp only [frontier_univ, mem_empty_iff_false, forall_false, implies_true]
  obtain ⟨aEL, fXs⟩ :=
    ked e a heU haU hO mD
  exact ⟨haR, yI, ano, aEL, fXs⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E] [Qe E]
  (K L : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype L.faces]
omit [Fintype L.faces] in
theorem qZq
    {s t : Finset E} (hs : s ∈ K.faces) (hst : s ⊂ t) :
    K.m6 t ≤ (K.m6 s).link (s.centroid ℝ id) := by
  exact K.eg9 hs hst
omit [Qe E] [Fintype L.faces] in
theorem aaXt [Finite L.faces]
    (hLK : L ≤ K) (aIs : ∀ t ∈ L.faces, t.card ≤ 3)
    {s : Finset E} (hs : s ∈ L.faces) (hscard : s.card = 3) :
    (K.m6 s).space ∩ L.space = {s.centroid ℝ id} := by
  classical
  let : Fintype L.faces := Fintype.ofFinite _
  rw [K.aQO L hLK]
  apply L.e12 hs
  intro t ht hst
  exact (Finset.eq_of_subset_of_card_le hst (by
    rw [hscard]
    exact aIs t ht)).symm
omit [Qe E] [Fintype L.faces] in
theorem aaXu
    (aIs : ∀ t ∈ L.faces, t.card ≤ 3)
    (kL : ∀ t ∈ K.faces, (∀ p ∈ t, p ∈ L.vertices) → t ∈ L.faces)
    {t u : Finset E} (ht : t ∈ L.faces) (hu : u ∈ L.faces)
    (htcard : t.card = 3) (hucard : u.card = 3) (htu : t ≠ u) :
    Disjoint (K.m6 t).space (K.m6 u).space := by
  classical
  have hnot : t ∪ u ∉ K.faces := by
    intro h
    have hL := kL _ h (fun p hp => (Finset.mem_union.mp hp).elim
      (fun hp => L.ala ht hp) (fun hp => L.ala hu hp))
    have hle := aIs _ hL
    have he : t ∪ u = t := (Finset.eq_of_subset_of_card_le
      Finset.subset_union_left (by omega)).symm
    have hut : u ⊆ t := he ▸ Finset.subset_union_right
    exact htu (Finset.eq_of_subset_of_card_le hut (by omega)).symm
  apply disjoint_iff_inter_eq_empty.mpr
  rw [K.bYL]
  exact K.bh1
    ((L.nonempty_of_mem_faces ht).mono Finset.subset_union_left) hnot
theorem aaKz [FiniteDimensional ℝ E]
    (hLK : L ≤ K) (aIs : ∀ t ∈ L.faces, t.card ≤ 3)
    (kL : ∀ t ∈ K.faces, (∀ p ∈ t, p ∈ L.vertices) → t ∈ L.faces)
    {s : Finset E} (hs : s ∈ L.faces) (hscard : s.card = 2)
    (rP : (L.aaQ s).vertices.ncard = 2)
    (hI : c8 ℝ (K.aaQ s).space (L.aaQ s).space) :
    c8 (ℝ × ℝ) (K.m6 s).space
        (((K.m6 s).link (s.centroid ℝ id)).space ∪
          (L.m6 s).space) ∧
      (K.m6 s).space ∩ L.space = (L.m6 s).space ∧
      ∃ t u : Finset E, t ∈ L.faces ∧ u ∈ L.faces ∧
        t.card = 3 ∧ u.card = 3 ∧ s ⊆ t ∧ s ⊆ u ∧ t ≠ u ∧
        (∀ v ∈ L.faces, s ⊆ v → v.card = 3 → v = t ∨ v = u) ∧
        c8 ℝ ((K.m6 s).link (s.centroid ℝ id)).space
          {t.centroid ℝ id, u.centroid ℝ id} ∧
        c8 ℝ (L.m6 s).space
          {t.centroid ℝ id, u.centroid ℝ id} ∧
        (L.m6 s).space =
          segment ℝ (s.centroid ℝ id) (t.centroid ℝ id) ∪
            segment ℝ (s.centroid ℝ id) (u.centroid ℝ id) ∧
        ((K.m6 s).link (s.centroid ℝ id)).space ∩
            (L.m6 s).space = {t.centroid ℝ id, u.centroid ℝ id} ∧
        (K.m6 t).space ⊆
          ((K.m6 s).link (s.centroid ℝ id)).space ∧
        (K.m6 u).space ⊆
          ((K.m6 s).link (s.centroid ℝ id)).space ∧
        (K.m6 t).space ∩ (L.m6 s).space =
          {t.centroid ℝ id} ∧
        (K.m6 u).space ∩ (L.m6 s).space =
          {u.centroid ℝ id} ∧
        Disjoint (K.m6 t).space (K.m6 u).space := by
  classical
  obtain ⟨t, u, ht, hu, htc, huc, hst, hsu, htu, k9, cVc, eBE⟩ :=
    K.qM0 L hLK aIs hs hscard rP hI
  have hW := L.dgQ aIs
    hs ht hu hscard htc huc hst hsu htu k9
  have dOj : ((L.m6 s).link (s.centroid ℝ id)).space.Nonempty := by
    rw [cVc]
    simp
  have hcone := (L.m6 s).qMy
    (L.blJ hs) dOj
  rw [L.bpt hs, cVc] at hcone
  have hpair : ({t.centroid ℝ id, u.centroid ℝ id} : Set E) =
      {t.centroid ℝ id} ∪ {u.centroid ℝ id} := by ext x; simp [or_comm]
  rw [hpair, convexJoin_union_right, convexJoin_singletons, convexJoin_singletons] at hcone
  have nZ := cEv
    (K.m6 s) (L.m6 s)
    (K.bG0 L hLK s) (s.centroid ℝ id)
    (L.bpt hs)
  have hstrict (v : Finset E) (hsv : s ⊆ v) (hvc : v.card = 3) : s ⊂ v := by
    apply hsv.ssubset_of_ne
    intro he
    have hc := congrArg Finset.card he
    omega
  have kS (v : Finset E) (hv : v ∈ L.faces) (hvc : v.card = 3) (hsv : s ⊆ v) :
      (K.m6 v).space ∩ (L.m6 s).space =
        {v.centroid ℝ id} := by
    rw [← K.aQO L hLK s, ← inter_assoc,
      K.bYL, Finset.union_eq_left.mpr hsv]
    exact K.aaXt L hLK aIs hv hvc
  refine ⟨K.aapz L hLK aIs hs hscard rP hI,
    K.aQO L hLK s,
    t, u, ht, hu, htc, huc, hst, hsu, htu, k9, eBE, hW.1, hcone, ?_,
    zV (K.qZq (hLK hs) (hstrict t hst htc)),
    zV (K.qZq (hLK hs) (hstrict u hsu huc)),
    kS t ht htc hst, kS u hu huc hsu,
    K.aaXu L aIs kL ht hu htc huc htu⟩
  rw [inter_comm, ← nZ, cVc]
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E F : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
  [Qe E]
  {ι : Type*} [Finite ι] [Nonempty ι]
theorem n9.qZm
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {f : E → F} (hf : K.n9 f) (hinj : InjOn f K.space)
    {p : E} (hp : p ∈ K.vertices) (hfp : f p = 0)
    (hself : (K.jZ p).space = K.space)
    (A : F →ₗ[ℝ] ℝ) (v : F) (hv : 0 < A v)
    (kH : f '' K.space ⊆ {x | 0 ≤ A x})
    {U : Set F} (hU : IsOpen U) (h0U : (0 : F) ∈ U)
    (kF : U ∩ {x | 0 ≤ A x} ⊆ f '' K.space)
    (c : F ≃L[ℝ] (ι → ℝ)) :
    ∃ (C : Set F) (H : K.space ≃ₜ (C ∩ {x | 0 ≤ A x} : Set F)),
      Qg C ∧ Convex ℝ C ∧ (0 : F) ∈ interior C ∧
      (∃ J : SimplicialComplex ℝ F, J.faces.Finite ∧ J.space = C) ∧
      c8 F K.space
        ((K.link p).space ∪ (K.space ∩ {x | A (f x) = 0})) ∧
      H.f8 ∧
      (∀ x : K.space, (x : E) ∈ (K.link p).space ↔ (H x : F) ∈ frontier C) ∧
      ∀ x : K.space, A (H x : F) = 0 ↔ A (f x) = 0 := by
  classical
  let J := hf.afc hinj
  have hJ := hf.apx hinj hK
  have hJs : J.space = f '' K.space := hf.akX hinj
  have hJp : (0 : F) ∈ J.vertices := by
    rw [hf.aTS hinj]
    exact ⟨p, hp, hfp⟩
  have bpr : (J.jZ 0).space = J.space := by
    have h := hf.df7 hinj hp
    change (J.jZ (f p)).space = f '' (K.jZ p).space at h
    simpa only [hfp, hself, ← hJs] using h
  have a2e : (J.link 0).space = f '' (K.link p).space := by
    have h := hf.blI hinj hp
    change (J.link (f p)).space = f '' (K.link p).space at h
    simpa only [hfp] using h
  obtain ⟨C, H, hC, hcv, hC0, am5, hpair, hH, fq, hzero⟩ :=
    J.aaXj hJ hJp A v hv
      (hJs.subset.trans kH) hU h0U (kF.trans hJs.symm.subset) c
  let e := hf.gTk hinj hK
  have he : e.f8 := ⟨f, ⟨K, hK, rfl, hf⟩, fun _ => rfl⟩
  let d := e.trans (Homeomorph.setCongr bpr.symm)
  have hd : d.f8 := he.setCongr rfl bpr.symm
  have qZn : (K.link p).space ⊆ K.space :=
    (zV (K.c4x p)).trans hself.subset
  have ace (x : K.space) : (x : E) ∈ (K.link p).space ↔
      (d x : F) ∈ (J.link 0).space := by
    change (x : E) ∈ (K.link p).space ↔ f x ∈ (J.link 0).space
    rw [a2e]
    constructor
    · exact fun hx => mem_image_of_mem f hx
    · rintro ⟨y, hy, heq⟩
      exact hinj (qZn hy) x.property heq ▸ hy
  have f71 : c8 F K.space
      ((K.link p).space ∪ (K.space ∩ {x | A (f x) = 0})) := by
    apply hpair.bnm (union_subset qZn inter_subset_left) d hd
    intro x
    change ((x : E) ∈ (K.link p).space ∨
      (x : E) ∈ K.space ∧ A (f x) = 0) ↔
      (d x : F) ∈ (J.link 0).space ∨
        (d x : F) ∈ (J.jZ 0).space ∧ A (d x : F) = 0
    simp only [x.property, (d x).property, true_and]
    exact or_congr (ace x) Iff.rfl
  exact ⟨C, d.trans H, hC, hcv, hC0, am5, f71, hd.trans hH,
    fun x => (ace x).trans (fq (d x)), fun x => hzero (d x)⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V" => (ℝ × ℝ)
private theorem aaXK
    {D q B w W : Set V} {a b : V}
    (hD : c8 V D q) (hB : c8 V B (w ∪ W))
    (hw : c8 ℝ w {a, b}) (hW : c8 ℝ W {a, b})
    (hab : a ≠ b) (ha : a ∈ q) (hb : b ∈ q)
    (kZ : w \ {a, b} ⊆ D \ q) (bwM : W \ {a, b} ⊆ D \ q)
    (nZ : w ∩ W = {a, b}) :
    ∃ C₀ C₁ q₀ q₁ : Set V,
      c8 V C₀ q₀ ∧ c8 V C₁ q₁ ∧
      C₀ ∩ B = w ∧ C₁ ∩ B = W ∧ C₀ ∩ C₁ ⊆ {a, b} ∧
      (C₀ ∪ B) ∪ C₁ = D ∧ w ⊆ q₀ ∧ W ⊆ q₁ := by
  obtain ⟨u, v, hu, hv, huv, gRI⟩ := hD.b3g ha hb hab
  obtain ⟨L₀, L₁, hL₀, hL₁, hcover, agh, bjM, bKd⟩ :=
    hD.ciP hu hv hW hab gRI.subset huv bwM
  have huq : u ⊆ q := subset_union_left.trans huv.subset
  have hvq : v ⊆ q := subset_union_right.trans huv.subset
  obtain ⟨x, hx⟩ := hw.sdiff_nonempty
  have hnot (y : V) (hy : y ∈ w \ {a, b}) : y ∉ W :=
    fun hyW => hy.2 (nZ.subset ⟨hy.1, hyW⟩)
  have lU {L l : Set V} (hL : c8 V L (l ∪ W))
      (hlq : l ⊆ q) (hxL : x ∈ L) : w \ {a, b} ⊆ L \ (l ∪ W) := by
    have kO (y : V) (hy : y ∈ w \ {a, b}) : y ∉ l ∪ W := by
      rintro (hyl | hyW)
      · exact (kZ hy).2 (hlq hyl)
      · exact hnot y hy hyW
    have hdis : Disjoint (frontier (interior L)) (w \ {a, b}) := by
      rw [hL.dYC rfl]
      exact disjoint_left.mpr (fun y hy hz => kO y hz hy)
    have aga : x ∈ interior L :=
      (hL.aYn rfl).symm.subset ⟨hxL, kO x hx⟩
    have hh := hw.bnp.isPreconnected.aTT
      isOpen_interior hdis ⟨x, hx, aga⟩
    exact hh.trans (hL.aYn rfl).subset
  obtain ⟨L, C, l, r, hL, hC, hl, hr, hlW, hLC, mNE, hwL⟩ :
      ∃ L C l r : Set V,
        c8 V L (l ∪ W) ∧ c8 V C (W ∪ r) ∧
        c8 ℝ l {a, b} ∧ c8 ℝ r {a, b} ∧
        l ∩ W = {a, b} ∧ L ∪ C = D ∧ L ∩ C = W ∧
        w \ {a, b} ⊆ L \ (l ∪ W) := by
    rcases hcover.symm.subset (kZ hx).1 with hxL | hxL
    · refine ⟨L₀, L₁, u, v, hL₀, hL₁, hu, hv, ?_, hcover, agh,
        lU hL₀ huq hxL⟩
      apply Subset.antisymm
      · rintro y ⟨hyu, hyW⟩
        by_contra hn
        exact (bwM ⟨hyW, hn⟩).2 (huq hyu)
      · exact subset_inter hu.1 hW.1
    · have hL₁' : c8 V L₁ (v ∪ W) := by simpa only [union_comm] using hL₁
      have hL₀' : c8 V L₀ (W ∪ u) := by simpa only [union_comm] using hL₀
      refine ⟨L₁, L₀, v, u, hL₁', hL₀', hv, hu, ?_,
        (union_comm _ _).trans hcover, (inter_comm _ _).trans agh,
        lU hL₁' hvq hxL⟩
      apply Subset.antisymm
      · rintro y ⟨hyv, hyW⟩
        by_contra hn
        exact (bwM ⟨hyW, hn⟩).2 (hvq hyv)
      · exact subset_inter hv.1 hW.1
  obtain ⟨E, B', hE, hB', hEB, hEBw, hEl, hB'W⟩ :=
    hL.ciP hl hW hw hab hlW.subset rfl hwL
  have hBB : B' = B := by
    apply hB'.mNF
    simpa only [union_comm] using hB
  subst B'
  have hBL : B ⊆ L := subset_union_right.trans hEB.subset
  have hEL : E ⊆ L := subset_union_left.trans hEB.subset
  have hCB : C ∩ B = W := by
    apply Subset.antisymm
    · exact fun y hy => mNE.subset ⟨hBL hy.2, hy.1⟩
    · exact fun y hy => ⟨(mNE.symm.subset hy).2, hB.1 (Or.inr hy)⟩
  have hEC : E ∩ C ⊆ {a, b} := by
    intro y hy
    have hyW : y ∈ W := mNE.subset ⟨hEL hy.1, hy.2⟩
    have hyl : y ∈ l := hEl.subset ⟨hy.1, Or.inr hyW⟩
    exact hlW.subset ⟨hyl, hyW⟩
  refine ⟨E, C, l ∪ w, W ∪ r, hE, hC, hEBw, hCB, hEC, ?_,
    subset_union_right, subset_union_left⟩
  rw [hEB, hLC]
private theorem qZx
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {A B : Set E} {f g : E → E}
    (hf : fF f A) (hg : fF g B)
    (hfi : InjOn f A) (hgi : InjOn g B) (hfA : MapsTo f A A) (hgB : MapsTo g B B)
    (jVK : EqOn f id (A ∩ B)) (juS : EqOn g id (A ∩ B)) :
    ∃ F : E → E, fF F (A ∪ B) ∧ InjOn F (A ∪ B) ∧
      MapsTo F (A ∪ B) (A ∪ B) ∧ EqOn F f A ∧ EqOn F g B := by
  classical
  let F := A.piecewise f g
  have hFa : EqOn F f A := fun x hx => piecewise_eq_of_mem A f g hx
  have hFb : EqOn F g B := by
    intro x hx
    by_cases hxA : x ∈ A
    · rw [hFa hxA, jVK ⟨hxA, hx⟩, juS ⟨hxA, hx⟩]
    · exact piecewise_eq_of_notMem A f g hxA
  have mD {x y : E} (hx : x ∈ A) (hy : y ∈ B) (heq : f x = g y) : x = y := by
    have hzA : g y ∈ A := heq ▸ hfA hx
    have hzB : g y ∈ B := hgB hy
    have hxz : x = g y := hfi hx hzA (heq.trans (jVK ⟨hzA, hzB⟩).symm)
    have hyz : y = g y := hgi hy hzB (juS ⟨hzA, hzB⟩).symm
    exact hxz.trans hyz.symm
  refine ⟨F, bJZ (hf.congr hFa.symm) (hg.congr hFb.symm),
    ?_, ?_, hFa, hFb⟩
  · intro x hx y hy hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · apply hfi hx hy
      rwa [hFa hx, hFa hy] at hxy
    · apply mD hx hy
      rwa [hFa hx, hFb hy] at hxy
    · apply (mD hy hx _).symm
      simpa only [hFa hy, hFb hx] using hxy.symm
    · apply hgi hx hy
      rwa [hFb hx, hFb hy] at hxy
  · intro x hx
    rcases hx with hx | hx
    · rw [hFa hx]
      exact Or.inl (hfA hx)
    · rw [hFb hx]
      exact Or.inr (hgB hx)
theorem qZy
    {D q B w W U : Set V} {a b : V}
    (hD : c8 V D q) (hB : c8 V B (w ∪ W))
    (hw : c8 ℝ w {a, b}) (hW : c8 ℝ W {a, b})
    (hab : a ≠ b) (ha : a ∈ q) (hb : b ∈ q)
    (kZ : w \ {a, b} ⊆ D \ q) (bwM : W \ {a, b} ⊆ D \ q)
    (nZ : w ∩ W = {a, b}) (hU : IsOpen U) (hBU : B ⊆ U) :
    ∃ F : V → V, fF F D ∧ InjOn F D ∧
      MapsTo F D (D ∩ U) ∧ EqOn F id B ∧ B ⊆ D := by
  obtain ⟨C₀, C₁, q₀, q₁, hC₀, hC₁, hC₀B, hC₁B, lo8, hcover, hwq, hWq⟩ :=
    aaXK hD hB hw hW hab ha hb kZ bwM nZ
  have hwB : w ⊆ B := subset_union_left.trans hB.1
  have hWB : W ⊆ B := subset_union_right.trans hB.1
  obtain ⟨f, hf, hfi, aEP, byU⟩ :=
    qZk hC₀ hw hab hwq hU (hwB.trans hBU)
  obtain ⟨g, hg, hgi, aQG, a5W⟩ :=
    qZk hC₁ hW hab hWq hU (hWB.trans hBU)
  have hid : fF (id : V → V) B := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKB, _⟩, _⟩, _⟩ := hB
    exact ⟨K, hK, hKB, K.wY (ContinuousAffineMap.id ℝ V)⟩
  obtain ⟨F₀, hF₀, hF₀i, aaXQ, hF₀f, mNG⟩ :=
    qZx hf hid hfi (fun _ _ _ _ h => h)
      (fun x hx => (aEP hx).1) (fun _ hx => hx)
      (hC₀B.symm ▸ byU) (fun _ _ => rfl)
  have hiW : (C₀ ∪ B) ∩ C₁ ⊆ W := by
    rintro x ⟨hx | hx, hxC⟩
    · exact hW.1 (lo8 ⟨hx, hxC⟩)
    · exact hC₁B.subset ⟨hxC, hx⟩
  have dsE : EqOn F₀ id ((C₀ ∪ B) ∩ C₁) := by
    intro x hx
    exact mNG (hWB (hiW hx))
  obtain ⟨F, hF, hFi, cfj, mNH, hFg⟩ :=
    qZx hF₀ hg hF₀i hgi aaXQ
      (fun x hx => (aQG hx).1) dsE (a5W.mono hiW)
  have hFU : MapsTo F ((C₀ ∪ B) ∪ C₁) U := by
    rintro x ((hx | hx) | hx)
    · rw [mNH (Or.inl hx), hF₀f hx]
      exact (aEP hx).2
    · rw [mNH (Or.inr hx), mNG hx]
      exact hBU hx
    · rw [hFg hx]
      exact (aQG hx).2
  refine ⟨F, hcover ▸ hF, hcover ▸ hFi, ?_, ?_, ?_⟩
  · intro x hx
    have hx' := hcover.symm.subset hx
    exact ⟨hcover.subset (cfj hx'), hFU hx'⟩
  · intro x hx
    exact (mNH (Or.inr hx)).trans (mNG hx)
  · exact subset_union_right.trans (subset_union_left.trans hcover.subset)
theorem aaph
    {W B U : Set V} {a b : V}
    (hW : c8 ℝ W {a, b}) (hab : a.1 < b.1)
    (ha : a.2 = 0) (hb : b.2 = 0)
    (hup : ∀ x ∈ W, 0 ≤ x.2)
    (mJ : W ∩ {x : V | x.2 = 0} = {a, b})
    (hB : c8 V B (segment ℝ a b ∪ W))
    (hU : IsOpen U) (hBU : B ⊆ U) :
    ∃ D : Set V, Qg D ∧ c8 V D (frontier D) ∧
      D ⊆ U ∧ B ⊆ D ∧ a ∈ frontier D ∧ b ∈ frontier D ∧
      W ⊆ D ∧ segment ℝ a b ⊆ D ∧
      W \ {a, b} ⊆ interior D ∧ segment ℝ a b \ {a, b} ⊆ interior D ∧
      D ∩ {x : V | x.2 = 0} = segment ℝ a b := by
  have hab' : a ≠ b := fun h => hab.ne (congrArg Prod.fst h)
  have hw : c8 ℝ (segment ℝ a b) {a, b} := by
    have hh := bNe zero_lt_one
      (ContinuousAffineMap.lineMap a b) (AffineMap.lineMap_injective ℝ hab').injOn
    simpa only [ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one, ← segment_eq_image_lineMap] using hh
  obtain ⟨D₀, hcompact, hconvex, hD₀, ha₀, hb₀, qZz, qZA, cPv, cib, fuA⟩ :=
    qZp hW hab ha hb hup mJ
  have nZ : segment ℝ a b ∩ W = {a, b} := by
    apply Subset.antisymm
    · rintro x ⟨hx, hxW⟩
      have hx0 := (bbn.ccR hab.ne).mp hx
      have hxz : x.2 = 0 := by
        simpa [bbn.height, ha, hb] using hx0.2
      exact mJ.subset ⟨hxW, hxz⟩
    · exact subset_inter hw.1 hW.1
  have mDX : segment ℝ a b \ {a, b} ⊆ D₀ \ frontier D₀ :=
    cib.trans (hD₀.aYn rfl).subset
  have eBD : W \ {a, b} ⊆ D₀ \ frontier D₀ :=
    cPv.trans (hD₀.aYn rfl).subset
  obtain ⟨F, hF, hFi, cfj, arE, mNI⟩ := qZy
    hD₀ hB hw hW hab' ha₀ hb₀ mDX eBD nZ hU hBU
  have himage := hD₀.image hF hFi
  have cW := himage.aGR rfl
  have hBD : B ⊆ F '' D₀ := by
    intro x hx
    exact ⟨x, mNI hx, arE hx⟩
  have hWB : W ⊆ B := subset_union_right.trans hB.1
  have hwB : segment ℝ a b ⊆ B := subset_union_left.trans hB.1
  have haB : a ∈ B := hwB (left_mem_segment ℝ a b)
  have hbB : b ∈ B := hwB (right_mem_segment ℝ a b)
  have aBz : F '' D₀ ⊆ D₀ ∩ U := by
    rintro x ⟨y, hy, rfl⟩
    exact cfj hy
  refine ⟨F '' D₀, himage.isCompact, cW.symm ▸ himage,
    aBz.trans inter_subset_right, hBD, ?_, ?_, hWB.trans hBD, hwB.trans hBD,
    ?_, ?_, ?_⟩
  · rw [cW]
    exact ⟨a, ha₀, arE haB⟩
  · rw [cW]
    exact ⟨b, hb₀, arE hbB⟩
  · intro x hx
    have hh := hF.ciM rfl hFi (cPv hx)
    rwa [arE (hWB hx.1)] at hh
  · intro x hx
    have hh := hF.ciM rfl hFi (cib hx)
    rwa [arE (hwB hx.1)] at hh
  · apply Subset.antisymm
    · exact fun x hx => fuA.subset ⟨(aBz hx.1).1, hx.2⟩
    · intro x hx
      exact ⟨hBD (hwB hx), (fuA.symm.subset hx).2⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem kpD :
    ∃ K : SimplicialComplex ℝ V2, K.faces.Finite ∧ K.space = Q := by
  obtain ⟨_, C, _, _, _, e, he, _⟩ :=
    (arl (ι := Fin 2))
  obtain ⟨f, ⟨K, hK, hKD, _⟩, _⟩ := he
  refine ⟨K.aVZ D, K.a8i D hK, ?_⟩
  rw [K.a8j isClosed_closedBall (convex_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hKD,
    frontier_closedBall _ one_ne_zero]
end PoincareMT.aY
end
