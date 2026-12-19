/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import PoincareCore.Part263
import PoincareCore.Part265
import PoincareCore.Part264
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => ContMDiff
local notation:max "Qf" => SimpleGraph
local notation:max "Qg" => Diffeomorph
local notation:max "Qh" => ContMDiffAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
open Poincare.Manifold.kG.Plane
open Set Function
open scoped Manifold ContDiff Topology
namespace PoincareMT.M25.abJ
private instance i7g : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
noncomputable def a4P (q0 : aZ) (L : E3 ≃L[ℝ] E3) :
    aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ := by
  let F (K : E3 ≃L[ℝ] E3) (q : aZ) := aNj q0 (K (q : E3))
  have hn (K : E3 ≃L[ℝ] E3) (q : aZ) : K (q : E3) ≠ 0 :=
    K.injective.ne (ne_zero_of_mem_unit_sphere q) |>.trans_eq (map_zero K)
  have hs (K : E3 ≃L[ℝ] E3) : Qe (𝓡 2) (𝓡 2) ∞ (F K) := by
    have hK : Qe (𝓡 2) 𝓘(ℝ, E3) ∞ (fun q : aZ => K (q : E3)) :=
      K.contDiff.contMDiff.comp (contMDiff_coe_sphere (n := 2) (m := ∞))
    intro q
    have hπ := (eeD (n := 2) (m := ∞) q0).contMDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds (show K (q : E3) ∈ ({0} : Set E3)ᶜ from hn K q))
    exact hπ.comp q hK.contMDiffAt
  have hi (K : E3 ≃L[ℝ] E3) : LeftInverse (F K.symm) (F K) := by
    intro q
    change aNj q0 (K.symm (aNj q0 (K (q : E3)) : E3)) = q
    rw [eeY q0 (hn K q), map_smul, K.symm_apply_apply,
      gOi q0 (inv_pos.mpr (norm_pos_iff.mpr (hn K q))),
      cDd]
  exact
    { toEquiv :=
        { toFun := F L
          invFun := F L.symm
          left_inv := hi L
          right_inv := hi L.symm }
      contMDiff_toFun := hs L
      contMDiff_invFun := hs L.symm }
@[simp] theorem afCO (q0 q : aZ) (L : E3 ≃L[ℝ] E3) :
    a4P q0 L q = aNj q0 (L (q : E3)) := rfl
@[simp] theorem adnI (q0 q : aZ)
    (L : E3 ≃L[ℝ] E3) :
    (a4P q0 L).symm q = aNj q0 (L.symm (q : E3)) := rfl
theorem adnN (q0 q : aZ)
    (A : E3 ≃ₗᵢ[ℝ] E3) :
    a4P q0 A.toContinuousLinearEquiv q = azv A q := by
  apply Subtype.ext
  change (aNj q0 (A (q : E3)) : E3) = A (q : E3)
  have hn : A (q : E3) ≠ 0 :=
    A.injective.ne (ne_zero_of_mem_unit_sphere q) |>.trans_eq (map_zero A)
  rw [eeY q0 hn, A.norm_map,
    norm_eq_of_mem_sphere q, inv_one, one_smul]
theorem adnM (q0 : aZ)
    (L : ℝ → E3 ≃L[ℝ] E3)
    (hL : ContDiff ℝ ∞ (fun p : ℝ × E3 => L p.1 p.2)) :
    Qe (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun p : ℝ × aZ => a4P q0 (L p.1) p.2) := by
  have hinner : Qe (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) ∞
      (fun p : ℝ × aZ => L p.1 (p.2 : E3)) :=
    hL.contMDiff.comp (contMDiff_fst.prodMk_space
      ((contMDiff_coe_sphere (n := 2) (m := ∞)).comp contMDiff_snd))
  intro p
  have hn : L p.1 (p.2 : E3) ≠ 0 :=
    (L p.1).injective.ne (ne_zero_of_mem_unit_sphere p.2) |>.trans_eq (map_zero (L p.1))
  have hπ := (eeD (n := 2) (m := ∞) q0).contMDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds
      (show L p.1 (p.2 : E3) ∈ ({0} : Set E3)ᶜ from hn))
  exact hπ.comp p hinner.contMDiffAt
end PoincareMT.M25.abJ
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Vcoord" => ((Fin 0 ⊕ Fin 3) → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
private instance : Fact (0 < p) := ⟨by norm_num⟩
noncomputable def c53 (theta : ℝ) : C(X0, X0) :=
  ⟨fun y => (Q0).symm (((theta : C0), (Q0 y).1.2), (Q0 y).2),
    (Q0).symm.continuous.comp
      ((continuous_const.prodMk (Q0).continuous.fst.snd).prodMk (Q0).continuous.snd)⟩
theorem i0V (theta : ℝ) (y : X0) :
    Q0 (c53 theta y) =
      (((theta : C0), (Q0 y).1.2), (Q0 y).2) :=
  (Q0).apply_symm_apply _
theorem aex.rr5
    {E κ : Type*} [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (theta : ℝ) {Y : E → X0} {S : Set E} (hY : e5 d Y S) :
    e5 d (c53 theta ∘ Y) S := by
  classical
  let m : Vcoord →L[ℝ] Vcoord := ContinuousLinearMap.pi fun j =>
    if j = Sum.inr (0 : Fin 3) then 0 else ContinuousLinearMap.proj j
  let v : Vcoord := fun j => if j = Sum.inr (0 : Fin 3) then theta else 0
  let a : Vcoord →ᴬ[ℝ] Vcoord := m.toContinuousAffineMap + ContinuousAffineMap.const ℝ Vcoord v
  apply hd.naH
    (c53 theta) a _ hY
  intro z
  apply (Q0).injective
  rw [i0V]
  change (((theta : C0), (z (Sum.inr 1) : C0)), (z (Sum.inr 2) : C0)) =
    ((((a z) (Sum.inr 0) : C0), ((a z) (Sum.inr 1) : C0)), ((a z) (Sum.inr 2) : C0))
  simp [a, m, v]
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V1" => (Fin 1 → ℝ)
local notation "D1" => closedBall (0 : V1) 1
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
noncomputable def eEu : X ≃ₜ ((V1 × C) × C) := by
  let q := aHc (Fin 2)
  refine {
    toFun := fun z => ((z.1, q z.2 0), q z.2 1)
    invFun := fun z => (z.1.1, q.symm ![z.1.2, z.2])
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · intro z
    apply Prod.ext
    · rfl
    · apply q.injective
      change q (q.symm ![q z.2 0, q z.2 1]) = q z.2
      rw [q.apply_symm_apply]
      funext i
      fin_cases i <;> rfl
  · intro z
    change ((z.1.1, q (q.symm ![z.1.2, z.2]) 0),
      q (q.symm ![z.1.2, z.2]) 1) = z
    rw [q.apply_symm_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact (continuous_fst.prodMk
      ((continuous_apply 0).comp (q.continuous.comp continuous_snd))).prodMk
        ((continuous_apply 1).comp (q.continuous.comp continuous_snd))
  · apply continuous_fst.fst.prodMk
    apply q.symm.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst.snd
    · exact continuous_snd
theorem rol :
    R = eEu ⁻¹' ((D1 ×ˢ (univ : Set C)) ×ˢ (univ : Set C)) := by
  ext x
  change (x.1 ∈ D1 ∧ x.2 ∈ (univ : Set _)) ↔ (x.1 ∈ D1 ∧ True) ∧ True
  simp
theorem roo (a b : ℝ) :
    wQ (ContinuousMap.id H) a b = eEu ⁻¹'
      ((D1 ×ˢ (univ : Set C)) ×ˢ AddCircle.nV p a b) := by
  ext x
  constructor
  · intro hx
    let xR : R := ⟨x, a7n (ContinuousMap.id H) a b hx⟩
    have hq := (bw1 (ContinuousMap.id H) a b xR).mp hx
    exact ⟨⟨xR.property.1, mem_univ _⟩, hq⟩
  · intro hx
    let xR : R := ⟨x, hx.1.1, mem_univ _⟩
    exact (bw1 (ContinuousMap.id H) a b xR).mpr hx.2
theorem kpd (theta : C) :
    v7 (ContinuousMap.id H) theta = eEu ⁻¹'
      ((D1 ×ˢ (univ : Set C)) ×ˢ {theta}) := by
  ext x
  constructor
  · intro hx
    let xR : R := ⟨x, bw0 (ContinuousMap.id H) theta hx⟩
    have hq := (beJ (ContinuousMap.id H) theta xR).mp hx
    exact ⟨⟨xR.property.1, mem_univ _⟩, hq⟩
  · intro hx
    let xR : R := ⟨x, hx.1.1, mem_univ _⟩
    exact (beJ (ContinuousMap.id H) theta xR).mpr hx.2
theorem kpc {c a b : ℝ}
    (ha : c < a) (hab : a ≤ b) (hb : b < c + p) :
    frontier (wQ (ContinuousMap.id H) a b) =
      (wQ (ContinuousMap.id H) a b ∩ frontier R) ∪
        (v7 (ContinuousMap.id H) (a : C) ∪
          v7 (ContinuousMap.id H) (b : C)) := by
  let D : Set (V1 × C) := D1 ×ˢ univ
  let arc := AddCircle.nV p a b
  have hD : IsClosed D := isClosed_closedBall.prod isClosed_univ
  have afn : IsClosed arc := (AddCircle.br5 p a b).isClosed
  rw [roo, ← eEu.preimage_frontier,
    frontier_prod_eq, hD.closure_eq, afn.closure_eq,
    AddCircle.d0i p ha hab hb,
    rol, ← eEu.preimage_frontier,
    frontier_prod_univ_eq, kpd,
    kpd]
  ext x
  have hsub : (eEu x).1.1 ∈ frontier D1 →
      (eEu x).1.1 ∈ D1 := fun hx => isClosed_closedBall.frontier_subset hx
  simp only [D, arc, frontier_prod_univ_eq, mem_preimage, mem_union, mem_prod, mem_inter_iff, mem_insert_iff,
    mem_singleton_iff, mem_univ, and_true]
  tauto
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "A" => (ℝ × ℝ)
variable {U M ι : Type*} [Qb U] [Qc ℝ U]
  [Qd M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K : SimplicialComplex ℝ A} {j : A → t.Carrier} {R : Set M}
structure cjy
    (step : Step s t) (K : SimplicialComplex ℝ A) (j : A → t.Carrier) (R : Set M)
    (a b : K.space) (W : Set s.Carrier) (ε : ℝ) where
  window : a3z (step.projection ∘ step.inclusion)
  coordinates : V3 ≃L[ℝ] C3
  chart : Qa s.Carrier V3
  iT6 : j a ∈ window.left.source
  iT7 : j b ∈ window.right.source
  point : (step.projection ∘ step.inclusion ∘ j) a ∈ chart.source
  centered : chart ((step.projection ∘ step.inclusion ∘ j) a) = 0
  bc4 : chart.source ⊆ W ∩ (interior (s.projection ⁻¹' R) ∩ window.target)
  dZf : ∀ k, (s.charts k).symm.trans chart ∈ jz V3
  iT8 : ∀ k,
    (t.charts k).symm.trans (window.left.trans chart) ∈ jz V3 ∧
    (t.charts k).symm.trans (window.right.trans chart) ∈ jz V3
  eih : ∀ y ∈ chart.source, y ∈ (step.projection ∘ step.inclusion) ''
    (j '' K.space ∩ window.left.source) ↔ (coordinates (chart y)).2 = 0
  support : SimplicialComplex ℝ V3
  source : SimplicialComplex ℝ V3
  fixed : SimplicialComplex ℝ V3
  cw8 : SimplicialComplex ℝ V3
  arP : SimplicialComplex ℝ V3
  aH3 : SimplicialComplex ℝ V3
  plane : SimplicialComplex ℝ V3
  parameter : V3 → ℝ × ℝ
  radius : ℝ
  radius_pos : 0 < radius
  duA : support.faces.Finite
  fv0 : Convex ℝ support.space
  aTZ : support.space ⊆ chart.target
  cWd : (0 : V3) ∈ interior support.space
  eDz : closedBall (0 : V3) radius ⊆ interior support.space
  a9B : source.faces.Finite
  ayU : source.space = (window.right.trans chart) ''
    (j '' K.space ∩ (window.right.trans chart).source) ∩ support.space
  a3y : (0 : V3) ∈ source.space
  iT9 : fixed.faces.Finite
  bU8 : fixed.space = source.space \ ball (0 : V3) radius
  f9Q : fF parameter source.space
  c49 : InjOn parameter source.space
  fv3 : ∀ z ∈ source.space, z ∈ interior support.space →
    parameter z ∈ interior (parameter '' source.space)
  ci7 : cw8.faces.Finite
  subdivision : cw8.aqi support
  bQ7 : arP ≤ cw8
  bKl : arP.space = source.space
  bYV : arP.n9 parameter
  cw5 : aH3 ≤ arP
  dJp : aH3.space = fixed.space
  eDy : ∀ face ∈ arP.faces,
    (∀ v ∈ face, v ∈ aH3.vertices) → face ∈ aH3.faces
  mWl : plane.faces.Finite
  mWm : plane.space = support.space ∩ {z | (coordinates z).2 = 0}
  iUa : ∀ v ∈ arP.vertices, v ∈ interior support.space →
    ∃ (n : ℕ) (P : Polygon V3 (n + 3)), Function.Injective P ∧
      P.vH ∧ P.boundary ℝ = (arP.link v).space
  motion : aCl support.space fixed.space ε
  bQ6 : cw8.n9 (motion.map 1)
  signs : ∀ v ∈ cw8.vertices, (coordinates v).2 ≠ 0 → ∀ u,
    (0 < (coordinates (motion.map u v)).2 ↔ 0 < (coordinates v).2) ∧
      ((coordinates (motion.map u v)).2 < 0 ↔ (coordinates v).2 < 0)
  gVe : ∀ v ∈ arP.vertices,
    (coordinates (motion.map 1 v)).2 = 0 ↔
      v ∈ aH3.vertices ∧ (coordinates v).2 = 0
  ehi : ∀ face ∈ arP.faces,
    (∀ v ∈ face, (coordinates (motion.map 1 v)).2 = 0) ↔
      face ∈ aH3.faces ∧ ∀ v ∈ face, (coordinates v).2 = 0
  position : ∀ face ∈ arP.faces, face ∉ aH3.faces →
    ∀ other ∈ plane.faces,
      affineSpan ℝ (motion.map 1 '' (face : Set V3) ∪ (other : Set V3)) = ⊤ ∨
        Disjoint (intrinsicInterior ℝ (convexHull ℝ (motion.map 1 '' (face : Set V3))))
          (convexHull ℝ (other : Set V3))
  dJq : SimplicialComplex ℝ V3
  bnE : SimplicialComplex ℝ V3
  iUb : dJq.faces.Finite
  iUc : dJq.space = support.space
  iUd : bnE ≤ dJq
  e3e : bnE.space = motion.map 1 '' source.space
  iUe : aH3 ≤ bnE
  mWn : bnE.n9 (parameter ∘ (motion.map 1).symm)
  mWo : InjOn (parameter ∘ (motion.map 1).symm) bnE.space
  iUf : ∀ v ∈ arP.vertices,
    (bnE.link (motion.map 1 v)).space = motion.map 1 '' (arP.link v).space ∧
    (bnE.jZ (motion.map 1 v)).space =
      motion.map 1 '' (arP.jZ v).space
  mWp : ∀ v ∈ arP.vertices, v ∈ interior support.space →
    ∃ (n : ℕ) (P : Polygon V3 (n + 3)), Function.Injective P ∧
      P.vH ∧ P.boundary ℝ = (bnE.link (motion.map 1 v)).space
  ambient : I → t.Carrier ≃ₜ t.Carrier
  continuous : Continuous (fun z : I × t.Carrier ↦ ambient z.1 z.2)
  bp3 : Continuous (fun z : I × t.Carrier ↦ (ambient z.1).symm z.2)
  zero : ∀ x, ambient 0 x = x
  formula : ∀ u, EqOn (ambient u)
    ((window.right.trans chart).symm ∘ motion.map u ∘ (window.right.trans chart))
    (window.right.trans chart).source
  outside : ∀ u, EqOn (ambient u) id ((window.right.trans chart).symm '' support.space)ᶜ
  eio : ∀ u, EqOn (ambient u) id ((window.right.trans chart).symm '' fixed.space)
  dhn : ∀ u, EqOn (ambient u) id window.left.source
  eid : ∀ u, EqOn (ambient u) id (frontier (t.projection ⁻¹' R))
  region : ∀ u, (ambient u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R
  fvX : ∀ u k l, (t.charts k).symm.trans
    ((ambient u).toOpenPartialHomeomorph.trans (t.charts l)) ∈ jz V3
  bbs : ∀ u k l, (t.charts k).symm.trans
    ((ambient u).symm.toOpenPartialHomeomorph.trans (t.charts l)) ∈ jz V3
theorem Step.acxI
    (step : Step s t) (hK : K.faces.Finite)
    (hj : e5 t.charts j K.space)
    (hji : IsEmbedding (fun x : K.space => j x))
    (kZ : ∀ x ∈ K.space,
      j x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ frontier K.space)
    (a b : K.space) (hab : a ≠ b) (hpair : (step.projection ∘ step.inclusion ∘ j) a = (step.projection ∘ step.inclusion ∘ j) b)
    (aRV : (step.projection ∘ step.inclusion ∘ j) a ∈ interior (s.projection ⁻¹' R))
    {W : Set s.Carrier} (hW : IsOpen W) (haW : (step.projection ∘ step.inclusion ∘ j) a ∈ W)
    (ε : ℝ) (hε : 0 < ε) : Nonempty (cjy step K j R a b W ε) := by
  classical
  obtain ⟨w, c, Q, hal, hbr, haQ, hQzero, hQW, akn, bfn, _, adH, aKo⟩ :=
    step.acxJ hK hj hji kZ a b hab hpair aRV hW haW
  have bPz : (0 : V3) ∈ Q.target := hQzero ▸ Q.map_source haQ
  obtain ⟨r₀, J, hr₀, hJ, hJs, hJQ, _, _⟩ :=
    SimplicialComplex.ef5 Q.open_target bPz
  have hcv : Convex ℝ J.space := hJs.symm ▸ convex_closedBall (0 : V3) (3 * r₀)
  have bQY : (0 : V3) ∈ interior J.space := by
    rw [hJs]
    apply ball_subset_interior_closedBall
    simpa only [mem_ball, dist_self] using (show 0 < 3 * r₀ by positivity)
  obtain ⟨P, g, q₀, hP, hPs, _, _, _, _, hq₀, f9R, kkc⟩ := aKo J hJ hJQ
  obtain ⟨ρ, P₀, hρ, hclosed, hP₀, a55, cW⟩ :=
    mWq J P hP bQY
  have aGq : P₀.space ⊆ P.space := a55.subset.trans sdiff_subset
  have hPJ : P.space ⊆ J.space := hPs.subset.trans inter_subset_right
  let q : V3 → ℝ × ℝ := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) ∘ q₀
  have hq : fF q P.space :=
    hq₀.postcomp (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearMap.toContinuousAffineMap
  have hqi : InjOn q P.space := fun x hx y hy h ↦
    f9R hx hy ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).injective h)
  have aEo (z : V3) (hz : z ∈ P.space) (hzJ : z ∈ interior J.space) :
      q z ∈ interior (q '' P.space) := by
    let E := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).toHomeomorph
    change E (q₀ z) ∈ interior ((E ∘ q₀) '' P.space)
    exact interior_mono (image_image E q₀ P.space).subset
      ((E.image_interior _).subset (mem_image_of_mem E (kkc z hz hzJ)))
  let B := w.right.trans Q
  have hJB : J.space ⊆ B.target := by
    intro z hz
    exact ⟨hJQ hz, w.bG6.symm.subset ((hQW (Q.map_target (hJQ hz))).2.2)⟩
  have hbB : j b ∈ B.source := by
    refine ⟨hbr, ?_⟩
    change w.right (j b) ∈ Q.source
    rw [w.arF]
    change (step.projection ∘ step.inclusion ∘ j) b ∈ Q.source
    rw [← hpair]
    exact haQ
  have dIO : (0 : V3) ∈ P.space := by
    apply hPs.symm.subset
    refine ⟨⟨j b, ⟨mem_image_of_mem _ b.property, hbB⟩, ?_⟩,
      interior_subset bQY⟩
    change Q (w.right (j b)) = 0
    rw [w.arF]
    change Q ((step.projection ∘ step.inclusion ∘ j) b) = 0
    rw [← hpair, hQzero]
  let ell : V3 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap
  have hell : ell ≠ 0 := by
    intro h
    have hv : ell (c.symm ((0, 0), 1)) = 1 := by
      change (c (c.symm ((0, 0), 1))).2 = 1
      rw [c.apply_symm_apply]
    rw [h, zero_apply] at hv
    exact zero_ne_one hv
  obtain ⟨T, L, L₀, plane, hT, hTJ, hLT, hLs, hqL, mWr, iUg, kL,
    mWs, mWt, abz, δ, _, _, cpz⟩ :=
    mWu J P P₀ hJ hP hP₀ hcv aGq hPJ
      cW q hq hqi ell hell
  obtain ⟨H, a18, hsign, hzero, q7, arx,
    T', L', hT', hT's, mWv, mWw, mWx, mWy, mWz, ac6, dIW⟩ := cpz ε hε
  have dH1 : B.source ⊆ interior (t.projection ⁻¹' R) := by
    intro x hx
    have hxp : (step.projection ∘ step.inclusion) x ∈ Q.source :=
      (congrFun w.arF x) ▸ hx.2
    have h := preimage_interior_subset_interior_preimage
      (step.projection.continuous.comp step.inclusion.continuous) (hQW hxp).2.1
    exact interior_mono (step.c5z R).symm.subset h
  obtain ⟨G, hG, hGi, aoQ, oA, hout, nT, _, _, afW,
    wD, anu, f9S⟩ := H.iTO J hJ B.symm hJB
      (aGq.trans (hPJ.trans hJB)) t.charts t.compatible (fun k ↦ (bfn k).2)
      (R := t.projection ⁻¹' R) (F := ∅) (empty_subset _) (Or.inl dH1)
  have hleft (u : I) : EqOn (G u) id w.left.source := by
    intro x hx
    apply hout u
    rintro ⟨z, hz, rfl⟩
    exact disjoint_left.mp w.disjoint hx (B.map_target (hJB hz)).1
  exact ⟨{
    window := w, coordinates := c, chart := Q
    iT6 := hal, iT7 := hbr, point := haQ, centered := hQzero
    bc4 := hQW, dZf := akn, iT8 := bfn, eih := adH
    support := J, source := P, fixed := P₀, cw8 := T
    arP := L, aH3 := L₀, plane := plane, parameter := q
    radius := ρ, radius_pos := hρ, duA := hJ, fv0 := hcv
    aTZ := hJQ, cWd := bQY, eDz := hclosed
    a9B := hP, ayU := hPs, a3y := dIO
    iT9 := hP₀, bU8 := a55
    f9Q := hq, c49 := hqi, fv3 := aEo
    ci7 := hT, subdivision := hTJ, bQ7 := hLT, bKl := hLs
    bYV := hqL, cw5 := mWr, dJp := iUg, eDy := kL
    mWl := mWs, mWm := mWt
    iUa := fun v hv hi ↦ abz v hv (aEo v (hLs.subset (L.vertices_subset_space hv)) hi)
    motion := H, bQ6 := a18
    signs := fun v hv hn u ↦ (hsign v hv hn u).2
    gVe := hzero, ehi := q7, position := arx
    dJq := T', bnE := L', iUb := hT', iUc := hT's
    iUd := mWv, e3e := mWw, iUe := mWx
    mWn := mWy, mWo := mWz, iUf := ac6
    mWp := fun v hv hi ↦ dIW v hv (aEo v (hLs.subset (L.vertices_subset_space hv)) hi)
    ambient := G, continuous := hG, bp3 := hGi, zero := aoQ
    formula := oA, outside := hout, eio := nT, dhn := hleft
    eid := afW, region := fun u ↦ (wD u).1
    fvX := anu, bbs := f9S }⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Metric Topology
namespace PoincareMT.aY.aqa
open dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "P2" => (ℝ × ℝ)
theorem aGT.actD
    {E X ι : Type*}
    [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qd X] [T2Space X]
    {e : ι → Qa X V3} {R S₀ S₁ : Set X}
    (he : j3 e R) (hR : IsCompact R) (hconn : IsConnected R)
    (hS₀ : S₀ ⊆ frontier R) (hS₁ : S₁ ⊆ frontier R) (hdis : Disjoint S₀ S₁)
    (hS : IsClopen ((Subtype.val : frontier R → X) ⁻¹' S₁))
    {p : ℝ} [Fact (0 < p)] {A : SimplicialComplex ℝ E}
    (model : aGT p A) (hA : A.faces.Finite)
    (F : E → X) (hF : e5 e F A.space)
    (H : A.space ≃ₜ S₁) (aos : ∀ x : A.space, F x = (H x : X))
    (h : (AddCircle p × AddCircle p) ≃ₜ S₁)
    (hvalue : ∀ z : Square p, h (projection p z) = H (model.map z)) (v : P2)
    (f : Bool → V1 × V2 → X)
    (hf : ∀ b, e5 e (f b) source)
    (hi : ∀ b, InjOn (f b) source) (hfR : ∀ b, MapsTo (f b) source R)
    (kZ : ∀ b x, x ∈ source →
      (f b x ∈ frontier R ↔ x.1 ∈ sphere (0 : V1) 1))
    (jG : ∀ b (u : Q), f b (endpoint false, u) ∈ S₀)
    (j4 : ∀ b (u : Q), f b (endpoint true, u) ∈ S₁) :
    ∃ j : Bool → V1 × V2 → X,
      (∀ b, e5 e (j b) source) ∧
      (∀ b, InjOn (j b) source) ∧ (∀ b, MapsTo (j b) source R) ∧
      (∀ b x, x ∈ source → (j b x ∈ frontier R ↔ x.1 ∈ sphere (0 : V1) 1)) ∧
      (∀ b (u : Q), j b (endpoint false, u) = f b (endpoint false, u)) ∧
      (∀ u : Q, j false (endpoint true, u) = f false (endpoint true, u)) ∧
      (∀ u : Q, j true (endpoint true, u) =
        (h (h.symm ⟨f true (endpoint true, u), j4 true u⟩ +
          ((v.1 : AddCircle p), (v.2 : AddCircle p))) : X)) ∧
      ∀ b (u : Q), j b (endpoint true, u) ∈ S₁ := by
  obtain ⟨M, _, _, _, cEZ, aXZ, hout, cW, _⟩ :=
    model.actV he hR hconn hS₁ hS hA F hF H aos h hvalue v
  have hfix (x : R) (hx : (x : X) ∈ S₀) : M 1 x = x :=
    hout 1 x (hS₀ hx) (disjoint_left.mp hdis hx)
  obtain ⟨j, _, _, hj, hji, hjR, hjp, cku, ksk, ksl⟩ :=
    actY (M 1) (cEZ 1).1 (cW 1) hfix
      f hf hi hfR kZ jG
  have aRU (u : Q) : j true (endpoint true, u) =
      (h (h.symm ⟨f true (endpoint true, u), j4 true u⟩ +
        ((v.1 : AddCircle p), (v.2 : AddCircle p))) : X) := by
    rw [ksl]
    simpa only [show ((1 : unitInterval) : ℝ) = 1 from rfl, one_mul] using
      aXZ 1 ⟨f true (endpoint true, u), j4 true u⟩
  refine ⟨j, hj, hji, hjR, hjp, cku, ksk, aRU, ?_⟩
  intro b u
  cases b
  · rw [ksk]
    exact j4 false u
  · rw [aRU]
    exact (h _).property
end PoincareMT.aY.aqa
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem acrM
    {E X ι : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qd X] [T2Space X]
    {e : ι → Qa X V3} {Z d0G : Set X}
    (Source : SimplicialComplex ℝ (ℝ × ℝ)) (axH : Source.faces.Finite)
    {f : (ℝ × ℝ) → X} (hf : e5 e f Source.space)
    (hfi : InjOn f Source.space)
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K M : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hMK : M ≤ K)
    (f6n : ∀ a ∈ M.faces, a.card ≤ 3)
    (g : E → X) (hgc : ContinuousOn g K.space) (hgi : InjOn g K.space)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : Qa X V3,
      MapsTo g (K.jZ p).space B.source ∧
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      (K.jZ p).n9 (B ∘ g))
    (hZ : IsClosed Z) (hmark : ∀ x ∈ K.space, g x ∈ Z ↔ x ∈ M.space)
    (geh : Disjoint (f '' Source.space ∩ Z) (g '' K.vertices))
    (faces : Finset (K.acf 3))
    (fyJ : ∀ a ∈ M.faces, a.card = 2 → (∃ s ∈ faces, a ⊆ s.1) →
      (f '' Source.space ∩ (g '' convexHull ℝ (a : Set E))).Finite ∧
        apP e (f '' Source.space) K g a)
    (ksa : d0G ⊆ Z)
    (lW : ∀ x ∈ Source.space, x ∉ interior Source.space → f x ∈ d0G)
    (aaD : ∀ s ∈ faces, s.1 ∉ M.faces)
    (Q : K.acf 3 → Qa X V3)
    (hQ : ∀ s ∈ faces, ∀ i, (e i).symm.trans (Q s) ∈ jz V3)
    (dWo : ∀ s ∈ faces, Disjoint (Q s).source d0G)
    (A : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s ∈ faces, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (hA : ∀ s ∈ faces, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set E))) :
    ∃ (F : X ≃ₜ X) (W : Set X),
      IsOpen W ∧ EqOn F id W ∧ g '' M.space ⊆ W ∧ EqOn F id d0G ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      e5 e (F ∘ f) Source.space ∧
      (∀ x ∈ Source.space, x ∉ interior Source.space → F (f x) = f x) ∧
      Disjoint (F '' (f '' Source.space)) (g '' K.vertices) ∧
      (∀ a ∈ K.faces, a.card = 2 → (a ∉ M.faces ∨ ∃ s ∈ faces, a ⊆ s.1) →
        (F '' (f '' Source.space) ∩ g '' convexHull ℝ (a : Set E)).Finite ∧
        apP e (F '' (f '' Source.space)) K g a) ∧
      ∀ s ∈ faces, eBP (Q s) (F '' (f '' Source.space))
        (g '' convexHull ℝ (s.1 : Set E)) (convexHull ℝ ((A s) '' (s.1 : Set E))) := by
  obtain ⟨F, C, hC, hCZ, ayo, akw, auc, hfF, hFV, alO⟩ :=
    acr3 Source axH hf hcover he
      K M hK hMK g hgc hgi ac6 hZ hmark geh
      (fun a => a ∉ M.faces ∨ ∃ s ∈ faces, a ⊆ s.1)
      (fun a ha hc hel => fyJ a ha hc (hel.resolve_left (not_not.mpr ha)))
  have hFZ : EqOn F id Z := fun _ hx =>
    ayo (fun hc => disjoint_left.mp hCZ hc hx)
  have bhU : (F ∘ f) '' Source.space = F '' (f '' Source.space) :=
    (image_image F f Source.space).symm
  obtain ⟨G, W, hW, hGW, hGZ, i2F, e5u, anu, apS, _, _, dgo⟩ :=
    acr6 Source axH hfF
      (fun x hx y hy hxy => hfi hx hy (F.injective hxy)) hcover he K hK g hgc hgi
      (by rw [bhU]; exact hFV) faces
      (by intro s hs a ha has hc; rw [bhU]; exact (alO a ha hc (Or.inr ⟨s, hs, has⟩)).1)
      (by intro s hs a ha has hc; rw [bhU]; exact (alO a ha hc (Or.inr ⟨s, hs, has⟩)).2)
      d0G (by
        intro x hx hn
        change F (f x) ∈ d0G
        simpa only [hFZ (ksa (lW x hx hn)), id_eq] using lW x hx hn)
      Q hQ dWo A hmap hA
  have hPL := iNA e hcover F G akw auc anu apS
  have himage : (F.trans G) '' (f '' Source.space) = G '' (F '' (f '' Source.space)) := by
    rw [image_image G F]
    rfl
  have hfix : EqOn (F.trans G) id d0G := by
    intro x hx
    change G (F x) = x
    simpa only [hFZ (ksa hx), id_eq] using hGZ hx
  have aap (x : X) (hx : x ∈ W) :
      x ∈ G '' (F '' (f '' Source.space)) ↔ x ∈ F '' (f '' Source.space) := by
    constructor
    · rintro ⟨y, hy, heq⟩
      exact G.injective (heq.trans (hGW hx).symm) ▸ hy
    · exact fun hy => ⟨x, hy, hGW hx⟩
  have ad6 : g '' M.space ⊆ Cᶜ ∩ W := by
    rintro _ ⟨x, hx, rfl⟩
    have hxZ : g x ∈ Z := (hmark x (SimplicialComplex.zV hMK hx)).mpr hx
    refine ⟨fun hc => disjoint_left.mp hCZ hc hxZ, ?_⟩
    obtain ⟨a, ha, hxa⟩ := SimplicialComplex.mem_space_iff.mp hx
    exact i2F a (hMK ha) (f6n a ha)
      (fun s hs heq => aaD s hs (heq.symm ▸ ha)) ⟨x, hxa, rfl⟩
  have acr7 : EqOn (F.trans G) id (Cᶜ ∩ W) := by
    intro x hx
    change G (F x) = x
    simpa only [ayo hx.1, id_eq] using hGW hx.2
  refine ⟨F.trans G, Cᶜ ∩ W, hC.isClosed.isOpen_compl.inter hW,
    acr7, ad6, hfix, hPL.1, hPL.2,
    hf.cwp Source axH (F.trans G) hcover hPL.1,
    fun x hx hn => hfix (lW x hx hn), ?_, ?_, ?_⟩
  · rw [himage]
    apply disjoint_left.mpr
    intro x hx hv
    obtain ⟨v, hvK, rfl⟩ := hv
    have hvW : g v ∈ W := e5u {v} hvK (by simp) (by simp)
    exact disjoint_left.mp hFV ((aap (g v) hvW).mp hx) ⟨v, hvK, rfl⟩
  · intro a ha hc hel
    have heW := e5u a ha hc.le
    have heq : (F.trans G) '' (f '' Source.space) ∩ g '' convexHull ℝ (a : Set E) =
        F '' (f '' Source.space) ∩ g '' convexHull ℝ (a : Set E) := by
      rw [himage]
      ext x
      exact and_congr_left (fun hx => aap x (heW hx))
    refine ⟨heq.symm ▸ (alO a ha hc hel).1, ?_⟩
    rw [himage]
    apply (alO a ha hc hel).2.eBn G hW.isClosed_compl
    · exact disjoint_left.mpr (fun x hx he => hx (heW he))
    · simpa only [compl_compl] using hGW
  · intro s hs
    simpa only [himage, bhU] using dgo s hs
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Metric Topology wZ
namespace PoincareMT.aY
open PoincareMT.aY.dO PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "Q2" => sphere (0 : V2) 1
theorem aciQ
    {X ι : Type*} [Qd X]
    {e : ι → Qa X V3} {R : Set X} {F : Bool → Set X}
    (j : P2 → X) (original : C(Ann, R))
    (hj : e5 e j Ann) (hji : IsEmbedding (fun x : Ann => j x))
    (hvalue : ∀ x : Ann, j x = (original x : X))
    (kZ : ∀ x : Ann, j x ∈ frontier R ↔ depth 8 (x : P2) = -1 ∨ depth 8 (x : P2) = 1)
    (hmark : ∀ b z, j (ab3 b z) ∈ F b)
    (anv : ∀ b, ¬ (a2h original b).Nullhomotopic) :
    ∃ (g : (V1 × V2) → X) (d0u : C(source, R)),
      e5 e g source ∧ IsEmbedding (fun x : source => g x) ∧
      (∀ x : source, g x = (d0u x : X)) ∧
      (∀ x : source, g x ∈ frontier R ↔ (x : V1 × V2).1 ∈ sphere (0 : V1) 1) ∧
      (∀ b (z : Q2), g (endpoint b, z) ∈ F b) ∧
      ∀ b, ¬ (a8s d0u b).Nullhomotopic := by
  obtain ⟨period, H, _, _, hHi, hHr, hHb⟩ :=
    gVf (S := source) rfl
  obtain ⟨G, anu, hG⟩ := hHi
  let g := j ∘ G
  have clF (x : source) : g x = j (H.symm x) := congrArg j (hG x).symm
  have aciR : MapsTo G source Ann := by
    intro x hx
    rw [← hG ⟨x, hx⟩]
    exact (H.symm ⟨x, hx⟩).property
  obtain ⟨K, hK, hKs, hGK⟩ := anu
  have abw : e5 e g source := by
    have hh := hj.afH K hK ⟨K, hK, rfl, hGK⟩
      (fun x hx => aciR (hKs.subset hx))
    simpa only [hKs] using hh
  let d0u := original.comp (⟨H.symm, H.symm.continuous⟩ : C(source, Ann))
  have bgg (b : Bool) (z : Q2) : H.symm
      ⟨(endpoint b, z), sphere_subset_closedBall (aOb b), z.property⟩ =
      ab3 b (period.symm z) := by
    apply H.injective
    apply Subtype.ext
    rw [H.apply_symm_apply, hHr, period.apply_symm_apply]
  refine ⟨g, d0u, abw, ?_, ?_, ?_, ?_, ?_⟩
  · have hh : (fun x : source => g x) = (fun x : Ann => j x) ∘ H.symm := funext clF
    rw [hh]
    exact hji.comp H.symm.isEmbedding
  · intro x
    exact (clF x).trans (hvalue (H.symm x))
  · intro x
    rw [clF, kZ]
    have hh := hHb (H.symm x)
    rw [H.apply_symm_apply] at hh
    exact hh.symm.trans (and_iff_left x.property.2)
  · intro b z
    rw [clF ⟨(endpoint b, z), sphere_subset_closedBall (aOb b), z.property⟩,
      bgg]
    exact hmark b (period.symm z)
  · intro b hn
    have hh : (a8s d0u b).comp ⟨period, period.continuous⟩ =
        a2h original b := by
      apply ContinuousMap.ext
      intro z
      change original (H.symm ⟨(endpoint b, period z),
        sphere_subset_closedBall (aOb b), (period z).property⟩) =
        original (ab3 b z)
      rw [bgg, period.symm_apply_apply]
    exact anv b (hh ▸ hn.comp_left ⟨period, period.continuous⟩)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
universe w z
open Set Metric Geometry
open PoincareMT.aY PoincareMT.aY.dO
open PreAbstractSimplicialComplex.afK
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
theorem Stage.aciC
    {M : Type w} {ι : Type z} [Qd M]
    {e : ι → Qa M V3}
    {S : SimplicialComplex ℝ (V1 × V2)} {f : (V1 × V2) → M}
    {r : M → ℝ} {C : Set M}
    (st : Stage e S f r C)
    (hS : S.faces.Finite) (hsource : S.space = afx.source)
    {R : Set M} (hfR : MapsTo f S.space R) (hR : IsClosed R)
    (hr : Continuous r)
    (aYp : ∀ i, k7 (r ∘ (e i).symm) (e i).target)
    (j8 : ∀ x ∈ C, x ∈ R ↔ 0 ≤ r x)
    (hzero : ∀ x ∈ C, x ∈ frontier R ↔ r x = 0)
    (fq : ∀ x ∈ frontier R,
      ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3) (B : Qa M V3),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz V3) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))
    (cW : ∀ u : Q2, f (afx.endpoint false, u) ∈ frontier R)
    (yP : ∀ (Y : Type w) [Qd Y] [T2Space Y] [ConnectedSpace Y]
      (p : Y → st.Carrier), IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) →
      ∀ negative : C(Q2, Y),
        (∀ u, p (negative u) = st.af8 (afx.endpoint false, u)) → False) :
    Nonempty (bY0 st R) := by
  classical
  obtain ⟨z, c, _, _, _, _, hN, _, hDN, dIJ, bDX, _⟩ :=
    st.mO1 hS hfR hR hr aYp j8 hzero fq
  let N : Set st.Carrier := {x | st.projection x ∈ R ∧ c ≤ z x}
  have hNR : N ⊆ st.projection ⁻¹' R := fun _ hx => hx.1
  obtain ⟨a, H, ha, _⟩ := dIJ
  have heN : j3 st.charts N := ⟨st.cover, st.compatible, hN.isClosed, bDX⟩
  obtain ⟨p, F, K0, A0, J0, hFc, akw, hK0, hA0, _, aGr, cyE, hJ0, _, r8⟩ :=
    OpenPartialHomeomorph.dXB
      st.charts st.compatible st.cover hN bDX
  let u0 : Q2 := acZ 0
  let v0 : S.space := ⟨(afx.endpoint false, u0), hsource.symm.subset
    ⟨sphere_subset_closedBall (afx.aOb false), u0.property⟩⟩
  obtain ⟨K, A, J, g, hK, _, hA, hKs, hAs, _, hJF, _, hg, abw, ac6, _⟩ :=
    mPY heN S hS st.dYG v0
      (image_subset_iff.mp hDN) F akw K0 A0 hK0 hA0 aGr cyE J0 hJ0 r8
  let : Fintype K.vertices := (K.asy hK).fintype
  let : Fintype (A 0).vertices :=
    ((A 0).asy (hK.subset (hA 0).1)).fintype
  have hrank :
      Module.finrank (ZMod 2)
          (LinearMap.ker (ak5 K.lJ.toPreAbstractSimplicialComplex)) ≤
        Module.finrank (ZMod 2) (LinearMap.range
          (apR K.lJ.toPreAbstractSimplicialComplex)) + 1 := by
    apply rw3
      K.lJ.toPreAbstractSimplicialComplex
      K.lJ.singleton_mem
      hDN st.deformation (fun x => st.ci6.subset (mem_range_self x)) H
      (fun y => ha.subset (mem_range_self y)) (K.buq.trans J.symm)
      (st.aRB hsource false)
      (fun u => st.fvw hsource false (mem_range_self u)) yP
  have ehU := st.ki5
    hN.isClosed hDN hNR v0.property (cW u0) a H ha
    K hK (A 0) (hA 0).1 (hA 0).2.2 J F g hJF hg hAs
    (by
      intro p hp
      obtain ⟨B, hB, _, bG5, hreg⟩ := ac6 p hp
      exact ⟨B, hB, bG5, hreg⟩) hrank
  exact ⟨{
    region := N
    compact := hN
    domain := heN
    ayI := hDN
    fvz := hNR
    ki2 := fun u hu hfu =>
      st.gTz hN.isClosed hDN hNR hu hfu
    endpoint := a
    deformation := H
    ci6 := ha
    sample := p
    graph := F
    b7Y := hFc
    dYd := akw
    complex := K
    boundary := A 0
    finite := hK
    boundary_le := (hA 0).1
    ki3 := (hA 0).2.2
    image := hKs
    bM0 := hAs
    homeomorph := J
    bnB := hJF
    inverse := g
    aU4 := hg
    bbs := abw
    stars := ac6
    ki4 := hrank
    gUF := ehU }⟩
end Geometry.aaU
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qd X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  {T : aoJ e R j}
theorem fyj.ft4 (F : fyj T)
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hcard : s.card = 2) :
    ∃ P : kqw T s,
      (∀ t ∈ (T.marked 2).faces, t.card = 3 → s ⊆ t →
        ∀ x ∈ (T.ad3 t ∩ (T.marked 2).space) ×ˢ I, P.map x = F.map t x.2) ∧
      (s ∈ (T.marked 1).faces →
        (fun r : ℝ => P.map (s.centroid ℝ id, r)) '' I =
          T.ad3 s ∩ (T.marked 1).space) := by
  classical
  obtain ⟨endpoints⟩ := F.iWJ hs hcard
  obtain ⟨p0, hp0⟩ := (T.marked 2).nonempty_of_mem_faces hs
  let p : (T.marked 2).vertices := ⟨p0, (T.marked 2).ala hs hp0⟩
  have hps : (p : T.index → ℝ × V3) ∈ s := hp0
  let B := T.ad3 s ∩ (T.marked 2).space
  have hN := T.e3Y p hps hs hcard
  have hzero : T.ad3 s ∩ {x | T.height p x = 0} = B := by
    ext x
    exact and_congr_right (fun hx => T.cpQ p hps hx)
  have ajO : T.ak6 s ∩ {x | T.height p x = 0} =
      {endpoints.endpoint false, endpoints.endpoint true} := by
    rw [← endpoints.fwT]
    ext x
    exact and_congr_right (fun hx => T.cpQ p hps (hN.1 hx))
  obtain ⟨G, hG, hG0, hGF, duu, bbN, ga7⟩ :=
    afP.gWy endpoints.endpoint hN endpoints.base
      endpoints.distinct (T.height p) (T.dZP p hps)
      hzero ajO endpoints.fiber endpoints.afd endpoints.injective
      endpoints.central endpoints.image_subset endpoints.disjoint
      (fun i r hr => endpoints.positive i p hps r hr)
      (fun i r hr => endpoints.negative i p hps r hr)
  obtain ⟨g, hg, hval⟩ := hG
  have hi : InjOn g (B ×ˢ I) := by
    intro x hx y hy he
    have hxy : G ⟨x, hx⟩ = G ⟨y, hy⟩ := by
      apply Subtype.ext
      exact (hval ⟨x, hx⟩).trans (he.trans (hval ⟨y, hy⟩).symm)
    exact congrArg Subtype.val (G.injective hxy)
  have him : g '' (B ×ˢ I) = T.ad3 s := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact (hval ⟨x, hx⟩) ▸ (G ⟨x, hx⟩).property
    · intro y hy
      let x := G.symm ⟨y, hy⟩
      refine ⟨x, x.property, ?_⟩
      exact (hval x).symm.trans (congrArg Subtype.val (G.apply_symm_apply ⟨y, hy⟩))
  have haB (i : Bool) : endpoints.endpoint i ∈ B := by
    apply endpoints.base.1
    cases i <;> simp
  have aas (i : Bool) (r : ℝ) (hr : r ∈ I) :
      g (endpoints.endpoint i, r) = endpoints.fiber i r :=
    (hval ⟨(endpoints.endpoint i, r), haB i, hr⟩).symm.trans (hGF i ⟨r, hr⟩)
  have fq (hsB : s ∈ (T.marked 1).faces) :
      (fun r : ℝ => g (s.centroid ℝ id, r)) '' I =
        T.ad3 s ∩ (T.marked 1).space := by
    obtain ⟨i, hi0, hiF⟩ := endpoints.boundary hsB
    rw [← hiF]
    apply image_congr
    intro r hr
    simpa only [hi0] using aas i r hr
  have iWK : ∀ x ∈ B ×ˢ I, g x ∈ (T.marked 1).space ↔ x.1 ∈ (T.marked 1).space := by
    intro x hx
    by_cases hsB : s ∈ (T.marked 1).faces
    · have kS := T.duT hs hcard hsB
      have hcs : s.centroid ℝ id ∈ B ∩ (T.marked 1).space := kS.symm.subset rfl
      constructor
      · intro hgf
        obtain ⟨r, hr, he⟩ := (fq hsB).symm.subset
          ⟨him.subset (mem_image_of_mem g hx), hgf⟩
        have hxeq := hi ⟨hcs.1, hr⟩ hx he
        have fO := congrArg (fun z : (T.index → ℝ × V3) × ℝ => z.1) hxeq
        exact fO ▸ hcs.2
      · intro hxf
        have fO : x.1 = s.centroid ℝ id := kS.subset ⟨hx.1, hxf⟩
        have hxval : g (s.centroid ℝ id, x.2) = g x :=
          congrArg g (Prod.ext fO.symm rfl)
        exact ((fq hsB).subset ⟨x.2, hx.2, hxval⟩).2
    · let : Fintype (T.marked 1).faces := (T.aDd 1).fintype
      have hempty : T.ad3 s ∩ (T.marked 1).space = ∅ := by
        rw [T.iWI]
        exact (T.marked 1).bh1
          ((T.marked 2).nonempty_of_mem_faces hs) hsB
      exact iff_of_false
        (fun h => hempty.subset ⟨him.subset (mem_image_of_mem g hx), h⟩)
        (fun h => hempty.subset ⟨hx.1.1, h⟩)
  have iWL : ∀ x ∈ B ×ˢ I,
      g x ∈ T.ak6 s ↔ x.1 ∈ T.ak6 s ∩ (T.marked 2).space ∨
        x.2 ∈ ({-1, 1} : Set ℝ) := by
    intro x hx
    rw [← hval ⟨x, hx⟩, duu, endpoints.fwT]
  have d9C : ∀ q : (T.marked 2).vertices, (q : T.index → ℝ × V3) ∈ s →
      ∀ x ∈ B ×ˢ I, 0 ≤ T.height q (g x) ↔ 0 ≤ x.2 := by
    intro q hqs x hx
    have hxm := him.subset (mem_image_of_mem g hx)
    have heq := (T.eiR p q hs hps hqs).1
    have he : 0 ≤ T.height q (g x) ↔ 0 ≤ T.height p (g x) :=
      ⟨fun h => (heq.symm.subset ⟨hxm, h⟩).2, fun h => (heq.subset ⟨hxm, h⟩).2⟩
    rw [he, ← hval ⟨x, hx⟩]
    exact bbN ⟨x, hx⟩
  have fwU : ∀ q : (T.marked 2).vertices, (q : T.index → ℝ × V3) ∈ s →
      ∀ x ∈ B ×ˢ I, T.height q (g x) ≤ 0 ↔ x.2 ≤ 0 := by
    intro q hqs x hx
    have hxm := him.subset (mem_image_of_mem g hx)
    have heq := (T.eiR p q hs hps hqs).2
    have he : T.height q (g x) ≤ 0 ↔ T.height p (g x) ≤ 0 :=
      ⟨fun h => (heq.symm.subset ⟨hxm, h⟩).2, fun h => (heq.subset ⟨hxm, h⟩).2⟩
    rw [he, ← hval ⟨x, hx⟩]
    exact ga7 ⟨x, hx⟩
  let P : kqw T s :=
    { map := g
      afd := hg
      injective := hi
      image_eq := him
      central := fun x hx =>
        (hval ⟨(x, 0), hx, by norm_num⟩).symm.trans (hG0 ⟨x, hx⟩)
      proper := iWK
      rim := iWL
      positive := d9C
      negative := fwU }
  refine ⟨P, ?_, fq⟩
  intro t ht htc hst x hx
  obtain ⟨i, hi0, hieq⟩ := endpoints.coface t ht htc hst
  have fO : x.1 = endpoints.endpoint i :=
    ((T.duR ht htc).subset hx.1).trans hi0.symm
  calc
    P.map x = g (endpoints.endpoint i, x.2) := congrArg g (Prod.ext fO rfl)
    _ = endpoints.fiber i x.2 := aas i x.2 hx.2
    _ = F.map t x.2 := hieq hx.2
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qd X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
noncomputable def aoJ.apH
    (T : aoJ e R j) (s : Finset (T.index → ℝ × V3)) :
    Set (T.index → ℝ × V3) := T.ad3 s ∩ (T.marked 2).space
structure d0l (T : aoJ e R j) where
  map : Finset (T.index → ℝ × V3) → (T.index → ℝ × V3) × ℝ → (T.index → ℝ × V3)
  afd : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card →
    fF (map s) (T.apH s ×ˢ I)
  injective : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card → InjOn (map s) (T.apH s ×ˢ I)
  image_eq : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card →
    map s '' (T.apH s ×ˢ I) = T.ad3 s
  central : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card →
    ∀ x ∈ T.apH s, map s (x, 0) = x
  proper : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card → ∀ x ∈ T.apH s ×ˢ I,
    map s x ∈ (T.marked 1).space ↔ x.1 ∈ (T.marked 1).space
  rim : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card → ∀ x ∈ T.apH s ×ˢ I,
    map s x ∈ T.ak6 s ↔
      x.1 ∈ T.ak6 s ∩ (T.marked 2).space ∨ x.2 ∈ ({-1, 1} : Set ℝ)
  positive : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card →
    ∀ p : (T.marked 2).vertices, (p : T.index → ℝ × V3) ∈ s →
      ∀ x ∈ T.apH s ×ˢ I, 0 ≤ T.height p (map s x) ↔ 0 ≤ x.2
  negative : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card →
    ∀ p : (T.marked 2).vertices, (p : T.index → ℝ × V3) ∈ s →
      ∀ x ∈ T.apH s ×ˢ I, T.height p (map s x) ≤ 0 ↔ x.2 ≤ 0
  restrict : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card →
    ∀ t ∈ (T.marked 2).faces, s ⊆ t → ∀ x ∈ T.apH t ×ˢ I, map s x = map t x
  agrees : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card →
    ∀ t ∈ (T.marked 2).faces, 2 ≤ t.card →
      ∀ x ∈ (T.apH s ∩ T.apH t) ×ˢ I, map s x = map t x
  cEu : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card →
    ∀ t ∈ (T.marked 2).faces, 2 ≤ t.card →
      map s '' ((T.apH s ∩ T.apH t) ×ˢ I) =
        T.ad3 s ∩ T.ad3 t
  bM0 : ∀ s ∈ (T.marked 2).faces, s.card = 2 → s ∈ (T.marked 1).faces →
    (fun r : ℝ => map s (s.centroid ℝ id, r)) '' I =
      T.ad3 s ∩ (T.marked 1).space
end PoincareMT.aY
end
section
open Set Geometry
open scoped BigOperators
namespace PoincareMT.aY.arQ
local notation "V3" => (Fin 3 → ℝ)
theorem acGq
    {X ι : Type*} [Qd X]
    {e : ι → Qa X V3} {N N' F : Set X}
    (M : arQ e N F) (M' : arQ e N' F) :
    ∃ r : Fin M.count ≃ Fin M'.count,
      ∀ i, M.components i = M'.components (r i) := by
  classical
  have hex (i : Fin M.count) : ∃ j, M.components i = M'.components j := by
    obtain ⟨x, hx⟩ := (M.component i).2.1.nonempty
    obtain ⟨j, hj⟩ := mem_iUnion.mp (M'.cover.symm.subset ((M.component i).2.2.1 hx))
    exact ⟨j, ((M.component i).2.2.2 x hx).symm.trans ((M'.component j).2.2.2 x hj)⟩
  choose f hf using hex
  have hi : Function.Injective f := by
    intro i j hij
    obtain ⟨x, hx⟩ := (M.component i).2.1.nonempty
    have hxj : x ∈ M.components j := by rw [hf j, ← hij, ← hf i]; exact hx
    by_contra hne
    exact disjoint_left.mp (M.disjoint hne) hx hxj
  have hs : Function.Surjective f := by
    intro j
    obtain ⟨x, hx⟩ := (M'.component j).2.1.nonempty
    obtain ⟨i, hi⟩ := mem_iUnion.mp (M.cover.symm.subset ((M'.component j).2.2.1 hx))
    refine ⟨i, ?_⟩
    by_contra hne
    exact disjoint_left.mp (M'.disjoint hne) ((hf i).subset hi) hx
  exact ⟨Equiv.ofBijective f ⟨hi, hs⟩, hf⟩
theorem acGr
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qa X V3} {N N' F F' : Set X}
    (M : arQ e N F) (M' : arQ e N' F')
    (hF' : F' ⊆ N') (i : Fin M.count) (j : Fin M'.count)
    (hij : M.components i = M'.components j) : M.residual i = M'.residual j := by
  classical
  let A := M.complex.abX (M.pick i)
  let A' := M'.complex.abX (M'.pick j)
  have hA : A.faces.Finite := M.finite.subset (M.complex.aqj _)
  have hA' : A'.faces.Finite := M'.finite.subset (M'.complex.aqj _)
  have hsub : A.space ⊆ M.complex.space :=
    SimplicialComplex.zV (M.complex.aqj _)
  have hsub' : A'.space ⊆ M'.complex.space :=
    SimplicialComplex.zV (M'.complex.aqj _)
  have aCz := km2 A A' hA hA'
    (fun t ht => M.dimension t (M.complex.aqj _ ht))
    (fun t ht => M'.dimension t (M'.complex.aqj _ ht))
    M.map M'.map M'.coordinates (M.pl.restrict_finite A hA hsub)
    (M.injective.mono hsub) (M.images i).symm
    ((M'.images j).symm.trans hij.symm) M'.c4K
    (M'.cwB.mono (hij.subset.trans ((M'.component j).2.2.1.trans hF')))
    (fun z hz => M'.inverse z (hsub' hz))
  change (M.complex.abX (M.pick i)).aiu =
    (M'.complex.abX (M'.pick j)).aiu at aCz
  rw [M.euler i, M'.euler j] at aCz
  omega
theorem rsd
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qa X V3} {N N' F : Set X}
    (M : arQ e N F) (M' : arQ e N' F)
    (hF : F ⊆ N') : M.complexity = M'.complexity := by
  classical
  obtain ⟨r, hr⟩ := M.acGq M'
  have hres (i) := M.acGr M' hF i (r i) (hr i)
  unfold complexity
  calc
    (∑ i : Fin M.count, (M.residual i - 1)) =
        ∑ i : Fin M.count, (M'.residual (r i) - 1) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hres i]
    _ = ∑ j : Fin M'.count, (M'.residual j - 1) := r.sum_comp (fun j => M'.residual j - 1)
end PoincareMT.aY.arQ
end
section
open Set Geometry Classical Topology
open PreAbstractSimplicialComplex.afK
namespace AffineMap
variable {E F : Type*} [Qb E] [Qc ℝ E]
  [Qb F] [Qc ℝ F]
theorem acEj (a : E →ᵃ[ℝ] F) {s : Set E}
    (hs : Convex ℝ s) (hf : ∀ y, (s ∩ a ⁻¹' {y}).Finite) : InjOn a s := by
  intro x hx y hy heq
  have hc : Convex ℝ (s ∩ a ⁻¹' {a x}) :=
    hs.inter ((convex_singleton (a x)).affine_preimage a)
  have hsub := hc.isPreconnected.isDiscrete_iff_subsingleton.mp (hf (a x)).isDiscrete
  exact hsub ⟨hx, rfl⟩ ⟨hy, heq.symm⟩
end AffineMap
namespace LinearMap
variable {E F : Type*} [Qb E] [Qc ℝ E]
  [Qb F] [Qc ℝ F]
theorem acEk (a : E →ₗ[ℝ] F) {s U : Set E} {c : E}
    (hs : StarConvex ℝ c s) (hU : U ∈ 𝓝 c) (hi : InjOn a (s ∩ U)) : InjOn a s := by
  intro x hx y hy hxy
  have iJ (z : E) : {t : ℝ | (1 - t) • c + t • z ∈ U} ∈ 𝓝 0 := by
    have hc : Continuous (fun t : ℝ ↦ (1 - t) • c + t • z) := by fun_prop
    have ht : Filter.Tendsto (fun t : ℝ ↦ (1 - t) • c + t • z) (𝓝 0) (𝓝 c) := by
      simpa using hc.tendsto 0
    exact ht hU
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (Filter.inter_mem (iJ x) (iJ y))
  let r : ℝ := min (u / 2) (1 / 2)
  have hr : 0 < r := lt_min (half_pos hu) (by norm_num)
  have hru : r < u := (min_le_left _ _).trans_lt (half_lt_self hu)
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hmem := hsub ⟨hl.trans hr, hru⟩
  have he := hi ⟨hs hx (sub_nonneg.mpr hr1) hr.le (sub_add_cancel _ _), hmem.1⟩
    ⟨hs hy (sub_nonneg.mpr hr1) hr.le (sub_add_cancel _ _), hmem.2⟩
    (by simp only [map_add, map_smul, hxy])
  exact smul_right_injective _ hr.ne' (add_left_cancel he)
end LinearMap
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qb F] [Qc ℝ F]
  {L : SimplicialComplex ℝ E} {f : E → F}
omit [FiniteDimensional ℝ E] in
theorem n9.rD1 (hf : L.n9 f)
    (abD : ∀ y, (L.space ∩ f ⁻¹' {y}).Finite) {s : Finset E} (hs : s ∈ L.faces) :
    InjOn f (convexHull ℝ (s : Set E)) := by
  obtain ⟨a, ha⟩ := hf s hs
  have hi : InjOn a (convexHull ℝ (s : Set E)) :=
    a.toAffineMap.acEj (convex_convexHull ℝ _)
      (fun y ↦ (abD y).subset (fun x hx ↦
        ⟨L.convexHull_subset_space hs hx.1, (ha hx.1).trans hx.2⟩))
  exact fun x hx y hy hxy ↦ hi hx hy ((ha hx).symm.trans (hxy.trans (ha hy)))
theorem n9.acEl (hf : L.n9 f)
    (abD : ∀ y, (L.space ∩ f ⁻¹' {y}).Finite) {s : Finset E} (hs : s ∈ L.faces) :
    AffineIndependent ℝ (f ∘ ((↑) : s → E)) := by
  obtain ⟨a, ha⟩ := hf s hs
  have hinj := hf.rD1 abD hs
  have hi : InjOn a (convexHull ℝ (range ((↑) : s → E))) := by
    rw [Subtype.range_coe]
    exact fun x hx y hy hxy ↦ hinj hx hy ((ha hx).trans (hxy.trans (ha hy).symm))
  have hind := a.toAffineMap.c4o (L.indep hs) hi
  have heq : a.toAffineMap ∘ ((↑) : s → E) = f ∘ ((↑) : s → E) := by
    funext x
    exact (ha (subset_convexHull ℝ _ x.property)).symm
  rwa [heq] at hind
omit [FiniteDimensional ℝ E] in
theorem n9.acEm [DecidableEq E]
    (hf : L.n9 f) (s : Finset E) {c : E}
    (hc : c ∈ convexHull ℝ (s : Set E)) :
    StarConvex ℝ (f c) (f '' (L.ags s).space) := by
  rintro _ ⟨x, hx, rfl⟩ a b ha hb hab
  obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.mp hx
  have hsu : s ∪ t ∈ (L.ags s).faces :=
    ⟨ht.2, by simpa only [← Finset.union_assoc, Finset.union_self] using ht.2⟩
  obtain ⟨g, hg⟩ := hf (s ∪ t) ht.2
  have hc' : c ∈ convexHull ℝ ((s ∪ t : Finset E) : Set E) :=
    convexHull_mono (by simp only [Finset.coe_union]; exact subset_union_left) hc
  have hx' : x ∈ convexHull ℝ ((s ∪ t : Finset E) : Set E) :=
    convexHull_mono (by simp only [Finset.coe_union]; exact subset_union_right) hxt
  have hcv := (convex_convexHull ℝ ((s ∪ t : Finset E) : Set E)).affine_image g.toAffineMap
  obtain ⟨z, hz, hvalue⟩ := hcv ⟨c, hc', (hg hc').symm⟩
    ⟨x, hx', (hg hx').symm⟩ ha hb hab
  exact ⟨z, (L.ags s).convexHull_subset_space hsu hz, (hg hz).trans hvalue⟩
end Geometry.SimplicialComplex
namespace PoincareMT.aY.ash.aLA
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} [Fintype K.faces] [Fintype K.vertices]
  [Fintype K.aaB.faces]
  {P : Qf K.vertices}
  {D : Qf (PreAbstractSimplicialComplex.afK.Triangle
    K.lJ.toPreAbstractSimplicialComplex)}
  {hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P}
  {k9 : ∀ e ∈ K.faces, e.card = 2 →
    {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2}
  {hP : P ≤ K.lJ.pZ}
  [Fintype (ayD K P D)]
  {labels : ayD K P D ≃ Fin 2}
  (A : aLA K P D hD k9 hP labels)
  (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
include hbound
theorem acEn (x : E) :
    (A.carrier ∩ A.af8 ⁻¹' {x}).Finite := by
  by_cases hxK : x ∈ K.space
  · by_cases hxc : x = A.ape.center
    · subst x
      rw [A.nhk hbound]
      exact finite_range _
    · by_cases hsp : x ∈ ⋃ i, A.ape.aHE i
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hsp
        rw [A.nhm hbound i hi hxc]
        exact (finite_singleton _).insert _
      · by_cases hb : x ∈ geK K P D k9 A.bands
        · obtain ⟨s, hs⟩ := mem_iUnion.mp hb
          have hnP : x ∉ K.aaB.aH1
              (aT4 K P hP) := fun hx ↦
            hsp (A.nhh s hs hx)
          rw [A.nho hbound s hs hnP]
          exact (finite_singleton _).insert _
        · obtain ⟨p, hp⟩ := A.nhq
            hbound hxK hsp hb
          rw [hp]
          exact finite_singleton _
  · have hempty : A.carrier ∩ A.af8 ⁻¹' {x} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro p ⟨hp, heq⟩
      exact hxK (heq ▸ A.af8_image.subset (mem_image_of_mem _ hp))
    rw [hempty]
    exact finite_empty
theorem acEo
    {s : Set ((E × (aDK K P D → ℝ)) × (Fin 4 → ℝ))}
    {c : (E × (aDK K P D → ℝ)) × (Fin 4 → ℝ)}
    (hc : c ∈ A.carrier \ A.rim) (hs : StarConvex ℝ c s) (fnJ : s ⊆ A.carrier) :
    InjOn A.af8 s := by
  let a := ((ContinuousLinearMap.fst ℝ E (aDK K P D → ℝ)).comp
    (ContinuousLinearMap.fst ℝ (E × (aDK K P D → ℝ))
      (Fin 4 → ℝ)))
  have j8 : a c ∉ A.gZJ := by
    exact fun h ↦ hc.2 (A.nhn hbound hc.1 h)
  have hU : a ⁻¹' A.gZJᶜ ∈ 𝓝 c :=
    ((A.acEp hbound).isClosed.isOpen_compl.preimage a.continuous).mem_nhds j8
  apply a.toLinearMap.acEk hs hU
  intro x hx y hy hxy
  apply A.acCS hbound
    ⟨fnJ hx.1, fun h ↦ hx.2 (A.nhg.subset (mem_image_of_mem _ h))⟩
    ⟨fnJ hy.1, fun h ↦ hy.2 (A.nhg.subset (mem_image_of_mem _ h))⟩ hxy
theorem acCV
    (L : SimplicialComplex ℝ (ℝ × ℝ))
    (f : (ℝ × ℝ) → ((E × (aDK K P D → ℝ)) × (Fin 4 → ℝ)))
    (hf : L.n9 f) (hfi : InjOn f L.space)
    (hmap : MapsTo f L.space A.carrier) (s : Finset (ℝ × ℝ)) {c : ℝ × ℝ}
    (hc : f c ∈ A.carrier \ A.rim) (hcs : c ∈ convexHull ℝ (s : Set (ℝ × ℝ))) :
    InjOn (A.af8 ∘ f) (L.ags s).space := by
  have hsub := SimplicialComplex.zV (L.geg s)
  have hi := A.acEo hbound hc
    (hf.acEm s hcs)
    (image_subset_iff.mpr (fun _ hx ↦ hmap (hsub hx)))
  intro x hx y hy hxy
  exact hfi (hsub hx) (hsub hy) (hi (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) hxy)
theorem acEq
    (hpure : ∀ t ∈ K.faces, ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 3) :
    ∃ C : (aqa.aMN 1) ≃ₜ A.carrier, C.f8 ∧
      (∀ x, (C x).val ∈ A.aIx 0 ↔ x.val.2 = 0) ∧
      (∀ x, (C x).val ∈ A.aIx 2 ↔ x.val.2 = 1) ∧
      (∀ x, (C x).val ∈ A.aIx 3 ↔ x.val.1 = 0) ∧
      (∀ x, (C x).val ∈ A.aIx 1 ↔ x.val.1 = 1) ∧
      ∃ (f : (ℝ × ℝ) →
          ((E × (aDK K P D → ℝ)) × (Fin 4 → ℝ)))
        (F : (ℝ × ℝ) → E) (L : SimplicialComplex ℝ (ℝ × ℝ)),
        (∀ x, f x.val = (C x).val) ∧ F = A.af8 ∘ f ∧ L.n9 f ∧
        (∀ x, F x.val = (A.af8) (C x)) ∧
        L.faces.Finite ∧ L.space = aqa.aMN 1 ∧
        L.n9 F ∧ F '' L.space = K.space ∧
        (∀ s ∈ L.faces, InjOn F (convexHull ℝ (s : Set (ℝ × ℝ)))) ∧
        (∀ s ∈ L.faces, AffineIndependent ℝ (F ∘ ((↑) : s → ℝ × ℝ))) ∧
        ∀ s ∈ L.faces, ∃ t ∈ K.faces, t.card = 3 ∧
          MapsTo F (convexHull ℝ (s : Set (ℝ × ℝ))) (convexHull ℝ (t : Set E)) := by
  obtain ⟨C, hC, hw, hz, hl, hr⟩ := A.acB8 hbound
  obtain ⟨f, hf, hval⟩ := hC
  have hmap : MapsTo f (aqa.aMN 1) A.carrier := by
    intro x hx
    rw [← hval ⟨x, hx⟩]
    exact (C ⟨x, hx⟩).property
  have hfi : InjOn f (aqa.aMN 1) := by
    intro x hx y hy heq
    exact congrArg Subtype.val (C.injective (Subtype.ext
      ((hval ⟨x, hx⟩).trans (heq.trans (hval ⟨y, hy⟩).symm))))
  have himage : f '' aqa.aMN 1 = A.carrier := by
    apply Subset.antisymm
    · exact image_subset_iff.mpr hmap
    · intro y hy
      obtain ⟨x, hx⟩ := C.surjective ⟨y, hy⟩
      exact ⟨x, x.property, (hval x).symm.trans (congrArg Subtype.val hx)⟩
  let F := A.af8 ∘ f
  obtain ⟨J, hJ, hJs, hJf⟩ := hf
  let a := ((ContinuousLinearMap.fst ℝ E (aDK K P D → ℝ)).comp
    (ContinuousLinearMap.fst ℝ (E × (aDK K P D → ℝ))
      (Fin 4 → ℝ))).toContinuousAffineMap
  have en6 : J.n9 F := hJf.postcomp a
  have hN : ∀ s ∈ J.faces, s.card ≤ hJ.toFinset.sup Finset.card + 1 := by
    intro s hs
    exact (Finset.le_sup (hJ.mem_toFinset.mpr hs)).trans (Nat.le_succ _)
  have hcover : ∀ x ∈ J.space, ∃ t : K.faces, F x ∈ convexHull ℝ (t.val : Set E) := by
    intro x hx
    have hxK := A.af8_image.subset (mem_image_of_mem A.af8 (hmap (hJs.subset hx)))
    obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.mp hxK
    exact ⟨⟨t, ht⟩, hxt⟩
  obtain ⟨L, hL, hLJ, _, cwI⟩ := en6.rD2 hJ hN
    ((↑) : K.faces → Finset E) (fun t ↦ K.indep t.property) hcover
  have hLs := hLJ.aaN.trans hJs
  have egQ : L.n9 F := hLJ.a50 en6
  have abD (y : E) : (L.space ∩ F ⁻¹' {y}).Finite := by
    have him : f '' (L.space ∩ F ⁻¹' {y}) ⊆ A.carrier ∩ A.af8 ⁻¹' {y} := by
      rintro p ⟨x, ⟨hx, hxy⟩, rfl⟩
      exact ⟨hmap (hLs.subset hx), hxy⟩
    exact ((A.acEn hbound y).subset him).of_finite_image
      (hfi.mono (inter_subset_left.trans hLs.subset))
  refine ⟨C, ⟨f, ⟨J, hJ, hJs, hJf⟩, hval⟩, hw, hz, hl, hr, f, F, L,
    (fun x ↦ (hval x).symm), rfl, hLJ.a50 hJf, ?_, hL, hLs, egQ, ?_,
    (fun _ hs ↦ egQ.rD1 abD hs),
    (fun _ hs ↦ egQ.acEl abD hs), ?_⟩
  · intro x
    exact congrArg A.af8 (hval x).symm
  · change (A.af8 ∘ f) '' L.space = K.space
    rw [image_comp, hLs, himage]
    exact A.af8_image
  · intro s hs
    obtain ⟨t, hst⟩ := cwI s hs
    obtain ⟨u, hu, htu, huc⟩ := hpure t.val t.property
    exact ⟨u, hu, huc, fun _ hx ↦ convexHull_mono htu (hst hx)⟩
end PoincareMT.aY.ash.aLA
end
section
open Set Geometry Classical Topology
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash.aLA
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} [Fintype K.faces] [Fintype K.vertices]
  [Fintype K.aaB.faces]
  {P : Qf K.vertices}
  {D : Qf (PreAbstractSimplicialComplex.afK.Triangle
    K.lJ.toPreAbstractSimplicialComplex)}
  {hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P}
  {k9 : ∀ e ∈ K.faces, e.card = 2 →
    {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2}
  {hP : P ≤ K.lJ.pZ}
  [Fintype (ayD K P D)]
  {labels : ayD K P D ≃ Fin 2}
  (A : aLA K P D hD k9 hP labels)
  (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
local notation "CutSpace" => (E × (aDK K P D → ℝ)) × (Fin 4 → ℝ)
local notation "Primal" => K.aaB.aH1 (aT4 K P hP)
local notation "sm" => A.af8 K P D hD k9 hP labels
include hpure
theorem acCF
    (i : aDK K P D) {p : CutSpace} (hp : p ∈ A.carrier)
    (hnp : sm p ∉ Primal) (hi : p.1.2 i ≠ 0) :
    sm p ∈ convexHull ℝ (((A.bands i.1).coface i.2).val : Set E) := by
  obtain ⟨q, ⟨hq, _⟩, rfl⟩ :=
    (A.nhb hnp).subset ⟨hp, rfl⟩
  change q ∈ cXf A.bjW _ _ Finset.univ at hq
  rcases hq with ⟨x, hx, rfl⟩ | hq
  · exact (hi rfl).elim
  · obtain ⟨j, _, x, hx, rfl⟩ := mem_iUnion₂.mp hq
    have hji : j = i := by
      by_contra hne
      apply hi
      simp [a1b, Pi.single_eq_of_ne (Ne.symm hne)]
    subst j
    exact (A.bands i.1).acB7 K hpure k9 i.2 hx
include A in
omit hpure in
theorem acCG : IsClosed Primal := by
  rw [← A.ape.ab0_cover]
  exact (((A.ape.ab0_ball 0).isCompact.union
    (A.ape.ab0_ball 1).isCompact).union ((A.ape.ab0_ball 2).isCompact.union
    (A.ape.ab0_ball 3).isCompact)).isClosed
theorem acCH
    (s : ayD K P D) (j : Fin 2) {x : E}
    (hx : x ∈ buD K (aGU K P k9 s.val)
      ((A.bands s).ends 0) ((A.bands s).ends 1))
    (hnp : x ∉ Primal) :
    ∃ U : Set CutSpace, IsOpen U ∧
      aWP (ι := Fin 4) (a1b A.bjW (s, j) x) ∈ U ∧
      MapsTo sm (A.carrier ∩ U)
        (convexHull ℝ (((A.bands s).coface j).val : Set E)) := by
  have hbound : ∀ t ∈ K.faces, t.card ≤ 3 := by
    intro t ht
    obtain ⟨u, _, htu, huc⟩ := hpure t ht
    exact (Finset.card_le_card htu).trans_eq huc
  have hxj : x ∈ (A.bands s).piece j := by
    have hx01 := (A.bands s).gZI.symm.subset hx
    fin_cases j
    · exact hx01.1
    · exact hx01.2
  have hh : A.bjW (s, j) x ≠ 0 := by
    intro he
    exact disjoint_left.mp ((A.bands s).i3b hbound j) hx
      ((A.i3k (s, j) x hxj).2.mp he)
  let U : Set CutSpace := {p | p.1.2 (s, j) ≠ 0} ∩ sm ⁻¹' Primalᶜ
  have hcont : Continuous (fun p : CutSpace ↦ p.1.2 (s, j)) := by fun_prop
  have hsource : Continuous sm := continuous_fst.comp continuous_fst
  refine ⟨U, (isOpen_ne_fun hcont continuous_const).inter
    (A.acCG.isOpen_compl.preimage hsource), ?_, ?_⟩
  · exact ⟨by simpa [a1b] using hh, hnp⟩
  · intro p hp
    exact A.acCF hpure (s, j) hp.1 hp.2.2 hp.2.1
omit hpure in
theorem acCI
    (i : Fin 4) {p : CutSpace} (hp : p ∈ A.bNM i)
    (hp0 : p ≠ A.a8v i) (hp1 : p ≠ A.bdb i) : sm p ∉ Primal := by
  intro hnp
  have hx : sm p ∈ A.fyR i :=
    (A.i29 i).subset (mem_image_of_mem _ hp)
  have he := (ng5 K P hP _
    (br2 K.lJ.toPreAbstractSimplicialComplex P
      (dKu K k9) (A.aIw i).1.val).property
    (A.bands (A.aIw i).1).dIx
    (A.bands (A.aIw i).1).bEn).subset ⟨hnp, hx⟩
  change sm p ∈ {aK5 K
    (aGU K P k9 (A.aIw i).1.val)
      ((A.bands (A.aIw i).1).ends 0), aK5 K
    (aGU K P k9 (A.aIw i).1.val)
      ((A.bands (A.aIw i).1).ends 1)} at he
  rw [← A.ktj i] at he
  rcases he with he | he
  · exact hp0 (A.e5A i hp
      ((A.dKv i).1 (Or.inl rfl)) he)
  · exact hp1 (A.e5A i hp
      ((A.dKv i).1 (Or.inr rfl)) he)
theorem acCJ
    (i : Fin 4) {p : CutSpace} (hp : p ∈ A.bNM i)
    (hp0 : p ≠ A.a8v i) (hp1 : p ≠ A.bdb i) :
    ∃ U : Set CutSpace, IsOpen U ∧ p ∈ U ∧
      MapsTo sm (A.carrier ∩ U)
        (convexHull ℝ (((A.bands (A.aIw i).1).coface
          (A.aIw i).2).val : Set E)) := by
  have hnp := A.acCI i hp hp0 hp1
  change p ∈ aWP '' (a1b A.bjW
    (A.aIw i) '' A.fyR i) at hp
  obtain ⟨q, ⟨x, hx, rfl⟩, rfl⟩ := hp
  exact A.acCH hpure
    (A.aIw i).1 (A.aIw i).2 hx hnp
theorem acBP
    (L : SimplicialComplex ℝ (ℝ × ℝ)) (f : (ℝ × ℝ) → CutSpace)
    (hf : L.n9 f) (hmap : MapsTo f L.space A.carrier)
    {t : Finset (ℝ × ℝ)} (ht : t ∈ L.faces) (htc : t.card = 3)
    (hi : InjOn (sm ∘ f) (convexHull ℝ (t : Set (ℝ × ℝ))))
    {T : Finset E} (hTf : T ∈ K.faces) (hTc : T.card = 3)
    (hT : MapsTo (sm ∘ f) (convexHull ℝ (t : Set (ℝ × ℝ)))
      (convexHull ℝ (T : Set E)))
    {z : ℝ × ℝ} (hz : z ∈ convexHull ℝ (t : Set (ℝ × ℝ)))
    (i : Fin 4) (hzi : f z ∈ A.bNM i)
    (hz0 : f z ≠ A.a8v i) (hz1 : f z ≠ A.bdb i) :
    T = ((A.bands (A.aIw i).1).coface (A.aIw i).2).val := by
  obtain ⟨U, hU, hzU, aEF⟩ :=
    A.acCJ hpure i hzi hz0 hz1
  obtain ⟨af, haf⟩ := hf t ht
  let projection : CutSpace →ᴬ[ℝ] E :=
    ((ContinuousLinearMap.fst ℝ E (aDK K P D → ℝ)).comp
      (ContinuousLinearMap.fst ℝ (E × (aDK K P D → ℝ))
        (Fin 4 → ℝ))).toContinuousAffineMap
  have hF : L.n9 (sm ∘ f) := hf.postcomp projection
  apply acCK K L hTf
    ((A.bands (A.aIw i).1).coface (A.aIw i).2).property.1
    hTc ((A.bands (A.aIw i).1).coface (A.aIw i).2).property.2
    ht htc (sm ∘ f) hF hi hT hz (hU.preimage af.continuous)
  · change af z ∈ U
    rwa [← haf hz]
  · intro x hx
    apply aEF
    refine ⟨hmap (L.convexHull_subset_space ht hx.1), ?_⟩
    rw [haf hx.1]
    exact hx.2
end PoincareMT.aY.ash.aLA
end
section
open Set Geometry Classical
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
private theorem rEm
    {X : Type*} [Qb X] [Qc ℝ X] [FiniteDimensional ℝ X]
    {s : Set X} {a b : X} (hs : c8 ℝ s {a, b}) : a ≠ b := by
  intro he
  have h := hs.i1y
  simp only [he, pair_eq_singleton, Set.ncard_singleton] at h
  norm_num at h
theorem acE2
    {X : Type*} [Qb X] [Qc ℝ X] [FiniteDimensional ℝ X]
    {g : ℝ → X} (hg : fF g (Icc (0 : ℝ) 1))
    (hi : InjOn g (Icc (0 : ℝ) 1)) {left middle right : Set X} {a b : X}
    (hl : c8 ℝ left {g 0, a})
    (hm : c8 ℝ middle {a, b})
    (hr : c8 ℝ right {b, g 1})
    (hls : left ⊆ g '' Icc (0 : ℝ) 1)
    (hms : middle ⊆ g '' Icc (0 : ℝ) 1)
    (hrs : right ⊆ g '' Icc (0 : ℝ) 1) (hdis : Disjoint left right) :
    ∃ α β : ℝ, 0 < α ∧ α < β ∧ β < 1 ∧ g α = a ∧ g β = b ∧
      middle = g '' Icc α β := by
  obtain ⟨α, hα, hga⟩ := hls (hl.1 (Or.inr rfl))
  obtain ⟨β, hβ, hgb⟩ := hrs (hr.1 (Or.inl rfl))
  have h0α : 0 < α := by
    by_contra h
    have ha0 : α = 0 := le_antisymm (le_of_not_gt h) hα.1
    exact rEm hl (ha0 ▸ hga)
  have hβ1 : β < 1 := by
    by_contra h
    have hb1 : β = 1 := le_antisymm hβ.2 (le_of_not_gt h)
    exact rEm hr (hgb.symm.trans (congrArg g hb1))
  have hleft : left = g '' Icc 0 α := by
    apply (show c8 ℝ left {g 0, g α} by rwa [hga]).fwb
      hg hi h0α (fun _ hx ↦ ⟨hx.1, hx.2.trans hα.2⟩) hls
  have hαβ : α < β := by
    by_contra h
    have hmem : g β ∈ left := hleft.symm ▸
      (show g β ∈ g '' Icc 0 α from ⟨β, ⟨hβ.1, le_of_not_gt h⟩, rfl⟩)
    exact disjoint_left.mp hdis hmem (hgb.symm ▸ hr.1 (Or.inl rfl))
  refine ⟨α, β, h0α, hαβ, hβ1, hga, hgb, ?_⟩
  exact (show c8 ℝ middle {g α, g β} by rwa [hga, hgb]).fwb
    hg hi hαβ (fun _ hx ↦ ⟨hα.1.trans hx.1, hx.2.trans hβ.2⟩) hms
namespace aLA
end aLA
end PoincareMT.aY.ash
end
section
open Set Geometry Classical
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash.aLA
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} [Fintype K.faces] [Fintype K.vertices]
  [Fintype K.aaB.faces]
  {P : Qf K.vertices}
  {D : Qf (PreAbstractSimplicialComplex.afK.Triangle
    K.lJ.toPreAbstractSimplicialComplex)}
  {hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P}
  {k9 : ∀ e ∈ K.faces, e.card = 2 →
    {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2}
  {hP : P ≤ K.lJ.pZ}
  [Fintype (ayD K P D)]
  {labels : ayD K P D ≃ Fin 2}
  (A : aLA K P D hD k9 hP labels)
  (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
include hbound
theorem acEf {x : E} (hx : x ∈ K.space)
    (hxc : x ≠ A.ape.center) :
    ∃ p q, A.carrier ∩ A.af8 ⁻¹' {x} ⊆ {p, q} := by
  by_cases hsp : x ∈ ⋃ i : Fin 4, A.ape.aHE i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hsp
    exact ⟨_, _, (A.nhm hbound i hi hxc).subset⟩
  · by_cases hb : x ∈ geK K P D k9 A.bands
    · obtain ⟨s, hs⟩ := mem_iUnion.mp hb
      have hn : x ∉ K.aaB.aH1 (aT4 K P hP) :=
        fun h ↦ hsp (A.nhh s hs h)
      exact ⟨_, _, (A.nho hbound s hs hn).subset⟩
    · obtain ⟨p, hp⟩ := A.nhq hbound hx hsp hb
      exact ⟨p, p, hp.subset.trans (by simp)⟩
theorem acEg
    {p q r : (E × (aDK K P D → ℝ)) × (Fin 4 → ℝ)}
    (hp : p ∈ A.carrier) (hq : q ∈ A.carrier) (hr : r ∈ A.carrier)
    (hc : (A.af8) p ≠ A.ape.center)
    (hqv : (A.af8) q = (A.af8) p)
    (hrv : (A.af8) r = (A.af8) p) :
    p = q ∨ p = r ∨ q = r := by
  obtain ⟨u, v, huv⟩ := A.acEf hbound
    (A.af8_image.subset (mem_image_of_mem _ hp)) hc
  have hp' := huv ⟨hp, rfl⟩
  have hq' := huv ⟨hq, hqv⟩
  have hr' := huv ⟨hr, hrv⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hp' hq' hr'
  rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl <;>
    rcases hr' with rfl | rfl <;> simp
omit hbound in
theorem rDZ (i : Fin 4) : A.aIx i ⊆ A.carrier := by
  intro p hp
  exact A.disk.1 (A.geG.subset (mem_iUnion.mpr ⟨i, hp⟩))
theorem acEh {i j : Fin 4} (hij : i ≠ j)
    {p : (E × (aDK K P D → ℝ)) × (Fin 4 → ℝ)}
    (hi : p ∈ A.aIx i) (hj : p ∈ A.aIx j) :
    (A.af8) p = A.ape.center := by
  have hcases : j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  rcases hcases with rfl | rfl | aeH
  · have he : p = A.bic i := (A.c6b hbound i).subset ⟨hi, hj⟩
    rw [he]
    rfl
  · exact (Set.disjoint_left.mp (A.i3c hbound i) hi hj).elim
  · have hji : j + 1 = i := by
      rw [aeH, add_assoc, show (3 : Fin 4) + 1 = 0 from rfl, add_zero]
    have he : p = A.bic j :=
      (A.c6b hbound j).subset ⟨hj, hji.symm ▸ hi⟩
    rw [he]
    rfl
theorem nhT (i : Fin 4)
    (H : A.aIx i ≃ₜ A.aIx (A.aYt i))
    (hH : ∀ x, (A.af8) (H x) = (A.af8) x)
    (p : A.aIx i) (hc : (A.af8) p ≠ A.ape.center) :
    A.carrier ∩ A.af8 ⁻¹' {(A.af8) p} = {p.val, (H p).val} := by
  have hp := A.rDZ i p.property
  have hq := A.rDZ (A.aYt i) (H p).property
  have hne : p.val ≠ (H p).val := by
    intro he
    exact hc (A.acEh hbound
      (A.rDQ i).symm p.property (he.symm ▸ (H p).property))
  apply Subset.antisymm
  · rintro r ⟨hr, hrv⟩
    rcases A.acEg hbound hp hq hr hc (hH p) hrv with h | h | h
    · exact (hne h).elim
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro r (rfl | rfl)
    · exact ⟨hp, rfl⟩
    · exact ⟨hq, hH p⟩
omit hbound in
theorem acEi (i : Fin 4) :
    (A.af8) (A.a8v i) ≠ (A.af8) (A.bdb i) := by
  intro he
  have hball := A.dKv i
  have hp := hball.1 (Or.inl rfl)
  have hq := hball.1 (Or.inr rfl)
  have hpq := A.e5A i hp hq he
  have hn := hball.i1y
  rw [hpq] at hn
  simp at hn
theorem rD0 (i : Fin 4)
    (hrev : (A.af8) (A.a8v (A.aYt i)) =
      (A.af8) (A.bdb i)) :
    ∃ H : A.aIx i ≃ₜ A.aIx (A.aYt i), H.f8 ∧
      (∀ p, (A.af8) (H p) = (A.af8) p) ∧
      H (A.fy0 i) = A.fy1 (A.aYt i) ∧
      H (A.fy1 i) = A.fy0 (A.aYt i) ∧
      ∀ p : A.aIx i, (A.af8) p ≠ A.ape.center →
        A.carrier ∩ A.af8 ⁻¹' {(A.af8) p} = {p.val, (H p).val} := by
  obtain ⟨H, hH, hv, j6⟩ :=
    A.acEb hbound i
  rcases j6 with ⟨he, _, _⟩ | ⟨_, hs, ht⟩
  · exact (A.acEi i (he.symm.trans hrev)).elim
  · exact ⟨H, hH, hv, hs, ht, A.nhT hbound i H hv⟩
end PoincareMT.aY.ash.aLA
end
section
open Set Geometry Classical
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} [Fintype K.faces] [Fintype K.vertices]
  [Fintype K.aaB.faces]
  {P : Qf K.vertices}
  {D : Qf (PreAbstractSimplicialComplex.afK.Triangle
    K.lJ.toPreAbstractSimplicialComplex)}
  {hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P}
  {k9 : ∀ e ∈ K.faces, e.card = 2 →
    {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2}
  {hP : P ≤ K.lJ.pZ}
  [Fintype (ayD K P D)]
  {labels : ayD K P D ≃ Fin 2}
namespace aLA
variable (A : aLA K P D hD k9 hP labels)
def geP (i : Fin 4) (j : Fin 2) : Fin 4 := if j = 0 then i-1 else i
noncomputable def eki (i : Fin 4) (j : Fin 2) : E :=
  A.af8 K P D hD k9 hP labels (if j = 0 then A.a8v i else A.bdb i)
def e5D (a b : Fin 4) : Prop :=
  ∃ (i : Fin 4) (j k : Fin 2), a = geP i j ∧
    b = geP (A.aYt i) k ∧
    A.eki i j = A.eki (A.aYt i) k
theorem ktH (i : Fin 4) :
    A.af8 K P D hD k9 hP labels (A.a8v i) ≠
      A.af8 K P D hD k9 hP labels (A.bdb i) := by
  intro he
  have hc := A.e5A i
    ((A.dKv i).1 (Or.inl rfl))
    ((A.dKv i).1 (Or.inr rfl)) he
  have hn := (A.dKv i).i1y
  rw [hc,pair_eq_singleton,Set.ncard_singleton] at hn
  norm_num at hn
theorem acEA (i : Fin 4) : Function.Injective (A.eki i) := by
  intro j k he
  fin_cases j <;> fin_cases k
  · rfl
  · exact (A.ktH i he).elim
  · exact (A.ktH i he.symm).elim
  · rfl
theorem rD9 (i : Fin 4) (j : Fin 2) :
    ∃ k : Fin 2, A.eki i j =
      bRt K P D k9 A.bands labels
        ((bnN K P D labels).symm ((A.aIw i).1,k)) := by
  have hx : A.eki i j ∈
      ({A.af8 K P D hD k9 hP labels (A.a8v i),
        A.af8 K P D hD k9 hP labels (A.bdb i)} : Set E) := by
    fin_cases j <;> simp [eki]
  rw [A.ktj] at hx
  rcases hx with hx | hx
  · exact ⟨0,hx.trans (ktk K P D k9 A.bands labels _ 0).symm⟩
  · exact ⟨1,hx.trans (ktk K P D k9 A.bands labels _ 1).symm⟩
theorem acEB {i k : Fin 4} {j l : Fin 2}
    (he : A.eki i j = A.eki k l) : k = i ∨ k = A.aYt i := by
  obtain ⟨a,ha⟩ := A.rD9 i j
  obtain ⟨b,hb⟩ := A.rD9 k l
  have hm := i3m K P D k9 A.bands labels
    (ha.symm.trans (he.trans hb))
  have hp := (bnN K P D labels).symm.injective hm
  have hfst := congrArg (fun p : aDK K P D => p.1) hp
  have hd : (A.aIw k).2 = (A.aIw i).2 ∨
      (A.aIw k).2 = (A.aIw i).2+1 := by
    generalize (A.aIw k).2 = x
    generalize (A.aIw i).2 = y
    fin_cases x <;> fin_cases y <;> decide
  rcases hd with hd | hd
  · exact Or.inl (A.aIw.injective (Prod.ext hfst.symm hd))
  · apply Or.inr
    apply A.aIw.injective
    rw [A.fyZ]
    exact Prod.ext hfst.symm hd
theorem acEC {i k : Fin 4} {j l : Fin 2}
    (he : A.eki i j = A.eki k l) :
    Relation.EqvGen A.e5D (geP i j) (geP k l) := by
  rcases A.acEB he with hk | hk
  · subst k
    have h : j = l := A.acEA i he
    subst l
    exact Relation.EqvGen.refl _
  · subst k
    exact Relation.EqvGen.rel _ _ ⟨i,j,l,rfl,rfl,he⟩
theorem rEa (a t : Fin 4)
    (ht : t ∈ ({A.matching a,A.matching a+1} : Set (Fin 4))) :
    ∃ (i : Fin 4) (j : Fin 2), geP i j = a ∧
      A.eki i j =
        bRt K P D k9 A.bands labels (A.ape.order t) := by
  obtain ⟨l,r,hlr,_,_,hl,hr⟩ := A.acEc a
  rw [← hlr] at ht
  rcases ht with ht | ht
  · subst t
    exact ⟨a,1,by simp [geP],hl.symm⟩
  · subst t
    refine ⟨a+1,0,?_,hr.symm⟩
    simp [geP]
theorem nh0 (t : Fin 4) :
    Relation.EqvGen A.e5D (A.matching.symm (t-1)) (A.matching.symm t) := by
  obtain ⟨i,j,hij,hmark⟩ := A.rEa (A.matching.symm (t-1)) t
    (by simp)
  obtain ⟨k,l,hkl,c7g⟩ := A.rEa (A.matching.symm t) t
    (by simp)
  rw [← hij,← hkl]
  exact A.acEC (hmark.trans c7g.symm)
theorem acED :
    ∀ a b, Relation.EqvGen A.e5D a b := by
  have h01 : Relation.EqvGen A.e5D (A.matching.symm 0) (A.matching.symm 1) :=
    A.nh0 1
  have h12 : Relation.EqvGen A.e5D (A.matching.symm 1) (A.matching.symm 2) :=
    A.nh0 2
  have h23 : Relation.EqvGen A.e5D (A.matching.symm 2) (A.matching.symm 3) :=
    A.nh0 3
  have h0 (t : Fin 4) : Relation.EqvGen A.e5D (A.matching.symm 0) (A.matching.symm t) := by
    fin_cases t
    · exact Relation.EqvGen.refl _
    · exact h01
    · exact Relation.EqvGen.trans _ _ _ h01 h12
    · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h01 h12) h23
  intro a b
  have ha := h0 (A.matching a)
  have hb := h0 (A.matching b)
  simp only [A.matching.symm_apply_apply] at ha hb
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ ha) hb
theorem acEE
    (ano : ∀ i, A.af8 K P D hD k9 hP labels (A.a8v (A.aYt i)) =
      A.af8 K P D hD k9 hP labels (A.bdb i))
    {a b : Fin 4} (hab : A.e5D a b) :
    Relation.EqvGen (fy2 A.aYt) (a+1) (b+1) := by
  obtain ⟨i,j,k,rfl,rfl,he⟩ := hab
  fin_cases j <;> fin_cases k
  · change A.af8 K P D hD k9 hP labels (A.a8v i) =
      A.af8 K P D hD k9 hP labels (A.a8v (A.aYt i)) at he
    exact (A.ktH i (he.trans (ano i))).elim
  · change Relation.EqvGen (fy2 A.aYt) (i-1+1) (A.aYt i+1)
    rw [sub_add_cancel]
    exact Relation.EqvGen.rel _ _ rfl
  · change Relation.EqvGen (fy2 A.aYt) (i+1) (A.aYt i-1+1)
    rw [sub_add_cancel]
    apply Relation.EqvGen.symm
    apply Relation.EqvGen.rel
    change i+1 = A.aYt (A.aYt i)+1
    rw [A.nhP]
  · change A.af8 K P D hD k9 hP labels (A.bdb i) =
      A.af8 K P D hD k9 hP labels (A.bdb (A.aYt i)) at he
    have hp := ano (A.aYt i)
    rw [A.nhP] at hp
    exact (A.ktH i (hp.trans he.symm)).elim
theorem acEF
    (ano : ∀ i, A.af8 K P D hD k9 hP labels (A.a8v (A.aYt i)) =
      A.af8 K P D hD k9 hP labels (A.bdb i)) :
    ∀ i j, Relation.EqvGen (fy2 A.aYt) i j := by
  have hmap {a b : Fin 4} (hab : Relation.EqvGen A.e5D a b) :
      Relation.EqvGen (fy2 A.aYt) (a+1) (b+1) := by
    induction hab with
    | rel a b hab => exact A.acEE ano hab
    | refl a => exact Relation.EqvGen.refl _
    | symm a b hab ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c hab hbc nhU nhV => exact Relation.EqvGen.trans _ _ _ nhU nhV
  intro i j
  simpa only [sub_add_cancel] using hmap (A.acED (i-1) (j-1))
theorem rEb
    (ano : ∀ i, A.af8 K P D hD k9 hP labels (A.a8v (A.aYt i)) =
      A.af8 K P D hD k9 hP labels (A.bdb i)) :
    ∀ i, A.aYt i = i+2 :=
  acEu A.aYt A.nhP A.rDQ
    (A.acEF ano)
end aLA
end PoincareMT.aY.ash
end
section
open Set Metric Geometry
namespace PoincareMT.aY
open afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "V" => ((Fin 1 ⊕ Fin 2) → ℝ)
local notation "W" => (ℝ × (ℝ × ℝ))
local notation "J" => Finset.univ.map (Function.Embedding.inl : Fin 1 ↪ Fin 1 ⊕ Fin 2)
local notation "Cyl" => ap1 J
variable {L : Submodule ℤ V2} [DiscreteTopology L] {α : Type*}
  {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
  {T : dID L e}
  {region : dgT (Fin 1) (Fin 2) L e T.surface}
  {geometry : iYn L e T region} {A : V ≃ₜ V}
omit [DiscreteTopology L] in
theorem m4N.abIP
    (image : m4N geometry A)
    (cWJ : khK) :
    ∃ Q : V ≃ₜ V,
      fF Q (closedBall (0 : V) 1) ∧
      (∀ x : V, 2 ≤ ‖x‖ → Q x = x) ∧
      EqOn Q id (Cylᶜ ∪ frontier Cyl) ∧
      MapsTo Q (closedBall (0 : V) 1) (A '' geometry.aFi) := by
  classical
  have hAf : EqOn (du7 A) id (frontier aoP) :=
    fun _ hx => image.rjp hx.2
  obtain ⟨marked, boundary, D, b, hm, fxC, he, fe7, gW5,
    _, hDR, hb, _, fq, kZ⟩ :=
    abGS cWJ (du7 A) image.rjq hAf
      image.ball image.cMQ image.fxs.isClosed image.du5
      image.fxt image.tau image.m4O image.m4P
      image.euB image.euB_PL image.rjs
      image.bem image.iYp
  let l : W ≃L[ℝ] V3 := ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  let a := l.toContinuousAffineEquiv
  obtain ⟨hR, l7, _⟩ := iYM
    image.ball.isCompact.isClosed (image.ball.bJ9 rfl)
    image.cMQ image.fxs.isClosed
    (image.ball.aGR rfl) image.du5 image.fxt
  obtain ⟨_, cho⟩ := riT a
    image.ball.isCompact.isClosed (image.ball.bJ9 rfl)
    image.cMQ image.fxs.isClosed
    (image.ball.aGR rfl) image.du5 image.fxt
    image.tau image.m4O image.m4P
  obtain ⟨triangulation⟩ := abGy a cho hR l7
    hDR b hb kZ boundary he
  obtain ⟨unmarked⟩ := triangulation.m4d
    (by simp [Module.finrank_prod]) hb kZ
  obtain ⟨abIQ⟩ := abIR unmarked a cho
    hb boundary he fq
  obtain ⟨shell, cax, afW⟩ :=
    abIS abIQ he hR
  have hinner (x : aNn) (hx : (x : W) ∈ atW) :
      (shell ⟨x, hx⟩ : W) = marked x := by
    have hf : (x : W) ∈ frontier atW :=
      gcc.symm.subset (Or.inl x.property)
    exact (afW ⟨x, hf⟩ hx).trans (fe7 x hf)
  have o9 (x : cE4) (hx : (x : W) ∈ atW) :
      (shell ⟨x, hx⟩ : W) = x := by
    have hf : (x : W) ∈ frontier atW :=
      gcc.symm.subset (Or.inr x.property)
    exact (afW ⟨x, hf⟩ hx).trans (gW5 x hf)
  obtain ⟨Q, hQ, bBh, hfix⟩ := abIT
    image.ball image.cMQ image.fxs.isClosed image.du5
    image.fxt marked hm fxC shell cax hinner o9
  exact abIU geometry.aFi A Q hQ bBh hfix
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 1)
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
local notation "W" => ((Fin 2 ⊕ Fin 1) → ℝ)
local notation "J" => Finset.univ.map (Function.Embedding.inl : Fin 2 ↪ Fin 2 ⊕ Fin 1)
local notation "D" => ap1 J
local notation "pi" => aU8 (Fin 2) (Fin 1) L
theorem abM4
    (h : Qa (V2 × V1) V3)
    (hsource : closedBall (0 : V2) 1 ×ˢ (univ : Set V1) ⊆ h.source)
    {N0 : Set (V2 × V1)} (hN0 : IsOpen N0)
    (fxH : sphere (0 : V2) 1 ×ˢ (univ : Set V1) ⊆ N0)
    (hPL : k7 h (h.source ∩ N0))
    (wall : ∀ (U : TopologicalSpace.Opens X)
      (charts : Set (Qa U V3)),
      b2X (fun c : charts => (c : Qa U V3)))
    (brown : dhy)
    (cWJ : ∀ charts : Set (Qa X V3),
      kg6 L (fun c : charts => (c : Qa X V3)))
    (prime : ∀ charts : Set (Qa X V3),
      ccO (Fin 2) (Fin 1) L
        (fun c : charts => (c : Qa X V3)))
    (approximation : ∀ (charts : Set (Qa X V3))
      (d : (V2 × V1) → Qa X V3),
      dhz
        (fun c : charts => (c : Qa X V3)) d R)
    (rigidity : ∀ (charts : Set (Qa X V3))
      (d : (V2 × V1) → Qa X V3),
      cMU (Fin 2) (Fin 1) L
        (fun c : charts => (c : Qa X V3)) d) :
    ∃ B : W ≃ₜ W,
      fF
        ((fun x : W => h ((fun i => x (Sum.inl i)), fun i => x (Sum.inr i))) ∘ B)
        (closedBall (0 : W) 1) ∧
      Nonempty (ContinuousMap.HomotopyWith (ContinuousMap.id W) ⟨B, B.continuous⟩
        (fun f => IsHomeomorph f ∧ (∀ x, 2 ≤ ‖x‖ → f x = x) ∧
          ∀ x ∈ Dᶜ ∪ frontier D, f x = x)) := by
  classical
  obtain ⟨I⟩ := abJt
  obtain ⟨r0, _, fTa, d, charts, hd, he, ⟨retained⟩, aPF⟩ :=
    I.rjl (by simp) h hsource hN0 fxH hPL wall brown
  let e : charts → Qa X V3 := fun i => i
  have boM : frontier (closedBall (0 : V2) 1 ×ˢ (univ : Set V1)) ⊆ N0 := by
    simpa only [frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero] using fxH
  obtain ⟨T, ⟨region⟩⟩ := cWJ charts he h hsource N0 hN0 boM hPL ⟨retained⟩
  obtain ⟨ball⟩ := region.riH he h retained (Or.inr (by simp))
  obtain ⟨geometry⟩ := retained.abFA L e T region
  let O : Set X := {x | r0 < ‖x.1‖}
  have hO : IsOpen O := isOpen_lt continuous_const continuous_fst.norm
  have fq := hd.rjd
    (Fin 2) (Fin 1) L d charts he hO aPF
  have hBO : (Subtype.val : R → X) ⁻¹' frontier R ⊆
      (Subtype.val : R → X) ⁻¹' O := by
    intro x hx
    have hn : ‖(x : X).1‖ = 1 := by
      have hf : frontier R = sphere (0 : V2) 1 ×ˢ
          (univ : Set (V1 ⧸ (afI (Fin 1)).toAddSubgroup)) := by
        simp only [p7, frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero]
      exact mem_sphere_zero_iff_norm.mp (hf.subset hx).1
    change r0 < ‖(x : X).1‖
    rwa [hn]
  obtain ⟨replacement, N, _, hPN, _, yI, wL, g, abw,
    G, hG, _, _, _, _, p, hps, _, _, fSw, bG1, dJQ, A, hA, ⟨HA⟩⟩ :=
    m4H (Fin 2) (Fin 1) L
      e d (by simp) (by simp) he hd (prime charts)
      (fun replacement => approximation replacement d)
      (fun replacement => rigidity replacement d) region.region ⟨ball⟩
      ((Subtype.val : R → X) ⁻¹' O) hBO fq
      geometry.iYh geometry.iYi
  let e' : replacement → Qa X V3 := fun i => i
  have ba3 : EqOn p id geometry.aFi := fun x hx =>
    fSw x (geometry.ei3 hx) (geometry.norm_le x hx)
  have iYV (x : W) (hx : x ∈ geometry.aFi) : pi x ∈ N := by
    apply hPN
    left
    rw [← geometry.gbV ⟨x, hx⟩]
    exact (geometry.dJO ⟨x, hx⟩).property
  have bJS (x : W) (hx : 2 ≤ ‖x‖) : A x = x := by
    have hfix := (HA.prop 1).2.1 x hx
    change HA (1, x) = x at hfix
    rwa [HA.apply_one] at hfix
  have bKI (x : W) (hx : x ∈ Dᶜ ∪ frontier D) : A x = x := by
    have hfix := (HA.prop 1).2.2 x hx
    change HA (1, x) = x at hfix
    rwa [HA.apply_one] at hfix
  obtain ⟨Q, akn, cMV, ei7, bBh⟩ :=
    geometry.abMi ball e' d hd N yI
      g abw G hG p hps bG1 A hA ba3 iYV bJS bKI
  let original : W → V3 := fun x => h ((fun i => x (Sum.inl i)), fun i => x (Sum.inr i))
  have hC2 (x : W) (hx : x ∈ geometry.aFi) :
      ((fun i => x (Sum.inl i)), fun i => x (Sum.inr i)) ∈
        closedBall (0 : V2) 1 ×ˢ closedBall (0 : V1) 2 := by
    rw [geometry.iYg] at hx
    exact hx.1
  have lC (x : W) (hx : x ∈ geometry.aFi) : pi x ∈ (e retained.index).source :=
    retained.contains _ (hC2 x hx)
  have oA (x : W) (hx : x ∈ geometry.aFi) :
      original x = (ContinuousAffineMap.id ℝ V3) (e retained.index (pi x)) :=
    (retained.formula _ (hC2 x hx)).symm
  obtain ⟨data, z4⟩ := m5j
    original e d hd p hps dJQ A G hA geometry.aFi ba3 geometry.ei3
      retained.index (ContinuousAffineMap.id ℝ V3) lC oA
      Q akn cMV ei7 bBh
  obtain ⟨B, _, hB, hBH⟩ := m4I
    original e e' d ((Subtype.val : R → X) ⁻¹' N) wL g abw G hG
      p hps A hA bJS bKI data (by
        intro x hx
        change pi x ∈ N
        apply iYV x
        rwa [← z4])
  exact ⟨B, hB, hBH⟩
theorem abM5
    {E : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3)
    (J0 : Finset (Fin 3)) (hJ0 : J0.card = 2)
    (wall : ∀ (U : TopologicalSpace.Opens X)
      (charts : Set (Qa U V3)),
      b2X (fun c : charts => (c : Qa U V3)))
    (brown : dhy)
    (cWJ : ∀ charts : Set (Qa X V3),
      kg6 L (fun c : charts => (c : Qa X V3)))
    (prime : ∀ charts : Set (Qa X V3),
      ccO (Fin 2) (Fin 1) L
        (fun c : charts => (c : Qa X V3)))
    (approximation : ∀ (charts : Set (Qa X V3))
      (d : (V2 × V1) → Qa X V3),
      dhz
        (fun c : charts => (c : Qa X V3)) d R)
    (rigidity : ∀ (charts : Set (Qa X V3))
      (d : (V2 × V1) → Qa X V3),
      cMU (Fin 2) (Fin 1) L
        (fun c : charts => (c : Qa X V3)) d) :
    bwH E J0 := by
  apply rkd hdim (by norm_num : 0 < 2) J0 hJ0
  intro h hsource N hN fq hPL
  exact abM4 h hsource hN fq hPL
    wall brown cWJ prime approximation rigidity
end PoincareMT.aY
end
section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace PoincareMT.M74
local notation "Track" => ℝ × aZ
local notation "VTrack" => ℝ × EuclideanSpace ℝ (Fin 2)
local notation "ITrack" => ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)
private theorem z6b (e : Track ≃ Track)
    (he : Qe ITrack ITrack ∞ e)
    (hderiv : ∀ x, Bijective (mfderiv ITrack ITrack e x)) :
    Qe ITrack ITrack ∞ e.symm := by
  intro y
  let x := e.symm y
  suffices h : Qh ITrack ITrack ∞ e.symm (e x) by
    simpa only [x, e.apply_symm_apply] using h
  let c := extChartAt ITrack x
  let d := extChartAt ITrack (e x)
  let F := writtenInExtChartAt ITrack ITrack x e
  have hF : ContDiffAt ℝ ∞ F (c x) := by
    simpa [F, c, writtenInExtChartAt, (ITrack).range_eq_univ,
      contDiffWithinAt_univ] using (contMDiffAt_iff.mp (he x)).2
  have z6c : mfderiv ITrack ITrack e x = fderiv ℝ F (c x) := by
    erw [mfderiv, if_pos ((he x).mdifferentiableAt (by simp))]
    simp only [(ITrack).range_eq_univ, fderivWithin_univ]
    rfl
  have bnS : Bijective (fderiv ℝ F (c x)) := z6c ▸ hderiv x
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ F (c x))
    (LinearMap.ker_eq_bot.mpr bnS.1) (LinearMap.range_eq_top.mpr bnS.2)
  have hdF : HasFDerivAt F (L : VTrack →L[ℝ] VTrack) (c x) :=
    (hF.differentiableAt (by simp)).hasFDerivAt
  let i := hF.localInverse hdF (by simp)
  have hFx : F (c x) = d (e x) := by
    change d (e (c.symm (c x))) = d (e x)
    rw [c.left_inv (mem_extChartAt_source x)]
  have hi : ContDiffAt ℝ ∞ i (d (e x)) := by
    rw [← hFx]
    exact hF.to_localInverse hdF (by simp)
  have hix : i (d (e x)) = c x := by
    rw [← hFx]
    exact hF.localInverse_apply_image hdF (by simp)
  have hc : Qh 𝓘(ℝ, VTrack) ITrack ∞ c.symm (i (d (e x))) := by
    rw [hix]
    exact (contMDiffOn_extChartAt_symm x).contMDiffAt
      ((isOpen_extChartAt_target (I := ITrack) x).mem_nhds (mem_extChartAt_target x))
  let J : Track → Track := fun z => c.symm (i (d z))
  have hiM : Qh 𝓘(ℝ, VTrack) 𝓘(ℝ, VTrack) ∞ i (d (e x)) :=
    hi.contMDiffAt
  have hdM : Qh ITrack 𝓘(ℝ, VTrack) ∞ d (e x) := contMDiffAt_extChartAt
  have hJ : Qh ITrack ITrack ∞ J (e x) :=
    hc.comp (e x) (hiM.comp (e x) hdM)
  have hJx : J (e x) = x := by
    change c.symm (i (d (e x))) = x
    rw [hix, c.left_inv (mem_extChartAt_source x)]
  have hright : ∀ᶠ z in 𝓝 (d (e x)), F (i z) = z := by
    rw [← hFx]
    exact (hF.hasStrictFDerivAt' hdF (by simp)).eventually_right_inverse
  have hmap : ContinuousAt (fun z => e (J z)) (e x) :=
    he.continuous.continuousAt.comp hJ.continuousAt
  have z6d : ∀ᶠ z in 𝓝 (e x), e (J z) ∈ d.source := by
    apply hmap.tendsto.eventually
    apply (isOpen_extChartAt_source (I := ITrack) (e x)).mem_nhds
    rw [hJx]
    exact mem_extChartAt_source (e x)
  have aap : e.symm =ᶠ[𝓝 (e x)] J := by
    filter_upwards [z6d,
      extChartAt_source_mem_nhds (I := ITrack) (e x),
      (continuousAt_extChartAt (I := ITrack) (e x)).tendsto.eventually hright] with z hz hz' hi'
    apply e.injective
    rw [e.apply_symm_apply]
    apply d.injOn hz' hz
    exact hi'.symm
  exact hJ.congr_of_eventuallyEq aap
theorem z6e {F : ℝ → aZ → aZ}
    (hFt : ∀ t : ℝ, ∃ g : Qg (𝓡 2) (𝓡 2)
      aZ aZ ∞, ∀ q, g q = F t q) :
    Bijective (fun p : Track => (p.1, F p.1 p.2)) := by
  constructor
  · rintro ⟨t, q⟩ ⟨u, r⟩ h
    have htime : t = u := congrArg Prod.fst h
    subst u
    obtain ⟨g, hg⟩ := hFt t
    refine Prod.ext rfl ?_
    apply g.injective
    change g q = g r
    simpa only [hg q, hg r] using congrArg Prod.snd h
  · rintro ⟨t, q⟩
    obtain ⟨g, hg⟩ := hFt t
    exact ⟨(t, g.symm q), Prod.ext rfl ((hg _).symm.trans (g.apply_symm_apply q))⟩
theorem z6f {F : ℝ → aZ → aZ}
    (hF : Qe ITrack (𝓡 2) ∞ (fun p : Track => F p.1 p.2))
    (hFt : ∀ t : ℝ, ∃ g : Qg (𝓡 2) (𝓡 2)
      aZ aZ ∞, ∀ q, g q = F t q) (p : Track) :
    Bijective (mfderiv ITrack ITrack (fun z : Track => (z.1, F z.1 z.2)) p) := by
  let A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t => F t p.2) p.1
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) (F p.1) p.2
  have hB : Bijective B := by
    obtain ⟨g, hg⟩ := hFt p.1
    have hfg : F p.1 = g := funext (fun q => (hg q).symm)
    dsimp only [B]
    rw [hfg]
    exact (g.mfderivToContinuousLinearEquiv (by simp) p.2).bijective
  have oA (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
      mfderiv ITrack ITrack (fun z : Track => (z.1, F z.1 z.2)) p (a, v) =
        (a, A a + B v) := by
    rw [mfderiv_prodMk mdifferentiableAt_fst ((hF.mdifferentiable (by simp)) p),
      mfderiv_fst, mfderiv_prod_eq_add_comp ((hF.mdifferentiable (by simp)) p)]
    rfl
  constructor
  · rintro ⟨a, v⟩ ⟨b, w⟩ h
    rw [oA, oA] at h
    have hab : a = b := congrArg Prod.fst h
    subst b
    refine Prod.ext rfl ?_
    apply hB.1
    exact add_left_cancel (congrArg Prod.snd h)
  · rintro ⟨a, w⟩
    obtain ⟨v, hv⟩ := hB.2 (w - A a)
    refine ⟨(a, v), ?_⟩
    rw [oA, hv]
    simp
    rfl
noncomputable def ePy
    {F : ℝ → aZ → aZ}
    (hF : Qe ITrack (𝓡 2) ∞ (fun p : Track => F p.1 p.2))
    (hFt : ∀ t : ℝ, ∃ g : Qg (𝓡 2) (𝓡 2)
      aZ aZ ∞, ∀ q, g q = F t q) :
    Qg ITrack ITrack Track Track ∞ := by
  let e : Track ≃ Track := Equiv.ofBijective (fun p => (p.1, F p.1 p.2))
    (z6e hFt)
  have hs : Qe ITrack ITrack ∞ e := contMDiff_fst.prodMk hF
  exact {
    toEquiv := e
    contMDiff_toFun := hs
    contMDiff_invFun := z6b e hs
      (z6f hF hFt) }
@[simp] theorem jCk
    {F : ℝ → aZ → aZ}
    (hF : Qe ITrack (𝓡 2) ∞ (fun p : Track => F p.1 p.2))
    (hFt : ∀ t : ℝ, ∃ g : Qg (𝓡 2) (𝓡 2)
      aZ aZ ∞, ∀ q, g q = F t q) (p : Track) :
    ePy hF hFt p = (p.1, F p.1 p.2) := rfl
@[simp] theorem lnE
    {F : ℝ → aZ → aZ}
    (hF : Qe ITrack (𝓡 2) ∞ (fun p : Track => F p.1 p.2))
    (hFt : ∀ t : ℝ, ∃ g : Qg (𝓡 2) (𝓡 2)
      aZ aZ ∞, ∀ q, g q = F t q) (p : Track) :
    ((ePy hF hFt).symm p).1 = p.1 := by
  have h := congrArg Prod.fst ((ePy hF hFt).apply_symm_apply p)
  simpa only [jCk] using h
end PoincareMT.M74
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.M74
noncomputable def ccJ (s : ℝ) : ℝ := (1 + 2 * s) / (2 + s)
noncomputable def dHk (t : ℝ) : ℝ := (2 * t - 1) / (2 - t)
theorem j9B {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    ccJ s ∈ Ioo (-1 : ℝ) 1 := by
  have hden : 0 < 2 + s := by linarith [hs.1]
  exact ⟨(lt_div_iff₀ hden).mpr (by linarith [hs.1]),
    (div_lt_iff₀ hden).mpr (by linarith [hs.2])⟩
theorem z5P {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    dHk s ∈ Ioo (-1 : ℝ) 1 := by
  have hden : 0 < 2 - s := by linarith [hs.2]
  exact ⟨(lt_div_iff₀ hden).mpr (by linarith [hs.1]),
    (div_lt_iff₀ hden).mpr (by linarith [hs.2])⟩
theorem my4 {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    dHk (ccJ s) = s := by
  have hden : 2 + s ≠ 0 := by linarith [hs.1]
  unfold ccJ dHk
  field_simp
  ring
theorem qDL {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    ccJ (dHk s) = s := by
  have hden : 2 - s ≠ 0 := by linarith [hs.2]
  unfold ccJ dHk
  field_simp
  ring
theorem z6l :
    ContDiffOn ℝ ∞ ccJ (Ioo (-1 : ℝ) 1) := by
  exact (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn.div
    (contDiff_const.add contDiff_id).contDiffOn (fun s hs => by linarith [hs.1])
theorem z6m :
    ContDiffOn ℝ ∞ dHk (Ioo (-1 : ℝ) 1) := by
  exact ((contDiff_const.mul contDiff_id).sub contDiff_const).contDiffOn.div
    (contDiff_const.sub contDiff_id).contDiffOn (fun s hs => by linarith [hs.2])
noncomputable def c4b (p : e8) : e8 :=
  (p.1, ccJ p.2)
private theorem gPz {p : e8}
    (hp : p ∈ univ ×ˢ Ioo (-1 : ℝ) 1) : c4b p ∈ univ ×ˢ Ioo (-1 : ℝ) 1 :=
  ⟨mem_univ _, j9B hp.2⟩
theorem my5 :
    ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ c4b
      (univ ×ˢ Ioo (-1) 1) :=
  contMDiff_fst.contMDiffOn.prodMk
    (z6l.contMDiffOn.comp contMDiff_snd.contMDiffOn (fun _ hp => hp.2))
theorem z6n {p : e8}
    (hp : p ∈ univ ×ˢ Ioo (-1 : ℝ) 1) :
    Function.Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      c4b p) := by
  let G : e8 → e8 := fun q => (q.1, dHk q.2)
  have hG : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ G
      (univ ×ˢ Ioo (-1) 1) :=
    contMDiff_fst.contMDiffOn.prodMk
      (z6m.contMDiffOn.comp contMDiff_snd.contMDiffOn (fun _ hq => hq.2))
  have hopen : IsOpen (univ ×ˢ Ioo (-1 : ℝ) 1 : Set e8) :=
    isOpen_univ.prod isOpen_Ioo
  have ae3 : G ∘ c4b =ᶠ[𝓝 p] id := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact Prod.ext rfl (my4 hq.2)
  have hd := mfderiv_comp p
    ((hG.contMDiffAt (hopen.mem_nhds (gPz hp))).mdifferentiableAt (by simp))
    ((my5.contMDiffAt (hopen.mem_nhds hp)).mdifferentiableAt (by simp))
  rw [ae3.mfderiv_eq, mfderiv_id] at hd
  intro v w hvw
  have h := congrArg
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) G (c4b p)) hvw
  change ((mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) G (c4b p)).comp
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) c4b p)) v =
    ((mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) G (c4b p)).comp
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) c4b p)) w at h
  rw [← hd] at h
  exact h
theorem z5N {ψ : e8 → M25.abJ.E3}
    (hψ : M25.abJ.bIR ψ) :
    M25.abJ.bIR (ψ ∘ c4b) := by
  refine ⟨hψ.1.comp my5 (fun _ hp => gPz hp), ?_, ?_⟩
  · intro p hp q hq hpq
    have heq := hψ.2.1 (gPz hp) (gPz hq) hpq
    have fO := congrArg Prod.fst heq
    change p.1 = q.1 at fO
    apply Prod.ext fO
    have h := congrArg (fun z : e8 => dHk z.2) heq
    simpa only [c4b, my4 hp.2, my4 hq.2] using h
  · intro p hp
    have hopen : IsOpen (univ ×ˢ Ioo (-1 : ℝ) 1 : Set e8) :=
      isOpen_univ.prod isOpen_Ioo
    rw [mfderiv_comp p
      ((hψ.1.contMDiffAt (hopen.mem_nhds (gPz hp))).mdifferentiableAt (by simp))
      ((my5.contMDiffAt (hopen.mem_nhds hp)).mdifferentiableAt (by simp))]
    exact (hψ.2.2 _ (gPz hp)).comp (z6n hp)
end PoincareMT.M74
end
section
open Set Metric Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ahm
open M74
variable {A : l5.{u}} (B : ahm A)
  (d : Qg (𝓡 3) (𝓡 3) A.carrier aBi ∞)
private theorem mzm {p : e8}
    (hp : p ∈ univ ×ˢ Ioo (-1 : ℝ) 1) : ‖(1 + p.2) • p.1.1‖ = 1 + p.2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hp.2.1]),
    mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
private theorem j95 {p : e8}
    (hp : p ∈ univ ×ˢ Ioo (-1 : ℝ) 1) : (1 + p.2) • p.1.1 ∈ ball 0 2 := by
  rw [mem_ball_zero_iff, mzm hp]
  linarith [hp.2.2]
private theorem mzn {p : e8}
    (hp : p ∈ univ ×ˢ Ioo (-1 : ℝ) 1) : (1 + p.2) • p.1.1 ≠ 0 := by
  apply norm_pos_iff.mp
  rw [mzm hp]
  linarith [hp.2.1]
private theorem qEs {p : e8}
    (hp : p ∈ univ ×ˢ Ioo (-1 : ℝ) 1) :
    B.inverse ((B.aDb d).symm (B.brE d p)) = (1 + p.2) • p.1.1 := by
  rw [brE, (B.aDb d).left_inv
    ((B.eAV d (j95 hp)).mpr
      (mzn hp)), B.tA (j95 hp)]
theorem z7c {p : e8}
    (hp : p ∈ univ ×ˢ Ioo (-1 : ℝ) 1) :
    Function.Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (B.brE d) p) := by
  let c : cZ → cZ := fun y => B.inverse ((B.aDb d).symm y)
  let G : cZ → e8 := fun y =>
    (bDK p.1 (c y), ‖c y‖ - 1)
  have hc : Qh (𝓡 3) (𝓡 3) ∞ c (B.brE d p) := by
    apply ContMDiffAt.comp _ _ (B.myz d).contMDiffAt
    have hsource := (B.eAV d (j95 hp)).mpr
      (mzn hp)
    change ContMDiffAt (𝓡 3) (𝓡 3) ∞ B.inverse
      ((B.aDb d).symm ((B.aDb d) (B.map ((1 + p.2) • p.1.1))))
    rw [(B.aDb d).left_inv hsource]
    exact B.yF.contMDiffAt
      (B.myr.mem_nhds (mem_image_of_mem _ (j95 hp)))
  have hcne : c (B.brE d p) ≠ 0 := by
    rw [show c (B.brE d p) = (1 + p.2) • p.1.1 from B.qEs d hp]
    exact mzn hp
  have hG : Qh (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ G (B.brE d p) :=
    ((myw p.1 hcne).comp _ hc).prodMk
      ((((contDiffAt_norm ℝ hcne).contMDiffAt).comp _ hc).sub contMDiffAt_const)
  have hleft : ∀ q ∈ univ ×ˢ Ioo (-1 : ℝ) 1, G (B.brE d q) = q := by
    intro q hq
    change (bDK p.1 (c (B.brE d q)), ‖c (B.brE d q)‖ - 1) = q
    rw [show c (B.brE d q) = (1 + q.2) • q.1.1 from B.qEs d hq,
      j9x p.1 q.1 (by linarith [hq.2.1]), mzm hq]
    simp
  have hopen : IsOpen (univ ×ˢ Ioo (-1 : ℝ) 1 : Set e8) :=
    isOpen_univ.prod isOpen_Ioo
  have hF := (B.myK d).contMDiffAt (hopen.mem_nhds hp)
  have ae3 : G ∘ B.brE d =ᶠ[𝓝 p] id :=
    Filter.eventually_of_mem (hopen.mem_nhds hp) hleft
  have hderiv := mfderiv_comp p (hG.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))
  rw [ae3.mfderiv_eq, mfderiv_id] at hderiv
  intro v w hvw
  have h := congrArg (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) G (B.brE d p)) hvw
  change ((mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) G (B.brE d p)).comp
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (B.brE d) p)) v =
    ((mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) G (B.brE d p)).comp
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (B.brE d) p)) w at h
  rw [← hderiv] at h
  exact h
theorem z5O :
    M25.abJ.bIR (B.brE d) :=
  ⟨B.myK d, B.z5y d,
    fun _ hp => B.z7c d hp⟩
end PoincareMT.ahm
end
section
open Set Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ahm
open M25.abJ
variable {A : l5.{u}} (B : ahm A)
  (d : Qg (𝓡 3) (𝓡 3) A.carrier aBi ∞)
private theorem qDq {x : cZ} (hx : x ∈ sphere 0 1) :
    x ∈ ball 0 2 := by
  rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hx]
  norm_num
private theorem qDr {x : cZ} (hx : x ∈ sphere 0 1) :
    B.map x ∈ (B.aDb d).source := by
  apply (B.eAV d (qDq hx)).mpr
  intro h
  have := mem_sphere_zero_iff_norm.mp hx
  simp [h] at this
theorem z5h :
    B.brE d '' (univ ×ˢ {0}) =
      B.aDb d '' (B.map '' sphere (0 : cZ) 1) := by
  ext y
  constructor
  · rintro ⟨⟨q, s⟩, ⟨_, hs⟩, rfl⟩
    have hs0 : s = 0 := hs
    subst s
    exact ⟨B.map q.1, ⟨q.1, q.2, rfl⟩, by simp [brE]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨(⟨x, hx⟩, 0), ⟨mem_univ _, mem_singleton 0⟩, by simp [brE]⟩
theorem qDs {r : ℝ} (hr : r ≤ 2) :
    IsOpen ((B.aDb d) ''
      ((B.map '' ball (0 : cZ) r) \ {B.map 0})) := by
  apply (B.aDb d).isOpen_image_of_subset_source
    ((B.qDt hr).sdiff isClosed_singleton)
  intro x hx
  simpa only [B.dWY d, mem_compl_iff] using hx.2
theorem z5i :
    Disjoint ((B.aDb d) ''
      ((B.map '' ball (0 : cZ) 1) \ {B.map 0}))
      ((B.aDb d) '' B.closedBallᶜ) := by
  apply Set.disjoint_left.mpr
  rintro y ⟨a, ⟨ha, hane⟩, hay⟩ ⟨b, hb, hby⟩
  have has : a ∈ (B.aDb d).source := by
    simpa only [B.dWY d, mem_compl_iff] using hane
  have hab := (B.aDb d).injOn has
    (B.gPt d hb) (hay.trans hby.symm)
  subst b
  exact hb (image_mono ball_subset_closedBall ha)
theorem z5j :
    ((B.aDb d) ''
      ((B.map '' ball (0 : cZ) 1) \ {B.map 0})) ∪
      ((B.aDb d) '' B.closedBallᶜ) =
        (B.brE d '' (univ ×ˢ {0}))ᶜ := by
  rw [B.z5h d]
  ext y
  constructor
  · rintro (⟨a, ⟨⟨x, hx, hxa⟩, hane⟩, hay⟩ | ⟨a, ha, hay⟩) hy
    · obtain ⟨_, ⟨z, hz, rfl⟩, hzy⟩ := hy
      have has : a ∈ (B.aDb d).source := by
        simpa only [B.dWY d, mem_compl_iff] using hane
      have haz := (B.aDb d).injOn has (B.qDr d hz)
        (hay.trans hzy.symm)
      have hxz := B.tA.injOn (ball_subset_ball (by norm_num) hx)
        (qDq hz) (hxa.trans haz)
      subst z
      have := mem_ball_zero_iff.mp hx
      rw [mem_sphere_zero_iff_norm.mp hz] at this
      exact (lt_irrefl _ this)
    · obtain ⟨_, ⟨z, hz, rfl⟩, hzy⟩ := hy
      have haz := (B.aDb d).injOn
        (B.gPt d ha)
        (B.qDr d hz) (hay.trans hzy.symm)
      exact ha (haz ▸ mem_image_of_mem B.map (sphere_subset_closedBall hz))
  · intro hy
    have hyt : y ∈ (B.aDb d).target := by simp
    have has := (B.aDb d).map_target hyt
    have hay := (B.aDb d).right_inv hyt
    by_cases ha : (B.aDb d).symm y ∈ B.closedBall
    · obtain ⟨x, hx, hxa⟩ := ha
      have hn : ‖x‖ < 1 := by
        apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp hx)
        intro heq
        apply hy
        exact ⟨B.map x, ⟨x, mem_sphere_zero_iff_norm.mpr heq, rfl⟩,
          (congrArg (B.aDb d) hxa).trans hay⟩
      left
      refine ⟨(B.aDb d).symm y, ⟨⟨x, mem_ball_zero_iff.mpr hn, hxa⟩, ?_⟩, hay⟩
      simpa only [B.dWY d, mem_compl_iff] using has
    · exact Or.inr ⟨_, ha, hay⟩
end PoincareMT.ahm
end
