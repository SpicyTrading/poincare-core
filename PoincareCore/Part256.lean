/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.Set.Card
import Mathlib.Topology.Covering.AddCircle
import PoincareCore.Part252
import PoincareCore.Part190
import PoincareCore.Part253
import PoincareCore.Part254
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => ContMDiffOn
local notation:max "Qe" => IsCompact
local notation:max "Qf" => NormedSpace
local notation:max "Qg" => ContinuousOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
namespace ama
variable {f : S2 → E3} (M : ama f)
theorem zWs
    {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun p => M.D (f p)) g)
    (hP : P.aIS ((fun p => inner Real (M.v : E3) (M.D (f p))) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0}))
    (adJ : P.a4M) {p : S2} (hp : p ∈ P.core)
    (hmin : IsLocalMin (fun q => inner Real (M.v : E3) (g q)) p) :
    ∃ L : List (adw (M.v : E3) g
        ((fun q => inner Real (M.v : E3) (M.D (f q))) ''
          {q | mfderiv (𝓡 2) 𝓘(Real, Real)
            (fun y => inner Real (M.v : E3) (M.D (f y))) q = 0})),
      L.Pairwise (fun D E => Disjoint
        (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)) ∧
      P.core = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ ∧
      ∃ (h : S2 → Real) (c b : Real),
        ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h ∧
        c = inner Real (M.v : E3) (g p) ∧
        (∀ q ∈ P.core, h =ᶠ[𝓝 q] (fun y => inner Real (M.v : E3) (g y))) ∧
        (∀ q ∈ P.core, h q < b) ∧
        {q | h q ∈ Icc c b ∧ mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0} = {p} ∧
        ∃ (e : Qa E2 S2) (r : Real),
          0 ∈ e.source ∧ e 0 = p ∧
          Qd (𝓡 2) (𝓡 2) ∞ e e.source ∧
          Qd (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
          e.target ⊆ interior P.core ∧
          (∀ x ∈ e.source, h (e x) = c + ‖x‖ ^ 2) ∧
          0 < r ∧ closedBall (0 : E2) r ⊆ e.source ∧
          e '' closedBall (0 : E2) r ⊆ interior P.core ∧ c + r ^ 2 < b ∧
          ∃ δ : Real, 0 < δ ∧ ∃ F : Qa (S1 × Real) S2,
            F.source = univ ×ˢ Ioo (c + r ^ 2 - δ) (b + δ) ∧
            Qd Iprod (𝓡 2) ∞ F F.source ∧
            Qd (𝓡 2) Iprod ∞ F.symm F.target ∧
            (∀ q t, t ∈ Ioo (c + r ^ 2 - δ) (b + δ) → h (F (q, t)) = t) ∧
            range (fun q : S1 => F (q, c + r ^ 2)) = e '' sphere (0 : E2) r ∧
            P.core ⊆ e '' closedBall (0 : E2) r ∪ F '' (univ ×ˢ Icc (c + r ^ 2) b) := by
  have dsy := M.tree.bhS hg
  have adD : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞
      (fun q => inner Real (M.v : E3) (g q)) :=
    (innerSL Real (M.v : E3)).contMDiff.comp dsy.contMDiff
  have hc := Poincare.Geometry.Manifold.b8N adD hmin
  obtain ⟨q, _, c7X⟩ := P.dfq.isCompact.exists_isMaxOn
    ⟨p, hp⟩ adD.continuous.continuousOn
  let c := inner Real (M.v : E3) (g p)
  let b := inner Real (M.v : E3) (g q) + 1
  have hbound (y : S2) (hy : y ∈ P.core) : inner Real (M.v : E3) (g y) < b := by
    have hle : inner Real (M.v : E3) (g y) ≤ inner Real (M.v : E3) (g q) := c7X hy
    dsimp [b]
    linarith
  have hcb : c < b := hbound p hp
  obtain ⟨L, hpair, lP⟩ := P.iJz adJ hP
  obtain ⟨h, hh, acP, aFj, _, e, σ, hσ, he0, hep, he, hei, het, zF, mxb⟩ :=
    M.mxc hg P hP L hpair lP hp hc c b
      ⟨le_rfl, hcb.le⟩
  have hsign : ∀ i, σ i = 1 := f3F
    (h := fun y => inner Real (M.v : E3) (g y)) e he0 σ hσ
    (by simpa only [hep] using zF) (by simpa only [hep] using hmin)
  have hnorm : ∀ x ∈ e.source, h (e x) = c + ‖x‖ ^ 2 := by
    intro x hx
    simpa only [hsign, one_mul, ← EuclideanSpace.real_norm_sq_eq,
      (acP p hp).eq_of_nhds] using mxb x hx
  have cQ : IsOpen {x : E2 | c + ‖x‖ ^ 2 < b} :=
    isOpen_lt (continuous_const.add (continuous_norm.pow 2)) continuous_const
  have hzero : (0 : E2) ∈ {x : E2 | c + ‖x‖ ^ 2 < b} := by simpa using hcb
  obtain ⟨r, hr, azm⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (e.open_source.mem_nhds he0) (cQ.mem_nhds hzero))
  have hrs : closedBall (0 : E2) r ⊆ e.source := fun x hx => (azm hx).1
  have mxd : e '' closedBall (0 : E2) r ⊆ interior P.core := by
    rintro y ⟨x, hx, rfl⟩
    exact het (e.map_source (hrs hx))
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (E := E2)).mpr hr.le
  have hrb : c + r ^ 2 < b := by
    have h := (azm (sphere_subset_closedBall hx)).2
    simpa only [mem_ofPred_eq, mem_sphere_zero_iff_norm.mp hx] using h
  have hunique (y : S2) (hy : h y ∈ Icc c b)
      (hyc : mfderiv (𝓡 2) 𝓘(Real, Real) h y = 0) : y = e 0 := by
    have hyp : y ∈ ({p} : Set S2) := aFj ▸ ⟨hy, hyc⟩
    simpa only [mem_singleton_iff, hep] using hyp
  obtain ⟨δ, hδ, F, hFs, hF, hFi, ju, acR, _⟩ :=
    qyL hh e hr hrs hnorm hrb hunique
  have f4b (y : S2) (hy : y ∈ P.core) : h y < b := by
    rw [(acP y hy).eq_of_nhds]
    exact hbound y hy
  refine ⟨L, hpair, lP, h, c, b, hh, rfl, acP, f4b, aFj,
    e, r, he0, hep, he, hei, het, hnorm, hr, hrs, mxd, hrb,
    δ, hδ, F, hFs, hF, hFi, ju, acR, ?_⟩
  exact qyJ hh.continuous e hr hrs hnorm
    rfl hrb hδ F hFs ju acR (P.cKi adJ).isPreconnected
    (fun y hy => (f4b y hy).le) (hep ▸ hp)
end ama
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.adw
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
variable {v : E3} {g : S2 → E3} {B : Set Real}
theorem zV6 (D : adw v g B)
    (hg : Continuous g) {U : Set S2} (hU : IsOpen U)
    (fq : D.chart '' sphere (0 : E2) 1 ⊆ U) :
    ∃ η : Real, 0 < η ∧ η < 1 ∧ ∀ p ∈ D.chart '' closedBall 0 1,
      (inner Real v (g p) - D.center) / D.scale ≤ η → p ∈ U := by
  let n : S2 → Real := fun p => (inner Real v (g p) - D.center) / D.scale
  have hn : Continuous n := (((innerSL Real v).continuous.comp hg).sub continuous_const).div_const _
  let K : Set S2 := (D.chart '' closedBall 0 1) ∩ Uᶜ
  have hK : Qe K := ((isCompact_closedBall 0 1).image_of_continuousOn
    (D.chart.continuousOn.mono D.source)).inter_right hU.isClosed_compl
  have hzero : (0 : Real) ∈ (n '' K)ᶜ := by
    rintro ⟨p, ⟨hpD, hpU⟩, hpzero⟩
    obtain ⟨x, hx, rfl⟩ := hpD
    have amE : (inner Real v (D.parametrization x) - D.center) / D.scale = 0 := by
      simpa only [n, D.bGJ x hx] using hpzero
    exact hpU (fq (mem_image_of_mem D.chart
      ((D.mw4 hx).mp amE)))
  obtain ⟨ε, hε, b4e⟩ := Metric.mem_nhds_iff.mp
    ((hK.image hn).isClosed.isOpen_compl.mem_nhds hzero)
  let η := min ε 1 / 2
  have hη : 0 < η := half_pos (lt_min hε zero_lt_one)
  have hηε : η < ε := by dsimp [η]; linarith [min_le_left ε 1]
  have hη1 : η < 1 := by dsimp [η]; linarith [min_le_right ε 1]
  refine ⟨η, hη, hη1, ?_⟩
  intro p hpD hpn
  by_contra hpU
  have zV7 : 0 ≤ n p := by
    obtain ⟨x, hx, rfl⟩ := hpD
    change 0 ≤ (inner Real v (g (D.chart x)) - D.center) / D.scale
    rw [D.bGJ x hx]
    exact D.ezO hx
  apply b4e (show n p ∈ ball 0 ε by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg zV7]
    exact hpn.trans_lt hηε)
  exact ⟨p, ⟨hpD, hpU⟩, rfl⟩
private theorem zV8
    (G : Qa (S1 × Real) S2)
    (hG : Qd Iprod (𝓡 2) ∞ G G.source)
    (hGi : Qd (𝓡 2) Iprod ∞ G.symm G.target)
    (t : Real) (ht : ∀ q : S1, (q, t) ∈ G.source) (q : S1) :
    Function.Injective (mfderiv (𝓡 1) (𝓡 2) (fun p : S1 => G (p, t)) q) := by
  let d : PartialDiffeomorph Iprod (𝓡 2) (S1 × Real) S2 ∞ := {
    toPartialEquiv := G.toPartialEquiv
    open_source := G.open_source
    open_target := G.open_target
    contMDiffOn_toFun := hG
    contMDiffOn_invFun := hGi }
  have hloc : IsLocalDiffeomorphAt Iprod (𝓡 2) ∞ G (q, t) :=
    ⟨d, ht q, fun _ _ => rfl⟩
  have hp : MDifferentiableAt (𝓡 1) Iprod (fun p : S1 => (p, t)) q :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hpd := mfderiv_prodMk
    (mdifferentiableAt_id (I := 𝓡 1) (x := q))
    (mdifferentiableAt_const (I := 𝓡 1) (I' := 𝓘(Real, Real)) (c := t) (x := q))
  change mfderiv (𝓡 1) Iprod (fun p : S1 => (p, t)) q = _ at hpd
  change Function.Injective (mfderiv (𝓡 1) (𝓡 2) (G ∘ fun p : S1 => (p, t)) q)
  rw [mfderiv_comp q
    ((hG.contMDiffAt (G.open_source.mem_nhds (ht q))).mdifferentiableAt (by simp)) hp,
    hpd, mfderiv_id, mfderiv_const]
  apply (hloc.mfderivToContinuousLinearEquiv (by simp)).injective.comp
  intro x y hxy
  exact congrArg Prod.fst hxy
theorem zV9 (D : adw v g B)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    (F : Qa (S1 × Real) S2) {a b : Real}
    (hFs : F.source = univ ×ˢ Ioo a b)
    (hF : Qd Iprod (𝓡 2) ∞ F F.source)
    (hFi : Qd (𝓡 2) Iprod ∞ F.symm F.target)
    (ju : ∀ q t, t ∈ Ioo a b → inner Real v (g (F (q, t))) = t)
    {θ : Real} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hc : D.center + D.scale * θ ∈ Ioo a b)
    (htarget : (D.chart '' closedBall 0 1) ∩
      {p : S2 | inner Real v (g p) = D.center + D.scale * θ} ⊆ F.target) :
    (D.chart '' closedBall 0 1) ∩
      {p : S2 | inner Real v (g p) = D.center + D.scale * θ} =
        range (fun q : S1 => F (q, D.center + D.scale * θ)) := by
  obtain ⟨J, G, hGs, hG, hGi, hGg, hGt, _⟩ :=
    D.mwY hg le_rfl
  let t := D.scale * (θ - 1 / 2)
  have ht : t ∈ Ioo (- (|D.scale| / 2)) (|D.scale| / 2) := by
    apply abs_lt.mp
    change |D.scale * (θ - 1 / 2)| < |D.scale| / 2
    rw [abs_mul]
    have cQ : |θ - 1 / 2| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    nlinarith [mul_lt_mul_of_pos_left cQ (abs_pos.mpr D.aIq)]
  have htime : D.center + D.scale / 2 + t = D.center + D.scale * θ := by dsimp [t]; ring
  have mw5 (q : S1) : (q, t) ∈ G.source := hGs ▸ ⟨mem_univ _, ht⟩
  have gO4 (q : S1) : inner Real v (g (G (q, t))) = D.center + D.scale * θ := by
    rw [hGg q t ht]
    simp [inner_add_right, inner_smul_right, D.avY,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (D.aBK _).property, htime]
  have hrange : range (fun q : S1 => G (q, t)) = (D.chart '' closedBall 0 1) ∩
      {p : S2 | inner Real v (g p) = D.center + D.scale * θ} := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨(hGt ▸ G.map_source (mw5 q)).1, gO4 q⟩
    · rintro ⟨hpD, aVM⟩
      change inner Real v (g p) = D.center + D.scale * θ at aVM
      have hpG : p ∈ G.target := by
        rw [hGt]
        refine ⟨hpD, ?_⟩
        change |inner Real v (g p) - (D.center + D.scale / 2)| < |D.scale| / 2
        rw [aVM, ← htime]
        simpa only [add_sub_cancel_left] using abs_lt.mpr ht
      have jU := G.map_target hpG
      have zWa : inner Real v (g (G (G.symm p))) =
          D.center + D.scale / 2 + (G.symm p).2 := by
        rw [hGg _ _ (hGs ▸ jU).2]
        simp [inner_add_right, inner_smul_right, D.avY,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp (D.aBK _).property]
      rw [G.right_inv hpG, aVM, ← htime] at zWa
      have evm : (G.symm p).2 = t := by linarith
      refine ⟨(G.symm p).1, ?_⟩
      rw [← evm]
      exact G.right_inv hpG
  rw [← hrange]
  apply qt0 F hFs hF hFi
    (h := fun p => inner Real v (g p)) ju hc
    (fun q => G (q, t))
  · intro q
    exact (hG.contMDiffAt (G.open_source.mem_nhds (mw5 q))).comp q
      ((contMDiff_id.prodMk contMDiff_const) q)
  · exact zV8 G hG hGi t mw5
  · rwa [hrange]
  · exact gO4
theorem zWb (D : adw v g B) :
    (D.chart '' closedBall 0 1) ∩ {p : S2 | inner Real v (g p) = D.center} =
      D.chart '' sphere (0 : E2) 1 := by
  ext p
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, ju⟩
    refine mem_image_of_mem D.chart ((D.mw4 hx).mp ?_)
    change inner Real v (g (D.chart x)) = D.center at ju
    rw [D.bGJ x hx] at ju
    rw [ju, sub_self, zero_div]
  · intro hp
    exact ⟨image_mono sphere_subset_closedBall hp, D.cv4 p hp⟩
theorem zWc (D : adw v g B)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    (F : Qa (S1 × Real) S2) {a b : Real}
    (hFs : F.source = univ ×ˢ Ioo a b)
    (hF : Qd Iprod (𝓡 2) ∞ F F.source)
    (hFi : Qd (𝓡 2) Iprod ∞ F.symm F.target)
    (ju : ∀ q t, t ∈ Ioo a b → inner Real v (g (F (q, t))) = t)
    {θ : Real} (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hc : D.center + D.scale * θ ∈ Ioo a b)
    (htarget : (D.chart '' closedBall 0 1) ∩
      {p : S2 | inner Real v (g p) = D.center + D.scale * θ} ⊆ F.target) :
    (D.chart '' closedBall 0 1) ∩
      {p : S2 | inner Real v (g p) = D.center + D.scale * θ} =
        range (fun q : S1 => F (q, D.center + D.scale * θ)) := by
  rcases hθ.eq_or_lt with hzero | hpos
  · subst θ
    simp only [mul_zero, add_zero] at hc htarget ⊢
    rw [D.zWb] at htarget ⊢
    exact D.iJC F hFs hF hFi
      (h := fun p => inner Real v (g p)) ju hc htarget D.cv4
  · exact D.zV9 hg F hFs hF hFi ju hpos hθ1 hc htarget
theorem zWd (D : adw v g B)
    {θ : Real} (hθ : θ ∈ Ico (0 : Real) 1) :
    g '' ((D.chart '' closedBall 0 1) ∩
      {p : S2 | inner Real v (g p) = D.center + D.scale * θ}) =
        (fun x : Hemisphere.Plane v =>
          (D.center + D.scale * θ) • v + (D.aBK x : E3)) ''
            sphere (0 : Hemisphere.Plane v) 1 := by
  change g '' ((D.chart '' closedBall 0 1) ∩
    g ⁻¹' {y : E3 | inner Real v y = D.center + D.scale * θ}) = _
  rw [image_inter_preimage, D.image_closedBall, D.range_eq]
  exact eY7 D.avY D.center D.scale D.aIq D.aBK hθ
theorem muQ (D : adw v g B)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    (F : Qa (S1 × Real) S2) {a b : Real}
    (hFs : F.source = univ ×ˢ Ioo a b)
    (hF : Qd Iprod (𝓡 2) ∞ F F.source)
    (hFi : Qd (𝓡 2) Iprod ∞ F.symm F.target)
    (ju : ∀ q t, t ∈ Ioo a b → inner Real v (g (F (q, t))) = t)
    (hc : D.center ∈ Ioo a b)
    (fq : D.chart '' sphere (0 : E2) 1 ⊆ F.target) :
    ∃ η : Real, 0 < η ∧ η < 1 ∧ ∀ θ ∈ Icc (0 : Real) η,
      D.center + D.scale * θ ∈ Ioo a b ∧
      ((D.chart '' closedBall 0 1) ∩
        {p : S2 | inner Real v (g p) = D.center + D.scale * θ} =
          range (fun q : S1 => F (q, D.center + D.scale * θ))) ∧
      g '' range (fun q : S1 => F (q, D.center + D.scale * θ)) =
        (fun x : Hemisphere.Plane v =>
          (D.center + D.scale * θ) • v + (D.aBK x : E3)) ''
            sphere (0 : Hemisphere.Plane v) 1 := by
  obtain ⟨η₀, hη₀, qz9, aG1⟩ :=
    D.zV6 hg.contMDiff.continuous F.open_target fq
  let m := min (D.center - a) (b - D.center)
  have hm : 0 < m := lt_min (sub_pos.mpr hc.1) (sub_pos.mpr hc.2)
  have hs : 0 < |D.scale| := abs_pos.mpr D.aIq
  have hdiv : 0 < m / (2 * |D.scale|) := div_pos hm (by positivity)
  let η := min η₀ (m / (2 * |D.scale|)) / 2
  have hη : 0 < η := half_pos (lt_min hη₀ hdiv)
  have mw6 : η ≤ η₀ := by dsimp [η]; linarith [min_le_left η₀ (m / (2 * |D.scale|))]
  have hηm : η < m / (2 * |D.scale|) := by
    dsimp [η]
    linarith [min_le_right η₀ (m / (2 * |D.scale|))]
  refine ⟨η, hη, mw6.trans_lt qz9, ?_⟩
  intro θ hθ
  have hθ1 : θ < 1 := hθ.2.trans_lt (mw6.trans_lt qz9)
  have hmul : |D.scale| * θ < m := by
    have hx := (lt_div_iff₀ (by positivity : 0 < 2 * |D.scale|)).mp
      (hθ.2.trans_lt hηm)
    nlinarith [mul_nonneg (abs_nonneg D.scale) hθ.1]
  have habs : |D.scale * θ| < m := by rwa [abs_mul, abs_of_nonneg hθ.1]
  have oW : D.center + D.scale * θ ∈ Ioo a b := by
    have hlo := (abs_lt.mp habs).1
    have hhi := (abs_lt.mp habs).2
    have hma : m ≤ D.center - a := min_le_left _ _
    have hmb : m ≤ b - D.center := min_le_right _ _
    constructor <;> linarith
  have htarget : (D.chart '' closedBall 0 1) ∩
      {p : S2 | inner Real v (g p) = D.center + D.scale * θ} ⊆ F.target := by
    rintro p ⟨hpD, aVM⟩
    apply aG1 p hpD
    change inner Real v (g p) = D.center + D.scale * θ at aVM
    rw [aVM, add_sub_cancel_left, mul_div_cancel_left₀ _ D.aIq]
    exact hθ.2.trans mw6
  have heq := D.zWc hg F hFs hF hFi ju
    hθ.1 hθ1 oW htarget
  refine ⟨oW, heq, ?_⟩
  rw [← heq]
  exact D.zWd ⟨hθ.1, hθ1⟩
theorem muR (D : adw v g B)
    (F : Qa (S1 × Real) S2) (t : Real)
    (agL : g '' range (fun q : S1 => F (q, t)) =
      (fun x : Hemisphere.Plane v => t • v + (D.aBK x : E3)) ''
        sphere (0 : Hemisphere.Plane v) 1) :
    range (fun q : S1 => (Hemisphere.Plane v).orthogonalProjectionOnto (g (F (q, t)))) =
      D.aBK '' sphere (0 : Hemisphere.Plane v) 1 := by
  have h := congrArg (fun S : Set E3 => (Hemisphere.Plane v).orthogonalProjectionOnto '' S) agL
  simpa [image_image, ← Set.range_comp, Function.comp_def, Hemisphere.Plane,
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero] using h
end Poincare.Manifold.kG.adw
end
end
section
set_option maxHeartbeats 1200000
open Set Metric Geometry Geometry.dgc
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "J" => Icc (-1 : ℝ) 1
theorem aaBg
    {X ι κ : Type*} [MetricSpace X] [Fintype κ] [DecidableEq κ]
    {e : ι → OpenPartialHomeomorph X V3} {R U : Set X}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hR : IsCompact R) (he : j3 e R)
    (hSR : ∀ i, S i ⊆ interior R) (hU : IsOpen U) (hSU : ∀ i, S i ⊆ U) :
    ∃ P : Set X, IsCompact P ∧ R ⊆ interior P ∧ j3 e P ∧
    ∃ (t₀ : κ → Finset P)
      (N : ∀ i, SimplicialComplex ℝ (t₀ i → ℝ × V3))
      (HB : ∀ i, (N i).space ≃ₜ S i)
      (c : ∀ i, (t₀ i → ℝ × V3) × ℝ → X) (δ : κ → ℝ),
      let O := ⋃ i, c i '' ((N i).space ×ˢ Ioo (-(δ i / 2)) (δ i / 2))
      let bnn := P \ O
      let ft7 := R \ O
      let B : κ × Bool → Set X := fun b => c b.1 '' ((N b.1).space ×ˢ
        ({if b.2 then δ b.1 / 2 else -(δ b.1 / 2)} : Set ℝ))
      ∃ (H : ∀ b, S b.1 ≃ₜ B b) (_sB : ∀ b, oG e (B b))
        (t : Finset bnn) (F : X → (t → ℝ × V3))
        (K : SimplicialComplex ℝ (t → ℝ × V3)) (HQ : bnn ≃ₜ K.space)
        (C : SimplicialComplex ℝ ((t → ℝ × V3) × ((κ × Bool) → ℝ))),
        (∀ i, (N i).faces.Finite ∧
          e5 e (c i) ((N i).space ×ˢ J) ∧
          Topology.IsEmbedding (fun z : ((N i).space ×ˢ J :
            Set ((t₀ i → ℝ × V3) × ℝ)) => c i z) ∧
          (∀ x : (N i).space, c i ((x : t₀ i → ℝ × V3), 0) = HB i x) ∧
          0 < δ i ∧ δ i ≤ 1 / 2 ∧
          MapsTo (c i) ((N i).space ×ˢ Icc (-δ i) (δ i)) (U ∩ interior R)) ∧
        (∀ i, IsOpen (c i '' ((N i).space ×ˢ Ioo (-(δ i / 2)) (δ i / 2)))) ∧
        Pairwise (fun i j => Disjoint
          (c i '' ((N i).space ×ˢ Icc (-(δ i / 2)) (δ i / 2)))
          (c j '' ((N j).space ×ˢ Icc (-(δ j / 2)) (δ j / 2)))) ∧
        (∀ b (x : S b.1), (H b x : X) =
          c b.1 (((HB b.1).symm x : t₀ b.1 → ℝ × V3),
            if b.2 then δ b.1 / 2 else -(δ b.1 / 2))) ∧
        IsOpen O ∧ closure O ⊆ U ∩ interior R ∧
        IsCompact bnn ∧ j3 e bnn ∧
        frontier bnn = frontier P ∪ ⋃ b, B b ∧
        IsCompact ft7 ∧ j3 e ft7 ∧
        frontier ft7 = frontier R ∪ ⋃ b, B b ∧
        Pairwise (fun b a => Disjoint (B b) (B a)) ∧
        (⋃ b, B b) ⊆ U ∩ interior R ∧
        frontier P ⊆ bnn ∧ frontier R ⊆ ft7 ∧
        bnn \ U = P \ U ∧ ft7 \ U = R \ U ∧
        Disjoint (⋃ i, S i) bnn ∧
        Continuous F ∧
        (∀ j, k7 (F ∘ (e j).symm) (e j).target) ∧
        InjOn F bnn ∧ K.faces.Finite ∧ K.space = F '' bnn ∧
        (∀ x : bnn, (HQ x : t → ℝ × V3) = F x) ∧
        (∀ x ∈ bnn, ∃ (j : ι) (V : Set X) (a : (t → ℝ × V3) →ᴬ[ℝ] V3),
          IsOpen V ∧ x ∈ V ∧ V ⊆ (e j).source ∧ EqOn (a ∘ F) (e j) V) ∧
        (∀ b, c8 V3 (cap b (F '' B b)) (lift '' (F '' B b))) ∧
        (∀ b, cap b (F '' B b) ∩ lift '' K.space = lift '' (F '' B b)) ∧
        Pairwise (fun b a => Disjoint (cap b (F '' B b)) (cap a (F '' B a))) ∧
        Disjoint (lift '' (F '' frontier P)) (⋃ b, cap b (F '' B b)) ∧
        Disjoint (lift '' (F '' frontier R)) (⋃ b, cap b (F '' B b)) ∧
        Disjoint (lift '' (F '' (R \ U))) (⋃ b, cap b (F '' B b)) ∧
        C.faces.Finite ∧ C.space = lift '' K.space ∪ ⋃ b, cap b (F '' B b) ∧
        let W := C.space \ lift '' (F '' frontier P)
        let D := lift '' (F '' ft7) ∪ ⋃ b, cap b (F '' B b)
        D ⊆ W ∧
        ∃ cut : aA6 e R κ,
          cut.spheres = S ∧
          cut.collar = (fun i => c i '' ((N i).space ×ˢ Ioo (-(δ i / 2)) (δ i / 2))) ∧
          cut.ports = B ∧ HEq cut.dHF H ∧
        ∃ atlas : W → OpenPartialHomeomorph W V3,
          (∀ p : W, p ∈ (atlas p).source) ∧ j3 atlas Set.univ ∧
          (∀ p : W, ∃ (A : Set ((t → ℝ × V3) × ((κ × Bool) → ℝ)))
            (f : ((t → ℝ × V3) × ((κ × Bool) → ℝ)) → V3)
            (g : V3 → ((t → ℝ × V3) × ((κ × Bool) → ℝ))),
            fF f A ∧
            fF g (closedBall (0 : V3) 1) ∧
            (∀ x ∈ (atlas p).source, (x : (t → ℝ × V3) × ((κ × Bool) → ℝ)) ∈ A ∧
              atlas p x = f x) ∧
            (atlas p).target ⊆ interior (closedBall (0 : V3) 1) ∧
            ∀ y ∈ (atlas p).target,
              ((atlas p).symm y : (t → ℝ × V3) × ((κ × Bool) → ℝ)) = g y) ∧
          j3 atlas ((Subtype.val : W → ((t → ℝ × V3) × ((κ × Bool) → ℝ))) ⁻¹' D) ∧
          IsCompact ((Subtype.val : W → ((t → ℝ × V3) × ((κ × Bool) → ℝ))) ⁻¹' D) ∧
          frontier ((Subtype.val : W → ((t → ℝ × V3) × ((κ × Bool) → ℝ))) ⁻¹' D) =
            (Subtype.val : W → ((t → ℝ × V3) × ((κ × Bool) → ℝ))) ⁻¹'
              (lift '' (F '' frontier R)) ∧
          (∀ b, Nonempty (adW atlas
            ((Subtype.val : W → ((t → ℝ × V3) × ((κ × Bool) → ℝ))) ⁻¹' cap b (F '' B b))
            ((Subtype.val : W → ((t → ℝ × V3) × ((κ × Bool) → ℝ))) ⁻¹' lift '' (F '' B b)))) ∧
          (∀ b, (Subtype.val : W → ((t → ℝ × V3) × ((κ × Bool) → ℝ))) ⁻¹' cap b (F '' B b) ⊆
            interior ((Subtype.val : W → ((t → ℝ × V3) × ((κ × Bool) → ℝ))) ⁻¹' D)) ∧
          ∀ (S' : Set W), oG atlas S' → ∃ (G : W ≃ₜ W) (V : Set W),
            IsCompact V ∧ V ⊆ interior ((Subtype.val : W → ((t → ℝ × V3) × ((κ × Bool) → ℝ))) ⁻¹' D) ∧
            EqOn G id Vᶜ ∧
            (∀ i j, (atlas i).symm.trans (G.toOpenPartialHomeomorph.trans (atlas j)) ∈
              jz V3) ∧
            (∀ i j, (atlas i).symm.trans (G.symm.toOpenPartialHomeomorph.trans (atlas j)) ∈
              jz V3) ∧
            Nonempty (oG atlas (G '' S')) ∧
            Disjoint (G '' S') ((Subtype.val : W → ((t → ℝ × V3) × ((κ × Bool) → ℝ))) ⁻¹'
              ⋃ b, cap b (F '' B b)) ∧
            (S' ⊆ interior ((Subtype.val : W → ((t → ℝ × V3) × ((κ × Bool) → ℝ))) ⁻¹' D) →
              ∃ T : Set X, Nonempty (oG e T) ∧ T ⊆ interior ft7 ∧
                lift '' (F '' T) =
                  (Subtype.val : W → ((t → ℝ × V3) × ((κ × Bool) → ℝ))) '' (G '' S') ∧
                ((¬ ∃ A' : Set W,
                    A' ⊆ (Subtype.val : W → ((t → ℝ × V3) × ((κ × Bool) → ℝ))) ⁻¹' D ∧
                    Nonempty (adW atlas A' S')) →
                  ¬ ∃ A : Set X, A ⊆ ft7 ∧ Nonempty (adW e A T))) := by
  classical
  obtain ⟨P, hP, hRP, heP⟩ := he.mDa hR
  obtain ⟨t₀, N, HB, c, δ, H, sB, t, F, K, HQ, C,
    oq, bvf, coP, hmark, hQo, ftw, iOf, avM, iOg, mIm, abY,
    hSQ, hFc, hF, hFi, hK, hKs, hHQ, r8, hball, aph,
    cU8, kea, hC, hCs, atlas, hcenter, bIQ, hrep⟩ :=
    aaLd S sS hdis hP heP
      (fun i => (hSR i).trans interior_subset |>.trans hRP)
      (hU.inter isOpen_interior) (fun i x hx => ⟨hSU i hx, hSR i hx⟩)
  let O := ⋃ i, c i '' ((N i).space ×ˢ Ioo (-(δ i / 2)) (δ i / 2))
  let Qo := P \ O
  let Qi := R \ O
  let B : κ × Bool → Set X := fun b => c b.1 '' ((N b.1).space ×ˢ
    ({if b.2 then δ b.1 / 2 else -(δ b.1 / 2)} : Set ℝ))
  have lU (i : κ) :
      MapsTo (c i) ((N i).space ×ˢ Icc (-δ i) (δ i)) (U ∩ interior R) :=
    fun _ hz => ((oq i).2.2.2.2.2.2 hz).1
  obtain ⟨hO, gRX, bLN⟩ := aalI
    t₀ N c δ (fun i => (oq i).1) (fun i => (oq i).2.1)
    (fun i => ⟨(oq i).2.2.2.2.1, (oq i).2.2.2.2.2.1⟩)
    lU hRP ftw.closed
  have hOR : closure O ⊆ interior R := gRX.trans inter_subset_right
  obtain ⟨mIl, hQi, aoW, _, _, afyH, kd9, _, _⟩ :=
    he.qLY hR hP hRP hO hOR ftw
  have eB5 : Qi ⊆ Qo := fun _ hx => ⟨interior_subset (hRP hx.1), hx.2⟩
  have dH1 : (⋃ b, B b) ⊆ U ∩ interior R := iOg.trans inter_subset_left
  have qUF (b : κ × Bool) : B b ⊆ Qo := by
    intro x hx
    apply ftw.closed.frontier_subset
    rw [iOf]
    exact Or.inr (mem_iUnion.mpr ⟨b, hx⟩)
  have kd8 : frontier Qi = frontier R ∪ ⋃ b, B b := by
    change frontier (R \ O) = _
    rw [aoW, mDO he.closed ftw.closed, iOf]
    ext x
    constructor
    · rintro (⟨hx, _⟩ | ⟨hxR, hxP | hxB⟩)
      · exact Or.inl hx
      · exact False.elim (hxP.2 (hRP hxR))
      · exact Or.inr hxB
    · rintro (hx | hx)
      · exact Or.inl ⟨hx, eB5 (kd9 hx)⟩
      · exact Or.inr ⟨interior_subset (dH1 hx).2, Or.inr hx⟩
  obtain ⟨cut, dTS, dXW, bkA, flh⟩ :=
    qLL (fun i => t₀ i → ℝ × V3)
      S sS hdis hSR hR N (fun i => (oq i).1) HB c
      (fun i => (oq i).2.1) (fun i => (oq i).2.2.1)
      (fun i => (oq i).2.2.2.1) (fun i => δ i / 2)
      (fun i => half_pos (oq i).2.2.2.2.1)
      (fun i => by have := (oq i).2.2.2.2.2.1; linarith)
      bvf (fun i => by
        rintro _ ⟨⟨x, r⟩, ⟨hx, hr⟩, rfl⟩
        apply (lU i _).2
        refine ⟨hx, ?_⟩
        have := (oq i).2.2.2.2.1
        constructor <;> linarith [hr.1, hr.2])
      coP B H sB hmark avM mIl kd8
  have hOU : O ⊆ U := subset_closure.trans (gRX.trans inter_subset_left)
  have qRg : Qo \ U = P \ U := by
    ext x
    constructor
    · exact fun hx => ⟨hx.1.1, hx.2⟩
    · exact fun hx => ⟨⟨hx.1, fun hn => hx.2 (hOU hn)⟩, hx.2⟩
  have mIn : Qi \ U = R \ U := by
    ext x
    constructor
    · exact fun hx => ⟨hx.1.1, hx.2⟩
    · exact fun hx => ⟨⟨hx.1, fun hn => hx.2 (hOU hn)⟩, hx.2⟩
  let E := (t → ℝ × V3) × ((κ × Bool) → ℝ)
  let FL : X → E := fun x => lift (F x)
  let KL : Set E := lift '' K.space
  let caps : κ × Bool → Set E := fun b => cap b (F '' B b)
  let D : Set E := FL '' Qi ∪ ⋃ b, caps b
  let Z : Set E := lift '' (F '' frontier P)
  have hKL : KL = FL '' Qo := by
    change lift '' K.space = _
    rw [hKs, image_image]
  have iPj : InjOn FL Qo := fun x hx y hy h => hFi hx hy (congrArg Prod.fst h)
  have mKX (b : κ × Bool) : caps b ∩ KL = FL '' B b := by
    simpa only [caps, KL, FL, B, image_image] using aph b
  have qUG (A : Set X) (hAQ : A ⊆ Qo) (hAB : Disjoint A (⋃ b, B b)) :
      Disjoint (FL '' A) (⋃ b, caps b) :=
    aaKC FL B caps iPj hKL qUF mKX hAQ hAB
  have mIo : Disjoint (FL '' frontier R) (⋃ b, caps b) := by
    apply qUG (frontier R) (kd9.trans eB5)
    exact disjoint_left.mpr (fun x hx hb => hx.2 (dH1 hb).2)
  have aaLe : Disjoint (FL '' (R \ U)) (⋃ b, caps b) := by
    apply qUG (R \ U)
    · rw [← mIn]
      exact sdiff_subset.trans eB5
    · exact disjoint_left.mpr (fun _ hx hb => hx.2 (dH1 hb).1)
  have hDZ : Disjoint D Z := by
    apply disjoint_left.mpr
    rintro y (⟨x, hx, rfl⟩ | hy) hz
    · obtain ⟨_, ⟨z, hzP, rfl⟩, hzx⟩ := hz
      have bcz : z = x := iPj (mIm hzP) (eB5 hx) hzx
      exact hzP.2 (bcz.symm ▸ hRP hx.1)
    · exact disjoint_left.mp kea hz hy
  have hDT : D ⊆ KL ∪ ⋃ b, caps b := by
    apply union_subset
    · exact (image_mono eB5).trans (hKL.symm.subset.trans subset_union_left)
    · exact subset_union_right
  have hDW : D ⊆ C.space \ Z := by
    intro y hy
    exact ⟨hCs.symm.subset (hDT hy), fun hz => disjoint_left.mp hDZ hy hz⟩
  let aL : (t → ℝ × V3) →ᴬ[ℝ] E :=
    (ContinuousAffineMap.id ℝ _).prod (ContinuousAffineMap.const ℝ _ 0)
  have haL : fF aL K.space :=
    ⟨K, hK, rfl, K.wY aL⟩
  obtain ⟨HL, _, hHL⟩ := haL.akI
    (fun _ _ _ _ h => congrArg Prod.fst h)
  let aHC : Qo ≃ₜ KL := HQ.trans HL
  have fiY (x : Qo) : (aHC x : E) = FL x := by
    change (HL (HQ x) : E) = _
    rw [hHL, hHQ]
    rfl
  have hFL : ∀ j, k7 (FL ∘ (e j).symm) (e j).target := by
    intro j
    exact (hF j).prod_mk (adV
      (ContinuousAffineMap.const ℝ V3 (0 : (κ × Bool) → ℝ)) (e j).open_target)
  have aaLf : IsClosed KL :=
    ((K.adC hK).image
      (continuous_id.prodMk continuous_const : Continuous (lift : (t → ℝ × V3) → E))).isClosed
  have bnx : IsCompact (⋃ b, caps b) := isCompact_iUnion (fun b => (hball b).isCompact)
  have b4N : IsClosed Z := by
    have cW := hP.of_isClosed_subset isClosed_frontier hP.isClosed.frontier_subset
    exact ((cW.image hFc).image
      (continuous_id.prodMk continuous_const : Continuous (lift : (t → ℝ × V3) → E))).isClosed
  have aaLg : (⋃ b, caps b) ∩ KL ⊆ FL '' (closure O \ O) := by
    rintro y ⟨hy, hyK⟩
    obtain ⟨b, hb⟩ := mem_iUnion.mp hy
    obtain ⟨x, hx, rfl⟩ := (mKX b).subset ⟨hb, hyK⟩
    exact ⟨x, ⟨bLN b hx, (qUF b hx).2⟩, rfl⟩
  have cbC :
      j3 atlas ((Subtype.val : (C.space \ Z : Set E) → E) ⁻¹' D) ∧
      IsCompact ((Subtype.val : (C.space \ Z : Set E) → E) ⁻¹' D) ∧
      frontier ((Subtype.val : (C.space \ Z : Set E) → E) ⁻¹' D) =
        (Subtype.val : (C.space \ Z : Set E) → E) ⁻¹' (FL '' frontier R) := by
    have aaLh : ∀ (T : Set E), T = KL ∪ ⋃ b, caps b →
        ∀ (a : (T \ Z : Set E) → OpenPartialHomeomorph (T \ Z : Set E) V3),
        j3 a Set.univ →
        (∀ i, ∃ (A : Set E) (g : E → V3), fF g A ∧
          ∀ x ∈ (a i).source, (x : E) ∈ A ∧ a i x = g x) →
        j3 a ((Subtype.val : (T \ Z : Set E) → E) ⁻¹' D) ∧
        IsCompact ((Subtype.val : (T \ Z : Set E) → E) ⁻¹' D) ∧
        frontier ((Subtype.val : (T \ Z : Set E) → E) ⁻¹' D) =
          (Subtype.val : (T \ Z : Set E) → E) ⁻¹' (FL '' frontier R) := by
      intro T hT a ha yI
      subst T
      exact he.aaK5 hR hP hRP hO hOR ftw aHC FL fiY
        hFL aaLf bnx aaLg b4N hDZ a ha yI
    apply aaLh C.space hCs atlas bIQ
    intro i
    obtain ⟨A, f, g, hf, _, yI, _, _⟩ := hrep i
    exact ⟨A, f, hf, yI⟩
  have mKY := aaK0 atlas
    cbC.1 cbC.2.1 cbC.2.2
    (fun i => by
      obtain ⟨A,f,_,hf,_,yI,_,_⟩ := hrep i
      exact ⟨A,f,hf,yI⟩)
    caps (fun b => lift '' (F '' B b)) hball
    (fun b => (show caps b ⊆ D from fun _ hx => Or.inr (mem_iUnion.mpr ⟨b,hx⟩)).trans hDW)
    (fun b _ hx => Or.inr (mem_iUnion.mpr ⟨b,hx⟩)) cU8
    (by simpa only [caps,B,FL,image_image] using mIo.symm)
  have aqe (S' : Set (C.space \ Z : Set E)) (s' : oG atlas S') :
      ∃ (G : (C.space \ Z : Set E) ≃ₜ (C.space \ Z : Set E)) (V : Set (C.space \ Z : Set E)),
        IsCompact V ∧ V ⊆ interior ((Subtype.val : (C.space \ Z : Set E) → E) ⁻¹' D) ∧
        EqOn G id Vᶜ ∧
        (∀ i j, (atlas i).symm.trans (G.toOpenPartialHomeomorph.trans (atlas j)) ∈
          jz V3) ∧
        (∀ i j, (atlas i).symm.trans (G.symm.toOpenPartialHomeomorph.trans (atlas j)) ∈
          jz V3) ∧
        Nonempty (oG atlas (G '' S')) ∧
        Disjoint (G '' S') ((Subtype.val : (C.space \ Z : Set E) → E) ⁻¹' ⋃ b,caps b) ∧
        (S' ⊆ interior ((Subtype.val : (C.space \ Z : Set E) → E) ⁻¹' D) →
          ∃ T : Set X, Nonempty (oG e T) ∧ T ⊆ interior Qi ∧
            FL '' T = (Subtype.val : (C.space \ Z : Set E) → E) '' (G '' S') ∧
            ((¬ ∃ A' : Set (C.space \ Z : Set E),
                A' ⊆ (Subtype.val : (C.space \ Z : Set E) → E) ⁻¹' D ∧
                Nonempty (adW atlas A' S')) →
              ¬ ∃ A : Set X, A ⊆ Qi ∧ Nonempty (adW e A T))) := by
    obtain ⟨G,V,hV,hVD,hfix,anu,apS,⟨sG⟩,aSe⟩ := mKY.2.2 S' s'
    refine ⟨G,V,hV,hVD,hfix,anu,apS,⟨sG⟩,aSe,?_⟩
    intro hS'
    have lU : G '' S' ⊆ interior ((Subtype.val : (C.space \ Z : Set E) → E) ⁻¹' D) := by
      rintro _ ⟨x,hx,rfl⟩
      by_contra hn
      have nT : G (G x) = G x := hfix (fun h => hn (hVD h))
      exact hn ((G.injective nT).symm ▸ hS' hx)
    have hret : G '' S' ⊆ (Subtype.val : (C.space \ Z : Set E) → E) ⁻¹' FL '' Qi := by
      intro x hx
      rcases interior_subset (lU hx) with h | h
      · exact h
      · exact False.elim (disjoint_left.mp aSe hx h)
    obtain ⟨T,hT,hTQi,himage⟩ := aaKD K hK HQ F eB5
      hHQ r8 atlas (fun i => by
        obtain ⟨_,_,g,_,hg,_,hgt,hgv⟩ := hrep i
        exact ⟨g,hg,hgt,hgv⟩) sG hret
    refine ⟨T,hT,?_,himage,?_⟩
    · intro x hx
      by_contra hn
      obtain ⟨y,hy,hyx⟩ := himage.subset (mem_image_of_mem FL hx)
      have ag8 : x ∈ frontier Qi := ⟨subset_closure (hTQi hx),hn⟩
      rcases kd8.subset ag8 with hxR | hxB
      · have auv : y ∈ frontier ((Subtype.val : (C.space \ Z : Set E) → E) ⁻¹' D) := by
          rw [cbC.2.2]
          change (y : E) ∈ FL '' frontier R
          exact hyx.symm ▸ mem_image_of_mem FL hxR
        exact auv.2 (lU hy)
      · obtain ⟨b,hb⟩ := mem_iUnion.mp hxB
        have hcap : FL x ∈ caps b := ((mKX b).symm.subset
          (mem_image_of_mem FL hb)).1
        apply disjoint_left.mp aSe hy
        change (y : E) ∈ ⋃ b,caps b
        exact hyx.symm ▸ mem_iUnion.mpr ⟨b,hcap⟩
    · rintro hno ⟨A,hA,⟨b⟩⟩
      apply hno
      exact aaKZ b hA FL hFL (iPj.mono eB5)
        subset_union_left hDW atlas bIQ.cover
        (fun i => by
          obtain ⟨A,f,_,hf,_,yI,_,_⟩ := hrep i
          exact ⟨A,f,hf,yI⟩)
        G apS (hVD.trans interior_subset) hfix himage
  refine ⟨P, hP, hRP, heP, t₀, N, HB, c, δ, H, sB, t, F, K, HQ, C,
    ?_, bvf, coP, hmark, hO, gRX, hQo, ftw, iOf, hQi, mIl, kd8,
    avM, dH1, mIm, kd9, qRg, mIn, hSQ,
    hFc, hF, hFi, hK, hKs, hHQ, r8, hball, aph, cU8,
    kea, ?_, ?_, hC, hCs, ?_, cut, dTS, dXW, bkA, flh,
    atlas, hcenter, bIQ, hrep, ?_⟩
  · intro i
    exact ⟨(oq i).1, (oq i).2.1, (oq i).2.2.1,
      (oq i).2.2.2.1, (oq i).2.2.2.2.1,
      (oq i).2.2.2.2.2.1, lU i⟩
  · simpa only [FL, caps, B, image_image] using mIo
  · simpa only [FL, caps, B, image_image] using aaLe
  · simpa only [D, FL, Qi, O, caps, B, Z, image_image] using hDW
  · have kL := And.intro cbC.1
      (And.intro cbC.2.1 (And.intro cbC.2.2
        (And.intro mKY.1 (And.intro mKY.2.1 aqe))))
    simpa only [D, FL, Qi, O, caps, B, Z, image_image] using kL
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Idx" => Sum Bool (Fin 3)
theorem qNe
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite) :
    e5 (fun _ : Unit => OpenPartialHomeomorph.refl V3) id K.space := by
  refine ⟨continuousOn_id, ?_⟩
  intro x
  refine ⟨(), K, univ, hK, Subset.rfl, isOpen_univ, mem_univ _, ?_, ?_, ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact z.property
  · exact fun _ _ => mem_univ _
  · exact (K.wY (ContinuousAffineMap.id ℝ V3)).afb hK
theorem aap9
    (P : Fin 3 → SimplicialComplex ℝ V3) (hP : ∀ i, (P i).faces.Finite)
    {m : ℕ} (L : Polygon V3 (m + 3)) (hL : L.vH)
    (hLi : Function.Injective L) (hPL : (P 2).space = L.boundary ℝ)
    {W : Set V3} (hW : IsOpen W) (hLW : L.boundary ℝ ⊆ W)
    (aZ6 : ∀ x ∈ W, x ∈ L.boundary ℝ ↔ x ∈ (P 0).space ∧ x ∈ (P 1).space)
    (abp : ∀ x ∈ L.boundary ℝ, ∃ B : Qa V3 V3,
      x ∈ B.source ∧ B ∈ jz V3 ∧
      ∀ (i : Fin 2) y, y ∈ B.source → (y ∈ (P i.castSucc).space ↔ B y i.castSucc = 0)) :
    ∃ (N : SimplicialComplex ℝ V3) (M : Idx → SimplicialComplex ℝ V3)
      (n : ℕ) (p : Fin (n + 3) → V3),
      N.faces.Finite ∧ L.boundary ℝ ⊆ interior N.space ∧ N.space ⊆ W ∧
      (∀ i, M i ≤ N ∧ (M i).faces.Finite ∧
        ∀ f ∈ N.faces, (∀ v ∈ f, v ∈ (M i).vertices) → f ∈ (M i).faces) ∧
      M (.inl false) = N ∧ (M (.inl true)).space = ∅ ∧
      (M (.inr 2)).space = L.boundary ℝ ∧
      (∀ i : Fin 2, (M (.inr i.castSucc)).space = N.space ∩ (P i.castSucc).space) ∧
      Function.Injective p ∧ range p = (M (.inr 2)).vertices ∧
      (∀ s : Finset V3, s ∈ (M (.inr 2)).faces ↔ s.Nonempty ∧
        ∃ j : Fin (n + 3), s ⊆ {p j, p (finRotate (n + 3) j)}) ∧
      ∃ B : (M (.inr 2)).vertices → Qa V3 V3,
        (∀ v, (B v).source ⊆ W ∧ B v ∈ jz V3) ∧
        ∀ v : (M (.inr 2)).vertices,
          (N.jZ v).space ⊆ (B v).source ∧
          (N.jZ v).n9 (B v) ∧
          (∀ y ∈ (B v).source, y ∈ L.boundary ℝ ↔ B v y 0 = 0 ∧ B v y 1 = 0) ∧
          ∀ (i : Fin 2) y, y ∈ (B v).source →
            (y ∈ (P i.castSucc).space ↔ B v y i.castSucc = 0) := by
  classical
  have hcompact : Qe (L.boundary ℝ) := L.bJ6
  have aaqa (x : V3) (_hx : x ∈ W) :
      ∃ Q : Qa V3 V3, x ∈ Q.source ∧
        k7 Q Q.source ∧
        (Q.source ⊆ interior (univ : Set V3) ∨
          ∃ ell : V3 →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
            ∀ y ∈ Q.source, y ∈ (univ : Set V3) ↔ 0 ≤ ell (Q y)) := by
    refine ⟨OpenPartialHomeomorph.refl V3, mem_univ _, ?_, Or.inl (by simp)⟩
    exact (amL _).mp (jz V3).id_mem
  obtain ⟨K, M₀, hK, hLK, hKW, hM₀, d2N, hfr₀, dpj⟩ :=
    qNg hcompact hW hLW aaqa P hP
  have aaqc : (M₀ (.inl false)).space = K.space := by simpa using d2N
  have aaqd : (M₀ (.inl true)).space = ∅ := by simpa using hfr₀
  have qNh : (M₀ (.inr 2)).space = L.boundary ℝ := by
    rw [dpj 2, inter_univ, hPL]
    exact inter_eq_right.mpr (hLK.trans interior_subset)
  have cLF (i : Fin 2) : (M₀ (.inr i.castSucc)).space =
      K.space ∩ (P i.castSucc).space := by simpa using dpj i.castSucc
  choose G hpoint anu kcv using abp
  let C : L.boundary ℝ → Qa V3 V3 :=
    fun x => (G x x.property).restrOpen W hW
  have aaqe (x : L.boundary ℝ) : (x : V3) ∈ (C x).source :=
    ⟨hpoint x x.property, hLW x.property⟩
  have aXy (x : L.boundary ℝ) : C x ∈ jz V3 := by
    apply (amL _).mpr
    exact ((amL _).mp (anu x x.property)).mono
      (C x).open_source (fun _ hy => hy.1)
  have kcw (x : L.boundary ℝ) (y : V3) (hy : y ∈ (C x).source) :
      y ∈ L.boundary ℝ ↔ C x y 0 = 0 ∧ C x y 1 = 0 := by
    rw [aZ6 y hy.2]
    exact and_congr (kcv x x.property 0 y hy.1) (kcv x x.property 1 y hy.1)
  let e := fun _ : Unit => OpenPartialHomeomorph.refl V3
  have he (i j : Unit) : (e i).symm.trans (e j) ∈ jz V3 := by
    simpa only [e, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] using
      (jz V3).id_mem
  let charts : ↥(K.space ∩ id ⁻¹' L.boundary ℝ) → Qa V3 V3 :=
    fun x => C ⟨x, x.property.2⟩
  have lV (x : ↥(K.space ∩ id ⁻¹' L.boundary ℝ)) (i : Unit) :
      (e i).symm.trans (charts x) ∈ jz V3 := by
    simpa only [e, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] using
      aXy ⟨x, x.property.2⟩
  have hmark : (M₀ (.inr 2)).space = K.space ∩ id ⁻¹' L.boundary ℝ := by
    rw [qNh]
    exact (inter_eq_right.mpr (hLK.trans interior_subset)).symm
  obtain ⟨N, M, hN, hNK, hM, ac6⟩ := dO.f5W
    e he (fun x => ⟨(), mem_univ x⟩) K hK (qNe K hK)
      hcompact.isClosed charts lV (fun x => aaqe ⟨x, x.property.2⟩)
      M₀ (fun i => (hM₀ i).2.1) (fun i => zV (hM₀ i).1) (.inr 2) hmark
  have afn : (M (.inr 2)).space = L.boundary ℝ := (hM (.inr 2)).2.1.trans qNh
  have hreg : (M (.inl false)).space = N.space :=
    (hM (.inl false)).2.1.trans (aaqc.trans hNK.aaN.symm)
  have iME : M (.inl false) = N := by
    apply le_antisymm (hM (.inl false)).1
    intro s hs
    apply (hM (.inl false)).2.2 s hs
    intro v hv
    have hvN := N.ala hs hv
    have hvM : v ∈ (M (.inl false)).space := hreg.symm.subset (N.vertices_subset_space hvN)
    obtain ⟨t, ht, hvt⟩ := mem_space_iff.mp hvM
    have hvt' := (N.vertex_mem_convexHull_iff hvN ((hM (.inl false)).1 ht)).mp hvt
    exact (M (.inl false)).down_closed ht
      (Finset.singleton_subset_iff.mpr hvt') (Finset.singleton_nonempty _)
  obtain ⟨circle⟩ := L.blL hL hLi
  have hconn : IsConnected (M (.inr 2)).space := by
    rw [afn]
    exact isConnected_iff_connectedSpace.mpr (circle.connectedSpace_iff.mpr inferInstance)
  obtain ⟨n, Q, hQi, _, hQv, _, hQf, _⟩ :=
    (M (.inr 2)).iMH
      (hN.subset (hM (.inr 2)).1) hconn L hL hLi afn.symm
  choose q aMB aaqf using fun v : (M (.inr 2)).vertices => ac6 v v.property
  let B := fun v : (M (.inr 2)).vertices => charts (q v)
  refine ⟨N, M, n, Q, hN, ?_, hNK.aaN.subset.trans hKW,
    (fun i => ⟨(hM i).1, hN.subset (hM i).1, (hM i).2.2⟩),
    iME, (hM (.inl true)).2.1.trans aaqd, afn, ?_, hQi, hQv, hQf,
    B, ?_, ?_⟩
  · simpa only [hNK.aaN] using hLK
  · intro i
    exact (hM (.inr i.castSucc)).2.1.trans ((cLF i).trans (by rw [hNK.aaN]))
  · intro v
    exact ⟨fun _ hx => hx.2, aXy ⟨q v, (q v).property.2⟩⟩
  · intro v
    refine ⟨aMB v, aaqf v, kcw ⟨q v, (q v).property.2⟩, ?_⟩
    intro i y hy
    exact kcv (q v) (q v).property.2 i y hy.1
end PoincareMT.aY
end
section
open Set Metric Geometry aoI
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Sphere" => sphere (0 : V3) 1
local notation "B" => frontier (aqr 1)
local notation "I" => Icc (0 : ℝ) 1
theorem aaYI
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {U : Set X}
    (H : U ≃ₜ (B ×ˢ I : Set (P3 × ℝ))) (σ : P3 × ℝ → X)
    (hσ : e5 e σ (B ×ˢ I))
    (aBp : ∀ z : (B ×ˢ I : Set (P3 × ℝ)), σ z = (H.symm z : X)) :
    closure (interior U) = U := by
  obtain ⟨hU,hi,_⟩ := iNe H σ hσ aBp
  have hc : closure (B ×ˢ Ioo (0 : ℝ) 1) = B ×ˢ I := by
    rw [closure_prod_eq,isClosed_frontier.closure_eq,closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  have hmap : MapsTo σ (B ×ˢ Ioo (0 : ℝ) 1) (interior U) := by
    intro z hz
    exact (hi ⟨z,hz.1,le_of_lt hz.2.1,le_of_lt hz.2.2⟩).mpr hz.2
  have hclosure := hmap.closure_of_continuousOn (hc.symm ▸ hσ.continuousOn)
  apply Subset.antisymm (closure_minimal interior_subset hU.isClosed)
  intro x hx
  have hz : (H ⟨x,hx⟩ : P3 × ℝ) ∈ closure (B ×ˢ Ioo (0 : ℝ) 1) :=
    hc.symm.subset (H ⟨x,hx⟩).property
  have hval := (aBp (H ⟨x,hx⟩)).trans
    (congrArg Subtype.val (H.symm_apply_apply ⟨x,hx⟩))
  simpa only [hval] using hclosure hz
theorem kcX
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {U : Set X}
    (H : U ≃ₜ (B ×ˢ I : Set (P3 × ℝ))) (σ : P3 × ℝ → X)
    (hσ : e5 e σ (B ×ˢ I))
    (aBp : ∀ z : (B ×ˢ I : Set (P3 × ℝ)), σ z = (H.symm z : X))
    {t : ℝ} (ht : t ∈ I) :
    Nonempty (oG e (σ '' (B ×ˢ {t}))) := by
  have hpair : c8 P3 (aqr 1) B := by
    rw [fsS (Or.inl rfl)]
    exact eBN (Or.inl rfl)
  have mNX := hpair.prod_singleton t
  obtain ⟨C,hC,hCb⟩ := mNX.aXz
    (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]) : P3 ≃L[ℝ] V3)
  have fQ6 (x : (aqr 1 ×ˢ {t} : Set (P3 × ℝ))) :
      (x : P3 × ℝ) ∈ B ×ˢ {t} ↔ (C x : V3) ∈ Sphere := by
    simpa only [frontier_closedBall _ one_ne_zero] using hCb x
  obtain ⟨KS,hKS,mNQ⟩ := a2d (ι := Fin 3)
  let Q := C.aqz mNX.1 sphere_subset_closedBall fQ6
  have hQ : Q.f8 := hC.eBy
    mNX.1 sphere_subset_closedBall fQ6 KS hKS mNQ
  have mNR := hQ
  obtain ⟨_,⟨K,hK,hKs,_⟩,_⟩ := mNR
  change K.space = B ×ˢ {t} at hKs
  have hsub : B ×ˢ {t} ⊆ B ×ˢ I := prod_mono subset_rfl (singleton_subset_iff.mpr ht)
  have hg : e5 e σ K.space :=
    hσ.restrict_finite K hK (hKs.subset.trans hsub)
  have hgi : InjOn σ K.space := by
    intro z hz w hw hzw
    have hz' := hsub (hKs.subset hz)
    have hw' := hsub (hKs.subset hw)
    have hh : H.symm ⟨z,hz'⟩ = H.symm ⟨w,hw'⟩ :=
      Subtype.ext ((aBp ⟨z,hz'⟩).symm.trans (hzw.trans (aBp ⟨w,hw'⟩)))
    exact congrArg Subtype.val (H.symm.injective hh)
  exact eBz K hg hgi hKs.symm.subset Q hQ
theorem aal3
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {U S : Set X}
    (H : U ≃ₜ (B ×ˢ I : Set (P3 × ℝ))) (σ : P3 × ℝ → X)
    (hσ : e5 e σ (B ×ˢ I))
    (aBp : ∀ z : (B ×ˢ I : Set (P3 × ℝ)), σ z = (H.symm z : X))
    {t : ℝ} (ht : t ∈ I) (hSU : S ⊆ U)
    (hmark : ∀ x : U, (x : X) ∈ S ↔ (H x : P3 × ℝ).2 = t) :
    Nonempty (oG e S) := by
  have hS : S = σ '' (B ×ˢ {t}) := by
    apply Subset.antisymm
    · intro x hx
      let y : U := ⟨x,hSU hx⟩
      exact ⟨H y,⟨(H y).property.1,(hmark y).mp hx⟩,
        (aBp _).trans (congrArg Subtype.val (H.symm_apply_apply y))⟩
    · rintro _ ⟨z,hz,rfl⟩
      have hzt : z.2 = t := hz.2
      have hz' : z ∈ B ×ˢ I := ⟨hz.1,hzt.symm ▸ ht⟩
      have hh : (H (H.symm ⟨z,hz'⟩) : P3 × ℝ).2 = t := by
        rw [H.apply_symm_apply]
        exact hzt
      simpa only [aBp ⟨z,hz'⟩] using (hmark (H.symm ⟨z,hz'⟩)).mpr hh
  rw [hS]
  exact kcX H σ hσ aBp ht
theorem mDh
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {U : Set X}
    (H : U ≃ₜ (B ×ˢ I : Set (P3 × ℝ))) (σ : P3 × ℝ → X)
    (hσ : e5 e σ (B ×ˢ I))
    (aBp : ∀ z : (B ×ˢ I : Set (P3 × ℝ)), σ z = (H.symm z : X))
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source) :
    j3 e U := by
  obtain ⟨hU,_,cW⟩ := iNe H σ hσ aBp
  have hreg := aaYI H σ hσ aBp
  obtain ⟨s₀⟩ := kcX H σ hσ aBp (show (0 : ℝ) ∈ I by norm_num)
  obtain ⟨s₁⟩ := kcX H σ hσ aBp (show (1 : ℝ) ∈ I by norm_num)
  have arA : frontier U = (σ '' (B ×ˢ {(0 : ℝ)})) ∪ (σ '' (B ×ˢ {(1 : ℝ)})) := by
    rw [cW,show ({0,1} : Set ℝ) = {0} ∪ {1} by ext; simp [or_comm],prod_union,image_union]
  have hdis : Disjoint (σ '' (B ×ˢ {(0 : ℝ)})) (σ '' (B ×ˢ {(1 : ℝ)})) := by
    apply disjoint_left.mpr
    rintro x ⟨z,hz,hzx⟩ ⟨w,hw,hwx⟩
    have hz' : z ∈ B ×ˢ I := ⟨hz.1,by rw [show z.2 = 0 from hz.2]; norm_num⟩
    have hw' : w ∈ B ×ˢ I := ⟨hw.1,by rw [show w.2 = 1 from hw.2]; norm_num⟩
    have hh : H.symm ⟨z,hz'⟩ = H.symm ⟨w,hw'⟩ := Subtype.ext
      ((aBp ⟨z,hz'⟩).symm.trans (hzx.trans (hwx.symm.trans (aBp ⟨w,hw'⟩))))
    have hh' := congrArg (fun z : (B ×ˢ I : Set (P3 × ℝ)) => (z : P3 × ℝ).2)
      (H.symm.injective hh)
    have hz0 : z.2 = 0 := hz.2
    have hw1 : w.2 = 1 := hw.2
    dsimp at hh'
    linarith
  refine ⟨hcover,lV,hU.isClosed,?_⟩
  intro x hx
  rcases arA.subset hx with hx | hx
  · exact s₀.eBt hU.isClosed hreg s₁.isCompact.isClosed
      lV hcover (arA.trans (union_comm _ _)) hx
      (fun h => disjoint_left.mp hdis hx h)
  · exact s₁.eBt hU.isClosed hreg s₀.isCompact.isClosed
      lV hcover arA hx (fun h => disjoint_left.mp hdis h hx)
end PoincareMT.aY
end
section
open Set Geometry Geometry.aSp
namespace Set
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
theorem aaYk
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {κ : Bool → Type*} [∀ b, Finite (κ b)]
    (R : Bool → Set E) (a r : ∀ b, κ b → Set V4)
    (ha : ∀ b j, c8 V3 (a b j) (r b j))
    (haS : ∀ b j, a b j ⊆ sphere)
    (hopen : ∀ b j, IsOpen ((Subtype.val : sphere → V4) ⁻¹' (a b j \ r b j)))
    (hdis : ∀ b, Pairwise fun j k => Disjoint (a b j) (a b k)) (i : ∀ b, κ b)
    (C : ∀ b, R b ≃ₜ (sphere \ ⋃ j, a b j \ r b j : Set V4))
    (hC : ∀ b, (C b).f8)
    {d q : Set E} (hd : c8 (ℝ × ℝ) d q)
    (kS : R false ∩ R true = d)
    (bza : ∀ b (x : R b), (x : E) ∈ d → (C b x : V4) ∈ r b (i b))
    (hout : ∀ b, ∃ x : R b, (C b x : V4) ∈ r b (i b) ∧ (x : E) ∉ d) :
    let s : Bool → Set E := fun b => (Subtype.val : R b → E) ''
      ((fun x : R b => (C b x : V4)) ⁻¹' r b (i b))
    let outer := (s false \ (d \ q)) ∪ (s true \ (d \ q))
    let J := (b : Bool) × {j : κ b // j ≠ i b}
    let m : J → Set E := fun j => (Subtype.val : R j.1 → E) ''
      ((fun x : R j.1 => (C j.1 x : V4)) ⁻¹' r j.1 j.2)
    ∃ A t : Option J → Set V4,
      (∀ j, c8 V3 (A j) (t j) ∧ A j ⊆ sphere ∧
        IsOpen ((Subtype.val : sphere → V4) ⁻¹' (A j \ t j))) ∧
      Pairwise (fun j k => Disjoint (A j) (A k)) ∧
      ∃ H : (R false ∪ R true : Set E) ≃ₜ (sphere \ ⋃ j, A j \ t j : Set V4),
        H.f8 ∧
        (∀ x : (R false ∪ R true : Set E), (x : E) ∈ outer ↔ (H x : V4) ∈ t none) ∧
        ∀ j (x : (R false ∪ R true : Set E)), (x : E) ∈ m j ↔ (H x : V4) ∈ t (some j) := by
  dsimp only
  let J := (b : Bool) × {j : κ b // j ≠ i b}
  obtain ⟨c,t,hct,hcin,cJf,f4x,L,F,hL,hLs,hF,hmark,_,o9,_⟩ :=
    aaZl R a r ha haS hopen hdis i C hC
      hd kS bza hout
  let A : Option J → Set V4 := Option.elim' upper c
  let T : Option J → Set V4 := Option.elim' aAh t
  have hA (j : Option J) : c8 V3 (A j) (T j) ∧ A j ⊆ sphere ∧
      IsOpen ((Subtype.val : sphere → V4) ⁻¹' (A j \ T j)) := by
    cases j with
    | none =>
      refine ⟨gQR,inter_subset_left,?_⟩
      have heq : (Subtype.val : sphere → V4) ⁻¹' (upper \ aAh) =
          ((Subtype.val : sphere → V4) ⁻¹' lower)ᶜ := by
        ext x
        have hx := e0c.symm.subset x.property
        have hs := Set.ext_iff.mp gQQ (x : V4)
        simp only [mem_union] at hx
        simp only [mem_inter_iff] at hs
        simp only [mem_preimage,mem_sdiff,mem_compl_iff]
        tauto
      change IsOpen ((Subtype.val : sphere → V4) ⁻¹' (upper \ aAh))
      rw [heq]
      exact (dXA.isCompact.isClosed.preimage continuous_subtype_val).isOpen_compl
    | some j =>
      refine ⟨hct j,(hcin j).trans (sdiff_subset.trans inter_subset_left),?_⟩
      have h := gQR.qZL dXA
        (by rw [inter_comm,gQQ]) (hct j) (hcin j)
      exact h.preimage (Homeomorph.setCongr
        ((union_comm upper lower).trans e0c).symm).continuous
  have aaZm : Pairwise fun j k => Disjoint (A j) (A k) := by
    intro j k hjk
    cases j with
    | none =>
      cases k with
      | none => exact False.elim (hjk rfl)
      | some k => exact cJf k
    | some j =>
      cases k with
      | none => exact (cJf j).symm
      | some k => exact f4x (fun h => hjk (congrArg some h))
  have heq : (upper \ aAh) ∪ ⋃ j, c j \ t j = ⋃ j, A j \ T j := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact mem_iUnion.mpr ⟨none,hx⟩
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨some j,hj⟩
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      cases j with
      | none => exact Or.inl hj
      | some j => exact Or.inr (mem_iUnion.mpr ⟨j,hj⟩)
  let H := F.trans (Homeomorph.setCongr (congrArg (fun Z => sphere \ Z) heq))
  exact ⟨A,T,hA,aaZm,H,hF.setCongr rfl (congrArg (fun Z => sphere \ Z) heq),o9,hmark⟩
end Set
end
section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory HomologicalComplex
universe u
namespace PoincareMT.aY.a2b
open a3x
variable {V I X Q : Type u} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  [Qb X] [Qb Q]
noncomputable def aaBk (ends : I → Bool → V)
    (j : C(Q, X)) (s : C(carrier ends, X)) :
    (homology Q 1 × LinearMap.ker (ccY (K := ZMod 2) ends)) →ₗ[ZMod 2]
      homology X 1 :=
  (a9A j 1).hom.coprod (kd7 ends s)
theorem aaBl (ends : I → Bool → V)
    (j : C(Q, X)) (q : C(X, carrier ends)) (s : C(carrier ends, X))
    (H : (q.comp s).Homotopic (ContinuousMap.id (carrier ends)))
    (hj : Function.Injective (a9A j 1))
    (hzero : a9A j 1 ≫ a9A q 1 = 0) :
    Function.Injective (aaBk ends j s) := by
  have hf (x : homology Q 1) : a9A q 1 (a9A j 1 x) = 0 :=
    congrArg (fun f => f x) hzero
  have hg (z : LinearMap.ker (ccY (K := ZMod 2) ends)) :
      a9A q 1 (kd7 ends s z) = kd6 ends z := by
    have he := mHW coefficient q s H 1
    exact congrArg (fun f => f (kd6 ends z)) he
  intro x y hxy
  have h : a9A j 1 x.1 + kd7 ends s x.2 =
      a9A j 1 y.1 + kd7 ends s y.2 := hxy
  have hh := congrArg (a9A q 1) h
  simp only [map_add, hf, hg, zero_add] at hh
  have hz := aaA1 ends hh
  apply Prod.ext _ hz
  rw [hz] at h
  exact hj (add_right_cancel h)
theorem aaAo (ends : I → Bool → V)
    (j : C(Q, X)) (q : C(X, carrier ends)) (s : C(carrier ends, X))
    (H : (q.comp s).Homotopic (ContinuousMap.id (carrier ends)))
    (hj : Function.Injective (a9A j 1))
    (hzero : a9A j 1 ≫ a9A q 1 = 0)
    [Module.Finite (ZMod 2) (homology X 1)] :
    Module.finrank (ZMod 2) (homology Q 1) +
      Module.finrank (ZMod 2) (LinearMap.ker (ccY (K := ZMod 2) ends)) ≤
        Module.finrank (ZMod 2) (homology X 1) := by
  let : Module.Finite (ZMod 2) (homology Q 1) := Module.Finite.of_injective
    (a9A j 1).hom hj
  have h := LinearMap.finrank_le_finrank_of_injective
    (aaBl ends j q s H hj hzero)
  simpa only [Module.finrank_prod] using h
end PoincareMT.aY.a2b
end
section
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Limits
open scoped Topology
universe u v
namespace PoincareMT.aY.a2b
theorem qQW
    {K : Type v} [Ring K] (A : ModuleCat.{u} K)
    {X Y : Type u} [Qb X] [Qb Y]
    (s : C(X,Y)) (r : C(Y,X)) (H : (r.comp s).Homotopic (ContinuousMap.id X))
    (n : ℕ)
    (i : A ⟶ (TopCat.toSSet.obj (TopCat.of X)).homology A n)
    (p : (TopCat.toSSet.obj (TopCat.of X)).homology A n ⟶ A)
    (hip : i ≫ p = 𝟙 A) :
    ∃ (j : A ⟶ (TopCat.toSSet.obj (TopCat.of Y)).homology A n)
      (q : (TopCat.toSSet.obj (TopCat.of Y)).homology A n ⟶ A), j ≫ q = 𝟙 A := by
  refine ⟨i ≫ eB4 A s n,eB4 A r n ≫ p,?_⟩
  have hh := mHW A r s H n
  simp only [Category.assoc,← Category.assoc (eB4 A s n),hh,Category.id_comp,hip]
theorem aazR
    {K : Type v} [Ring K] (A : ModuleCat.{u} K)
    {X Y : Type u} [Qb X] [Qb Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ)
    (i : A ⟶ (TopCat.toSSet.obj (TopCat.of X)).homology A n)
    (p : (TopCat.toSSet.obj (TopCat.of X)).homology A n ⟶ A)
    (hip : i ≫ p = 𝟙 A) :
    ∃ (j : A ⟶ (TopCat.toSSet.obj (TopCat.of Y)).homology A n)
      (q : (TopCat.toSSet.obj (TopCat.of Y)).homology A n ⟶ A), j ≫ q = 𝟙 A :=
  qQW A e.toFun e.invFun e.left_inv n i p hip
end PoincareMT.aY.a2b
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aal7
    {X ι κ : Type*} [MetricSpace X] [Finite κ]
    {e : ι → Qa X V3} {R U : Set X}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hR : Qe R) (he : j3 e R)
    (hSR : ∀ i, S i ⊆ interior R) (hU : IsOpen U) (hSU : ∀ i, S i ⊆ U) :
    ∃ d : aA6 e R κ, d.spheres = S ∧
      (∀ i, Qe (closure (d.collar i)) ∧ IsConnected (closure (d.collar i)) ∧
        closure (d.collar i) ⊆ U) ∧
      (∀ i, Nonempty (eBo e R (S i) (d.collar i)
        (fun b => d.ports (i,b)))) ∧
      ∀ (b : κ × Bool) (A : Set X), adW e A (d.ports b) →
        A ⊆ d.carrier → ∃ A', Nonempty (adW e A' (S b.1)) ∧
          A ⊆ interior A' ∧ A' ⊆ A ∪ closure (d.collar b.1) ∧ A' ⊆ R := by
  classical
  obtain ⟨t, N, HB, c, ε, Q, B, H, sB, aqP, iL6, a2K, anh, avM,
    _, aoW, _, akn, _, hQf, _⟩ :=
    qLD S sS hdis hR he hSR hU hSU
  have hεle (i : κ) : ε i ≤ 1 := by linarith [(aqP i).2.2.2.2.2.1]
  obtain ⟨d, hdS, hdO, hdB, _⟩ := qLL
    (fun i => t i → ℝ × V3) S sS hdis hSR hR N (fun i => (aqP i).1) HB c
    (fun i => (aqP i).2.1) (fun i => (aqP i).2.2.1)
    (fun i => (aqP i).2.2.2.1) ε (fun i => (aqP i).2.2.2.2.1) hεle
    (fun i => (aqP i).2.2.2.2.2.2.1)
    (fun i => (aqP i).2.2.2.2.2.2.2.2.2.trans inter_subset_right)
    iL6 B H sB anh avM (aoW ▸ akn) (aoW ▸ hQf)
  have hclosure (i : κ) : closure (d.collar i) =
      c i '' ((N i).space ×ˢ Icc (-ε i) (ε i)) := by
    rw [hdO]
    exact (aqP i).2.2.2.2.2.2.2.2.1
  refine ⟨d, hdS, ?_, ?_, ?_⟩
  · intro i
    rw [hclosure]
    have cb2 : IsConnected (N i).space := isConnected_iff_connectedSpace.mpr
      ((HB i).connectedSpace_iff.mpr (isConnected_iff_connectedSpace.mp (sS i).isConnected))
    have hprod := cb2.prod (isConnected_Icc (show -ε i ≤ ε i by
      linarith [(aqP i).2.2.2.2.1]))
    refine ⟨(aqP i).2.2.2.2.2.2.2.1, hprod.image (c i) ?_,
      (aqP i).2.2.2.2.2.2.2.2.2.trans inter_subset_left⟩
    apply (aqP i).2.1.continuousOn.mono
    rintro ⟨x, r⟩ ⟨hx, hr⟩
    exact ⟨hx, by constructor <;> linarith [hr.1, hr.2, hεle i]⟩
  · intro i
    rw [hdO, hdB]
    exact ⟨{
      parameters := t i
      complex := N i
      finite := (aqP i).1
      parametrization := HB i
      map := c i
      width := ε i
      anr := (aqP i).2.2.2.2.1
      dXv := (aqP i).2.2.2.2.2.1
      pl := (aqP i).2.1
      embedding := (aqP i).2.2.1
      center := (aqP i).2.2.2.1
      mDj := rfl
      mDk := (aqP i).2.2.2.2.2.2.2.2.1
      isOpen := (aqP i).2.2.2.2.2.2.1
      closedInterior := (aqP i).2.2.2.2.2.2.2.2.2.trans inter_subset_right
      iL7 := fun b => a2K (i,b)
      qLM := fun b => H (i,b)
      aal8 := fun b => anh (i,b) }⟩
  · intro b A ball hA
    have hball : adW e A
        (c b.1 '' ((N b.1).space ×ˢ {if b.2 then ε b.1 else -ε b.1})) := by
      rw [hdB, a2K] at ball
      exact ball
    have hA' : A ⊆ R \ c b.1 '' ((N b.1).space ×ˢ Ioo (-ε b.1) (ε b.1)) := by
      intro x hx
      have h := hA hx
      change x ∈ R \ ⋃ i, d.collar i at h
      rw [hdO] at h
      exact ⟨h.1, fun xQ => h.2 (mem_iUnion.mpr ⟨b.1, xQ⟩)⟩
    obtain ⟨hnew, hAint, df0⟩ := hball.qLN
      he.cover he.compatible (N b.1) (aqP b.1).1 (HB b.1) (c b.1)
      (aqP b.1).2.1 (aqP b.1).2.2.1 (aqP b.1).2.2.2.1
      (aqP b.1).2.2.2.2.1 (hεle b.1) b.2 hA'
      ((aqP b.1).2.2.2.2.2.2.2.2.2.trans (inter_subset_right.trans interior_subset))
    refine ⟨_, hnew, hAint, ?_, df0⟩
    apply union_subset_union_right
    rw [hclosure]
    apply image_mono (prod_mono Subset.rfl ?_)
    intro r hr
    have hpos := (aqP b.1).2.2.2.2.1
    cases hb : b.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, mem_Icc] at hr ⊢ <;>
      constructor <;> linarith [hr.1, hr.2]
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
private theorem aaqV
    {X Y ν : Type*} [Qb X] [Qb Y] [Finite ν]
    (S : ν → Set X) (f : ∀ i,C(S i,Y)) (hclosed : ∀ i,IsClosed (S i))
    (hcover : ⋃ i,S i = univ)
    (hagree : ∀ i j (x : X) (hi : x ∈ S i) (hj : x ∈ S j),
      f i ⟨x,hi⟩ = f j ⟨x,hj⟩) :
    ∃ F : C(X,Y),∀ i (x : S i),F x = f i x := by
  let F := Set.liftCover S (fun i => f i) hagree hcover
  have hc : Continuous F := by
    apply (locallyFinite_of_finite S).continuous hcover hclosed
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    convert (f i).continuous using 1
    funext x
    exact Set.liftCover_coe (hS := hcover) x
  exact ⟨⟨F,hc⟩,fun i x => Set.liftCover_coe (hf := hagree) (hS := hcover) x⟩
private theorem aaqW
    {X E : Type*} [Qb X] [Qb E]
    {p : E → X} (hp : IsCoveringMap p) {Q S C : Set X}
    (hball : aPk V3 Q S) (hS : IsConnected S) (hSC : S ⊆ C)
    (f : C(C,E)) (hf : ∀ x : C,p (f x) = x) :
    ∃ g : C(Q,E),(∀ x : Q,p (g x) = x) ∧
      ∀ x : S,g ⟨x,hball.1 x.property⟩ = f ⟨x,hSC x.property⟩ := by
  classical
  obtain ⟨H,_⟩ := hball.2
  have : ContractibleSpace (closedBall (0 : V3) 1) :=
    (convex_closedBall (0 : V3) 1).contractibleSpace ⟨0,mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace Q := H.contractibleSpace_iff.mpr inferInstance
  have : LocallyPathConnectedSpace (closedBall (0 : V3) 1) :=
    (convex_closedBall (0 : V3) 1).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace Q := H.isOpenEmbedding.locallyPathConnectedSpace
  obtain ⟨x,hx⟩ := hS.nonempty
  obtain ⟨g,⟨hg0,hg⟩,_⟩ := hp.existsUnique_continuousMap_lifts
    (⟨Subtype.val,continuous_subtype_val⟩ : C(Q,X)) ⟨x,hball.1 hx⟩
    (f ⟨x,hSC hx⟩) (hf ⟨x,hSC hx⟩)
  have : ConnectedSpace S := isConnected_iff_connectedSpace.mp hS
  have heq : (fun z : S => g ⟨z,hball.1 z.property⟩) =
      (fun z : S => f ⟨z,hSC z.property⟩) := by
    apply hp.eq_of_comp_eq (by fun_prop) (by fun_prop) (a := ⟨x,hx⟩)
    · exact hg0
    · funext z
      exact (congrFun hg ⟨z,hball.1 z.property⟩).trans (hf ⟨z,hSC z.property⟩).symm
  exact ⟨g,fun z => congrFun hg z,fun z => congrFun heq z⟩
namespace aA6
variable {ι κ α ν : Type*} [Fintype ι] [Fintype κ]
  (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L]
  {e : α → Qa (lY ι κ L) V3}
  {R : Set (lY ι κ L)} (c : aA6 e R ν)
omit [Fintype ι] [Fintype κ] in
theorem aaqX (i : ν) :
    ∃ f : C(closure (c.collar i),(ι → ℝ) × (κ → ℝ)),
      ∀ x,((f x).1,(QuotientAddGroup.mk (f x).2 :
        (κ → ℝ) ⧸ L.toAddSubgroup)) = (x : lY ι κ L) := by
  let p : ((ι → ℝ) × (κ → ℝ)) → lY ι κ L :=
    fun z => (z.1,QuotientAddGroup.mk z.2)
  have hp : IsCoveringMap p :=
    (L.toAddSubgroup.isAddQuotientCoveringMap_of_comm
      DiscreteTopology.isDiscrete).isCoveringMap.id_prod
  obtain ⟨l,_,hl⟩ := (c.bDP (i,false)).iMS ι κ L
  let g : C(c.spheres i,(ι → ℝ) × (κ → ℝ)) :=
    ⟨fun z => l ((c.bDP (i,false)).parametrization.symm (c.dHF (i,false) z)),
      by fun_prop⟩
  let H : C(unitInterval × c.spheres i,lY ι κ L) :=
    ⟨fun z => (c.product i (z.2,z.1) : lY ι κ L),by fun_prop⟩
  have hzero (z : c.spheres i) : H (0,z) = p (g z) := by
    change (c.product i (z,0) : lY ι κ L) = _
    rw [(c.endpoints i z).1]
    change _ = p (l ((c.bDP (i,false)).parametrization.symm (c.dHF (i,false) z)))
    dsimp only [p]
    rw [hl]
    exact (congrArg Subtype.val ((c.bDP (i,false)).parametrization.apply_symm_apply _)).symm
  let F := hp.liftHomotopy H g hzero
  let f : C(closure (c.collar i),(ι → ℝ) × (κ → ℝ)) :=
    ⟨fun x => F ((c.product i).symm x).swap,by fun_prop⟩
  refine ⟨f,fun x => ?_⟩
  have h := congrFun (hp.liftHomotopy_lifts H g hzero) ((c.product i).symm x).swap
  change p (f x) = _
  exact h.trans (congrArg Subtype.val ((c.product i).apply_symm_apply x))
theorem aaqY (i : ν)
    (hdim : Fintype.card ι + Fintype.card κ = 3)
    (Q : Bool → Set (lY ι κ L))
    (hball : ∀ b,aPk V3 (Q b) (c.ports (i,b)))
    (hdis : Disjoint (Q false) (Q true))
    (adq : ∀ b,closure (c.collar i) ∩ Q b = c.ports (i,b)) :
    closure (c.collar i) ∪ Q false ∪ Q true ≠ univ := by
  classical
  let E := (ι → ℝ) × (κ → ℝ)
  let X := lY ι κ L
  let p : E → X := fun z => (z.1,QuotientAddGroup.mk z.2)
  have hp : IsCoveringMap p :=
    (L.toAddSubgroup.isAddQuotientCoveringMap_of_comm
      DiscreteTopology.isDiscrete).isCoveringMap.id_prod
  obtain ⟨f,hf⟩ := c.aaqX L i
  have hQ (b : Bool) : Qe (Q b) := by
    obtain ⟨_,H,_⟩ := hball b
    exact isCompact_iff_compactSpace.mpr H.symm.compactSpace
  choose g hg hagree using (fun b =>
    aaqW hp (hball b) (c.bDP (i,b)).isConnected
      (c.ciG (i,b)) f hf)
  let P : Option Bool → Set X := fun j => match j with
    | none => closure (c.collar i)
    | some b => Q b
  let F : ∀ j,C(P j,E) := fun j => match j with
    | none => f
    | some b => g b
  intro hcover
  have a38 : ⋃ j,P j = univ := by
    ext x
    simp only [mem_iUnion,mem_univ,iff_true]
    have hx : x ∈ closure (c.collar i) ∪ Q false ∪ Q true := hcover.symm ▸ mem_univ x
    rcases hx with (hx | hx) | hx
    · exact ⟨none,hx⟩
    · exact ⟨some false,hx⟩
    · exact ⟨some true,hx⟩
  have a98 (j : Option Bool) : IsClosed (P j) := by
    cases j with
    | none => exact isClosed_closure
    | some b => exact (hQ b).isClosed
  have epU : ∀ j k (x : X) (hj : x ∈ P j) (hk : x ∈ P k),
      F j ⟨x,hj⟩ = F k ⟨x,hk⟩ := by
    intro j k x hj hk
    cases j with
    | none =>
      cases k with
      | none => rfl
      | some b =>
        exact (hagree b ⟨x,(adq b) ▸ And.intro hj hk⟩).symm
    | some b =>
      cases k with
      | none => exact hagree b ⟨x,(adq b) ▸ And.intro hk hj⟩
      | some d =>
        by_cases hbd : b = d
        · subst d; rfl
        · have aKY : Disjoint (Q b) (Q d) := by
            cases b <;> cases d
            · exact (hbd rfl).elim
            · exact hdis
            · exact hdis.symm
            · exact (hbd rfl).elim
          exact (disjoint_left.mp aKY hj hk).elim
  obtain ⟨s,hs⟩ := aaqV P F a98 a38 epU
  have adi (x : X) : p (s x) = x := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp (a38.symm ▸ mem_univ x)
    rw [hs j ⟨x,hj⟩]
    cases j with
    | none => exact hf ⟨x,hj⟩
    | some b => exact hg b ⟨x,hj⟩
  have bMK := hp.mEt s adi (p 0)
  have hsurj : Function.Surjective s := fun y =>
    ⟨p y,bMK (adi (p y))⟩
  have hC : Qe (closure (c.collar i)) := by
    have : CompactSpace (c.spheres i) := isCompact_iff_compactSpace.mp (c.dHG i).isCompact
    exact isCompact_iff_compactSpace.mpr (c.product i).compactSpace
  have hX : Qe (univ : Set X) := hcover ▸ (hC.union (hQ false)).union (hQ true)
  have hE : Qe (univ : Set E) := by
    simpa only [image_univ,hsurj.range_eq] using hX.image s.continuous
  have ciK : Module.finrank ℝ E = 3 := by
    simpa only [E,Module.finrank_prod,Module.finrank_pi,Module.finrank_self,
      Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] using hdim
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [ciK]; norm_num)
  exact NormedSpace.unbounded_univ ℝ E hE.isBounded
end aA6
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
theorem oG.aaB7
    {X E ι : Type*} [MetricSpace X]
    [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R T S : Set X}
    (s : oG e T) (hR : Qe R) (he : j3 e R)
    (hTR : T ⊆ interior R) {d r : Set E}
    (hd : c8 P2 d r) (p : E → X)
    (hp : e5 e p d) (hpi : InjOn p d)
    (hpT : p '' d ⊆ T) (kS : p '' d ∩ S = p '' r)
    (pole : X) (egA : pole ∈ T) (bdt : pole ∉ p '' d) :
    ∃ (Q : Qa X V3) (n : ℕ) (L : Polygon V3 (n + 3)),
      p '' d ⊆ Q.source ∧ Q.source ⊆ interior R ∧
      (∀ i, (e i).symm.trans Q ∈ jz V3) ∧
      (∀ x ∈ Q.source, x ∈ T ↔ Q x 2 = 0) ∧
      fF (Q ∘ p) d ∧ InjOn (Q ∘ p) d ∧
      Function.Injective L ∧ L.vH ∧
      c8 P2 ((Q ∘ p) '' d) (L.boundary ℝ) ∧
      L.boundary ℝ = (Q ∘ p) '' r ∧
      (Q ∘ p) '' d ⊆ Q.target ∩ {x | x 2 = 0} ∧
      ((Q ∘ p) '' d) ∩ Q '' (S ∩ Q.source) = L.boundary ℝ ∧
      Q.symm '' ((Q ∘ p) '' d) = p '' d ∧
      Q.symm '' L.boundary ℝ = p '' r ∧ Q.target = ball (0 : V3) 1 := by
  obtain ⟨Q, hpQ, hQR, hQ, hQT, cJm⟩ := s.qRK hR he hTR
    (hd.isCompact.image_of_continuousOn hp.continuousOn) hpT pole egA bdt
  obtain ⟨K, _, hK, hKd, _, _⟩ := hd.aN8
  have hQp : fF (Q ∘ p) d := by
    rw [← hKd]
    exact (hKd.symm ▸ hp).c4F K hK Q hQ
      (fun x hx => hpQ ⟨x, hKd.subset hx, rfl⟩)
  have qRL : InjOn (Q ∘ p) d := by
    intro x hx y hy hxy
    exact hpi hx hy (Q.injOn (hpQ ⟨x, hx, rfl⟩) (hpQ ⟨y, hy, rfl⟩) hxy)
  have hD := hd.image hQp qRL
  obtain ⟨n, L, hLi, hL, hLr⟩ := hD.bIv
  have wL (A : Set E) (hAd : A ⊆ d) : Q.symm '' ((Q ∘ p) '' A) = p '' A := by
    rw [image_image]
    exact (image_congr (fun x hx => Q.left_inv (hpQ ⟨x, hAd hx, rfl⟩)))
  refine ⟨Q, n, L, hpQ, hQR, hQ, hQT, hQp, qRL, hLi, hL,
    hLr.symm ▸ hD, hLr, ?_, ?_, wL d subset_rfl, ?_, cJm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨Q.map_source (hpQ ⟨x, hx, rfl⟩),
      (hQT (p x) (hpQ ⟨x, hx, rfl⟩)).mp (hpT ⟨x, hx, rfl⟩)⟩
  · rw [hLr]
    apply Subset.antisymm
    · rintro _ ⟨⟨x, hx, rfl⟩, y, ⟨hyS, hyQ⟩, hyx⟩
      have hy : y = p x := Q.injOn hyQ (hpQ ⟨x, hx, rfl⟩) hyx
      obtain ⟨z, hz, hzx⟩ := kS.subset ⟨⟨x, hx, rfl⟩, hy ▸ hyS⟩
      exact ⟨z, hz, congrArg Q hzx⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hxS : p x ∈ S := (kS.symm.subset ⟨x, hx, rfl⟩).2
      exact ⟨⟨x, hd.1 hx, rfl⟩, p x, ⟨hxS, hpQ ⟨x, hd.1 hx, rfl⟩⟩, rfl⟩
  · rw [hLr]
    exact wL r hd.1
end PoincareMT.aY
end
section
open Set Geometry Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Q3" => sphere (0 : V3) 1
theorem alo.qSB
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R S : Set X}
    (hI : alo e R) (hR : Qe R)
    (s : oG e S) (hSR : S ⊆ R) :
    ∃ B : Set X, B ⊆ R ∧ Nonempty (adW e B S) := by
  classical
  obtain ⟨q,hq⟩ := NormedSpace.sphere_nonempty (E := V3) (x := 0) |>.mpr (show (0 : ℝ) ≤ 1 by norm_num)
  obtain ⟨M⟩ := hI.1.keu hR
    ⟨s.parametrization ⟨q,hq⟩,hSR (s.parametrization ⟨q,hq⟩).property⟩
  let F := M.vertices → ℝ × V3
  let g : F → X := fun z => M.inverse z
  have hg : InjOn g M.complex.space := by
    intro x hx y hy hxy
    have hh : M.homeomorph.symm ⟨x,hx⟩ = M.homeomorph.symm ⟨y,hy⟩ :=
      Subtype.ext ((M.inverse_eq ⟨x,hx⟩).symm.trans (hxy.trans (M.inverse_eq ⟨y,hy⟩)))
    exact congrArg Subtype.val (M.homeomorph.symm.injective hh)
  have hfg (z : F) (hz : z ∈ M.complex.space) : M.coordinates (g z) = z := by
    change M.coordinates (M.inverse z) = z
    rw [M.inverse_eq ⟨z,hz⟩,←M.eaP,M.homeomorph.apply_symm_apply]
  obtain ⟨D,H,hH,hDK,hDA,_,bSo⟩ := M.aaFa
  obtain ⟨a,ha,axv⟩ := hH
  obtain ⟨a',ha',kev⟩ := (show H.f8 from ⟨a,ha,axv⟩).symm
  have haD (z : F) (hz : z ∈ M.complex.space) : a z ∈ D := by
    rw [←axv ⟨z,hz⟩]; exact (H ⟨z,hz⟩).property
  have haK (z : F) (hz : z ∈ D) : a' z ∈ M.complex.space := by
    rw [←kev ⟨z,hz⟩]; exact (H.symm ⟨z,hz⟩).property
  have hainj : InjOn a M.complex.space := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((axv ⟨x,hx⟩).trans (hxy.trans (axv ⟨y,hy⟩).symm))))
  have aaFb : InjOn a' D := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.symm.injective (Subtype.ext
      ((kev ⟨x,hx⟩).trans (hxy.trans (kev ⟨y,hy⟩).symm))))
  have hcancel (z : F) (hz : z ∈ M.complex.space) : a' (a z) = z := by
    rw [←axv ⟨z,hz⟩,←kev,H.symm_apply_apply]
  have lP : g '' D ⊆ interior R := by
    rintro _ ⟨z,hz,rfl⟩
    apply (mem_interior_iff_notMem_frontier (M.inverse z).property).mpr
    exact fun hn => disjoint_left.mp hDA hz ((M.aBy z (hDK hz)).mp hn)
  obtain ⟨Q,hQ,bwP⟩ := s.iOB M.coordinates
    M.c4K (M.cwB.mono hSR) rfl
  obtain ⟨v,hv,atL⟩ := hQ
  have hvK (x : V3) (hx : x ∈ Q3) : v x ∈ M.complex.space := by
    rw [←atL ⟨x,hx⟩]
    obtain ⟨y,hy,heq⟩ := (Q ⟨x,hx⟩).property
    exact heq ▸ M.gSb (hSR hy)
  have hav : fF (a ∘ v) Q3 := ha.comp hv hvK
  have iOC : MapsTo (a ∘ v) Q3 D := fun x hx => haD _ (hvK x hx)
  have hvi : InjOn v Q3 := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (Q.injective (Subtype.ext
      ((atL ⟨x,hx⟩).trans (hxy.trans (atL ⟨y,hy⟩).symm))))
  have aaFc : InjOn (a ∘ v) Q3 := fun x hx y hy h =>
    hvi hx hy (hainj (hvK x hx) (hvK y hy) h)
  let k := g ∘ (a ∘ v)
  have bhZ : e5 e k Q3 := by
    obtain ⟨K,hK,hKs,q7⟩ := hav
    rw [←hKs]
    exact M.iOD.afH K hK ⟨K,hK,rfl,q7⟩
      (fun x hx => hDK (iOC (hKs.subset hx)))
  have hki : InjOn k Q3 := fun x hx y hy h => aaFc hx hy
    (hg (hDK (iOC hx)) (hDK (iOC hy)) h)
  let K : Q3 ≃ₜ k '' Q3 := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn k Q3 hki) (bhZ.continuousOn.domRestrict.subtype_mk _)
  let s' : oG e (k '' Q3) :=
    ⟨K,k,fun _ => rfl,bhZ⟩
  have hS' : k '' Q3 ⊆ g '' D := by
    rintro _ ⟨x,hx,rfl⟩; exact ⟨a (v x),iOC hx,rfl⟩
  obtain ⟨B,hBR,⟨b⟩⟩ := hI.2 (k '' Q3) (hS'.trans lP) ⟨s'⟩
  have hBD := bSo B (k '' Q3) b hBR hS'
  have hBC : M.coordinates '' B ⊆ D := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,rfl⟩ := hBD hx
    rwa [hfg z (hDK hz)]
  have hb := b.e0b hBR M.coordinates M.c4K M.cwB
  have hb' := hb.aqT ha' hBC aaFb
  have wL : a' '' (M.coordinates '' B) ⊆ M.complex.space := by
    rintro _ ⟨x,hx,rfl⟩; exact haK x (hBC hx)
  obtain ⟨back⟩ := bUI hb' (ContinuousLinearEquiv.refl ℝ V3)
    M.iOD wL hg
  have fq : g '' (a' '' (M.coordinates '' (k '' Q3))) = S := by
    have hpoint (x : V3) (hx : x ∈ Q3) : g (a' (M.coordinates (k x))) = s.map x := by
      change g (a' (M.coordinates (g (a (v x))))) = _
      rw [hfg (a (v x)) (hDK (iOC hx)),hcancel (v x) (hvK x hx),←atL ⟨x,hx⟩,bwP]
      exact M.iOE _ (hSR (by rw [s.map_eq ⟨x,hx⟩]; exact (s.parametrization ⟨x,hx⟩).property))
    apply Subset.antisymm
    · rintro _ ⟨_,⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩,rfl⟩
      rw [hpoint x hx,s.map_eq ⟨x,hx⟩]
      exact (s.parametrization ⟨x,hx⟩).property
    · intro x hx
      obtain ⟨z,hz⟩ := s.parametrization.surjective ⟨x,hx⟩
      refine ⟨_,⟨_,⟨_,⟨z,z.property,rfl⟩,rfl⟩,rfl⟩,?_⟩
      exact (hpoint z z.property).trans ((s.map_eq z).trans (congrArg Subtype.val hz))
  rw [fq] at back
  refine ⟨g '' (a' '' (M.coordinates '' B)),?_,⟨back⟩⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (M.inverse z).property
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "Square" => Set.prod (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1)
local notation "Minus" => Set.prod Square (Icc (-1 : ℝ) 0)
private theorem aaGQ {z : V2} (hz : z ∈ Rim) :
    ∃ H : Qa V2 P2,
      z ∈ H.source ∧ H z = 0 ∧
      k7 H.symm H.target ∧
      (∀ y ∈ H.source,y ∈ Disk ↔ 0 ≤ (H y).2) ∧
      ∀ y ∈ H.source,y ∈ Rim ↔ (H y).2 = 0 := by
  obtain ⟨H,B,hzH,hHz,hB,_,hHi,kF,lW⟩ := keL hz
  have hne : ∃ v : V2,B v ≠ 0 := by
    by_contra h
    apply hB
    apply LinearMap.ext
    intro v
    exact not_not.mp ((not_exists.mp h) v)
  obtain ⟨v,hv⟩ := hne
  let a := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let m := B.toContinuousLinearMap.comp a.symm.toContinuousLinearMap
  let w := a ((B v)⁻¹ • v)
  have hw : m w = 1 := by
    change B (a.symm (a ((B v)⁻¹ • v))) = 1
    rw [a.symm_apply_apply,map_smul]
    exact inv_mul_cancel₀ hv
  obtain ⟨L,hL⟩ := qSu m w hw
  let A := a.trans L
  let Q := H.trans A.toHomeomorph.toOpenPartialHomeomorph
  have hQs : Q.source = H.source := by
    change H.source ∩ H ⁻¹' univ = H.source
    rw [preimage_univ,inter_univ]
  have hval (y : V2) : (Q y).2 = B (H y) := by
    change (L (a (H y))).2 = B (H y)
    rw [hL]
    change B (a.symm (a (H y))) = B (H y)
    rw [a.symm_apply_apply]
  refine ⟨Q,hQs.symm.subset hzH,?_,?_,?_,?_⟩
  · change A (H z) = 0
    rw [hHz,map_zero]
  · exact hHi.comp (adV
      A.symm.toContinuousAffineEquiv.toContinuousAffineMap isOpen_univ)
  · intro y hy
    rw [hval]
    exact kF y (hQs.subset hy)
  · intro y hy
    rw [hval]
    exact lW y (hQs.subset hy)
theorem uY.aaGR
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {N F S : Set X} {j : V2 → X}
    (P : uY e N j)
    (cW : frontier N = N ∩ (F ∪ S)) (hS : IsClosed S)
    {z : V2} (hz : z ∈ Rim) (positive : Bool)
    (aSe : P.map (z,if positive then (1/2 : ℝ) else -1/2) ∉ S) :
    ∃ (H : Qa V2 P2) (ε : ℝ) (u : C3 → X),
      0 < ε ∧ ε ≤ 1/4 ∧ z ∈ H.source ∧ H z = 0 ∧
      e5 e u Minus ∧ InjOn u Minus ∧
      (∀ q ∈ Minus,u q = P.map (H.symm (ε*q.1.2,-ε*q.2),
        if positive then 1/2+ε*q.1.1 else -(1/2+ε*q.1.1))) ∧
      u 0 = P.map (z,if positive then (1/2 : ℝ) else -1/2) ∧
      u '' Minus ⊆ N \ S ∧
      (∀ q ∈ Minus,u q ∈ F ↔ q.2 = 0) ∧
      (∀ q ∈ Minus,u q ∈ P.map '' (Disk ×ˢ Icc (-1/2 : ℝ) (1/2)) ↔ q.1.1 ≤ 0) ∧
      u '' Minus ⊆ P.map '' (Disk ×ˢ I) := by
  obtain ⟨H,hzH,hHz,hHi,kF,lW⟩ := aaGQ hz
  let c : ℝ := if positive then 1/2 else -1/2
  have hc : c ∈ I := by dsimp [c]; split <;> norm_num
  have hzD : z ∈ Disk := sphere_subset_closedBall hz
  have hH0 : H.symm 0 = z := by rw [←hHz,H.left_inv hzH]
  let W : Set (Disk ×ˢ I : Set (V2 × ℝ)) := (fun q => P.map q) ⁻¹' Sᶜ
  have hW : IsOpen W := hS.isOpen_compl.preimage P.polyhedral.continuousOn.domRestrict
  obtain ⟨O,hO,hOW⟩ := isOpen_induced_iff.mp hW
  have hzO : (z,c) ∈ O := by
    change (⟨(z,c),⟨hzD,hc⟩⟩ : Disk ×ˢ I) ∈ (Subtype.val : (Disk ×ˢ I : Set (V2 × ℝ)) → V2 × ℝ) ⁻¹' O
    rw [hOW]
    exact aSe
  let G : C3 → V2 × ℝ := fun q => (H.symm (q.1.2,-q.2),
    if positive then 1/2+q.1.1 else -(1/2+q.1.1))
  let V : Set C3 := {q | (q.1.2,-q.2) ∈ H.target}
  have hV : IsOpen V := H.open_target.preimage (continuous_fst.snd.prodMk continuous_snd.neg)
  have hG : k7 G V := by
    have ha := adV
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ P2 ℝ)).toContinuousAffineMap.prod
        (-(ContinuousLinearMap.snd ℝ P2 ℝ).toContinuousAffineMap)) isOpen_univ
    have hbase : k7 (fun q : C3 => H.symm (q.1.2,-q.2)) V := by
      have hh := hHi.comp ha
      change k7 (fun q : C3 => H.symm (q.1.2,-q.2)) (univ ∩ V) at hh
      simpa only [univ_inter] using hh
    have ht : k7 (fun q : C3 => if positive then 1/2+q.1.1 else -(1/2+q.1.1)) V := by
      let t : C3 →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ C3 (1/2 : ℝ) +
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ P2 ℝ)).toContinuousAffineMap
      split
      · exact adV t hV
      · exact adV (-t) hV
    exact hbase.prod_mk ht
  have h0V : (0 : C3) ∈ V := by
    change ((0 : ℝ),-(0 : ℝ)) ∈ H.target
    rw [neg_zero]
    change (0 : P2) ∈ H.target
    rw [←hHz]
    exact H.map_source hzH
  have hG0 : G 0 = (z,c) := by
    apply Prod.ext
    · change H.symm ((0 : ℝ),-(0 : ℝ)) = z
      rw [neg_zero]
      exact hH0
    · change (if positive then 1/2+(0 : ℝ) else -(1/2+(0 : ℝ))) = c
      dsimp [c]
      split <;> ring
  have hVO : IsOpen (V ∩ G ⁻¹' O) := hG.continuousOn.isOpen_inter_preimage hV hO
  have h0VO : (0 : C3) ∈ V ∩ G ⁻¹' O := ⟨h0V,by rw [mem_preimage,hG0]; exact hzO⟩
  obtain ⟨δ,hδ,hδV⟩ := alF.iOS hVO h0VO
  let ε := min δ (1/4 : ℝ)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  have hεδ : ε ≤ δ := min_le_left _ _
  have au7 : ε ≤ 1/4 := min_le_right _ _
  let scale : C3 →L[ℝ] C3 := ε • ContinuousLinearMap.id ℝ C3
  have jg (q : C3) (hq : q ∈ Minus) : scale q ∈ alF.box δ := by
    change ((-δ ≤ ε*q.1.1 ∧ ε*q.1.1 ≤ δ) ∧ (-δ ≤ ε*q.1.2 ∧ ε*q.1.2 ≤ δ)) ∧
      (-δ ≤ ε*q.2 ∧ ε*q.2 ≤ δ)
    rcases hq with ⟨⟨⟨ha,hb⟩,⟨hc,hd⟩⟩,⟨he,hf⟩⟩
    constructor
    · constructor <;> constructor <;> nlinarith
    · constructor <;> nlinarith
  let g : C3 → V2 × ℝ := G ∘ scale
  have hgV (q : C3) (hq : q ∈ Minus) : scale q ∈ V ∩ G ⁻¹' O := hδV (jg q hq)
  have e1q (q : C3) (hq : q ∈ Minus) : g q ∈ Disk ×ˢ I := by
    have ht := (hgV q hq).1
    have hb := H.map_target ht
    refine ⟨(kF _ hb).mpr ?_,?_⟩
    · rw [H.right_inv ht]
      change 0 ≤ -(ε*q.2)
      nlinarith [hq.2.2]
    · change -1 ≤ (if positive then 1/2+ε*q.1.1 else -(1/2+ε*q.1.1)) ∧
        (if positive then 1/2+ε*q.1.1 else -(1/2+ε*q.1.1)) ≤ 1
      split <;> constructor <;> nlinarith [hq.1.1.1,hq.1.1.2]
  have hgO (q : C3) (hq : q ∈ Minus) : g q ∈ O := (hgV q hq).2
  have abw : fF g Minus := by
    obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ :=
      ((aa2 (by norm_num : (-1 : ℝ) < 1)).prod
        (aa2 (by norm_num : (-1 : ℝ) < 1))).prod
        (aa2 (by norm_num : (-1 : ℝ) < 0))
    change K.space = Minus at hKs
    have hlocal := hG.comp (adV scale.toContinuousAffineMap isOpen_univ)
    have hsub : K.space ⊆ univ ∩ scale ⁻¹' V := fun q hq => ⟨mem_univ _,(hgV q (hKs.subset hq)).1⟩
    rw [←hKs]
    exact hlocal.afb K hK hsub
  have hgI : InjOn g Minus := by
    intro q hq w hw heq
    have hbase := congrArg Prod.fst heq
    have ht := congrArg Prod.snd heq
    have hh := H.symm.injOn (hgV q hq).1 (hgV w hw).1 hbase
    have hq2 : q.2 = w.2 := by
      have h := congrArg Prod.snd hh
      change -(ε*q.2) = -(ε*w.2) at h
      nlinarith
    have hq12 : q.1.2 = w.1.2 := by
      have h := congrArg Prod.fst hh
      change ε*q.1.2 = ε*w.1.2 at h
      nlinarith
    have dX7 : q.1.1 = w.1.1 := by
      change (if positive then 1/2+ε*q.1.1 else -(1/2+ε*q.1.1)) =
        (if positive then 1/2+ε*w.1.1 else -(1/2+ε*w.1.1)) at ht
      split at ht <;> nlinarith
    exact Prod.ext (Prod.ext dX7 hq12) hq2
  let u := P.map ∘ g
  have hu : e5 e u Minus := by
    obtain ⟨K,hK,hKs,hKf⟩ := abw
    rw [←hKs]
    exact P.polyhedral.afH K hK ⟨K,hK,rfl,hKf⟩
      (fun q hq => e1q q (hKs.subset hq))
  have hui : InjOn u Minus := fun q hq w hw hqw => hgI hq hw (P.injective (e1q q hq) (e1q w hw) hqw)
  have ftP (q : C3) (hq : q ∈ Minus) : u q ∈ N \ S := by
    refine ⟨P.inside (e1q q hq),?_⟩
    have hh : (⟨g q,e1q q hq⟩ : Disk ×ˢ I) ∈ W := by rw [←hOW]; exact hgO q hq
    exact hh
  refine ⟨H,ε,u,hε,au7,hzH,hHz,hu,hui,?_,?_,?_,?_,?_,?_⟩
  · intro q hq
    change P.map (H.symm (ε*q.1.2,-(ε*q.2)),_) = _
    rw [neg_mul]
    rfl
  · change P.map (G (scale 0)) = _
    rw [map_zero,hG0]
  · rintro _ ⟨q,hq,rfl⟩
    exact ftP q hq
  · intro q hq
    have hf : u q ∈ F ↔ u q ∈ frontier N := by rw [cW]; exact ⟨fun h => ⟨(ftP q hq).1,Or.inl h⟩,fun h => h.2.resolve_right (ftP q hq).2⟩
    rw [hf]
    change P.map (g q) ∈ frontier N ↔ q.2 = 0
    rw [P.proper (g q) (e1q q hq)]
    change H.symm ((scale q).1.2,-(scale q).2) ∈ Rim ↔ q.2 = 0
    rw [lW _ (H.map_target (hgV q hq).1),H.right_inv (hgV q hq).1]
    change -(ε*q.2) = 0 ↔ q.2 = 0
    constructor <;> intro h
    · nlinarith
    · rw [h,mul_zero,neg_zero]
  · intro q hq
    have hm : u q ∈ P.map '' (Disk ×ˢ Icc (-1/2 : ℝ) (1/2)) ↔ (g q).2 ∈ Icc (-1/2 : ℝ) (1/2) := by
      constructor
      · rintro ⟨w,hw,heq⟩
        have hwI : w ∈ Disk ×ˢ I := ⟨hw.1,by constructor <;> linarith [hw.2.1,hw.2.2]⟩
        have h := P.injective hwI (e1q q hq) heq
        exact h ▸ hw.2
      · exact fun h => ⟨g q,⟨(e1q q hq).1,h⟩,rfl⟩
    rw [hm]
    change ((-1/2 : ℝ) ≤ (if positive then 1/2+ε*q.1.1 else -(1/2+ε*q.1.1)) ∧
      (if positive then 1/2+ε*q.1.1 else -(1/2+ε*q.1.1)) ≤ 1/2) ↔ q.1.1 ≤ 0
    split <;> constructor <;> intro h
    · nlinarith [h.2]
    · constructor <;> nlinarith [hq.1.1.1]
    · nlinarith [h.1]
    · constructor <;> nlinarith [hq.1.1.1]
  · rintro _ ⟨q,hq,rfl⟩
    exact ⟨g q,e1q q hq,rfl⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aA6.aaCq
    {X α κ : Type*} [TopologicalSpace X] [T2Space X]
    {e : α → OpenPartialHomeomorph X V3} {R P : Set X}
    (c : aA6 e R κ) (hP : IsCompact P) (heP : j3 e P)
    (hRP : R ⊆ interior P)
    (heB : j3 e (P \ ⋃ i,c.collar i))
    (aCk : frontier (P \ ⋃ i,c.collar i) = frontier P ∪ ⋃ i,c.ports i)
    (Q : κ × Bool → Set X) (t : Finset (κ × Bool))
    (hQ : ∀ i : t, IsCompact (Q i))
    (bQI : ∀ i : t, frontier (Q i) = c.ports i)
    (hball : ∀ i : t, aPk V3 (Q i) (c.ports i))
    (lU : ∀ i : t, Q i ⊆ interior R)
    (hdis : Pairwise fun i j : t => Disjoint (Q i) (Q j))
    (hinner : (R \ ⋃ i : t, interior (Q i)) ⊆ c.carrier) :
    let A := P \ ⋃ i : t, interior (Q i)
    let B := P \ ⋃ i,c.collar i
    IsCompact A ∧ j3 e A ∧
      frontier A = frontier P ∪ ⋃ i : t,c.ports i ∧ frontier P ⊆ A ∧
      A ⊆ B ∧ IsClopen ((Subtype.val : B → X) ⁻¹' A) ∧
      IsCompact (B \ A) ∧ A ∩ R = R \ ⋃ i : t, interior (Q i) := by
  classical
  let A := P \ ⋃ i : t, interior (Q i)
  let B := P \ ⋃ i,c.collar i
  have hQR (i : t) : Q i ⊆ interior P := (lU i).trans (interior_subset.trans hRP)
  have heQ (i : t) := (c.bDP i).iMU (hQ i) (bQI i)
    (hball i) heP.compatible heP.cover
  obtain ⟨heA,hAf⟩ := heP.qRw (Finset.univ : Finset t)
    (fun i => Q i) (fun i _ => heQ i) (fun i _ => hQR i) (fun _ _ _ _ hij => hdis hij)
  simp only [Finset.mem_univ,iUnion_true] at heA hAf
  have hAf' : frontier A = frontier P ∪ ⋃ i : t,c.ports i := by simpa only [bQI] using hAf
  have hAc : IsCompact A := hP.of_isClosed_subset heA.closed sdiff_subset
  have hBA : A ⊆ B := by
    intro x hx
    refine ⟨hx.1,?_⟩
    intro xQ
    obtain ⟨i,hi⟩ := mem_iUnion.mp xQ
    have hxR : x ∈ R := interior_subset (c.cwh i (subset_closure hi))
    exact (hinner ⟨hxR,hx.2⟩).2 (mem_iUnion.mpr ⟨i,hi⟩)
  have cW : frontier A ⊆ frontier B := by
    rw [hAf',aCk]
    exact union_subset_union_right _ (iUnion_subset fun i => subset_iUnion _ (i : κ × Bool))
  have hopen : IsOpen ((Subtype.val : B → X) ⁻¹' A) := by
    simpa only [sdiff_empty] using heB.gQI
      heA.aJn hBA isClosed_empty (cW.trans subset_union_left)
  have hBc : IsCompact B := hP.of_isClosed_subset heB.closed sdiff_subset
  let : CompactSpace B := isCompact_iff_compactSpace.mp hBc
  have hrest : IsCompact (B \ A) := by
    have h := hopen.isClosed_compl.isCompact.image continuous_subtype_val
    have heq : (Subtype.val : B → X) '' ((Subtype.val : B → X) ⁻¹' A)ᶜ = B \ A := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨y.property,hy⟩
      · rintro ⟨hxB,hxA⟩
        exact ⟨⟨x,hxB⟩,hxA,rfl⟩
    rwa [heq] at h
  refine ⟨hAc,heA,hAf',?_,hBA,⟨heA.closed.preimage continuous_subtype_val,hopen⟩,hrest,?_⟩
  · intro x hx
    refine ⟨heP.closed.frontier_subset hx,?_⟩
    intro hh
    obtain ⟨i,hi⟩ := mem_iUnion.mp hh
    exact hx.2 (hQR i (interior_subset hi))
  · ext x
    constructor
    · rintro ⟨hxA,hxR⟩
      exact ⟨hxR,hxA.2⟩
    · rintro ⟨hxR,hxQ⟩
      exact ⟨⟨interior_subset (hRP hxR),hxQ⟩,hxR⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
theorem aats
    (G : SimplicialComplex ℝ V3) (hG : G.faces.Finite)
    (hdim : ∀ s ∈ G.faces, s.card ≤ 2)
    (t : Finset V3) (ht : t.Nonempty)
    (hind : AffineIndependent ℝ ((↑) : t → V3))
    (hsub : G.space ⊆ convexHull ℝ (t : Set V3))
    (hfinite : (G.space ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set V3))).Finite)
    (hinterior : ∀ v : G.vertices,
      (v : V3) ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set V3)) →
        (G.lJ.pZ.neighborSet v).ncard = 2)
    (ayC : ∀ v : G.vertices,
      (v : V3) ∉ intrinsicInterior ℝ (convexHull ℝ (t : Set V3)) →
        (G.lJ.pZ.neighborSet v).ncard = 1)
    (F : P2 →ᴬ[ℝ] V3) (R : V3 →ᴬ[ℝ] P2)
    (hRF : Function.LeftInverse R F)
    (hFR : EqOn (F ∘ R) id (convexHull ℝ (t : Set V3)))
    (agL : ∃ C : G.lJ.pZ.ConnectedComponent,
      C.toSimpleGraph.akK (fun v => (v.val : V3)) ∩
        intrinsicFrontier ℝ (convexHull ℝ (t : Set V3)) = ∅) :
    ∃ (C : G.lJ.pZ.ConnectedComponent)
      (n : ℕ) (P : Polygon P2 (n + 3)),
      Function.Injective P ∧ P.vH ∧
      F '' P.boundary ℝ = C.toSimpleGraph.akK (fun v => (v.val : V3)) ∧
      c8 P2 (F '' closure P.inside) (F '' P.boundary ℝ) ∧
      Qe (F '' closure P.inside) ∧
      F '' closure P.inside ⊆ intrinsicInterior ℝ (convexHull ℝ (t : Set V3)) ∧
      (F '' closure P.inside) ∩ G.space = F '' P.boundary ℝ := by
  classical
  let H := G.lJ.pZ
  let B : H.ConnectedComponent → Set V3 := fun C =>
    C.toSimpleGraph.akK (fun v => (v.val : V3))
  let T := convexHull ℝ (t : Set V3)
  let I := {C : H.ConnectedComponent // B C ∩ intrinsicFrontier ℝ T = ∅}
  let : Finite G.vertices := (G.asy hG).to_subtype
  let : Nonempty I := ⟨⟨agL.choose, agL.choose_spec⟩⟩
  obtain ⟨oL, hdis, alR⟩ := G.kcZ hG hdim
    t ht hind hsub hfinite hinterior ayC
  have hBT (C : H.ConnectedComponent) : B C ⊆ T := by
    intro x hx
    apply hsub
    rw [oL]
    exact mem_iUnion.mpr ⟨C, hx⟩
  have hRi : InjOn R T := by
    intro x hx y hy hxy
    exact (hFR hx).symm.trans ((congrArg F hxy).trans (hFR hy))
  have hno (x : V3) (hx : x ∈ intrinsicFrontier ℝ T) :
      x ∉ intrinsicInterior ℝ T := by
    rw [← closure_sdiff_intrinsicInterior] at hx
    exact hx.2
  have am5 (i : I) : ∃ (n : ℕ) (P : Polygon P2 (n + 3)),
      Function.Injective P ∧ P.vH ∧
        P.boundary ℝ = R '' B i.val ∧
        P.boundary ℝ ⊆ R '' intrinsicInterior ℝ T := by
    rcases alR i.val with ⟨n, e, _, _, lW, _⟩ | ⟨n, P, hi, hP, hPB, hPT⟩
    · have hx : ((e 0).val : V3) ∈ B i.val ∩ intrinsicFrontier ℝ T :=
        lW.symm.subset (by simp)
      exact (Set.notMem_empty _ (i.property ▸ hx)).elim
    · have hleft : LeftInvOn F R (P.boundary ℝ) :=
        fun x hx => hFR (hBT i.val (hPB.subset hx))
      obtain ⟨hinj, alO, _⟩ := P.cLE hP hi
        R.toAffineMap F.toAffineMap hleft
      refine ⟨n, P.aUZ R.toAffineMap, hinj, alO, ?_, ?_⟩
      · rw [P.bYD, hPB]
        rfl
      · rw [P.bYD]
        exact image_mono hPT
  choose n P hi hP hPB hPT using am5
  have aLv : Pairwise fun i j : I => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ) := by
    intro i j hij
    rw [hPB i, hPB j]
    exact (hdis (fun h => hij (Subtype.ext h))).image hRi (hBT i.val) (hBT j.val)
  obtain ⟨i, hball, a8Y, _⟩ :=
    Polygon.iNo n P hP hi aLv
  have hDT : closure (P i).inside ⊆ R '' intrinsicInterior ℝ T :=
    (P i).c4B (hP i) (hi i)
      ((convex_convexHull ℝ (t : Set V3)).intrinsicInterior.affine_image R.toAffineMap)
      (by rintro _ ⟨j, rfl⟩; exact hPT i ((P i).aWK j))
  have qOH : F '' closure (P i).inside ⊆ intrinsicInterior ℝ T := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hDT hx
    have heq : F (R y) = y := hFR (intrinsicInterior_subset hy)
    rw [heq]
    exact hy
  have mFy (j : I) : F '' (P j).boundary ℝ = B j.val := by
    rw [hPB j, ← image_comp]
    exact (image_congr (hFR.mono (hBT j.val))).trans (image_id _)
  have kO (C : H.ConnectedComponent) (hCi : C ≠ i.val) :
      Disjoint (closure (P i).inside) (R '' B C) := by
    have hbd : Disjoint ((P i).boundary ℝ) (R '' B C) := by
      rw [hPB i]
      exact (hdis (Ne.symm hCi)).image hRi (hBT i.val) (hBT C)
    by_cases hC : B C ∩ intrinsicFrontier ℝ T = ∅
    · let j : I := ⟨C, hC⟩
      apply disjoint_left.mpr
      intro x hxD hxB
      have hxP : x ∈ (P j).boundary ℝ := (hPB j).symm.subset hxB
      exact disjoint_left.mp hbd
        (a8Y.subset ⟨hxD, mem_iUnion.mpr ⟨j, hxP⟩⟩) hxB
    · rcases alR C with ⟨m, e, _, ahM, lW, _⟩ | ⟨m, Q, hQi, hQ, hQB, hQT⟩
      · have fq : Disjoint (frontier (P i).inside) (R '' B C) := by
          rw [(P i).aDc (hP i) (hi i)]
          exact hbd
        have hout : Disjoint (P i).inside (R '' B C) := by
          apply disjoint_left.mpr
          intro x hxD hxB
          have hconn : IsPreconnected (R '' B C) :=
            ahM.isConnected.isPreconnected.image R R.continuous.continuousOn
          have hBC : R '' B C ⊆ (P i).inside :=
            hconn.aTT
              ((P i).aP6 (hP i) (hi i)) fq ⟨x, hxB, hxD⟩
          have hy : ((e 0).val : V3) ∈ B C ∩ intrinsicFrontier ℝ T :=
            lW.symm.subset (by simp)
          have hyy := qOH (mem_image_of_mem F (subset_closure
            (hBC (mem_image_of_mem R hy.1))))
          have heq : F (R ((e 0).val : V3)) = ((e 0).val : V3) := hFR (hBT C hy.1)
          rw [heq] at hyy
          exact hno _ hy.2 hyy
        apply disjoint_left.mpr
        intro x hxD hxB
        rw [closure_eq_self_union_frontier, (P i).aDc (hP i) (hi i)] at hxD
        exact hxD.elim (fun hx => disjoint_left.mp hout hx hxB)
          (fun hx => disjoint_left.mp hbd hx hxB)
      · exfalso
        apply hC
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hno _ hx.2 (hQT (hQB.symm.subset hx.1))
  refine ⟨i.val, n i, P i, hi i, hP i, mFy i,
    hball.affine_image F hRF.injective.injOn,
    ((P i).iNp (hP i) (hi i)).image F.continuous, qOH, ?_⟩
  apply Subset.antisymm
  · rintro x ⟨⟨y, hy, rfl⟩, hxG⟩
    obtain ⟨C, hxC⟩ := mem_iUnion.mp (oL.subset hxG)
    by_cases hCi : C = i.val
    · exact (mFy i).symm.subset (hCi ▸ hxC)
    · have hyC : y ∈ R '' B C := ⟨F y, hxC, hRF y⟩
      exact (disjoint_left.mp (kO C hCi) hy hyC).elim
  · intro x hx
    refine ⟨image_mono hball.1 hx, ?_⟩
    rw [oL]
    exact mem_iUnion.mpr ⟨i.val, (mFy i).subset hx⟩
theorem aatt
    {E X : Type*} [Qc E] [Qf ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (Q : Qa X V3) (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    (G : SimplicialComplex ℝ V3) (hG : G.faces.Finite)
    (hdim : ∀ a ∈ G.faces, a.card ≤ 2)
    (hsub : G.space ⊆ convexHull ℝ (A '' (s : Set E)))
    (hfinite : (G.space ∩ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E)))).Finite)
    (hinterior : ∀ v : G.vertices,
      (v : V3) ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 2)
    (ayC : ∀ v : G.vertices,
      (v : V3) ∉ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 1)
    (agL : ∃ C : G.lJ.pZ.ConnectedComponent,
      C.toSimpleGraph.akK (fun v => (v.val : V3)) ∩
        intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E))) = ∅) :
    ∃ (F : P2 →ᴬ[ℝ] V3) (R : V3 →ᴬ[ℝ] P2)
      (C : G.lJ.pZ.ConnectedComponent)
      (n : ℕ) (P : Polygon P2 (n + 3)),
      Function.LeftInverse R F ∧ Function.Injective P ∧ P.vH ∧
      F '' P.boundary ℝ = C.toSimpleGraph.akK (fun v => (v.val : V3)) ∧
      c8 P2 (F '' closure P.inside) (F '' P.boundary ℝ) ∧
      Qe (F '' closure P.inside) ∧
      F '' closure P.inside ⊆ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) ∧
      (F '' closure P.inside) ∩ G.space = F '' P.boundary ℝ := by
  classical
  let K₀ : SimplicialComplex ℝ E :=
    { faces := {b | b ∈ K.faces ∧ b ⊆ s}
      indep := fun hb => K.indep hb.1
      isRelLowerSet_faces := by
        intro b hb
        exact ⟨K.nonempty_of_mem_faces hb.1, fun c hcb hc =>
          ⟨K.down_closed hb.1 hcb hc, hcb.trans hb.2⟩⟩
      inter_subset_convexHull := fun hb hc => K.inter_subset_convexHull hb.1 hc.1 }
  have hs₀ : s ∈ K₀.faces := ⟨hs, Finset.Subset.rfl⟩
  have aw5 : K₀.space = convexHull ℝ (s : Set E) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨b, hb, hxb⟩ := SimplicialComplex.mem_space_iff.mp hx
      exact convexHull_mono hb.2 hxb
    · exact K₀.convexHull_subset_space hs₀
  have hAi : InjOn A K₀.space := by
    intro x hx y hy hxy
    have hx' := aw5.subset hx
    have hy' := aw5.subset hy
    exact hgi (K.convexHull_subset_space hs hx') (K.convexHull_subset_space hs hy')
      (Q.injOn (hmap hx') (hmap hy') ((hA hx').trans (hxy.trans (hA hy').symm)))
  have hf : K₀.n9 A := K₀.wY A
  let T := hf.afc hAi
  have ht : s.image A ∈ T.faces :=
    (hf.aNm hAi (K₀.subset_space hs₀)).mpr hs₀
  have ht3 : (s.image A).card = 3 := by
    rw [Finset.card_image_of_injOn (hAi.mono (K₀.subset_space hs₀)), hs3]
  obtain ⟨v0, v1, v2, h01, h02, h12, am4⟩ := Finset.card_eq_three.mp ht3
  have n8 : ({v0, v1, v2} : Set V3) = A '' (s : Set E) := by
    simpa only [Finset.coe_image, Finset.coe_insert, Finset.coe_singleton] using
      (congrArg (fun t : Finset V3 => (t : Set V3)) am4).symm
  obtain ⟨F, R, hRF, hFR, _, _, _, _, _, _, _⟩ :=
    T.gRl h01 h02 h12 (by
      convert ht using 1
      ext x
      simp only [am4, Finset.mem_insert, Finset.mem_singleton])
  have e0G : EqOn (F ∘ R) id (convexHull ℝ ((s.image A : Finset V3) : Set V3)) := by
    rw [Finset.coe_image]
    exact hFR.mono (fun x hx => convexHull_subset_affineSpan _ (n8.symm ▸ hx))
  obtain ⟨C, n, P, hi, hP, hPB, hball, hcompact, hinter, aJE⟩ :=
    aats G hG hdim (s.image A)
      (T.nonempty_of_mem_faces ht) (T.indep ht)
      (by simpa only [Finset.coe_image] using hsub)
      (by simpa only [Finset.coe_image] using hfinite)
      (by simpa only [Finset.coe_image] using hinterior)
      (by simpa only [Finset.coe_image] using ayC) F R hRF e0G
      (by simpa only [Finset.coe_image] using agL)
  exact ⟨F, R, C, n, P, hRF, hi, hP, hPB, hball, hcompact,
    by simpa only [Finset.coe_image] using hinter, aJE⟩
end PoincareMT.aY
end
section
open Set Geometry Module
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem aawD
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X] [T2Space X] [Finite κ]
    {e : ι → OpenPartialHomeomorph X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j))
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hgc : ContinuousOn g K.space)
    (hgi : InjOn g K.space) (hSV : Disjoint (⋃ i, S i) (g '' K.vertices))
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (alO : ∀ a ∈ K.faces, a.card = 2 →
      ((⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (k9 : ∀ i, ∀ a ∈ K.faces, a.card = 2 →
      apP e (S i) K g a)
    (Q : OpenPartialHomeomorph X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3) (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    {D : Set X} (hD : IsClosed D) (hSD : Disjoint (⋃ i, S i) D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (J P P₀ : SimplicialComplex ℝ V3)
      (H : aCl J.space P₀.space ε)
      (M G : SimplicialComplex ℝ V3) (dQ : X ≃ₜ X) (W : Set X),
      (J.faces.Finite ∧ Convex ℝ J.space ∧
      convexHull ℝ (A '' (s : Set E)) ⊆ interior J.space ∧ J.space ⊆ Q.target ∧
      P.faces.Finite ∧ P.space = Q '' ((⋃ i, S i) ∩ Q.source) ∩ J.space ∧
      P₀.faces.Finite ∧ P₀.space ⊆ P.space ∧
      M.faces.Finite ∧ M.space = H.map 1 '' P.space ∧ M.space ⊆ J.space ∧
      (∀ a ∈ M.faces, a.card ≤ 3) ∧
      (∀ a ∈ M.faces,
        convexHull ℝ (a : Set V3) ⊆ P₀.space ∨
          affineSpan ℝ ((a : Set V3) ∪ A '' (s : Set E)) = ⊤ ∨
            Disjoint (intrinsicInterior ℝ (convexHull ℝ (a : Set V3)))
              (convexHull ℝ (A '' (s : Set E)))) ∧
      G.faces.Finite ∧ G.space = M.space ∩ convexHull ℝ (A '' (s : Set E)) ∧
      (∀ a ∈ G.faces, a.card ≤ 2) ∧
      Q.symm '' G.space = dQ '' (⋃ i, S i) ∩ (g '' convexHull ℝ (s : Set E)) ∧
      (∀ x ∈ Q.target, dQ (Q.symm x) = Q.symm (H.map 1 x)) ∧
      EqOn dQ id (Q.symm '' J.space)ᶜ ∧
      (∀ i j, (e i).symm.trans (dQ.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (dQ.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ x ∈ J.space, Q.symm x ∈ dQ '' (⋃ i, S i) ↔ x ∈ M.space) ∧
      IsOpen W ∧ D ⊆ W ∧
      (∀ a ∈ K.faces, a.card ≤ 3 → a ≠ s →
        g '' convexHull ℝ (a : Set E) ⊆ W) ∧
      EqOn dQ id W ∧ dQ '' (⋃ i, S i) ∩ W = (⋃ i, S i) ∩ W ∧
      (∀ i, ∀ a ∈ K.faces, a.card = 2 →
        apP e (dQ '' S i) K g a) ∧
      (Pairwise fun i j => Disjoint (dQ '' S i) (dQ '' S j)) ∧
      (∀ w (hwG : w ∈ G.vertices),
        w ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet ⟨w, hwG⟩).ncard = 2) ∧
      (∀ w ∈ M.space ∩ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))),
        ∀ O : Set V3, IsOpen O → w ∈ O →
          ∃ B : OpenPartialHomeomorph V3 ((ℝ × ℝ) × ℝ),
            w ∈ B.source ∧ B.source ⊆ O ∧ B w = 0 ∧
            k7 B B.source ∧
            k7 B.symm B.target ∧
            (∀ x ∈ B.source, x ∈ M.space ↔ (B x).2 = 0) ∧
            ∀ x ∈ B.source,
              x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (B x).1.1 = 0) ∧
      (∀ w : G.vertices,
        (w : V3) ∉ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet w).ncard = 1) ∧
      (G.space ∩ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E)))).Finite ∧
      (∀ v : G.vertices, (G.lJ.pZ.neighborSet v).Nonempty) ∧
      (∀ C : G.lJ.pZ.ConnectedComponent,
        ∃! i, Q.symm '' C.toSimpleGraph.akK (fun v => (v.val : V3)) ⊆ dQ '' S i) ∧
    G.space = ⋃ C : G.lJ.pZ.ConnectedComponent,
      C.toSimpleGraph.akK (fun v => (v.val : V3)) ∧
    Pairwise (fun C D : G.lJ.pZ.ConnectedComponent =>
      Disjoint (C.toSimpleGraph.akK (fun v => (v.val : V3)))
        (D.toSimpleGraph.akK (fun v => (v.val : V3)))) ∧
    ∀ C : G.lJ.pZ.ConnectedComponent,
      (∃ (n : ℕ) (e : Fin (n + 2) ≃ C),
        C.toSimpleGraph.akK (fun v => (v.val : V3)) =
          Polygon.auJ (fun i => ((e i).val : V3)) ∧
        c8 ℝ (C.toSimpleGraph.akK (fun v => (v.val : V3)))
          (C.toSimpleGraph.akK (fun v => (v.val : V3)) ∩
            intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E)))) ∧
        C.toSimpleGraph.akK (fun v => (v.val : V3)) ∩
            intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E))) =
          {((e 0).val : V3), ((e (Fin.last (n + 1))).val : V3)} ∧
        ∀ v w : C, C.toSimpleGraph.Adj v w ↔ ∃ i : Fin (n + 1),
          (e i.castSucc = v ∧ e i.succ = w) ∨
          (e i.castSucc = w ∧ e i.succ = v)) ∨
      (∃ (n : ℕ) (P : Polygon V3 (n + 3)), Function.Injective P ∧ P.vH ∧
        P.boundary ℝ = C.toSimpleGraph.akK (fun v => (v.val : V3)) ∧
        P.boundary ℝ ⊆ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))))) ∧
    ∀ C : G.lJ.pZ.ConnectedComponent,
      let d := C.toSimpleGraph.akK (fun v => (v.val : V3))
      ∀ p : Fin 2 → V3, p 0 ≠ p 1 →
        c8 ℝ d {p 0, p 1} →
        d ∩ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E))) = {p 0, p 1} →
        ∀ O : Set V3, IsOpen O → d ⊆ O →
          ∃ (R : Set V3) (B : Fin 2 → OpenPartialHomeomorph V3 V3)
            (V : Fin 2 → Set V3) (T : Set V3) (b : I ≃ₜ d)
            (iG : ↥(dO.oN ×ˢ I) ≃ₜ T),
            IsClosed R ∧ d ⊆ R ∧ d ∩ frontier R = {p 0, p 1} ∧
            d \ {p 0, p 1} ⊆ interior R ∧
            (∀ i, B i ∈ jz V3 ∧ p i ∈ (B i).source ∧
              (B i).source ⊆ O ∩ interior J.space ∧ B i (p i) = 0) ∧
            Pairwise (fun i j => Disjoint (B i).source (B j).source) ∧
            (∀ i x, x ∈ (B i).source →
              (x ∈ convexHull ℝ (A '' (s : Set E)) ↔ B i x 0 = 0 ∧ 0 ≤ B i x 2)) ∧
            (∀ i x, x ∈ (B i).source → (x ∈ M.space ↔ B i x 1 = 0)) ∧
            (∀ i, IsOpen (V i) ∧ p i ∈ V i ∧ V i ⊆ (B i).source ∩ (O ∩ interior J.space) ∧
              (∀ x ∈ V i, x ∈ R ↔ 0 ≤ B i x 2) ∧
              (∀ x ∈ V i, x ∈ frontier R ↔ B i x 2 = 0)) ∧
            T ⊆ R ∩ (O ∩ interior J.space) ∧ T ⊆ (⋃ i, V i) ∪ interior R ∧
            b.f8 ∧ (b ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : V3) = p 0 ∧
            (b ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : V3) = p 1 ∧ iG.f8 ∧
            (∀ t : I, (iG ⟨((0, 0), t), dO.axu 0 false
              (left_mem_segment ℝ _ _), t.property⟩ : V3) = b t) ∧
            (∀ x : ↥(dO.oN ×ˢ I),
              (x : P2 × ℝ).1 ∈ dO.alP 0 ↔
                (iG x : V3) ∈ convexHull ℝ (A '' (s : Set E))) ∧
            (∀ x : ↥(dO.oN ×ˢ I),
              (x : P2 × ℝ).1 ∈ dO.alP 1 ↔ (iG x : V3) ∈ M.space) ∧
            (∀ x : ↥(dO.oN ×ˢ I),
              (iG x : V3) ∈ frontier R ↔ (x : P2 × ℝ).2 = 0 ∨ (x : P2 × ℝ).2 = 1) ∧
            (∃ i, Q.symm '' d ⊆ dQ '' S i ∧
              ∀ j, j ≠ i → Disjoint (Q.symm '' T) (dQ '' S j)) := by
  classical
  obtain ⟨J, P, P₀, H, M, G, dQ, W, hbase⟩ :=
    aauv
      S sS hdisjoint he K hK g hgc hgi hSV hs hs3 alO k9 Q hQ A hmap hA hD hSD hε
  have hcopy := hbase
  obtain ⟨hJ, hcv, dtf, hJQ, hP, hPs, hP₀, aGq, hM, hMs, hMJ, hMc,
    hpos, hG, hGs, hGc, aar, fsV, dHN, b28, bYB, ciI,
    hW, hDW, c4E, cD1, hagree, bQO, iLN, hdegree,
    bbo, fq, hfinite, cGG, cHN, aqt⟩ := hcopy
  have heW (a : Finset E) (ha : a ∈ K.faces) (ha2 : a.card ≤ 2) :
      g '' convexHull ℝ (a : Set E) ⊆ W :=
    c4E a ha (by omega) (by intro h; subst a; omega)
  refine ⟨J, P, P₀, H, M, G, dQ, W, hbase, ?_⟩
  intro C
  dsimp only
  intro p hpne hd cW O hO hdO
  let d := C.toSimpleGraph.akK (fun v => (v.val : V3))
  have hdG : d ⊆ G.space := fun x hx =>
    aqt.1.symm.subset (mem_iUnion.mpr ⟨C, hx⟩)
  have hdJ : d ⊆ interior J.space := fun x hx =>
    dtf (hGs.subset (hdG hx)).2
  obtain ⟨i, hdi, _⟩ := cHN C
  obtain ⟨N, hN, hSiN, _, aawF⟩ :=
    eZ1 S sS hdisjoint i
  let Ni : Set V3 := Q.target ∩ Q.symm ⁻¹' (dQ.symm ⁻¹' N)
  have hNi : IsOpen Ni := Q.symm.isOpen_inter_preimage
    (hN.preimage dQ.symm.continuous)
  have hdNi : d ⊆ Ni := by
    intro x hx
    refine ⟨hJQ (interior_subset (hdJ hx)), ?_⟩
    obtain ⟨y, hy, a0u⟩ := hdi ⟨x, hx, rfl⟩
    change dQ.symm (Q.symm x) ∈ N
    rw [← a0u, dQ.symm_apply_apply]
    exact hSiN hy
  have aawH (j : κ) (hji : j ≠ i) :
      Disjoint (Q.symm '' Ni) (dQ '' S j) := by
    rw [Set.disjoint_left]
    rintro y ⟨x, hx, rfl⟩ ⟨z, hz, hzx⟩
    have hn : dQ.symm (Q.symm x) ∈ N := hx.2
    rw [← hzx, dQ.symm_apply_apply] at hn
    exact Set.disjoint_left.mp (aawF j hji) hn hz
  obtain ⟨F, hF, hFs⟩ := K.mGE hs A
  have hcopy := hd
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨Ar, hAr, hArs, _⟩, _⟩, _⟩ := hcopy
  let marks : Fin 3 → SimplicialComplex ℝ V3 := ![F, M, Ar]
  have hmarks (i : Fin 3) : (marks i).faces.Finite := by
    fin_cases i
    · exact hF
    · exact hM
    · exact hAr
  let cwv : Fin 2 → SimplicialComplex ℝ V3 := fun i => marks i.castSucc
  have blK : G.space = (cwv 1).space ∩ (cwv 0).space := by
    simpa [cwv, marks, hFs] using hGs
  have arA : d ∩ intrinsicFrontier ℝ (cwv 0).space = {p 0, p 1} := by
    simpa [cwv, marks, hFs] using cW
  obtain ⟨U, B, Cq, hU, hdU, hUW, aZ6, hB, hpB, hBU, hBp,
      mEH, cBq, hCq, hqCq, hCqU, hCqq, mD⟩ :=
    aarM cwv G hG hGc cGG blK C p hd
      arA ((hO.inter isOpen_interior).inter hNi)
      (fun x hx => ⟨⟨hdO hx, hdJ hx⟩, hdNi hx⟩)
      (by
        intro w hw V hV hwV
        have hw' : w ∈ M.space ∩
            intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) :=
          ⟨(hGs.subset hw.1).1, by simpa [cwv, marks, hFs] using hw.2⟩
        simpa [cwv, marks, hFs] using bbo w hw' V hV hwV)
      (by
        intro w hw V hV hwV
        have hw' : w ∈ G.space ∩
            intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E))) := by
          simpa [cwv, marks, hFs] using hw
        obtain ⟨B, hB, hwB, hBV, hBw, hBM, hBT, _⟩ :=
          aasb
            S sS hdisjoint K g hgi hSV hs hs3
            (fun i a ha _ ha2 => k9 i a ha ha2)
            Q hQ A hmap hA J M G dtf hJQ hGs dQ ciI hW
            (fun a ha _ ha2 => heW a ha ha2.le) hagree hw' hV hwV
        refine ⟨B, hB, hwB, (fun x hx => (hBV hx).1), hBw, ?_, ?_⟩
        · simpa [cwv, marks] using hBM
        · simpa [cwv, marks, hFs] using hBT)
  obtain ⟨R, Bcap, cfm, T, b, iG, hR, hdR, egm, b9S,
      fCB, hdis, aawL, aawM, dlP, hTU, bdn,
      hb, hb0, hb1, ajU, mJ, aer, afW⟩ :=
    aapQ marks hmarks d p hArs hd hpne U hU hdU
      aZ6 B hB hpB hBp mEH cBq Cq hCq hqCq mD
  refine ⟨R, Bcap, cfm, T, b, iG, hR, hdR, egm, b9S, ?_, hdis,
    ?_, ?_, ?_, (fun x hx => ⟨(hTU hx).1, (hUW (hTU hx).2).1⟩),
    bdn, hb, hb0, hb1, ajU, mJ, ?_, ?_, afW, ?_⟩
  · intro i
    exact ⟨(fCB i).1, (fCB i).2.1,
      fun x hx => (hUW ((fCB i).2.2.1 hx)).1, (fCB i).2.2.2⟩
  · simpa [marks, hFs] using aawL
  · simpa [marks] using aawM
  · intro i
    obtain ⟨hi, hpi, hVi, hRi, hFi⟩ := dlP i
    exact ⟨hi, hpi, fun x hx => ⟨(hVi hx).1, (hUW (hVi hx).2).1⟩, hRi, hFi⟩
  · simpa [marks, hFs] using aer 0
  · simpa [marks] using aer 1
  · refine ⟨i, hdi, ?_⟩
    intro j hji
    exact (aawH j hji).mono_left (Set.image_mono
      (fun x hx => (hUW (hTU hx).2).2))
theorem aat0
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X] [T2Space X] [Finite κ]
    {e : ι → OpenPartialHomeomorph X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j))
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hgc : ContinuousOn g K.space)
    (hgi : InjOn g K.space) (hSV : Disjoint (⋃ i, S i) (g '' K.vertices))
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (alO : ∀ a ∈ K.faces, a.card = 2 →
      ((⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (k9 : ∀ i, ∀ a ∈ K.faces, a.card = 2 →
      apP e (S i) K g a)
    (Q : OpenPartialHomeomorph X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3) (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    {D : Set X} (hD : IsClosed D) (hSD : Disjoint (⋃ i, S i) D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (J P P₀ : SimplicialComplex ℝ V3)
      (H : aCl J.space P₀.space ε)
      (M G : SimplicialComplex ℝ V3) (dQ : X ≃ₜ X) (W : Set X),
      (J.faces.Finite ∧ Convex ℝ J.space ∧
      convexHull ℝ (A '' (s : Set E)) ⊆ interior J.space ∧ J.space ⊆ Q.target ∧
      P.faces.Finite ∧ P.space = Q '' ((⋃ i, S i) ∩ Q.source) ∩ J.space ∧
      P₀.faces.Finite ∧ P₀.space ⊆ P.space ∧
      M.faces.Finite ∧ M.space = H.map 1 '' P.space ∧ M.space ⊆ J.space ∧
      (∀ a ∈ M.faces, a.card ≤ 3) ∧
      (∀ a ∈ M.faces,
        convexHull ℝ (a : Set V3) ⊆ P₀.space ∨
          affineSpan ℝ ((a : Set V3) ∪ A '' (s : Set E)) = ⊤ ∨
            Disjoint (intrinsicInterior ℝ (convexHull ℝ (a : Set V3)))
              (convexHull ℝ (A '' (s : Set E)))) ∧
      G.faces.Finite ∧ G.space = M.space ∩ convexHull ℝ (A '' (s : Set E)) ∧
      (∀ a ∈ G.faces, a.card ≤ 2) ∧
      Q.symm '' G.space = dQ '' (⋃ i, S i) ∩ (g '' convexHull ℝ (s : Set E)) ∧
      (∀ x ∈ Q.target, dQ (Q.symm x) = Q.symm (H.map 1 x)) ∧
      EqOn dQ id (Q.symm '' J.space)ᶜ ∧
      (∀ i j, (e i).symm.trans (dQ.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (dQ.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ x ∈ J.space, Q.symm x ∈ dQ '' (⋃ i, S i) ↔ x ∈ M.space) ∧
      IsOpen W ∧ D ⊆ W ∧
      (∀ a ∈ K.faces, a.card ≤ 3 → a ≠ s →
        g '' convexHull ℝ (a : Set E) ⊆ W) ∧
      EqOn dQ id W ∧ dQ '' (⋃ i, S i) ∩ W = (⋃ i, S i) ∩ W ∧
      (∀ i, ∀ a ∈ K.faces, a.card = 2 →
        apP e (dQ '' S i) K g a) ∧
      (Pairwise fun i j => Disjoint (dQ '' S i) (dQ '' S j)) ∧
      (∀ w (hwG : w ∈ G.vertices),
        w ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet ⟨w, hwG⟩).ncard = 2) ∧
      (∀ w ∈ M.space ∩ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))),
        ∀ O : Set V3, IsOpen O → w ∈ O →
          ∃ B : OpenPartialHomeomorph V3 ((ℝ × ℝ) × ℝ),
            w ∈ B.source ∧ B.source ⊆ O ∧ B w = 0 ∧
            k7 B B.source ∧
            k7 B.symm B.target ∧
            (∀ x ∈ B.source, x ∈ M.space ↔ (B x).2 = 0) ∧
            ∀ x ∈ B.source,
              x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (B x).1.1 = 0) ∧
      (∀ w : G.vertices,
        (w : V3) ∉ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet w).ncard = 1) ∧
      (G.space ∩ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E)))).Finite ∧
      (∀ v : G.vertices, (G.lJ.pZ.neighborSet v).Nonempty) ∧
      (∀ C : G.lJ.pZ.ConnectedComponent,
        ∃! i, Q.symm '' C.toSimpleGraph.akK (fun v => (v.val : V3)) ⊆ dQ '' S i) ∧
    G.space = ⋃ C : G.lJ.pZ.ConnectedComponent,
      C.toSimpleGraph.akK (fun v => (v.val : V3)) ∧
    Pairwise (fun C D : G.lJ.pZ.ConnectedComponent =>
      Disjoint (C.toSimpleGraph.akK (fun v => (v.val : V3)))
        (D.toSimpleGraph.akK (fun v => (v.val : V3)))) ∧
    ∀ C : G.lJ.pZ.ConnectedComponent,
      (∃ (n : ℕ) (e : Fin (n + 2) ≃ C),
        C.toSimpleGraph.akK (fun v => (v.val : V3)) =
          Polygon.auJ (fun i => ((e i).val : V3)) ∧
        c8 ℝ (C.toSimpleGraph.akK (fun v => (v.val : V3)))
          (C.toSimpleGraph.akK (fun v => (v.val : V3)) ∩
            intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E)))) ∧
        C.toSimpleGraph.akK (fun v => (v.val : V3)) ∩
            intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E))) =
          {((e 0).val : V3), ((e (Fin.last (n + 1))).val : V3)} ∧
        ∀ v w : C, C.toSimpleGraph.Adj v w ↔ ∃ i : Fin (n + 1),
          (e i.castSucc = v ∧ e i.succ = w) ∨
          (e i.castSucc = w ∧ e i.succ = v)) ∨
      (∃ (n : ℕ) (P : Polygon V3 (n + 3)), Function.Injective P ∧ P.vH ∧
        P.boundary ℝ = C.toSimpleGraph.akK (fun v => (v.val : V3)) ∧
        P.boundary ℝ ⊆ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))))) ∧
    ∀ a : Finset E, a ⊆ s → a.card = 2 →
    ∀ C : G.lJ.pZ.ConnectedComponent,
      let d := C.toSimpleGraph.akK (fun v => (v.val : V3))
      ∀ p : Fin 2 → V3, p 0 ≠ p 1 →
        c8 ℝ d {p 0, p 1} →
        d ∩ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E))) = {p 0, p 1} →
        (∀ i, p i ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (a : Set E)))) →
        ∀ O : Set V3, IsOpen O → d ⊆ O →
          ∃ (R : Set V3) (B : Fin 2 → OpenPartialHomeomorph V3 V3)
            (V : Fin 2 → Set V3) (T : Set V3) (b : I ≃ₜ d)
            (iG : ↥(dO.oN ×ˢ I) ≃ₜ T),
            IsClosed R ∧ d ⊆ R ∧ d ∩ frontier R = {p 0, p 1} ∧
            d \ {p 0, p 1} ⊆ interior R ∧
            (∀ i, B i ∈ jz V3 ∧ p i ∈ (B i).source ∧
              (B i).source ⊆ O ∩ interior J.space ∧ B i (p i) = 0) ∧
            Pairwise (fun i j => Disjoint (B i).source (B j).source) ∧
            (∀ i x, x ∈ (B i).source →
              (x ∈ convexHull ℝ (A '' (s : Set E)) ↔ B i x 0 = 0 ∧ 0 ≤ B i x 2)) ∧
            (∀ i x, x ∈ (B i).source → (x ∈ M.space ↔ B i x 1 = 0)) ∧
            (∀ i, IsOpen (V i) ∧ p i ∈ V i ∧ V i ⊆ (B i).source ∩ (O ∩ interior J.space) ∧
              (∀ x ∈ V i, x ∈ R ↔ 0 ≤ B i x 2) ∧
              (∀ x ∈ V i, x ∈ frontier R ↔ B i x 2 = 0)) ∧
            T ⊆ R ∩ (O ∩ interior J.space) ∧ T ⊆ (⋃ i, V i) ∪ interior R ∧
            b.f8 ∧ (b ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : V3) = p 0 ∧
            (b ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : V3) = p 1 ∧ iG.f8 ∧
            (∀ t : I, (iG ⟨((0, 0), t), dO.axu 0 false
              (left_mem_segment ℝ _ _), t.property⟩ : V3) = b t) ∧
            (∀ x : ↥(dO.oN ×ˢ I),
              (x : P2 × ℝ).1 ∈ dO.alP 0 ↔
                (iG x : V3) ∈ convexHull ℝ (A '' (s : Set E))) ∧
            (∀ x : ↥(dO.oN ×ˢ I),
              (x : P2 × ℝ).1 ∈ dO.alP 1 ↔ (iG x : V3) ∈ M.space) ∧
            (∀ x : ↥(dO.oN ×ˢ I),
              (iG x : V3) ∈ frontier R ↔ (x : P2 × ℝ).2 = 0 ∨ (x : P2 × ℝ).2 = 1) ∧
            (∀ z : ↥(dO.oN ×ˢ I),
              (z : P2 × ℝ).1 ∈ dO.alP 0 →
              ((z : P2 × ℝ).2 = 0 ∨ (z : P2 × ℝ).2 = 1) →
              (iG z : V3) ∈ convexHull ℝ (A '' (a : Set E))) ∧
            (∀ F : V3 → P2,
              (∀ y ∈ convexHull ℝ (A '' (a : Set E)), (F y).2 = 0) →
              ∀ z : ↥(dO.oN ×ˢ I),
                (z : P2 × ℝ).1 ∈ dO.alP 0 →
                ((z : P2 × ℝ).2 = 0 ∨ (z : P2 × ℝ).2 = 1) →
                (F (iG z)).2 = 0) ∧
            (∃ i, Q.symm '' d ⊆ dQ '' S i ∧
              ∀ j, j ≠ i → Disjoint (Q.symm '' T) (dQ '' S j)) := by
  classical
  obtain ⟨J, P, P₀, H, M, G, dQ, W, hbase, eSb⟩ :=
    aawD
      S sS hdisjoint he K hK g hgc hgi hSV hs hs3 alO k9 Q hQ A hmap hA hD hSD hε
  refine ⟨J, P, P₀, H, M, G, dQ, W, hbase, ?_⟩
  intro a hat ha2 C
  dsimp only
  intro p hpne hd cW cwt O hO hdO
  let t := s.image A
  let c := a.image A
  have hAi : InjOn A (convexHull ℝ (s : Set E)) := by
    intro x hx y hy hxy
    exact hgi (K.convexHull_subset_space hs hx) (K.convexHull_subset_space hs hy)
      (Q.injOn (hmap hx) (hmap hy) ((hA hx).trans (hxy.trans (hA hy).symm)))
  have kc8 : InjOn A (s : Set E) := hAi.mono (subset_convexHull ℝ _)
  have ht : AffineIndependent ℝ ((↑) : t → V3) := by
    change AffineIndependent ℝ ((↑) : ↥(t : Set V3) → V3)
    rw [show (t : Set V3) = A '' (s : Set E) by simp only [t, Finset.coe_image]]
    exact gRh K g hgi hs Q A hmap hA
  have ht3 : t.card = 3 := (Finset.card_image_iff.mpr kc8).trans hs3
  have hc2 : c.card = 2 := (Finset.card_image_iff.mpr (kc8.mono hat)).trans ha2
  have hct : c ⊆ t := Finset.image_subset_image hat
  have kS :
      C.toSimpleGraph.akK (fun v => (v.val : V3)) ∩
        intrinsicFrontier ℝ (convexHull ℝ (t : Set V3)) ⊆
          intrinsicInterior ℝ (convexHull ℝ (c : Set V3)) := by
    intro x hx
    have he : x ∈ ({p 0, p 1} : Set V3) := cW.subset (by
      simpa only [t, Finset.coe_image] using hx)
    rcases he with rfl | he
    · simpa only [c, Finset.coe_image] using cwt 0
    · have he' : x = p 1 := he
      simpa only [he', c, Finset.coe_image] using cwt 1
  obtain ⟨U, hU, hdU, aawN⟩ :=
    aapU t c ht ht3 hct hc2 kS
  obtain ⟨R, B, V, T, b, iG, hR, hdR, hdF, b9S, hB, hdis, hBT, hBM, hV,
      hT, hcover, hb, hb0, hb1, ajU, mJ, egn, e0N, afW, bb2⟩ :=
    eSb C p hpne hd cW (O ∩ U) (hO.inter hU) (fun x hx => ⟨hdO hx, hdU hx⟩)
  have adp (i : Fin 2) (y : V3) (hy : y ∈ (B i).source) :
      y ∈ convexHull ℝ (t : Set V3) ↔ B i y 0 = 0 ∧ 0 ≤ B i y 2 := by
    simpa only [t, Finset.coe_image] using hBT i y hy
  have rP (z : ↥(dO.oN ×ˢ I))
      (eBR : (z : P2 × ℝ).1 ∈ dO.alP 0)
      (hz : (z : P2 × ℝ).2 = 0 ∨ (z : P2 × ℝ).2 = 1) :
      (iG z : V3) ∈ convexHull ℝ (A '' (a : Set E)) := by
    have hf := aapX t ht ht3 iG B
      (fun i => (hB i).1) adp V
      (fun i x hx => ((hV i).2.2.1 hx).1) hcover
      (fun i => (hV i).2.2.2.2) afW z hz
      (by simpa only [t, Finset.coe_image] using (egn z).mp eBR)
    have hu : (iG z : V3) ∈ U := (hT (iG z).property).2.1.2
    simpa only [c, Finset.coe_image] using (aawN _ hu).mp hf
  refine ⟨R, B, V, T, b, iG, hR, hdR, hdF, b9S, ?_, hdis, hBT, hBM,
    ?_, ?_, hcover, hb, hb0, hb1, ajU, mJ, egn, e0N, afW,
    rP, ?_, bb2⟩
  · intro i
    exact ⟨(hB i).1, (hB i).2.1,
      fun x hx => ⟨((hB i).2.2.1 hx).1.1, ((hB i).2.2.1 hx).2⟩,
      (hB i).2.2.2⟩
  · intro i
    obtain ⟨hi, hpi, hVi, hRi, hFi⟩ := hV i
    exact ⟨hi, hpi, fun x hx => ⟨(hVi hx).1, (hVi hx).2.1.1, (hVi hx).2.2⟩,
      hRi, hFi⟩
  · exact fun x hx => ⟨(hT hx).1, (hT hx).2.1.1, (hT hx).2.2⟩
  · exact fun F hF z eBR hz => hF _ (rP z eBR hz)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
def eBP {X : Type*} [Qb X]
    (Q : Qa X V3) (S t : Set X) (T : Set V3) : Prop :=
  ∃ G : SimplicialComplex ℝ V3,
    G.faces.Finite ∧ G.space ⊆ T ∩ Q.target ∧
    (∀ a ∈ G.faces, a.card ≤ 2) ∧ Q.symm '' G.space = S ∩ t ∧
    (∀ v : G.vertices, (v : V3) ∈ intrinsicInterior ℝ T →
      (G.lJ.pZ.neighborSet v).ncard = 2) ∧
    (∀ v : G.vertices, (v : V3) ∉ intrinsicInterior ℝ T →
      (G.lJ.pZ.neighborSet v).ncard = 1) ∧
    (G.space ∩ intrinsicFrontier ℝ T).Finite ∧
    ∀ w ∈ G.space ∩ intrinsicInterior ℝ T,
      ∀ O : Set V3, IsOpen O → w ∈ O →
        ∃ B : Qa V3 P3,
          w ∈ B.source ∧ B.source ⊆ O ∧ B w = 0 ∧
          k7 B B.source ∧
          k7 B.symm B.target ∧
          (∀ x ∈ B.source, Q.symm x ∈ S ↔ (B x).2 = 0) ∧
          ∀ x ∈ B.source, x ∈ T ↔ (B x).1.1 = 0
theorem eBP.mFR
    {X : Type*} [Qb X]
    {Q : Qa X V3} {S t : Set X} {T : Set V3}
    (h : eBP Q S t T) (H : X ≃ₜ X)
    {W : Set X} (hW : IsOpen W) (htW : t ⊆ W) (hfix : EqOn H id W) :
    eBP Q (H '' S) t T := by
  obtain ⟨G, hG, hGT, hGc, aar, hi, he, hf, mD⟩ := h
  obtain ⟨hp, hc⟩ := qO8 Q H G
    (hGT.trans inter_subset_right) aar hW htW hfix mD
  exact ⟨G, hG, hGT, hGc, hp, hi, he, hf, hc⟩
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
noncomputable def b3m {X : Type*} [Qb X]
    (S B F : Set X) : ℕ :=
  (connectedComponentIn (S ∩ F) '' (S ∩ F)).ncard -
    (connectedComponentIn (S ∩ B) '' (S ∩ F)).ncard
theorem kf5
    {X γ : Type*} [Qb X] [Finite γ]
    {A : Set X} (P : γ → Set X)
    (hclosed : ∀ c, IsClosed (P c)) (hconn : ∀ c, IsConnected (P c))
    (hdis : Pairwise fun c d => Disjoint (P c) (P d)) (hcover : (⋃ c, P c) = A)
    (c : γ) {x : X} (hx : x ∈ P c) : connectedComponentIn A x = P c := by
  have hsub (d : γ) : P d ⊆ A := (subset_iUnion P d).trans hcover.subset
  have hxA := hsub c hx
  obtain ⟨d,hd,_⟩ := (isConnected_connectedComponentIn_iff.mpr hxA).cDW
    P hclosed hdis
      ((connectedComponentIn_subset A x).trans hcover.symm.subset)
  have hdc : d = c := by
    by_contra hn
    exact disjoint_left.mp (hdis hn) (hd (mem_connectedComponentIn hxA)) hx
  subst d
  exact Subset.antisymm hd ((hconn c).isPreconnected.subset_connectedComponentIn hx (hsub c))
theorem kf3
    {X γ ρ : Type*} [Qb X] [Finite γ] [Finite ρ]
    {S B F : Set X} (P : γ → Set X) (rim : ρ → Set X) (owner : ρ → γ)
    (a98 : ∀ c, IsClosed (P c)) (bUU : ∀ c, IsConnected (P c))
    (aLv : Pairwise fun c d => Disjoint (P c) (P d))
    (a38 : (⋃ c, P c) = S ∩ B)
    (dtO : ∀ j, IsClosed (rim j)) (cwJ : ∀ j, IsConnected (rim j))
    (cwK : Pairwise fun j k => Disjoint (rim j) (rim k))
    (bG3 : (⋃ j, rim j) = S ∩ F) (ayR : ∀ j, rim j ⊆ P (owner j)) :
    b3m S B F = Nat.card ρ - (Set.range owner).ncard := by
  classical
  have d9e := kf5 P a98 bUU aLv a38
  have qW0 := kf5 rim dtO cwJ cwK bG3
  have bOZ : Function.Injective P := by
    intro c d heq
    by_contra hn
    obtain ⟨x,hx⟩ := (bUU c).nonempty
    exact disjoint_left.mp (aLv hn) hx (heq ▸ hx)
  have mMc : Function.Injective rim := by
    intro j k heq
    by_contra hn
    obtain ⟨x,hx⟩ := (cwJ j).nonempty
    exact disjoint_left.mp (cwK hn) hx (heq ▸ hx)
  have fq : connectedComponentIn (S ∩ F) '' (S ∩ F) = Set.range rim := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp (bG3.symm.subset hx)
      exact ⟨j,(qW0 j hj).symm⟩
    · rintro _ ⟨j,rfl⟩
      obtain ⟨x,hx⟩ := (cwJ j).nonempty
      exact ⟨x,bG3.subset (mem_iUnion.mpr ⟨j,hx⟩),qW0 j hx⟩
  have aiE : connectedComponentIn (S ∩ B) '' (S ∩ F) = P '' Set.range owner := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp (bG3.symm.subset hx)
      exact ⟨owner j,mem_range_self j,(d9e (owner j) (ayR j hj)).symm⟩
    · rintro _ ⟨c,⟨j,rfl⟩,rfl⟩
      obtain ⟨x,hx⟩ := (cwJ j).nonempty
      exact ⟨x,bG3.subset (mem_iUnion.mpr ⟨j,hx⟩),d9e (owner j) (ayR j hx)⟩
  simp only [b3m,fq,aiE,ncard_range_of_injective mMc,
    ncard_image_of_injective _ bOZ]
theorem aaRN
    {X γ : Type*} [Qb X] [Finite γ]
    {S B F : Set X} (P : γ → Set X)
    (a98 : ∀ c, IsClosed (P c)) (bUU : ∀ c, IsConnected (P c))
    (aLv : Pairwise fun c d => Disjoint (P c) (P d))
    (a38 : (⋃ c, P c) = S ∩ B) (hF : IsClosed F) (hFB : F ⊆ B)
    (cW : ∀ c, IsPreconnected (P c ∩ F)) : b3m S B F = 0 := by
  classical
  let δ := {c : γ // (P c ∩ F).Nonempty}
  let rim : δ → Set X := fun c => P c.val ∩ F
  have cwK : Pairwise fun c d : δ => Disjoint (rim c) (rim d) := by
    intro c d hcd
    exact (aLv (fun h => hcd (Subtype.ext h))).mono inter_subset_left inter_subset_left
  have bG3 : (⋃ c, rim c) = S ∩ F := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨c,hc⟩ := mem_iUnion.mp hx
      exact ⟨(a38.subset (mem_iUnion.mpr ⟨c.val,hc.1⟩)).1,hc.2⟩
    · rintro x ⟨hxS,hxF⟩
      obtain ⟨c,hc⟩ := mem_iUnion.mp (a38.symm.subset ⟨hxS,hFB hxF⟩)
      exact mem_iUnion.mpr ⟨⟨c,x,hc,hxF⟩,hc,hxF⟩
  have heq := kf3 P rim Subtype.val
    a98 bUU aLv a38 (fun c => (a98 c.val).inter hF)
    (fun c => ⟨c.property,cW c.val⟩) cwK bG3 (fun _ => inter_subset_left)
  rw [heq,ncard_range_of_injective Subtype.val_injective,Nat.sub_self]
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem aaR1
    {ρ α β : Type*} (U : Set ρ) (old : ρ → α) (new : ρ → β)
    (abD : ∀ i ∈ U, ∀ j ∈ U, old i = old j ↔ new i = new j) :
    (old '' U).ncard = (new '' U).ncard := by
  classical
  let F : ∀ a ∈ old '' U, β := fun a ha => new (Classical.choose ha)
  have hF (a : α) (ha : a ∈ old '' U) : F a ha ∈ new '' U :=
    mem_image_of_mem new (Classical.choose_spec ha).1
  apply ncard_congr F hF
  · intro a b ha hb hab
    have heq := (abD _ (Classical.choose_spec ha).1 _ (Classical.choose_spec hb).1).mpr hab
    exact (Classical.choose_spec ha).2.symm.trans (heq.trans (Classical.choose_spec hb).2)
  · rintro _ ⟨i,hi,rfl⟩
    let ha : old i ∈ old '' U := mem_image_of_mem old hi
    refine ⟨old i,ha,?_⟩
    exact (abD _ (Classical.choose_spec ha).1 i hi).mp (Classical.choose_spec ha).2
theorem aaR2
    {X ρ η : Type*} [Qb X]
    (A B : η → Set X) (G : ∀ k, A k ≃ₜ B k)
    (side : ρ → η) (point : ρ → X)
    (hpoint : ∀ i, point i ∈ A (side i))
    (hfix : ∀ i, (G (side i) ⟨point i,hpoint i⟩ : X) = point i)
    (selected : Set η) :
    ((fun i => (side i,connectedComponentIn (A (side i)) (point i))) ''
      {i | side i ∈ selected}).ncard =
    ((fun i => (side i,connectedComponentIn (B (side i)) (point i))) ''
      {i | side i ∈ selected}).ncard := by
  classical
  let f : η → X → X := fun k x => if hx : x ∈ A k then (G k ⟨x,hx⟩ : X) else x
  have aeh (k : η) (x : A k) : f k x = (G k x : X) := by
    simp only [f,dif_pos x.property]
  have hfi (k : η) : InjOn (f k) (A k) := by
    intro x hx y hy hxy
    have heq : G k ⟨x,hx⟩ = G k ⟨y,hy⟩ := Subtype.ext
      ((aeh k ⟨x,hx⟩).symm.trans (hxy.trans (aeh k ⟨y,hy⟩)))
    exact congrArg Subtype.val ((G k).injective heq)
  have kL (k : η) : f k '' A k = B k := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [aeh k ⟨x,hx⟩]
      exact (G k ⟨x,hx⟩).property
    · intro y hy
      refine ⟨(G k).symm ⟨y,hy⟩,((G k).symm ⟨y,hy⟩).property,?_⟩
      rw [aeh,(G k).apply_symm_apply]
  have xO (i : ρ) :
      f (side i) '' connectedComponentIn (A (side i)) (point i) =
        connectedComponentIn (B (side i)) (point i) := by
    have h := (G (side i)).gRY (aeh (side i))
      subset_rfl (hpoint i)
    rwa [kL,aeh (side i) ⟨point i,hpoint i⟩,hfix i] at h
  apply aaR1
  intro i _ j _
  constructor
  · intro hij
    have hs := congrArg Prod.fst hij
    have hc := congrArg Prod.snd hij
    dsimp only at hs hc
    have hj := xO j
    rw [←hs] at hc hj
    apply Prod.ext hs
    have hcc := (xO i).symm.trans ((congrArg (fun C => f (side i) '' C) hc).trans hj)
    simpa only [hs] using hcc
  · intro hij
    have hs := congrArg Prod.fst hij
    have hc := congrArg Prod.snd hij
    dsimp only at hs hc
    have hj := xO j
    rw [←hs] at hc hj
    apply Prod.ext hs
    have heq := (xO i).trans (hc.trans hj.symm)
    have hcc := ((hfi (side i)).image_eq_image_iff
      (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)).mp heq
    simpa only [hs] using hcc
theorem qW6
    {X Y ρ η : Type*} [Qb X] [Qb Y]
    {K : Set X} {L : Set Y} (H : K ≃ₜ L) (f : X → Y)
    (hval : ∀ x : K, f x = (H x : Y))
    (A : η → Set X) (hAK : ∀ k, A k ⊆ K)
    (side : ρ → η) (point : ρ → X) (hpoint : ∀ i, point i ∈ A (side i))
    (selected : Set η) :
    ((fun i => (side i,connectedComponentIn (A (side i)) (point i))) ''
      {i | side i ∈ selected}).ncard =
    ((fun i => (side i,connectedComponentIn (f '' A (side i)) (f (point i)))) ''
      {i | side i ∈ selected}).ncard := by
  have hfi : InjOn f K := by
    intro x hx y hy hxy
    have heq : H ⟨x,hx⟩ = H ⟨y,hy⟩ := Subtype.ext
      ((hval ⟨x,hx⟩).symm.trans (hxy.trans (hval ⟨y,hy⟩)))
    exact congrArg Subtype.val (H.injective heq)
  let label := fun i => (side i,connectedComponentIn (A (side i)) (point i))
  let transport : η × Set X → η × Set Y := fun z => (z.1,f '' z.2)
  have hinj : InjOn transport (label '' {i | side i ∈ selected}) := by
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ hij
    have hs := congrArg Prod.fst hij
    have hc := congrArg Prod.snd hij
    change side i = side j at hs
    change (side i,connectedComponentIn (A (side i)) (point i)) =
      (side j,connectedComponentIn (A (side j)) (point j))
    apply Prod.ext hs
    exact (hfi.image_eq_image_iff ((connectedComponentIn_subset _ _).trans (hAK _))
      ((connectedComponentIn_subset _ _).trans (hAK _))).mp hc
  have himage : transport '' (label '' {i | side i ∈ selected}) =
      (fun i => (side i,connectedComponentIn (f '' A (side i)) (f (point i)))) ''
        {i | side i ∈ selected} := by
    rw [←image_comp]
    apply image_congr
    intro i _
    exact Prod.ext rfl (H.gRY hval (hAK _) (hpoint i))
  exact hinj.ncard_image.symm.trans (congrArg Set.ncard himage)
theorem aaR3
    {X E ι ρ η : Type*} [Qb X] [T2Space X]
    [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X (Fin 3 → ℝ)}
    (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hg : Geometry.e5 e g K.space) (hgi : InjOn g K.space)
    (A B : η → Set E) (hAK : ∀ k, A k ⊆ K.space) (hBK : ∀ k, B k ⊆ K.space)
    (G : ∀ k, A k ≃ₜ B k) (side : ρ → η) (point : ρ → X)
    (hpoint : ∀ i, point i ∈ g '' A (side i))
    (hfix : ∀ i (x : A (side i)), g x = point i → (G (side i) x : E) = x)
    (selected : Set η) :
    ((fun i => (side i,connectedComponentIn (g '' A (side i)) (point i))) ''
      {i | side i ∈ selected}).ncard =
    ((fun i => (side i,connectedComponentIn (g '' B (side i)) (point i))) ''
      {i | side i ∈ selected}).ncard := by
  classical
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp (K.adC hK)
  let J := hg.continuousOn.domRestrict.isClosedEmbedding
    (fun x y h => Subtype.ext (hgi x.property y.property h)) |>.isEmbedding.toHomeomorph
  let pr : K.space ≃ₜ (g '' K.space) :=
    J.trans (Homeomorph.setCongr (image_eq_range g K.space).symm)
  have hpr (x : K.space) : g x = (pr x : X) := rfl
  choose p hp anH using hpoint
  have nT (i : ρ) : (G (side i) ⟨p i,hp i⟩ : E) = p i :=
    hfix i ⟨p i,hp i⟩ (anH i)
  have hpB (i : ρ) : p i ∈ B (side i) := by
    rw [←nT i]
    exact (G (side i) ⟨p i,hp i⟩).property
  have z8 := qW6 pr g hpr A hAK side p hp selected
  have hsep := qW6 pr g hpr B hBK side p hpB selected
  have hcount := aaR2 A B G side p hp nT selected
  have heq := z8.symm.trans (hcount.trans hsep)
  simpa only [anH] using heq
theorem aaR4
    {X E ι ρ η : Type*} [Qb X] [T2Space X]
    [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X (Fin 3 → ℝ)}
    (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hg : Geometry.e5 e g K.space) (hgi : InjOn g K.space)
    (A B : η → Set E) (hAK : ∀ k, A k ⊆ K.space) (hBK : ∀ k, B k ⊆ K.space)
    {T : Set E} (hTK : T ⊆ K.space)
    (G : ∀ k, (A k ∩ T : Set E) ≃ₜ (B k ∩ T : Set E)) (f : η → E → E)
    (hval : ∀ k (x : (A k ∩ T : Set E)), (G k x : E) = f k x)
    (hsupport : ∀ k, EqOn (f k) id (A k \ g ⁻¹' interior (g '' T)))
    (side : ρ → η) (point : ρ → X)
    (hpoint : ∀ i, point i ∈ (g '' A (side i)) ∩ (g '' T))
    (fq : ∀ i, point i ∉ interior (g '' T)) (selected : Set η) :
    ((fun i => (side i,connectedComponentIn ((g '' A (side i)) ∩ (g '' T)) (point i))) ''
      {i | side i ∈ selected}).ncard =
    ((fun i => (side i,connectedComponentIn ((g '' B (side i)) ∩ (g '' T)) (point i))) ''
      {i | side i ∈ selected}).ncard := by
  have hinter (W : Set E) (hWK : W ⊆ K.space) :
      g '' (W ∩ T) = (g '' W) ∩ (g '' T) :=
    image_inter_on (fun x hx y hy hxy => hgi (hTK hx) (hWK hy) hxy)
  have hfix (i : ρ) (x : (A (side i) ∩ T : Set E)) (hx : g x = point i) :
      (G (side i) x : E) = x := by
    rw [hval]
    apply hsupport (side i)
    exact ⟨x.property.1,fun hn => fq i (hx ▸ hn)⟩
  have hout := aaR3 K hK hg hgi
    (fun k => A k ∩ T) (fun k => B k ∩ T)
    (fun k => inter_subset_left.trans (hAK k)) (fun k => inter_subset_left.trans (hBK k))
    G side point (fun i => (hinter _ (hAK _)).symm.subset (hpoint i)) hfix selected
  simpa only [hinter _ (hAK _),hinter _ (hBK _)] using hout
end PoincareMT.aY
end
section
open Set Geometry Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aavD
    {E X ι κ : Type*} [Qc E] [Qf ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hS : ∀ i, S i ⊆ g '' K.space)
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (x : X) (hx : x ∈ (g '' convexHull ℝ (t : Set E)) ∩ (⋃ i, S i))
    (cW : Disjoint
      (connectedComponentIn ((g '' convexHull ℝ (t : Set E)) ∩ (⋃ i, S i)) x)
      (g '' intrinsicFrontier ℝ (convexHull ℝ (t : Set E)))) :
    ∃ i D, D ⊆ interior (g '' convexHull ℝ (t : Set E)) ∧
      Nonempty (adW e D (S i)) ∧
      Disjoint (interior D) (⋃ j, S j) ∧ (interior D).Nonempty ∧
      ∀ y ∈ interior D,
        connectedComponentIn (⋃ j, S j)ᶜ y = interior D ∧
        closure (connectedComponentIn (⋃ j, S j)ᶜ y) = D := by
  obtain ⟨i,_,hi⟩ := aaQU
    he K hK g hg hgi S sS hS hdis ht ht4 x hx cW
  obtain ⟨b⟩ := bUI
    (dgI t (K.indep ht) ht4)
    (ContinuousLinearEquiv.refl ℝ V3) hg (K.convexHull_subset_space ht) hgi
  exact aaQL he S sS hdis b ⟨i,hi⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Sphere" => sphere (0 : V3) 1
theorem oG.aaQC
    {X E ι γ : Type*} [Qb X] [T2Space X] [Finite γ]
    [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {S B : Set X}
    (s : oG e S)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hB : IsClosed B) (P : γ → Set X) (hP : ∀ c, IsClosed (P c))
    (hdis : Pairwise fun c d => Disjoint (P c) (P d))
    (hcover : S ∩ B ⊆ ⋃ c, P c)
    (c : γ) (hcS : P c ⊆ S) (hcB : P c ⊆ B)
    {n : ℕ} (L : Polygon E (n + 3)) (hL : L.vH)
    (hLi : Function.Injective L) {g : E → X}
    (hg : e5 e g (L.boundary ℝ))
    (hgi : InjOn g (L.boundary ℝ))
    (cW : P c ∩ frontier B = g '' L.boundary ℝ)
    (hne : (P c \ g '' L.boundary ℝ).Nonempty) (hout : ¬ S ⊆ B) :
    ∃ d q : Set V3, c8 (ℝ × ℝ) d q ∧ d ⊆ Sphere ∧
      s.map '' d = P c ∧ s.map '' q = g '' L.boundary ℝ := by
  have hLS : g '' L.boundary ℝ ⊆ S :=
    cW.symm.subset.trans (inter_subset_left.trans hcS)
  obtain ⟨x,hxc,hxr⟩ := hne
  obtain ⟨m,R,d,hRi,hRe,hd,oL,hinter,lW⟩ :=
    s.mLZ he L hL hLi hg hgi hLS ⟨x,hcS hxc⟩ hxr
  have hdS (i : Fin 2) : d i ⊆ Sphere := by
    fin_cases i
    · exact subset_union_left.trans oL.subset
    · exact subset_union_right.trans oL.subset
  have hrS : R.boundary ℝ ⊆ Sphere := (hd 0).1.trans (hdS 0)
  have hsi : InjOn s.map Sphere := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x,hx⟩,s.map_eq ⟨y,hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  have aaQW : s.map '' Sphere = S := by
    apply Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩
      rw [s.map_eq ⟨y,hy⟩]
      exact (s.parametrization ⟨y,hy⟩).property
    · intro y hy
      refine ⟨s.parametrization.symm ⟨y,hy⟩,(s.parametrization.symm ⟨y,hy⟩).property,?_⟩
      rw [s.map_eq]
      exact congrArg Subtype.val (s.parametrization.apply_symm_apply ⟨y,hy⟩)
  have hdiff (i : Fin 2) : s.map '' (d i \ R.boundary ℝ) =
      (s.map '' d i) \ (g '' L.boundary ℝ) := by
    rw [←lW]
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨⟨z,hz.1,rfl⟩,?_⟩
      rintro ⟨w,hw,hwz⟩
      exact hz.2 (hsi (hrS hw) (hdS i hz.1) hwz ▸ hw)
    · rintro ⟨⟨z,hz,rfl⟩,hnot⟩
      exact ⟨z,⟨hz,fun hr => hnot ⟨z,hr,rfl⟩⟩,rfl⟩
  let D (b : Bool) := s.map '' d (if b then 1 else 0)
  have aaQX : D false ∪ D true = S := by
    change s.map '' d 0 ∪ s.map '' d 1 = S
    rw [←image_union,oL,aaQW]
  have e1L : D false ∩ D true = g '' L.boundary ℝ := by
    change s.map '' d 0 ∩ s.map '' d 1 = _
    rw [←image_inter_on (fun x hx y hy hxy => hsi (hdS 1 hx) (hdS 0 hy) hxy),
      hinter,lW]
  have cfZ (b : Bool) : IsConnected (D b \ g '' L.boundary ℝ) := by
    rw [←hdiff]
    exact (hd _).bnp.image s.map
      (s.afd.continuousOn.mono (sdiff_subset.trans (hdS _)))
  have gQ7 (b : Bool) : closure (D b \ g '' L.boundary ℝ) = D b := by
    let i : Fin 2 := if b then 1 else 0
    change closure ((s.map '' d i) \ g '' L.boundary ℝ) = s.map '' d i
    rw [←hdiff]
    apply Subset.antisymm
    · exact closure_minimal (image_mono sdiff_subset)
        (((hd i).isCompact.image_of_continuousOn
          (s.afd.continuousOn.mono (hdS i))).isClosed)
    · have hc : Qg s.map (closure (d i \ R.boundary ℝ)) := by
        rw [(hd i).closure_sdiff]
        exact s.afd.continuousOn.mono (hdS i)
      simpa only [(hd i).closure_sdiff] using hc.image_closure
  obtain ⟨b,hb⟩ := aaQD hB s.isCompact.isClosed
    P hP hdis hcover c hcS hcB cW ⟨x,hxc,hxr⟩ D aaQX e1L cfZ gQ7 hout
  exact ⟨d (if b then 1 else 0),R.boundary ℝ,hd _,hdS _,hb.symm,lW⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "Source" => SProd.sprod Disk (Icc (-1 : ℝ) 1)
theorem aaSy
    {X E ι : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {e : ι → OpenPartialHomeomorph X V3} {R S : Set X} {j : V2 → X}
    (P : uY e R j) (s : oG e S)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    {T : Set E} (hTK : T ⊆ K.space)
    (hP : MapsTo P.map Source (interior (g '' T))) (hS : S ⊆ g '' K.space)
    (k q : Bool → Set V3)
    (hk : ∀ b, c8 (ℝ × ℝ) (k b) (q b) ∧ k b ⊆ Sphere ∧
      s.map '' q b = P.aw0 b ∧ (s.map '' k b) ∩ P.wR = s.map '' q b) :
    ∃ f : V2 × ℝ → E, fF f Source ∧ InjOn f Source ∧
      MapsTo f Source K.space ∧ (∀ z ∈ Source, g (f z) = P.map z) ∧
      (∀ A : Set (V2 × ℝ), A ⊆ Source → f '' A = K.space ∩ g ⁻¹' (P.map '' A)) ∧
      ∀ b : Bool,
        let D := K.space ∩ g ⁻¹' (s.map '' k b)
        let I := if b then Icc (0 : ℝ) (1/2) else Icc (-(1/2 : ℝ)) 0
        let t := if b then (1/2 : ℝ) else -(1/2)
        let A := D ∪ f '' ((Disk ×ˢ {(0 : ℝ)}) ∪ (Rim ×ˢ I))
        let B := D ∪ f '' (Disk ×ˢ {t})
        ∃ h : E → E, fF h A ∧ InjOn h A ∧ h '' A = B ∧
          EqOn h id D ∧ EqOn h id (A \ g ⁻¹' interior (g '' T)) ∧
          (∀ x ∈ A, h x ∈ T ↔ x ∈ T) ∧
          (∃ G : (A ∩ T : Set E) ≃ₜ (B ∩ T : Set E),
            ∀ x : (A ∩ T : Set E), (G x : E) = h x) ∧
          ∀ (Z r : Set E), c8 (ℝ × ℝ) Z r → Z ⊆ A → Z ⊆ T →
            Disjoint (g '' r) (interior (g '' T)) →
            c8 (ℝ × ℝ) (h '' Z) r ∧ EqOn h id r ∧ h '' Z ⊆ T ∧
              (h '' Z) \ g ⁻¹' interior (g '' T) = Z \ g ⁻¹' interior (g '' T) ∧
              ((∀ x ∈ g '' Z,
                connectedComponentIn ((g '' A) ∩ (g '' T)) x = g '' Z) →
                ∀ x ∈ g '' (h '' Z),
                  connectedComponentIn ((g '' B) ∩ (g '' T)) x = g '' (h '' Z)) := by
  have hPK : MapsTo P.map Source (g '' K.space) :=
    fun _ hz => image_mono hTK (interior_subset (hP hz))
  obtain ⟨f,hf,hfi,hfK,hfg,o7,bxN⟩ :=
    P.aaSz s he K hK hg hgi hPK hS k q hk
  refine ⟨f,hf,hfi,hfK,hfg,o7,?_⟩
  intro b
  let D := K.space ∩ g ⁻¹' (s.map '' k b)
  let I := if b then Icc (0 : ℝ) (1/2) else Icc (-(1/2 : ℝ)) 0
  let t := if b then (1/2 : ℝ) else -(1/2)
  let C := (Disk ×ˢ {(0 : ℝ)}) ∪ (Rim ×ˢ I)
  let N := Disk ×ˢ {t}
  let A := D ∪ f '' C
  let B := D ∪ f '' N
  have aBf : C ⊆ Source := by
    rintro ⟨x,u⟩ (⟨hx,hu⟩ | ⟨hx,hu⟩)
    · exact ⟨hx,by rw [show u = 0 from hu]; norm_num⟩
    · refine ⟨sphere_subset_closedBall hx,?_⟩
      cases b <;> dsimp [I] at hu <;> constructor <;> linarith [hu.1,hu.2]
  have bqs : N ⊆ Source := by
    rintro ⟨x,u⟩ ⟨hx,hu⟩
    refine ⟨hx,?_⟩
    rw [show u = t from hu]
    cases b <;> norm_num [t]
  have hfint {z : V2 × ℝ} (hz : z ∈ Source) : g (f z) ∈ interior (g '' T) := by
    rw [hfg z hz]
    exact hP hz
  have hfT {z : V2 × ℝ} (hz : z ∈ Source) : f z ∈ T := by
    obtain ⟨x,hx,hxeq⟩ := interior_subset (hfint hz)
    exact (hgi (hTK hx) (hfK hz) hxeq) ▸ hx
  have hAK : A ⊆ K.space := union_subset inter_subset_left (by
    rintro _ ⟨z,hz,rfl⟩
    exact hfK (aBf hz))
  have hBK : B ⊆ K.space := union_subset inter_subset_left (by
    rintro _ ⟨z,hz,rfl⟩
    exact hfK (bqs hz))
  obtain ⟨_,_,_,H,hH,auH,hHD⟩ := bxN b
  obtain ⟨h,hh,hval⟩ := hH
  have b0b (x : A) : h x = (H x : E) := (hval x).symm
  have hinj : InjOn h A := by
    intro x hx y hy hxy
    have heq : H ⟨x,hx⟩ = H ⟨y,hy⟩ := Subtype.ext
      ((hval ⟨x,hx⟩).trans (hxy.trans (hval ⟨y,hy⟩).symm))
    exact congrArg Subtype.val (H.injective heq)
  have kL : h '' A = B := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [b0b ⟨x,hx⟩]
      exact (H ⟨x,hx⟩).property
    · intro y hy
      refine ⟨H.symm ⟨y,hy⟩,(H.symm ⟨y,hy⟩).property,?_⟩
      rw [b0b,H.apply_symm_apply]
  have hfix : EqOn h id D := by
    intro x hx
    exact (b0b ⟨x,Or.inl hx⟩).trans (auH ⟨x,hx⟩)
  have hsupport : EqOn h id (A \ g ⁻¹' interior (g '' T)) := by
    rintro x ⟨hx,hn⟩
    rcases hx with hx | ⟨z,hz,rfl⟩
    · exact hfix hx
    · exact (hn (hfint (aBf hz))).elim
  have hpres (x : E) (hx : x ∈ A) : h x ∈ T ↔ x ∈ T := by
    by_cases hxD : x ∈ D
    · rw [hfix hxD]
      rfl
    · have hxC : x ∈ f '' C := hx.resolve_left hxD
      have hxT : x ∈ T := by
        obtain ⟨z,hz,rfl⟩ := hxC
        exact hfT (aBf hz)
      have hhD : h x ∉ D := by
        rw [b0b ⟨x,hx⟩]
        exact fun h => hxD ((hHD ⟨x,hx⟩).mp h)
      have hhN : h x ∈ f '' N := (kL.subset (mem_image_of_mem h hx)).resolve_left hhD
      have hhT : h x ∈ T := by
        obtain ⟨z,hz,hzx⟩ := hhN
        exact hzx ▸ hfT (bqs hz)
      exact iff_of_true hhT hxT
  obtain ⟨G,hG⟩ := H.aaSA (fun x => by
    rw [hval x]
    exact hpres x x.property)
  refine ⟨h,hh,hinj,kL,hfix,hsupport,hpres,
    ⟨G,fun x => (hG x).trans (hval ⟨x,x.property.1⟩)⟩,?_⟩
  intro Z r hZ hZA hZT hr
  have a2N : EqOn h id r := by
    intro x hx
    exact hsupport ⟨hZA (hZ.1 hx),fun hn => disjoint_left.mp hr (mem_image_of_mem g hx) hn⟩
  have aNN : h '' r = r := by
    exact (image_congr a2N).trans (image_id r)
  have qXh := hZ.aqT hh hZA hinj
  rw [aNN] at qXh
  refine ⟨qXh,a2N,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (hpres x (hZA hx)).mpr (hZT hx)
  · apply Subset.antisymm
    · rintro y ⟨⟨x,hx,hxy⟩,hy⟩
      have hyD : y ∈ D := by
        rcases kL.subset ⟨x,hZA hx,hxy⟩ with hyD | ⟨z,hz,hzy⟩
        · exact hyD
        · exact (hy (hzy ▸ hfint (bqs hz))).elim
      have hxy' : x = y := hinj (hZA hx) (Or.inl hyD)
        (hxy.trans (hfix hyD).symm)
      exact ⟨hxy' ▸ hx,hy⟩
    · rintro x ⟨hx,hn⟩
      exact ⟨⟨x,hx,hsupport ⟨hZA hx,hn⟩⟩,hn⟩
  · exact aaSB K hK hg hgi hAK hBK hTK H
      b0b hpres hZA hZT
end PoincareMT.aY.uY
end
section
open Set
namespace PoincareMT.aY
theorem qWU
    {X γ : Type*} [Qb X] [Finite γ]
    {S B cap Q : Set X} (P : γ → Set X)
    (hP : ∀ c, IsClosed (P c))
    (hdis : Pairwise fun c d => Disjoint (P c) (P d))
    (hcover : S ∩ B ⊆ ⋃ c, P c) (hPS : ∀ c, P c ⊆ S)
    (c : γ) (hcap : IsClosed cap) (kS : cap ∩ S ⊆ P c)
    (hQ : IsConnected Q) (a1B : Q ⊆ (S ∪ cap) ∩ B) :
    ∃ d, Q ⊆ P d ∪ cap ∧ Q ∩ S ⊆ P d := by
  classical
  let A : γ → Set X := fun d => P d ∪ (if d = c then cap else ∅)
  have hAc (d : γ) : IsClosed (A d) := by
    dsimp only [A]
    split_ifs
    · exact (hP d).union hcap
    · exact (hP d).union isClosed_empty
  have mME (d : γ) : A d ∩ S ⊆ P d := by
    rintro x ⟨hx,hxS⟩
    rcases hx with hx | hx
    · exact hx
    · by_cases hdc : d = c
      · subst d
        exact kS ⟨by simpa using hx,hxS⟩
      · simpa [hdc] using hx
  have aSX : Pairwise fun d e => Disjoint (A d) (A e) := by
    intro d e hde
    apply disjoint_left.mpr
    intro x hxd hxe
    by_cases hxS : x ∈ S
    · exact disjoint_left.mp (hdis hde) (mME d ⟨hxd,hxS⟩) (mME e ⟨hxe,hxS⟩)
    · have hdc : d = c := by
        by_contra hn
        have hxP : x ∈ P d := by simpa [A,hn] using hxd
        exact hxS (hPS d hxP)
      have hec : e = c := by
        by_contra hn
        have hxP : x ∈ P e := by simpa [A,hn] using hxe
        exact hxS (hPS e hxP)
      exact hde (hdc.trans hec.symm)
  have fLU : Q ⊆ ⋃ d, A d := by
    intro x hx
    rcases a1B hx with ⟨hxS | aLX,hxB⟩
    · obtain ⟨d,hd⟩ := mem_iUnion.mp (hcover ⟨hxS,hxB⟩)
      exact mem_iUnion.mpr ⟨d,Or.inl hd⟩
    · exact mem_iUnion.mpr ⟨c,Or.inr (by simpa using aLX)⟩
  obtain ⟨d,hd,_⟩ := hQ.cDW A hAc aSX fLU
  refine ⟨d,?_,fun x hx => mME d ⟨hd hx.1,hx.2⟩⟩
  intro x hx
  rcases hd hx with hxP | aLX
  · exact Or.inl hxP
  · exact Or.inr (by split_ifs at aLX <;> simpa using aLX)
theorem aaRw
    {X γ : Type*} [Qb X] [Finite γ]
    {S B R cap ann : Set X} (P : γ → Set X)
    (hP : ∀ c, IsClosed (P c))
    (hdis : Pairwise fun c d => Disjoint (P c) (P d))
    (hcover : S ∩ B ⊆ ⋃ c, P c) (hPS : ∀ c, P c ⊆ S)
    (c : γ) (hR : R ⊆ S) (hcap : cap ⊆ B)
    (aaTl : ann ⊆ B) (aaTm : ann ⊆ R) (aaTn : ann ⊆ P c)
    (alI : R ∩ P c ⊆ ann) (kS : cap ∩ S ⊆ ann)
    (hclosed : IsClosed (cap ∪ ann)) (hconn : IsConnected (cap ∪ ann)) :
    ∀ x ∈ cap ∪ ann,
      connectedComponentIn ((R ∪ cap) ∩ B) x = cap ∪ ann := by
  classical
  let O := ⋃ d : {d : γ // d ≠ c}, P d
  have hO : IsClosed O := isClosed_iUnion_of_finite fun d => hP d
  have kO : Disjoint (cap ∪ ann) O := by
    apply disjoint_left.mpr
    intro x hx hxo
    obtain ⟨d,hd⟩ := mem_iUnion.mp hxo
    have hxa : x ∈ ann := by
      rcases hx with hx | hx
      · exact kS ⟨hx,hPS d hd⟩
      · exact hx
    exact disjoint_left.mp (hdis d.property) hd (aaTn hxa)
  have hsub : cap ∪ ann ⊆ (R ∪ cap) ∩ B := by
    rintro x (hx | hx)
    · exact ⟨Or.inr hx,hcap hx⟩
    · exact ⟨Or.inl (aaTm hx),aaTl hx⟩
  have dgM : (R ∪ cap) ∩ B ⊆ (cap ∪ ann) ∪ O := by
    rintro x ⟨hx | hx,hxB⟩
    · obtain ⟨d,hd⟩ := mem_iUnion.mp (hcover ⟨hR hx,hxB⟩)
      by_cases hdc : d = c
      · exact Or.inl (Or.inr (alI ⟨hx,hdc ▸ hd⟩))
      · exact Or.inr (mem_iUnion.mpr ⟨⟨d,hdc⟩,hd⟩)
    · exact Or.inl (Or.inl hx)
  intro x hx
  have aUm := hsub hx
  have hcc := isConnected_connectedComponentIn_iff.mpr aUm
  have aaTo := connectedComponentIn_subset ((R ∪ cap) ∩ B) x
  have hsplit := isPreconnected_iff_subset_of_disjoint_closed.mp hcc.isPreconnected
    (cap ∪ ann) O hclosed hO (aaTo.trans dgM)
    (by rw [disjoint_iff_inter_eq_empty.mp kO,inter_empty])
  have lU : connectedComponentIn ((R ∪ cap) ∩ B) x ⊆ cap ∪ ann := by
    rcases hsplit with h | h
    · exact h
    · exact (disjoint_left.mp kO hx (h (mem_connectedComponentIn aUm))).elim
  exact Subset.antisymm lU (hconn.isPreconnected.subset_connectedComponentIn hx hsub)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
theorem rrq
    {ι : Type*} (e : ι → OpenPartialHomeomorph X0 V3) (phi : C(H0, H0))
    {R : Set X0} (he : j3 e R) {cut a b : ℝ}
    (ha : cut < a) (hab : a < b) (hb : b < cut + p)
    (hreg : ∀ theta ∈ ({a, b} : Set ℝ), bVg e R phi (theta : C0)) :
    let q := aau phi
    let N := R ∩ q ⁻¹' AddCircle.nV p a b
    j3 e N ∧ frontier N = (N ∩ frontier R) ∪
      ((R ∩ q ⁻¹' {(a : C0)}) ∪ (R ∩ q ⁻¹' {(b : C0)})) := by
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  let : Fact (0 < p) := ⟨by norm_num⟩
  let q : C(R, C0) := (aau phi).comp
    ⟨Subtype.val, continuous_subtype_val⟩
  have hR : IsCompact R :=
    a09.of_isClosed_subset he.closed (subset_univ _)
  obtain ⟨hPL, cW⟩ := acr.m7S
    e he hR p q ha hab hb (fun theta ht x hx => by
      obtain ⟨d, ell, v, T, hd, hv, hxT, hz, hT, hq, _⟩ := (hreg theta ht).1 x hx
      exact ⟨d, ell, v, T, hd, hv, hxT, hz, hT, hq⟩)
    (fun theta ht x hxB hx => by
      obtain ⟨d, psi, ell, u, v, T, hd, hu, hv, huv, hxT, hlx, hpx, hT, hR, hB, hq, _⟩ :=
        (hreg theta ht).2 x hxB hx
      exact ⟨d, psi, ell, u, v, T, hd, hu, hv, huv, hxT, hlx, hpx, hT, hR, hB, hq⟩)
  have himage (S : Set C0) : Subtype.val '' (q ⁻¹' S) =
      R ∩ aau phi ⁻¹' S := by
    ext x
    exact ⟨fun ⟨y, hy, heq⟩ => heq ▸ ⟨y.property, hy⟩,
      fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩⟩
  rw [himage] at hPL
  rw [himage, himage] at cW
  refine ⟨hPL, cW.trans ?_⟩
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_insert_iff, mem_singleton_iff, mem_union]
  tauto
theorem ab30
    {ι κ : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {R : Set X0} (he : j3 e R) :
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      (∀ theta ∈ ({a, b} : Set ℝ), bVg e R phi (theta : C0)) ∧
      ∀ uv ∈ ({(a, b), (b, a + p)} : Set (ℝ × ℝ)),
        let q := aau phi
        let N := R ∩ q ⁻¹' AddCircle.nV p uv.1 uv.2
        j3 e N ∧ frontier N = (N ∩ frontier R) ∪
          ((R ∩ q ⁻¹' {(a : C0)}) ∪ (R ∩ q ⁻¹' {(b : C0)})) := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  obtain ⟨a, ha, b, hb, _, _, _, _, hreg⟩ :=
    ab3W e d hd phi jw he
  have ha0 : 0 < a := by linarith [ha.1]
  have hab : a < b := by linarith [ha.2, hb.1]
  have hbp : b < p := by linarith [hb.2]
  refine ⟨a, ha, b, hb, hreg, ?_⟩
  intro uv huv
  rcases huv with huv | huv
  · rw [show uv = (a, b) from huv]
    exact rrq e phi he ha0 hab (by simpa using hbp) hreg
  · rw [show uv = (b, a + p) from huv]
    have a2v (theta : ℝ) (ht : theta ∈ ({b, a + p} : Set ℝ)) :
        bVg e R phi (theta : C0) := by
      rcases ht with ht | ht
      · rw [show theta = b from ht]
        exact hreg b (Or.inr rfl)
      · rw [show theta = a + p from ht, AddCircle.coe_add_period]
        exact hreg a (Or.inl rfl)
    have h := rrq e phi he
      (show (a + b) / 2 < b by linarith) (show b < a + p by linarith)
      (show a + p < (a + b) / 2 + p by linarith) a2v
    simpa only [AddCircle.coe_add_period, union_comm] using h
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
private instance : Fact (0 < p) := ⟨by norm_num⟩
private theorem gYl {cut a b x y : ℝ}
    (ha : cut < a) (hb : b < cut + p) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (heq : (x : C0) = (y : C0)) : x = y := by
  let J := AddCircle.openPartialHomeomorphCoe p cut
  have h := congrArg J.symm heq
  change J.symm (J x) = J.symm (J y) at h
  rwa [J.left_inv ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩,
    J.left_inv ⟨ha.trans_le hy.1, hy.2.trans_lt hb⟩] at h
theorem ab4a
    {ι κ : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (j : V2 → X0) (hj : e5 e j D)
    {cut alpha beta aZj a b : ℝ}
    (aal : cut < alpha) (hab : alpha < beta) (aam : beta < cut + p)
    (ha : aZj < a) (horder : a < b) (hb : b < aZj + p)
    (fO : ∀ z ∈ D, rG phi (j z) ∈
      AddCircle.nV p alpha beta)
    (kJ : ∀ z ∈ D, wM phi (j z) ∈
      AddCircle.nV p a b)
    (theta : C0) (apq : ∀ z ∈ D, aau phi (j z) = theta)
    (i0G : ∀ z ∈ Q,
      rG phi (j z) ∈ ({(alpha : C0), (beta : C0)} : Set C0) ∨
      wM phi (j z) ∈ ({(a : C0), (b : C0)} : Set C0))
    (hinj : InjOn (fun z => q5 phi (j z)) Q) :
    let u : C(D, X0) := ⟨fun z => q5 phi (j z),
      (q5 phi).continuous.comp hj.continuousOn.domRestrict⟩
    ∃ (v w : V2 → ℝ) (q : V2 → X0)
      (E : D ≃ₜ (Icc alpha beta ×ˢ Icc a b)),
      fF v D ∧ fF w D ∧ E.f8 ∧
      (∀ z : D, (E z : ℝ × ℝ) = (v z, w z)) ∧
      e5 d q D ∧
      (∀ z ∈ D, Q0 (q z) = ((theta, (w z : C0)), (v z : C0))) ∧
      InjOn q D ∧ EqOn q (fun z => q5 phi (j z)) Q ∧
      ∃ qD : C(D, X0), (∀ z : D, qD z = q z) ∧
      ∃ H : u.HomotopyRel qD {z : D | (z : V2) ∈ Q},
        ∀ t z, (Q0 (H (t, z))).1.1 = theta ∧
          (Q0 (H (t, z))).2 ∈ AddCircle.nV p alpha beta ∧
          (Q0 (H (t, z))).1.2 ∈ AddCircle.nV p a b := by
  intro u
  obtain ⟨v0, w0, q0, hv0, hw0, cYo, hq0, ckM, fv7,
      q0D, rrN, ab4K, hH0⟩ := ab4L
    hd jw j hj aal hab.le aam ha horder.le hb fO kJ theta apq
  have rrO (z : V2) (hz : z ∈ Q) :
      (v0 z : C0) = rG phi (j z) ∧
      (w0 z : C0) = wM phi (j z) := by
    have h := ckM z (sphere_subset_closedBall hz)
    rw [fv7 hz] at h
    exact ⟨(congrArg Prod.snd h).symm, (congrArg (fun x => x.1.2) h).symm⟩
  have alO : ∀ z ∈ Q, v0 z ∈ ({alpha, beta} : Set ℝ) ∨
      w0 z ∈ ({a, b} : Set ℝ) := by
    intro z hz
    have hr := cYo z (sphere_subset_closedBall hz)
    have h := i0G z hz
    rw [← (rrO z hz).1, ← (rrO z hz).2] at h
    simp only [mem_insert_iff, mem_singleton_iff] at h ⊢
    rcases h with (h | h) | (h | h)
    · exact Or.inl (Or.inl (gYl aal aam hr.1 ⟨le_rfl, hab.le⟩ h))
    · exact Or.inl (Or.inr (gYl aal aam hr.1 ⟨hab.le, le_rfl⟩ h))
    · exact Or.inr (Or.inl (gYl ha hb hr.2 ⟨le_rfl, horder.le⟩ h))
    · exact Or.inr (Or.inr (gYl ha hb hr.2 ⟨horder.le, le_rfl⟩ h))
  have hri : InjOn (fun z => (v0 z, w0 z)) Q := by
    intro x hx y hy hxy
    apply hinj hx hy
    rw [← fv7 hx, ← fv7 hy]
    apply (Q0).injective
    rw [ckM x (sphere_subset_closedBall hx), ckM y (sphere_subset_closedBall hy)]
    have fxB : v0 x = v0 y := congrArg Prod.fst hxy
    have fJv : w0 x = w0 y := congrArg Prod.snd hxy
    rw [fxB, fJv]
  obtain ⟨E, hE, gOT⟩ := ab4M
    (fun z => (v0 z, w0 z)) (hv0.prod_mk hw0) hab horder
    (fun z hz => cYo z hz) alO hri
  obtain ⟨r, hr, aZA⟩ := hE
  let v : V2 → ℝ := fun z => (r z).1
  let w : V2 → ℝ := fun z => (r z).2
  have hv : fF v D :=
    hr.postcomp (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  have hw : fF w D :=
    hr.postcomp (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  have hEv (z : D) : (E z : ℝ × ℝ) = (v z, w z) := aZA z
  have hrange (z : V2) (hz : z ∈ D) : v z ∈ Icc alpha beta ∧ w z ∈ Icc a b := by
    have h := (E ⟨z, hz⟩).property
    rwa [hEv] at h
  have i0K : EqOn v v0 Q := by
    intro z hz
    exact (congrArg Prod.fst ((hEv ⟨z, sphere_subset_closedBall hz⟩).symm.trans (gOT ⟨z, hz⟩)))
  have gdp : EqOn w w0 Q := by
    intro z hz
    exact (congrArg Prod.snd ((hEv ⟨z, sphere_subset_closedBall hz⟩).symm.trans (gOT ⟨z, hz⟩)))
  let dKl : ℝ := AddCircle.equivIco p 0 theta
  have lX : (dKl : C0) = theta := AddCircle.coe_equivIco
  let q : V2 → X0 := fun z => (0, QuotientAddGroup.mk ![dKl, w z, v z])
  have biv (z : V2) : Q0 (q z) = ((theta, (w z : C0)), (v z : C0)) := by
    change (((dKl : C0), (w z : C0)), (v z : C0)) = _
    rw [lX]
  let linear : (ℝ × ℝ) →L[ℝ] V3 := ContinuousLinearMap.pi
    ![0, ContinuousLinearMap.snd ℝ ℝ ℝ, ContinuousLinearMap.fst ℝ ℝ ℝ]
  let lift : (ℝ × ℝ) →ᴬ[ℝ] ((Fin 0 ⊕ Fin 3) → ℝ) :=
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin 0) (Fin 3)
      (fun _ => ℝ)).symm.toContinuousAffineEquiv.toContinuousAffineMap.comp
      ((ContinuousAffineMap.const ℝ (ℝ × ℝ) (0 : Fin 0 → ℝ)).prod
        (linear.toContinuousAffineMap + ContinuousAffineMap.const ℝ (ℝ × ℝ) ![dKl, 0, 0]))
  have hq : e5 d q D := by
    apply (hd.cxg ((hv.prod_mk hw).postcomp lift)).congr
    intro z hz
    apply Prod.ext
    · rfl
    · apply congrArg QuotientAddGroup.mk
      funext i
      fin_cases i
      · change 0 + dKl = dKl
        exact zero_add _
      · change w z + 0 = w z
        exact add_zero _
      · change v z + 0 = v z
        exact add_zero _
  have hqi : InjOn q D := by
    intro x hx y hy hxy
    have hc := congrArg Q0 hxy
    rw [biv, biv] at hc
    have fxB := gYl aal aam (hrange x hx).1 (hrange y hy).1
      (congrArg Prod.snd hc)
    have fJv := gYl ha hb (hrange x hx).2 (hrange y hy).2
      (congrArg (fun z => z.1.2) hc)
    apply congrArg Subtype.val (E.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) ?_)
    apply Subtype.ext
    rw [hEv, hEv, fxB, fJv]
  have bj8 : EqOn q (fun z => q5 phi (j z)) Q := by
    intro z hz
    rw [← fv7 hz]
    apply (Q0).injective
    rw [biv, ckM z (sphere_subset_closedBall hz), i0K hz, gdp hz]
  let vc : C(D, ℝ) := ⟨fun z => v z, hv.continuousOn.domRestrict⟩
  let wc : C(D, ℝ) := ⟨fun z => w z, hw.continuousOn.domRestrict⟩
  let v0c : C(D, ℝ) := ⟨fun z => v0 z, hv0.continuousOn.domRestrict⟩
  let w0c : C(D, ℝ) := ⟨fun z => w0 z, hw0.continuousOn.domRestrict⟩
  let qD : C(D, X0) := ⟨fun z => q z, hq.continuousOn.domRestrict⟩
  let mix (f g : C(D, ℝ)) : C(unitInterval × D, ℝ) :=
    ⟨fun z => (1 - (z.1 : ℝ)) * f z.2 + (z.1 : ℝ) * g z.2, by fun_prop⟩
  let G : C(unitInterval × D, X0) := ⟨fun z => (Q0).symm
    ((theta, ((mix w0c wc z : ℝ) : C0)), ((mix v0c vc z : ℝ) : C0)), by fun_prop⟩
  have czX (t : unitInterval) (z : D) : Q0 (G (t, z)) =
      ((theta, ((mix w0c wc (t, z) : ℝ) : C0)), ((mix v0c vc (t, z) : ℝ) : C0)) :=
    (Q0).apply_symm_apply _
  let H1 : q0D.HomotopyRel qD {z : D | (z : V2) ∈ Q} := {
    toFun := G
    continuous_toFun := G.continuous
    map_zero_left := by
      intro z
      apply (Q0).injective
      rw [czX, rrN, ckM z z.property]
      simp only [mix, ContinuousMap.coe_mk, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      rfl
    map_one_left := by
      intro z
      apply (Q0).injective
      rw [czX]
      change _ = Q0 (q z)
      rw [biv]
      simp only [mix, ContinuousMap.coe_mk, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
      rfl
    prop' := by
      intro t z hz
      apply (Q0).injective
      change Q0 (G (t, z)) = Q0 (q0D z)
      rw [czX, rrN, ckM z z.property]
      have hm (f g : C(D, ℝ)) (heq : g z = f z) : mix f g (t, z) = f z := by
        dsimp [mix]
        rw [heq]
        ring
      rw [hm w0c wc (gdp hz), hm v0c vc (i0K hz)]
      rfl }
  have hH1 (t : unitInterval) (z : D) : (Q0 (H1 (t, z))).1.1 = theta ∧
      (Q0 (H1 (t, z))).2 ∈ AddCircle.nV p alpha beta ∧
      (Q0 (H1 (t, z))).1.2 ∈ AddCircle.nV p a b := by
    rw [show H1 (t, z) = G (t, z) from rfl, czX]
    refine ⟨rfl, ⟨mix v0c vc (t, z), ?_, rfl⟩, ⟨mix w0c wc (t, z), ?_, rfl⟩⟩
    · exact (convex_Icc alpha beta) (cYo z z.property).1 (hrange z z.property).1
        (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
    · exact (convex_Icc a b) (cYo z z.property).2 (hrange z z.property).2
        (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
  refine ⟨v, w, q, E, hv, hw, ⟨r, hr, aZA⟩, hEv, hq, fun z _ => biv z,
    hqi, bj8, qD, fun _ => rfl, ab4K.trans H1, ?_⟩
  intro t z
  rw [ContinuousMap.HomotopyRel.trans_apply]
  split
  · exact hH0 _ z
  · exact hH1 _ z
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "V2" => (Fin 2 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => (Set.ofPred (fun z : Disk => (z : V2) ∈ sphere (0 : V2) 1))
local notation "Q0" => afz.trans ahg
theorem ab4W
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {j q : V2 → X0} (hj : e5 e j Disk)
    (hq : e5 d q Disk)
    {v : C(Disk, X0)} (hv : ∀ z : Disk, q z = v z)
    (zW : ∀ z : Disk, (Q0 (v z)).1.1 =
      (Q0 (q5 phi (j z))).1.1)
    (H : (⟨fun z : Disk => q5 phi (j z),
      (q5 phi).continuous.comp hj.continuousOn.domRestrict⟩ :
      C(Disk, X0)).HomotopyRel v Rim) :
    ∃ w : V2 → V3, fF w Disk ∧
      (∀ z : Disk, w z 0 = 0) ∧
      (∀ z : Disk, z ∈ Rim → w z = 0) ∧
      ∀ z : Disk, aOP
        (w z, q5 phi (j z)) = q z := by
  classical
  let P : C(X0, C0 × C0) := ⟨fun x => ((Q0 x).1.2, (Q0 x).2), by fun_prop⟩
  obtain ⟨W, hW, aRb⟩ := buA.naw p
    (H.compContinuousMap P)
  let w : V2 → V3 := fun x =>
    if hx : x ∈ Disk then ![0, (W ⟨x, hx⟩).1, (W ⟨x, hx⟩).2] else 0
  have a94 (z : Disk) : w z = ![0, (W z).1, (W z).2] := by
    simp only [w, dif_pos z.property]
  have hwc : Qg w Disk := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h : Continuous (fun z : Disk => ![(0 : ℝ), (W z).1, (W z).2]) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_const
      · exact W.continuous.fst
      · exact W.continuous.snd
    exact h.congr (fun z => (a94 z).symm)
  have bWy (z : Disk) : aOP
      (w z, q5 phi (j z)) = q z := by
    apply (Q0).injective
    rw [c5Y, hv, a94]
    have hsum :
        ((Q0 (q5 phi (j z))).1.2 + ((W z).1 : C0),
          (Q0 (q5 phi (j z))).2 + ((W z).2 : C0)) =
        ((Q0 (v z)).1.2, (Q0 (v z)).2) := by
      have h := hW z
      change buA.quotientMap p (W z) =
        ((Q0 (v z)).1.2, (Q0 (v z)).2) -
          ((Q0 (q5 phi (j z))).1.2,
            (Q0 (q5 phi (j z))).2) at h
      change ((Q0 (q5 phi (j z))).1.2,
        (Q0 (q5 phi (j z))).2) +
        buA.quotientMap p (W z) = _
      rw [h]
      abel
    change (((Q0 (q5 phi (j z))).1.1 + ((0 : ℝ) : C0),
      (Q0 (q5 phi (j z))).1.2 + ((W z).1 : C0)),
      (Q0 (q5 phi (j z))).2 + ((W z).2 : C0)) = _
    have fO := congrArg (fun x : C0 × C0 => x.1) hsum
    have hlast := congrArg (fun x : C0 × C0 => x.2) hsum
    have agG : (Q0 (q5 phi (j z))).1.1 + ((0 : ℝ) : C0) =
        (Q0 (v z)).1.1 := by simpa using (zW z).symm
    exact Prod.ext (Prod.ext agG fO) hlast
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    arl (ι := Fin 2)
  have hjK : e5 e j K.space := by simpa only [hKs] using hj
  have hqK : e5 d q K.space := by simpa only [hKs] using hq
  have blT := hd.i0e K hK
    (jw.cWY K hK hjK) hqK w
    (by simpa only [hKs] using hwc)
    (fun x hx => bWy ⟨x, hKs.subset hx⟩)
  refine ⟨w, by simpa only [hKs] using blT, ?_, ?_, bWy⟩
  · intro z
    rw [a94]
    rfl
  · intro z hz
    rw [a94, aRb z hz]
    ext i
    fin_cases i <;> rfl
theorem rrS
    (u v : C(Disk, C0)) {cut alpha beta : ℝ}
    (aal : cut < alpha) (_hab : alpha ≤ beta) (aam : beta < cut + p)
    (hu : ∀ z : Disk, u z ∈ AddCircle.nV p alpha beta)
    (hv : ∀ z : Disk, v z ∈ AddCircle.nV p alpha beta)
    (w : C(Disk, ℝ))
    (hw : ∀ z : Disk, (w z : C0) = v z - u z)
    (hzero : ∀ z : Disk, z ∈ Rim → w z = 0) :
    let J := AddCircle.openPartialHomeomorphCoe p cut
    ∀ z : Disk,
      w z = J.symm (v z) - J.symm (u z) ∧
        J.symm (u z) + w z ∈ Icc alpha beta := by
  intro J
  let : PreconnectedSpace Disk := isPreconnected_iff_preconnectedSpace.mp
    (convex_closedBall (0 : V2) 1).isPreconnected
  have hsource (t : ℝ) (ht : t ∈ Icc alpha beta) : t ∈ J.source :=
    ⟨aal.trans_le ht.1, ht.2.trans_lt aam⟩
  have htarget (x : C0) (hx : x ∈ AddCircle.nV p alpha beta) : x ∈ J.target := by
    obtain ⟨t, ht, rfl⟩ := hx
    exact J.map_source (hsource t ht)
  have hlift (x : C0) (hx : x ∈ AddCircle.nV p alpha beta) :
      J.symm x ∈ Icc alpha beta ∧ ((J.symm x : ℝ) : C0) = x := by
    obtain ⟨t, ht, rfl⟩ := hx
    have htJ := J.left_inv (hsource t ht)
    change J.symm (t : C0) = t at htJ
    rw [htJ]
    exact ⟨ht, rfl⟩
  let U : C(Disk, ℝ) := ⟨fun z => J.symm (u z),
    J.continuousOn_symm.comp_continuous u.continuous
      (fun z => htarget _ (hu z))⟩
  let V : C(Disk, ℝ) := ⟨fun z => J.symm (v z),
    J.continuousOn_symm.comp_continuous v.continuous
      (fun z => htarget _ (hv z))⟩
  let D : C(Disk, ℝ) := w - (V - U)
  have hD (z : Disk) : (D z : C0) = 0 := by
    change ((w z - (V z - U z) : ℝ) : C0) = 0
    rw [AddCircle.coe_sub, AddCircle.coe_sub, hw z]
    change v z - u z -
      (((J.symm (v z) : ℝ) : C0) - ((J.symm (u z) : ℝ) : C0)) = 0
    rw [(hlift _ (hv z)).2, (hlift _ (hu z)).2, sub_self]
  let z0 : Disk := ⟨(1 : V2), by simp [mem_closedBall, dist_eq_norm]⟩
  have hz0 : z0 ∈ Rim := by change (1 : V2) ∈ sphere 0 1; simp
  have dAZ : v z0 = u z0 := by
    have h := hw z0
    rw [hzero z0 hz0, AddCircle.coe_zero] at h
    exact sub_eq_zero.mp h.symm
  have hD0 : D z0 = 0 := by
    change w z0 - (J.symm (v z0) - J.symm (u z0)) = 0
    rw [hzero z0 hz0, dAZ, sub_self, sub_self]
  intro z
  have hz : D z = 0 :=
    ((AddCircle.isCoveringMap_coe p).const_of_comp D.continuous
      (fun x y => (hD x).trans (hD y).symm) z z0).trans hD0
  have heq : w z = V z - U z := sub_eq_zero.mp hz
  refine ⟨heq, ?_⟩
  change U z + w z ∈ Icc alpha beta
  rw [heq, add_sub_cancel]
  exact (hlift _ (hv z)).1
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
theorem abZc
    (phi psi : C(H, H)) {A : Set X}
    (nT : ∀ x : H,
      ((aoO (Fin 1) (Fin 2) L).symm x : X) ∉ interior A → psi x = phi x)
    (u v : ℝ) : ∀ x ∈ Aᶜ, x ∈ wQ psi u v ↔ x ∈ wQ phi u v := by
  intro x hx
  by_cases hxR : x ∈ R
  · let xR : R := ⟨x, hxR⟩
    have hf := nT (aoO (Fin 1) (Fin 2) L xR)
      (by simpa only [Homeomorph.symm_apply_apply] using
        (fun h => hx (interior_subset h) : x ∉ interior A))
    rw [bw1 psi u v xR, bw1 phi u v xR]
    change (aKy (psi _)).2 ∈ _ ↔
      (aKy (phi _)).2 ∈ _
    rw [hf]
  · exact iff_of_false (fun h => hxR (a7n psi u v h))
      (fun h => hxR (a7n phi u v h))
theorem rpq
    {α : Type*} {e : α → Qa X V3}
    (phi psi : C(H, H)) {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (hold : j3 e (wQ phi b (a + p)))
    (hnew : j3 e (wQ psi a b))
    (cW : frontier (wQ psi a b) = (wQ psi a b ∩ frontier R) ∪
      (v7 psi (a : C) ∪ v7 psi (b : C)))
    {A : Set X} (hA : IsClosed A) (hAR : A ⊆ interior R)
    (nT : ∀ x : H,
      ((aoO (Fin 1) (Fin 2) L).symm x : X) ∉ interior A → psi x = phi x) :
    j3 e (wQ psi b (a + p)) := by
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  have hclosed := (bRh psi b (a + p)).isClosed
  apply rpo hnew.dHL hold hclosed
    isOpen_interior hA.isOpen_compl
  · intro x _
    by_cases hx : x ∈ interior R
    · exact Or.inl hx
    · exact Or.inr (fun h => hx (hAR h))
  · exact rpm psi ha hab hb cW
  · exact abZc phi psi nT b (a + p)
end PoincareMT.aY.acr
end
section
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem abU5
    {E α β : Type*} [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {e : α → Qa X V3} {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F : (ContinuousMap.id H).HomotopyRel phi B)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (q : E → R) (hq : Qg q K.space)
    (hqB : ∀ z ∈ K.space, (q z : X) ∈ frontier R)
    (akv : e5 e (fun z => (q z : X)) K.space)
    {w : E → ℝ} (hw : fF w K.space) :
    e5 e (fun z => dvc (w z, (q z : X))) K.space := by
  let f := acD (Fin 1) (Fin 2) L phi
  let F' := iZA (Fin 1) (Fin 2) L phi F
  have hfix (x : R) (hx : (x : X) ∈ frontier R) : f x = x :=
    (F'.fst_eq_snd hx).symm
  have hqd : e5 d (fun z => (q z : X)) K.space :=
    (jw.duM K hK q hq akv (fun _ _ => mem_univ _)).congr
      (fun z hz => congrArg Subtype.val (hfix (q z) (hqB z hz)))
  have b5g := rnu hd hqd hw
  let q' : E → R := fun z => ⟨dvc (w z, (q z : X)), (q z).property⟩
  have hq' : Qg q' K.space :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr b5g.continuousOn
  have cRT : MapsTo q' K.space ((Subtype.val : R → X) ⁻¹' frontier R) := by
    intro z hz
    have hb := hqB z hz
    change (dvc (w z, (q z : X))) ∈ frontier R
    change (q z : X) ∈ frontier (closedBall (0 : Fin 1 → ℝ) 1 ×ˢ Set.univ) at hb
    change dvc (w z, (q z : X)) ∈
      frontier (closedBall (0 : Fin 1 → ℝ) 1 ×ˢ Set.univ)
    rw [frontier_prod_univ_eq] at hb ⊢
    exact ⟨hb.1, mem_univ _⟩
  exact jw.iZB hfix K hK q' hq' cRT b5g
theorem ko1
    {E α β : Type*} [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {e : α → Qa X V3} {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (q : E → R) (hq : Qg q K.space)
    (akv : e5 e (fun z => (q z : X)) K.space)
    (c : ℝ)
    (ajN : ∀ z ∈ K.space,
      aZi phi (aoO (Fin 1) (Fin 2) L (q z)) ≠ (c : C)) :
    fF (fun z => (AddCircle.openPartialHomeomorphCoe p c).symm
      (aZi phi (aoO (Fin 1) (Fin 2) L (q z)))) K.space := by
  let A := AddCircle.openPartialHomeomorphCoe p c
  let Bc : Set ℝ := ((↑) : ℝ → C) ⁻¹' {(c : C)}ᶜ
  have hBc : IsOpen Bc := isClosed_singleton.isOpen_compl.preimage (AddCircle.continuous_mk' p)
  have hmod : k7 (toIcoMod (by norm_num : 0 < p) c) Bc :=
    gcM                         _ c hBc (fun _ h => h)
  have hqc : Continuous (fun z : K.space => (q z : X)) :=
    continuous_subtype_val.comp hq.domRestrict
  apply K.duf hK
  intro x
  obtain ⟨i, J, V, hJ, hJK, hV, hxV, hVJ, hqi, jU⟩ := akv.coordinates x
  have hxJ : (x : E) ∈ J.space := hVJ ⟨x, hxV, rfl⟩
  obtain ⟨T, w, hT, hxT, _, hw, hlift⟩ :=
    koV e d hd phi jw (q x) (e i)
      (fun j => jw.bh2.compatible j i) (hqi hxJ)
  let O : Set K.space := V ∩ (fun z : K.space => (q z : X)) ⁻¹'
    ((e i).source ∩ (e i) ⁻¹' interior T.space)
  have hO : IsOpen O := hV.inter
    (((e i).continuousOn.isOpen_inter_preimage (e i).open_source isOpen_interior).preimage hqc)
  obtain ⟨N, W, hN, hNK, hW, hxW, hWN, hNO⟩ :=
    K.a7f hK x hO ⟨hxV, hqi hxJ, hxT⟩
  have hNJ : N.space ⊆ J.space := by
    intro y hy
    exact hVJ ⟨⟨y, hNK hy⟩, (hNO hy).1, rfl⟩
  have hqT : MapsTo (fun z => e i (q z)) N.space T.space := by
    intro y hy
    exact interior_subset (hNO (show (⟨y, hNK hy⟩ : K.space) ∈
      Subtype.val ⁻¹' N.space from hy)).2.2
  have abU6 : fF (fun z => w (e i (q z))) N.space :=
    (hw.afb hT).comp (jU.restrict N hN hNJ) hqT
  have zW (y : E) (hy : y ∈ N.space) :
      aZi phi (aoO (Fin 1) (Fin 2) L (q y)) =
        (w (e i (q y)) : C) := hlift (q y) (hqi (hNJ hy)) (hqT hy)
  have abU7 : MapsTo (fun z => w (e i (q z))) N.space Bc := by
    intro y hy
    change (w (e i (q y)) : C) ≠ (c : C)
    rw [← zW y hy]
    exact ajN y (hNK hy)
  have hlocal := hmod.afH abU6 abU7
  have hfinal : fF (fun z => A.symm
      (aZi phi (aoO (Fin 1) (Fin 2) L (q z)))) N.space :=
    hlocal.congr (by
      intro y hy
      change toIcoMod _ c (w (e i (q y))) = A.symm
        (aZi phi (aoO (Fin 1) (Fin 2) L (q y)))
      rw [zW y hy]
      rfl)
  obtain ⟨M, hM, hMN, hMF⟩ := hfinal
  exact ⟨M, W, hM, hW, hxW, fun y hy => hMN.symm.subset (hWN hy), hMF⟩
theorem abU8
    (phi : C(H, H)) (a b : ℝ) (F : (ContinuousMap.id H).HomotopyRel phi B)
    (hab : a < b) (o8 : b < a + p)
    (x : ↥(wQ phi a b ∩ frontier R)) :
    let z := dJ0 phi a b F x
    let t := (gcP a b o8).symm z.2
    (fx1 phi a b F hab o8 x : X) =
      dvc
        ((dJ1 a b hab o8 t : ℝ) - (t : ℝ), (x : X)) := by
  intro z t
  let E := aoO (Fin 1) (Fin 2) L
  let J := aKy
  let w := (dJ1 a b hab o8 t : ℝ) - (t : ℝ)
  have ht : ((t : ℝ) : C) = z.2 :=
    congrArg Subtype.val ((gcP a b o8).apply_symm_apply z.2)
  have zW : J.symm (z.1.val, ((dJ1 a b hab o8 t : ℝ) : C)) =
      dvb (w, J.symm (z.1.val, z.2.val)) := by
    apply J.injective
    rw [J.apply_symm_apply, rnq, J.apply_symm_apply]
    apply Prod.ext
    · rfl
    · change ((dJ1 a b hab o8 t : ℝ) : C) = (z.2 : C) + (w : C)
      rw [← ht]
      change _ = _ + (((dJ1 a b hab o8 t : ℝ) - (t : ℝ) : ℝ) : C)
      rw [AddCircle.coe_sub]
      abel
  calc
    (fx1 phi a b F hab o8 x : X) =
        (E.symm (J.symm (z.1.val,
          ((dJ1 a b hab o8 t : ℝ) : C))) : X) := rfl
    _ = (E.symm (dvb (w, J.symm (z.1.val, z.2.val))) : X) := by rw [zW]
    _ = dvc (w, (x : X)) := by
      rw [rnt]
      congr 1
      exact Prod.ext rfl (congrArg Subtype.val ((dJ0 phi a b F).symm_apply_apply x))
theorem abU0
    {E α β : Type*} [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {e : α → Qa X V3} {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F : (ContinuousMap.id H).HomotopyRel phi B)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (q : E → ↥(wQ phi a b ∩ frontier R)) (hq : Qg q K.space)
    (akv : e5 e (fun z => (q z : X)) K.space) :
    e5 e
      (fun z => (fx1 phi a b F hab (by linarith) (q z) : X))
      K.space := by
  let o8 : b < a + p := by linarith
  let qR : E → R := fun z => ⟨q z, a7n phi a b (q z).property.1⟩
  have hqR : Qg qR K.space := by
    apply Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
    change ContinuousOn (fun z => (q z : X)) K.space
    exact continuous_subtype_val.comp_continuousOn hq
  let z := fun y => dJ0 phi a b F (q y)
  let t := fun y => (gcP a b o8).symm (z y).2
  have zW (y : E) :
      aZi phi (aoO (Fin 1) (Fin 2) L (qR y)) = (z y).2 := by
    apply gcI phi F
    exact (Set.ext_iff.mp (eja (Fin 1) (Fin 2) L)
      (qR y)).mpr (q y).property.2
  have abU9 (y : E) : (((t y : Icc a b) : ℝ) : C) = (z y).2 :=
    congrArg Subtype.val ((gcP a b o8).apply_symm_apply (z y).2)
  have evm (y : E) : (AddCircle.openPartialHomeomorphCoe p 0).symm
      (aZi phi (aoO (Fin 1) (Fin 2) L (qR y))) = (t y : ℝ) := by
    rw [zW y, ← abU9 y]
    exact (AddCircle.openPartialHomeomorphCoe p 0).left_inv
      ⟨ha.trans_le (t y).property.1, by simpa only [zero_add] using (t y).property.2.trans_lt hb⟩
  have ht : fF (fun y => (t y : ℝ)) K.space :=
    (ko1 hd phi jw K hK qR hqR akv 0
      (by
        intro y _ hy
        have hm := (bw1 phi a b (qR y)).mp (q y).property.1
        rw [hy] at hm
        exact AddCircle.ko2 p ha hb hm)).congr
      (fun y _ => evm y)
  let l : ℝ →ᴬ[ℝ] ℝ :=
    (-(a + p - b) / (b - a) - 1) • ContinuousAffineMap.id ℝ ℝ +
      ContinuousAffineMap.const ℝ ℝ ((a + p - b) * (1 + a / (b - a)) + b)
  let w := fun y => (dJ1 a b hab o8 (t y) : ℝ) - (t y : ℝ)
  have hw : fF w K.space := (ht.postcomp l).congr (by
    intro y _
    rw [Function.comp_apply, show l (t y) =
      (-(a + p - b) / (b - a) - 1) * (t y : ℝ) +
        ((a + p - b) * (1 + a / (b - a)) + b) from rfl]
    change _ = (dJ1 a b hab o8 (t y) : ℝ) - (t y : ℝ)
    rw [m7Z]
    simp only [div_eq_mul_inv]
    ring)
  have b5g := abU5 hd phi jw F K hK qR hqR
    (fun y _ => (q y).property.2) akv hw
  exact b5g.congr (fun y _ =>
    (abU8 phi a b F hab o8 (q y)).symm)
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
local notation "Q" => aKy
local notation "E" => aoO (Fin 1) (Fin 2) L
private instance cp3 : Fact (0 < p) := ⟨by norm_num⟩
theorem abXE
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    {D S : Set X} (b : adW e D S) (hDR : D ⊆ interior R)
    (lower upper : ℝ) (jG : 0 < lower) (horder : lower ≤ upper)
    (j4 : upper < p)
    (fq : ∀ x ∈ S, aT3 phi x ∈
      ((↑) : ℝ → C) '' Icc lower upper) :
    ∃ (psi : C(H, H)) (T : phi.HomotopyRel psi B),
      aa8 e d (acD (Fin 1) (Fin 2) L psi) ∧
      (∀ (t : unitInterval) (x : H), ((E).symm x : X) ∉ interior D → T (t, x) = phi x) ∧
      (∀ (t : unitInterval) (x : H), (Q (T (t, x))).1 = (Q (phi x)).1) ∧
      psi ⁻¹' B = phi ⁻¹' B ∧
      (∀ x : H, ((E).symm x : X) ∈ D →
        aZi psi x ∈ ((↑) : ℝ → C) '' Icc lower upper) ∧
      ∀ theta : C, theta ∉ ((↑) : ℝ → C) '' Icc lower upper →
        v7 psi theta = v7 phi theta \ D := by
  let f : C(X, H) := phi.comp ((⟨E, (E).continuous⟩ : C(R, H)).comp kpn)
  have hf (x : R) : f x = phi (E x) := by
    change phi (E (kpn (x : X))) = _
    rw [roP]
  let q : C({x : D | (x : X) ∈ S}, C) :=
    ⟨fun x => (Q (f x)).2, by fun_prop⟩
  obtain ⟨boundary, jWd, cFa⟩ :=
    AddCircle.m8M p q lower upper jG j4 (by
      intro x
      have hxR : (x.val : X) ∈ R := interior_subset (hDR x.val.property)
      change (Q (f (⟨x.val, hxR⟩ : R))).2 ∈ _
      rw [hf]
      change aZi phi (E ⟨x.val, hxR⟩) ∈ _
      rw [← dhQ]
      exact fq x x.property)
  obtain ⟨g, W, dEW, m8N, cDv⟩ :=
    abXI b f boundary jWd lower upper horder cFa
  let j : C(H, X) := ⟨fun x => ((E).symm x : X), by fun_prop⟩
  have hfj (x : H) : f (j x) = phi x := by
    change f ((E).symm x : X) = _
    rw [hf, (E).apply_symm_apply]
  let psi : C(H, H) := g.comp j
  have hB (x : H) (hx : x ∈ B) : j x ∉ interior D := by
    have hxF : j x ∈ frontier R := by
      apply (Set.ext_iff.mp
        (eja (Fin 1) (Fin 2) L) ((E).symm x)).mp
      simpa using hx
    exact fun h => disjoint_left.mp disjoint_interior_frontier (hDR (interior_subset h)) hxF
  let T : phi.HomotopyRel psi B := {
    toFun := fun z => W (z.1, j z.2)
    continuous_toFun := W.continuous_toFun.comp
      (continuous_fst.prodMk (j.continuous.comp continuous_snd))
    map_zero_left := fun x => (W.apply_zero (j x)).trans (hfj x)
    map_one_left := fun x => W.apply_one (j x)
    prop' := fun t x hx => (W.eq_fst t (hB x hx)).trans (hfj x) }
  have atG (x : H) : psi x = phi x ∨
      psi x = dJ7 lower (phi x) ∨
      psi x = dJ7 upper (phi x) := by
    change g (j x) = phi x ∨ g (j x) = dJ7 lower (phi x) ∨
      g (j x) = dJ7 upper (phi x)
    simpa only [hfj] using m8N (j x)
  have nT (t : unitInterval) (x : H) (hx : j x ∉ interior D) :
      T (t, x) = phi x := (W.eq_fst t hx).trans (hfj x)
  have hrange (x : H) (hx : j x ∈ D) :
      aZi psi x ∈ ((↑) : ℝ → C) '' Icc lower upper := cDv (j x) hx
  refine ⟨psi, T, abXK hd jw lower upper psi atG,
    nT, ?_, ?_, hrange, ?_⟩
  · intro t x
    exact (dEW t (j x)).trans (congrArg (fun z : H => (Q z).1) (hfj x))
  · ext x
    exact abXL atG x
  · intro theta lX
    ext x
    constructor
    · intro hx
      have hxR := bw0 psi theta hx
      let xR : R := ⟨x, hxR⟩
      have zW := (beJ psi theta xR).mp hx
      have hxD : x ∉ D := by
        intro hxD
        apply lX
        rw [← zW]
        apply hrange (E xR)
        simpa only [j, ContinuousMap.coe_mk, Homeomorph.symm_apply_apply] using hxD
      have hfix : psi (E xR) = phi (E xR) :=
        (T.apply_one _).symm.trans (nT 1 _ (by
          simpa only [j, ContinuousMap.coe_mk, Homeomorph.symm_apply_apply] using
            (fun hi => hxD (interior_subset hi))))
      refine ⟨(beJ phi theta xR).mpr ?_, hxD⟩
      change (Q (phi (E xR))).2 = theta
      change (Q (psi (E xR))).2 = theta at zW
      rwa [hfix] at zW
    · rintro ⟨hx, hxD⟩
      let xR : R := ⟨x, bw0 phi theta hx⟩
      have hfix : psi (E xR) = phi (E xR) :=
        (T.apply_one _).symm.trans (nT 1 _ (by
          simpa only [j, ContinuousMap.coe_mk, Homeomorph.symm_apply_apply] using
            (fun hi => hxD (interior_subset hi))))
      apply (beJ psi theta xR).mpr
      change (Q (psi (E xR))).2 = theta
      rw [hfix]
      exact (beJ phi theta xR).mp hx
end PoincareMT.aY.acr
end
