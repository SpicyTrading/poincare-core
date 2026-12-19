/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part375
import PoincareCore.Part374
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ContMDiffOn
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => IsManifold
local notation:max "Qg" => IsCompact
local notation:max "Qh" => PartialDiffeomorph
local notation:max "Qi" => Diffeomorph
local notation:max "Qj" => NormedAddCommGroup
local notation:max "Qk" => ContinuousOn
local notation:max "Ql" => OpenPartialHomeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.je
variable {F : kW.{u}} {W : al9 F}
  (H : apc W) {base : ℝ} (ht : base ∈ H.generalized.interval)
theorem xCw
    {gamma : ℝ → (F.slice base).carrier} {a b : ℝ}
    (kN : Qd 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Icc a b))
    (alI : MapsTo gamma (Icc a b) (range (H.history.forward base ht))) :
    (H.generalized.metric base).pathELength (H.history.inverse base ht ∘ gamma) a b ≤
      (F.metric base).pathELength gamma a b := by
  let e := (lVw H base ht).toOpenPartialHomeomorph
  have hf : Qd (𝓡 3) (𝓡 3) 1 e e.source :=
    (H.history.aa6 base ht).of_le (by simp) |>.contMDiffOn
  have hi : Qd (𝓡 3) (𝓡 3) 1 e.symm e.target :=
    (H.history.yF base ht).of_le (by simp)
  have hbound (y : (F.slice base).carrier) (hy : y ∈ e.target)
      (v : Qc (𝓡 3) y) :
      (H.generalized.metric base).cV (e.symm y)
        (mfderiv (𝓡 3) (𝓡 3) e.symm y v) ≤ 1 * (F.metric base).cV y v := by
    apply (H.generalized.metric base).flU
      (F.metric base) e hf hi hy
    intro w
    have heq := congrArg Real.sqrt (H.history.amg base ht (e.symm y) w w)
    change (F.metric base).cV (e (e.symm y))
      (mfderiv (𝓡 3) (𝓡 3) e (e.symm y) w) =
        (H.generalized.metric base).cV (e.symm y) w at heq
    rw [one_mul, heq]
  have uj := (F.metric base).ir8
    (H.generalized.metric base) e.symm
    (fun y hy => (hi y hy).contMDiffAt (e.open_target.mem_nhds hy))
    (by norm_num : (0 : ℝ) ≤ 1) hbound gamma a b kN alI
  have xCx : (e.symm : (F.slice base).carrier → (H.generalized.slice base).carrier) =
      H.history.inverse base ht := rfl
  rw [xCx] at uj
  simpa only [ENNReal.ofReal_one, one_mul] using uj
theorem pJ1
    {Q A D s : ℝ} (hQ : 0 < Q)
    (x : (H.generalized.slice base).carrier)
    (jg : H.generalized.scalar ⟨base, x⟩ = Q)
    (aWf : esL H.generalized A D base x)
    {gamma : ℝ → (F.slice base).carrier}
    (kN : Qd 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Icc 0 1))
    (hzero : gamma 0 = H.history.forward base ht x)
    (uj : (F.metric base).pathELength gamma 0 1 < ENNReal.ofReal (A / Real.sqrt Q))
    (hs : s ∈ Icc (0 : ℝ) 1)
    (alI : MapsTo gamma (Icc 0 s) (range (H.history.forward base ht))) :
    (F.connection base).aF (gamma s) ≤ D * Q := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : (F.slice base).carrier → Type _) :=
    ⟨(F.metric base).toRiemannianMetric⟩
  have hsub : Icc (0 : ℝ) s ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hs.2
  have hprefix := kN.mono hsub
  have yQ : Qd 𝓘(ℝ, ℝ) (𝓡 3) 1
      (H.history.inverse base ht ∘ gamma) (Icc 0 s) :=
    ((H.history.yF base ht).of_le (by simp)).comp hprefix alI
  have hdist := (H.generalized.metric base).crT yQ
    (show s ∈ Icc (0 : ℝ) s from ⟨hs.1, le_rfl⟩)
  have hlen := xCw H ht hprefix alI
  have hmono : (F.metric base).pathELength gamma 0 s ≤
      (F.metric base).pathELength gamma 0 1 := Manifold.pathELength_mono le_rfl hs.2
  have hball : H.history.inverse base ht (gamma s) ∈
      (H.generalized.metric base).ball x (A / Real.sqrt Q) := by
    simpa only [RiemannianMetric.ball, mem_ofPred_eq, Function.comp_apply,
      hzero, H.history.tA base ht x] using
      hdist.trans_lt (hlen.trans_lt (hmono.trans_lt uj))
  have aao : A / Real.sqrt Q = A * Q ^ (-1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg hQ.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have hscalar := aWf (H.history.inverse base ht (gamma s))
    (by simpa only [jg, aao] using hball)
  rw [jg] at hscalar
  have yA := H.aBH base ht (H.history.inverse base ht (gamma s))
  rw [H.history.z7 base ht (alI ⟨hs.1, le_rfl⟩)] at yA
  exact yA.trans_le hscalar
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open Proofs.je nD
local notation "E" => cZ
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => n6
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {F : kW.{u}} {t : ℝ} {hT : t ∈ F.lG}
  [Nonempty (F.slice t).carrier] {i : Fin (F.event t hT).w6} {A : ℝ}
  {S : anL F.n5} {eta : ℝ}
  {J : Set ℝ} {U : Set (F.slice t).carrier}
  (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
  (initial : asT F t hT i A)
  (comparison : atT F S A eta e initial.chart)
  (hh : 0 < F.parameters.h t) {g : RiemannianMetric 3 E} (N : d9 g)
  (s H c : ℝ)
  (lB : MapsTo (fun u : ℝ => s + u / H) (Icc (-H * s) 0) J)
noncomputable def dUO : ℝ → abl :=
  fun u => if hu : u ∈ Icc (-H * s) 0 then
    let phi := aXu e initial comparison (s + u / H) (lB hu)
    let q := (F.parameters.h t)⁻¹ ^ 2
    let g' := aEY (F.metric (t + (s + u / H) / q)) q
      (sq_pos_of_pos (inv_pos.mpr hh))
    fun z v w => H * awJ 1 c
      (oP g' (phi ∘ N.cO)) z v w
  else fun _ _ _ => 0
theorem xEv {epsilon : ℝ}
    (hsource : N.carrier ⊆ F.n5.metric.ball 0 A)
    (hdom : ∀ r ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
      r + c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    ∀ u ∈ Icc (-H * s) 0, akJ epsilon
      (dUO e initial comparison hh N s H c lB u) := by
  intro u hu
  let phi := aXu e initial comparison (s + u / H) (lB hu)
  let q := (F.parameters.h t)⁻¹ ^ 2
  let g' := aEY (F.metric (t + (s + u / H) / q)) q
    (sq_pos_of_pos (inv_pos.mpr hh))
  have aUu : N.carrier ⊆ phi.source := by
    rw [ddz]
    exact hsource
  have jU : Qd Ic (𝓡 3) ∞ (phi ∘ N.cO)
      (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :=
    phi.contMDiffOn_toFun.comp N.acz
      (fun _ hz => aUu (N.a4z hz.2))
  let B : e8 → V →L[ℝ] V →L[ℝ] ℝ := fun z =>
    let D : V →L[ℝ] E₃ := mfderiv Ic (𝓡 3) (phi ∘ N.cO) z
    let G : E₃ →L[ℝ] E₃ →L[ℝ] ℝ := g'.inner ((phi ∘ N.cO) z)
    H • G.bilinearComp D D
  have hB : akJ N.epsilon (fun z v w => B z v w) :=
    (b2g g' jU).const_mul
  simp only [dUO, dif_pos hu]
  change akJ epsilon (awJ 1 c (fun z v w => B z v w))
  exact jUb hdom B hB
theorem xEw {epsilon K : ℝ}
    (hsource : N.carrier ⊆ F.n5.metric.ball 0 A)
    (hdom : ∀ r ∈ Icc (-epsilon⁻¹) epsilon⁻¹,
      r + c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (m : ℕ)
    (yJ : ∀ (u : ℝ) (hu : u ∈ Icc (-H * s) 0),
      let phi := aXu e initial comparison (s + u / H) (lB hu)
      let q := (F.parameters.h t)⁻¹ ^ 2
      let g' := aEY (F.metric (t + (s + u / H) / q)) q
        (sq_pos_of_pos (inv_pos.mpr hh))
      ∀ q0 : aZ, ∀ r ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹,
        ∀ j ≤ m, ∀ a b : Fin 3,
          ‖iteratedFDeriv ℝ j (fun y => H * vh
            (oP g' (phi ∘ N.cO)) (chartAt E₂ q0) y a b -
            H * vh
              (oP (S.metric (s + u / H)) N.cO)
              (chartAt E₂ q0) y a b) (0, r)‖ ≤ K) :
    ∀ u ∈ Icc (-H * s) 0, ∀ q0 : aZ,
      ∀ r ∈ Icc (-epsilon⁻¹) epsilon⁻¹, ∀ j ≤ m, ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y => vh
          (dUO e initial comparison hh N s H c lB u) (chartAt E₂ q0) y a b -
          H * vh (awJ 1 c
            (oP (S.metric (s + u / H)) N.cO))
            (chartAt E₂ q0) y a b) (0, r)‖ ≤ K := by
  intro u hu
  let phi := aXu e initial comparison (s + u / H) (lB hu)
  let q := (F.parameters.h t)⁻¹ ^ 2
  let g' := aEY (F.metric (t + (s + u / H) / q)) q
    (sq_pos_of_pos (inv_pos.mpr hh))
  have aUu : N.carrier ⊆ phi.source := by
    rw [ddz]
    exact hsource
  have jU : ContMDiffOn Ic (𝓡 3) ∞ (phi ∘ N.cO)
      (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :=
    phi.contMDiffOn_toFun.comp N.acz
      (fun _ hz => aUu (N.a4z hz.2))
  let B : e8 → V →L[ℝ] V →L[ℝ] ℝ := fun z =>
    let D : V →L[ℝ] E₃ := mfderiv Ic (𝓡 3) (phi ∘ N.cO) z
    let G : E₃ →L[ℝ] E₃ →L[ℝ] ℝ := g'.inner ((phi ∘ N.cO) z)
    H • G.bilinearComp D D
  let D : e8 → V →L[ℝ] V →L[ℝ] ℝ := fun z =>
    let D' : V →L[ℝ] E₃ := mfderiv Ic (𝓡 3) N.cO z
    let G : E₃ →L[ℝ] E₃ →L[ℝ] ℝ := (S.metric (s + u / H)).inner (N.cO z)
    H • G.bilinearComp D' D'
  have hB : akJ N.epsilon (fun z v w => B z v w) :=
    (b2g g' jU).const_mul
  have hD : akJ N.epsilon (fun z v w => D z v w) :=
    (b2g
      (S.metric (s + u / H)) N.acz).const_mul
  have hb := xFm hdom B D hB hD m (yJ u hu)
  intro q0 r hr j hj a b
  simp only [dUO, dif_pos hu]
  change ‖iteratedFDeriv ℝ j (fun y => vh
      (awJ 1 c (fun z v w => B z v w)) (chartAt E₂ q0) y a b -
      vh (awJ 1 c (fun z v w => D z v w))
        (chartAt E₂ q0) y a b) (0, r)‖ ≤ K
  exact hb q0 r hr j hj a b
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
open PoincareMT.je aaI Proofs.wI
local notation "E" => cZ
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
noncomputable local instance afec :
    Qj (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afed : NormedSpace ℝ (aaT 3) :=
  ContinuousLinearMap.toNormedSpace
theorem xvd {g0 : k5}
    (standard : agj g0) {theta A v nu : ℝ}
    (lX : theta < 1) (hA : 0 < A) (hv : v ∈ Icc 0 theta)
    (N : d9 (standard.flow.metric v))
    (hsource : N.carrier ⊆ g0.metric.ball 0 A)
    (m : ℕ) (hm : m ≤ Nat.floor N.epsilon⁻¹) (hnu : 0 < nu) :
    ∃ adu delta : ℝ, 0 < adu ∧ 0 < delta ∧
      ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
        (S : anL F.n5), HEq S standard.flow →
      ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t hT).w6) (J : Set ℝ) (U : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
        (initial : asT F t hT i A)
        (eta : ℝ), 0 < eta → eta ≤ adu →
      ∀ (comparison : atT F S A eta e initial.chart)
        (hh : 0 < F.parameters.h t) (s : ℝ) (hs : s ∈ J),
      s ≤ theta → |s - v| < delta →
      let phi := aXu e initial comparison s hs
      let Q := (F.parameters.h t)⁻¹ ^ 2
      let g' := aEY (F.metric (t + s / Q)) Q
        (sq_pos_of_pos (inv_pos.mpr hh))
      ∀ (q : aZ) (z : ℝ), z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ j ≤ m, ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh (fun w u u' => N.scale⁻¹ ^ 2 *
            oP g' (phi ∘ N.cO) w u u')
              (chartAt E₂ q) y a b -
          vh (fun w u u' => N.scale⁻¹ ^ 2 *
            oP (standard.flow.metric v) N.cO w u u')
              (chartAt E₂ q) y a b) (0, z)‖ ≤ nu := by
  have hNK : N.carrier ⊆ {x : E | g0.metric.edist 0 x ≤ ENNReal.ofReal A} := by
    intro x hx
    exact (show g0.metric.edist 0 x < ENNReal.ofReal A from hsource hx).le
  obtain ⟨C, hC, baO⟩ := pHt N m hm
    (M36.byJ g0 hA.le) hNK
  let alpha := N.scale⁻¹ ^ 2
  have aal : 0 < alpha := sq_pos_of_pos (inv_pos.mpr N.iO)
  let tau := nu / (C * alpha)
  have kB : 0 < tau := div_pos hnu (mul_pos hC aal)
  obtain ⟨adu, delta, aqQ, hdelta, aEL⟩ :=
    xuV standard lX hA m kB
  refine ⟨adu, delta, aqQ, hdelta, ?_⟩
  intro F z5 S hS t hT hn i J U e initial eta jh ivL comparison hh s hs hst iJ
  have fXs := aEL F z5 S hS t hT hn i J U e initial eta jh ivL
    comparison s hs hst v hv iJ
  cases z5
  cases hS
  let V := F.n5.metric.ball 0 A
  have hV : IsOpen V := (aVT initial).open_source
  have himage : initial.chart '' V = U := comparison.choose_spec.2.2.2.1
  have hU : IsOpen U := himage ▸ (aVT initial).open_target
  have hmap : MapsTo initial.chart V U := fun _ hx => himage ▸ mem_image_of_mem initial.chart hx
  let phi := aXu e initial comparison s hs
  let Q := (F.parameters.h t)⁻¹ ^ 2
  let g' := aEY (F.metric (t + s / Q)) Q (sq_pos_of_pos (inv_pos.mpr hh))
  let coeff := a6Z e initial.chart s hs
  let T : E → E →L[ℝ] E →L[ℝ] ℝ :=
    fun x => alpha • (coeff x - (standard.flow.metric v).jd x)
  have hcoeff := ivP e hU hV initial.a4n hmap s hs
  have hT (x : E) (hx : x ∈ N.carrier) : ContDiffAt ℝ ∞ T x :=
    ((hcoeff.contDiffAt (hV.mem_nhds (hsource hx))).sub
      ((standard.flow.metric v).afL x)).const_smul alpha
  have cnu (x : E) (hx : x ∈ N.carrier) (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j T x‖ ≤ alpha * tau := by
    have hnew := hcoeff.contDiffAt (hV.mem_nhds (hsource hx))
    have hold := (standard.flow.metric v).afL x
    change ‖iteratedFDeriv ℝ j
      (fun x => alpha • (coeff x - (standard.flow.metric v).jd x)) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' ((hnew.sub hold).of_le
      (show (j : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)), norm_smul, Real.norm_eq_abs,
      abs_of_pos aal, fun_iteratedFDeriv_sub_apply
        (hnew.of_le (by exact_mod_cast le_top)) (hold.of_le (by exact_mod_cast le_top))]
    exact mul_le_mul_of_nonneg_left (fXs x (hsource hx) j hj) aal.le
  have lXu : ContMDiffOn (𝓡 3) (𝓡 3) ∞ phi V := by
    simpa only [phi, ddz] using
      (aXu e initial comparison s hs).contMDiffOn_toFun
  have d7 (x : E) (hx : x ∈ V) (u u' : E) :
      g'.inner (phi x) (mfderiv (𝓡 3) (𝓡 3) phi x u)
        (mfderiv (𝓡 3) (𝓡 3) phi x u') = coeff x u u' :=
    jTE e initial comparison s hs hh hx u u'
  dsimp only
  intro q z hz j hj a b
  let tensor : abl := fun w u u' => T (N.cO w)
    (mfderiv Ic (𝓡 3) N.cO w u) (mfderiv Ic (𝓡 3) N.cO w u')
  have hbound := baO T hT (alpha * tau) (mul_nonneg aal.le kB.le)
    cnu q z hz j hj a b
  have heq : (fun y =>
      vh (fun w u u' => N.scale⁻¹ ^ 2 *
        oP g' (phi ∘ N.cO) w u u') (chartAt E₂ q) y a b -
      vh (fun w u u' => N.scale⁻¹ ^ 2 *
        oP (standard.flow.metric v) N.cO w u u')
        (chartAt E₂ q) y a b) =ᶠ[𝓝 (0, z)]
      (fun y => vh tensor (chartAt E₂ q) y a b) := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show (0, z) ∈ (univ : Set E₂) ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ from
        ⟨mem_univ _, hz⟩)] with y hy
    have h := xve N g' hV lXu hsource coeff
      d7 q hy.2 a b
    change alpha * vh (oP g'
      (phi ∘ N.cO)) (chartAt E₂ q) y a b -
      alpha * vh (oP (standard.flow.metric v)
        N.cO) (chartAt E₂ q) y a b = _
    rw [← mul_sub, h]
    rfl
  rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
  apply hbound.trans_eq
  dsimp only [tau]
  field_simp [hC.ne', aal.ne']
theorem xvf {g0 : k5}
    (standard : agj g0) {theta A v : ℝ}
    (lX : theta < 1) (hA : 0 < A) (hv : v ∈ Icc 0 theta)
    (N : d9 (standard.flow.metric v))
    (aeS : N.connection = standard.flow.connection v)
    (hsource : N.carrier ⊆ g0.metric.ball 0 A) :
    ∃ adu delta : ℝ, 0 < adu ∧ 0 < delta ∧
      ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
        (S : anL F.n5), HEq S standard.flow →
      ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t hT).w6) (J : Set ℝ) (U : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
        (initial : asT F t hT i A)
        (eta : ℝ), 0 < eta → eta ≤ adu →
      ∀ (comparison : atT F S A eta e initial.chart)
        (_hh : 0 < F.parameters.h t) (s : ℝ) (hs : s ∈ J),
      s ≤ theta → |s - v| < delta →
      let phi := aXu e initial comparison s hs
      let Q := (F.parameters.h t)⁻¹ ^ 2
      let R := (F.connection (t + s / Q)).aF (phi N.center)
      0 < R ∧ acF N.epsilon 0 (fun z u u' =>
        R * oP (F.metric (t + s / Q)) (phi ∘ N.cO) z u u') := by
  let D : abl := fun z u u' => N.scale⁻¹ ^ 2 *
    oP (standard.flow.metric v) N.cO z u u'
  obtain ⟨rho, jD, sigma, oO, dqv, aC5⟩ :=
    pHu N.epsilon_pos D N.aj0.close
  obtain ⟨jTC, jTD, lXm, dUK, yJ⟩ :=
    xvd standard lX hA hv N hsource
      (Nat.floor N.epsilon⁻¹) le_rfl jD
  let nu := sigma / N.scale ^ 2
  have hnu : 0 < nu := div_pos oO (sq_pos_of_pos N.iO)
  obtain ⟨gHE, b0r, c2P, b0s, aVy⟩ :=
    jTB standard lX hA hnu
  refine ⟨min jTC gHE, min jTD b0r, lt_min lXm c2P,
    lt_min dUK b0s, ?_⟩
  intro F z5 S hS t hT hn i J U e initial eta jh fm0 comparison hh s hs hst iJ
  have es6 := yJ F z5 S hS t hT hn i J U e initial eta jh
    (fm0.trans (min_le_left _ _)) comparison hh s hs hst
    (iJ.trans_le (min_le_left _ _))
  have xvg := aVy F z5 S hS t hT hn i J U e initial eta jh
    (fm0.trans (min_le_right _ _)) comparison hh s hs hst v hv
    (iJ.trans_le (min_le_right _ _))
  cases z5
  cases hS
  let phi := aXu e initial comparison s hs
  let Q := (F.parameters.h t)⁻¹ ^ 2
  let g' := aEY (F.metric (t + s / Q)) Q (sq_pos_of_pos (inv_pos.mpr hh))
  let R := (F.connection (t + s / Q)).aF (phi N.center)
  let beta := N.scale ^ 2 * ((F.parameters.h t) ^ 2 * R)
  have hcenter := N.abQ N.aay
  have hscalar : |(F.parameters.h t) ^ 2 * R - N.connection.aF N.center| ≤ nu := by
    rw [aeS]
    exact (norm_fst_le _).trans (xvg N.center (hsource hcenter))
  have hnormal : N.scale ^ 2 * N.connection.aF N.center = 1 := by
    rw [N.aye, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg N.aiy.le, ← Real.sqrt_eq_rpow, inv_pow,
      Real.sq_sqrt N.aiy.le, inv_mul_cancel₀ N.aiy.ne']
  have aam : |beta - 1| ≤ sigma := by
    have heq : beta - 1 = N.scale ^ 2 *
        ((F.parameters.h t) ^ 2 * R - N.connection.aF N.center) := by
      dsimp only [beta]
      rw [mul_sub, hnormal]
    rw [heq, abs_mul, abs_of_pos (sq_pos_of_pos N.iO)]
    apply (mul_le_mul_of_nonneg_left hscalar (sq_nonneg _)).trans_eq
    dsimp only [nu]
    field_simp [N.iO.ne']
  have iu4 : 0 < beta := by
    have h := (abs_le.mp (aam.trans dqv)).1
    linarith
  have hR : 0 < R := by
    by_contra hnot
    have h := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sq_nonneg N.scale) (sq_nonneg (F.parameters.h t))) (le_of_not_gt hnot)
    dsimp only [beta] at iu4
    nlinarith
  let B : abl := fun z u u' => N.scale⁻¹ ^ 2 *
    oP g' (phi ∘ N.cO) z u u'
  have aUu : N.carrier ⊆ phi.source := by
    rw [ddz]
    exact hsource
  have hsmooth : ContMDiffOn Ic (𝓡 3) ∞ (phi ∘ N.cO)
      (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :=
    phi.contMDiffOn_toFun.comp N.acz
      (fun _ hz => aUu (N.a4z hz.2))
  have hB : akJ N.epsilon B :=
    (nD.b2g g' hsmooth).const_mul
  have lZ : acF N.epsilon 0 (fun z u u' => beta * B z u u') :=
    aC5 B hB es6 beta aam
  dsimp only
  refine ⟨hR, lZ.congr_cylinder ?_⟩
  intro z _ u u'
  change (N.scale ^ 2 * ((F.parameters.h t) ^ 2 * R)) *
    (N.scale⁻¹ ^ 2 * ((F.parameters.h t)⁻¹ ^ 2 *
      oP (F.metric (t + s / Q)) (phi ∘ N.cO) z u u')) =
    R * oP (F.metric (t + s / Q)) (phi ∘ N.cO) z u u'
  field_simp [N.iO.ne', hh.ne']
theorem pHp {g0 : k5}
    (standard : agj g0) {theta A v : ℝ}
    (lX : theta < 1) (hA : 0 < A) (hv : v ∈ Icc 0 theta)
    (N : d9 (standard.flow.metric v))
    (aeS : N.connection = standard.flow.connection v)
    (hsource : N.carrier ⊆ g0.metric.ball 0 A) :
    ∃ adu delta : ℝ, 0 < adu ∧ 0 < delta ∧
      ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
        (S : anL F.n5), HEq S standard.flow →
      ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t hT).w6) (J : Set ℝ) (U : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
        (initial : asT F t hT i A)
        (eta : ℝ), 0 < eta → eta ≤ adu →
      ∀ (comparison : atT F S A eta e initial.chart)
        (_hh : 0 < F.parameters.h t) (s : ℝ) (hs : s ∈ J),
      s ≤ theta → |s - v| < delta →
      let phi := aXu e initial comparison s hs
      let Q := (F.parameters.h t)⁻¹ ^ 2
      ∃ cTn : d9 (F.metric (t + s / Q)),
        cTn.epsilon = N.epsilon ∧ cTn.center = phi N.center ∧
        cTn.connection = F.connection (t + s / Q) ∧
        cTn.carrier = phi '' N.carrier ∧ cTn.lK = phi '' N.lK ∧
        cTn.cO = phi ∘ N.cO ∧
        cTn.dD = N.dD ∘ phi.symm ∧
        ∀ a b : ℝ, -N.epsilon⁻¹ ≤ a → b ≤ N.epsilon⁻¹ →
          cTn.region a b = phi '' N.region a b := by
  obtain ⟨adu, delta, aqQ, hdelta, acM⟩ :=
    xvf standard lX hA hv N aeS hsource
  refine ⟨adu, delta, aqQ, hdelta, ?_⟩
  intro F z5 S hS t hT hn i J U e initial eta jh fm0 comparison hh s hs hst iJ
  have h := acM F z5 S hS t hT hn i J U e initial eta jh fm0
    comparison hh s hs hst iJ
  apply lXv N
    (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2)))
    (aXu e initial comparison s hs) _ h.1 h.2
  rw [ddz, z5]
  exact hsource
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.Proofs.je
theorem xw5
    {epsilon u ell : ℝ} {x : cZ}
    (N : ah5 epsilon⁻¹ x) (g : RiemannianMetric 3 cZ)
    (he : 0 < epsilon) (cQ : epsilon ≤ 1 / 1200) (hu : u ∈ Icc (-1) 0)
    (hell : 0 < ell) (atN : ell < epsilon⁻¹)
    (lZ : acF epsilon u (oP g N.coordinate)) :
    g.ball x ((20 / 21 : ℝ) * ell) ⊆ N.carrier := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : cZ → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hcenter : (N.inverse x).2 = 0 := by
    obtain ⟨q, hq⟩ := N.brd
    have hdom : (q, (0 : ℝ)) ∈ univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ :=
      ⟨mem_univ _, ⟨neg_neg_of_pos N.length_pos, N.length_pos⟩⟩
    have hi := N.aZ1 hdom
    rw [hq] at hi
    exact congrArg Prod.snd hi
  intro y hy
  by_contra hout
  obtain ⟨gamma, hzero, hone, hsmooth, uj⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt hy
  obtain ⟨t, ht, abC, bqV⟩ := N.lSu hell atN
    gamma hsmooth.continuousOn hzero (hone ▸ hout)
  let clock : ℝ → ℝ := fun s => t * s
  let eta := gamma ∘ clock
  have lB : ContDiff ℝ 1 clock := contDiff_const.mul contDiff_id
  have cuX : MapsTo clock (Icc (0 : ℝ) 1) (Icc 0 t) := by
    intro s hs
    exact ⟨mul_nonneg ht.1.le hs.1,
      (mul_le_mul_of_nonneg_left hs.2 ht.1.le).trans_eq (mul_one t)⟩
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc le_rfl ht.2
  have jh : Qd 𝓘(ℝ, ℝ) (𝓡 3) 1 eta (Icc 0 1) :=
    (hsmooth.mono hsub).comp lB.contMDiff.contMDiffOn cuX
  have himage : MapsTo eta (Icc (0 : ℝ) 1) N.carrier :=
    fun s hs => N.fWq atN (abC _ (cuX hs))
  have hmon : MonotoneOn clock (Icc (0 : ℝ) 1) := by
    intro a _ b _ hab
    exact mul_le_mul_of_nonneg_left hab ht.1.le
  have hd : MDifferentiableOn 𝓘(ℝ, ℝ) (𝓡 3) gamma (Icc (clock 0) (clock 1)) := by
    simpa only [clock, mul_zero, mul_one] using
      (hsmooth.mono hsub).mdifferentiableOn one_ne_zero
  have u7 : g.pathELength eta 0 1 = g.pathELength gamma 0 t := by
    have h := Manifold.pathELength_comp_of_monotoneOn (I := 𝓡 3) zero_le_one
      hmon (lB.differentiable one_ne_zero).differentiableOn hd
    convert! h using 1
    simp only [clock, mul_zero, mul_one]
    rfl
  have ebY : g.pathELength eta 0 1 ≤ g.pathELength gamma 0 1 :=
    u7.le.trans (Manifold.pathELength_mono le_rfl ht.2)
  have hax := xvV
    N g he cQ hu lZ eta jh himage
  have dAU : eta 0 = x := by simpa only [eta, Function.comp_apply, clock, mul_zero] using hzero
  have d7k : eta 1 = gamma t := by simp only [eta, Function.comp_apply, clock, mul_one]
  rw [dAU, d7k, hcenter, edist_dist, Real.dist_eq, zero_sub, abs_neg, bqV] at hax
  have hstrict : ENNReal.ofReal (21 / 20 : ℝ) * g.pathELength eta 0 1 <
      ENNReal.ofReal ell := by
    calc
      _ ≤ ENNReal.ofReal (21 / 20 : ℝ) * g.pathELength gamma 0 1 :=
        mul_le_mul_right ebY _
      _ < ENNReal.ofReal (21 / 20 : ℝ) * ENNReal.ofReal ((20 / 21 : ℝ) * ell) :=
        ENNReal.mul_lt_mul_right (by norm_num) ENNReal.ofReal_ne_top uj
      _ = ENNReal.ofReal ((21 / 20 : ℝ) * ((20 / 21 : ℝ) * ell)) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 21 / 20)]
      _ = ENNReal.ofReal ell := by congr 1; ring
  exact (not_lt_of_ge hax) hstrict
theorem xvo
    {epsilon u : ℝ} {x : cZ}
    (N : ah5 epsilon⁻¹ x) (g : RiemannianMetric 3 cZ)
    (he : 0 < epsilon) (cQ : epsilon ≤ 1 / 1200) (hu : u ∈ Icc (-1) 0)
    (lZ : acF epsilon u (oP g N.coordinate)) :
    g.ball x ((19 / 20 : ℝ) * epsilon⁻¹) ⊆ N.carrier := by
  have hell : 0 < (399 / 400 : ℝ) * epsilon⁻¹ := by positivity
  have atN : (399 / 400 : ℝ) * epsilon⁻¹ < epsilon⁻¹ := by
    nlinarith [inv_pos.mpr he]
  have h := xw5 N g he cQ hu hell atN lZ
  convert h using 1
  congr 1
  ring
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.Proofs.je
open PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
private theorem jOQ (g : RiemannianMetric 3 E) (x : E)
    (e : E ≃L[ℝ] E) (he : ∀ v w : E, g.inner x (e v) (e w) = inner ℝ v w)
    (v : E) : g.cV x (e v) = ‖v‖ := by
  change Real.sqrt (g.inner x (e v) (e v)) = ‖v‖
  rw [he, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]
theorem gHo (g : RiemannianMetric 3 E) (x : E)
    (e : E ≃L[ℝ] E) (he : ∀ v w : E, g.inner x (e v) (e w) = inner ℝ v w)
    {r : ℕ} (T : r6 3 E r) (hT : vX T)
    {gamma : ℝ} (hbound : g.acp T x ≤ gamma) (a : Fin r → Fin 3) :
    |T x (fun j => e (EuclideanSpace.basisFun (Fin 3) ℝ (a j)))| ≤ gamma := by
  obtain ⟨A, hA⟩ := hT.1 x
  have h := bSa g T x A hA
    (fun j => e (EuclideanSpace.basisFun (Fin 3) ℝ (a j)))
  simp only [jOQ g x e he, OrthonormalBasis.norm_eq_one,
    Finset.prod_const_one, mul_one] at h
  exact h.trans hbound
private theorem pIe (A : E →L[ℝ] E) (i j : Fin 3) :
    |inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (A (EuclideanSpace.basisFun (Fin 3) ℝ j))| ≤ ‖A‖ := by
  have h := abs_real_inner_le_norm (EuclideanSpace.basisFun (Fin 3) ℝ i)
    (A (EuclideanSpace.basisFun (Fin 3) ℝ j))
  simp only [OrthonormalBasis.norm_eq_one, one_mul] at h
  have ha := A.le_opNorm (EuclideanSpace.basisFun (Fin 3) ℝ j)
  exact h.trans (by simpa only [OrthonormalBasis.norm_eq_one, mul_one] using ha)
private theorem xxn (A : E →L[ℝ] E) {gamma : ℝ}
    (_hgamma : 0 ≤ gamma)
    (hA : ∀ i j : Fin 3,
      |inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (A (EuclideanSpace.basisFun (Fin 3) ℝ j))| ≤ gamma) :
    ‖A‖ ≤ 9 * gamma := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have aPw (j : Fin 3) : ‖A (b j)‖ ≤ 3 * gamma := by
    conv_lhs => rw [← b.sum_repr (A (b j))]
    calc
      _ ≤ ∑ i : Fin 3, ‖b.repr (A (b j)) i • b i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 3, gamma := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [norm_smul, Real.norm_eq_abs, OrthonormalBasis.norm_eq_one,
          mul_one, b.repr_apply_apply] using hA i j
      _ = _ := by simp
  have hexpand : A = ∑ j : Fin 3, (innerSL ℝ (b j)).smulRight (A (b j)) := by
    ext v
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, sum_apply, ContinuousLinearMap.smulRight_apply,
      b.repr_apply_apply, innerSL_apply_apply]
  rw [hexpand]
  calc
    _ ≤ ∑ j : Fin 3, ‖(innerSL ℝ (b j)).smulRight (A (b j))‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, 3 * gamma := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ = ‖innerSL ℝ (b j)‖ * ‖A (b j)‖ := ContinuousLinearMap.norm_smulRight_apply _ _
        _ ≤ 1 * (3 * gamma) := mul_le_mul (by simp [b]) (aPw j)
          (norm_nonneg _) (by norm_num)
        _ = _ := one_mul _
    _ = _ := by simp; ring
theorem lXy {g0 g1 : RiemannianMetric 3 E}
    (x : E) (e : E ≃L[ℝ] E)
    (he : ∀ v w : E, g0.inner x (e v) (e w) = inner ℝ v w)
    {gamma : ℝ} (cQ : gamma ≤ 1 / 2)
    (hbound : g0.acp (fun y (v : Fin 2 → Qc (𝓡 3) y) =>
      g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)) x ≤ gamma) :
    ‖(M04.aSO g1 x e.toContinuousLinearMap).inverse‖ ≤ 2 ∧
      ∀ i j : Fin 3, |M04.aXd g1 x e.toContinuousLinearMap i j| ≤ 2 := by
  let H : r6 3 E 2 :=
    fun y v => g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)
  change g0.acp H x ≤ gamma at hbound
  have hH : vX H := cCk g0 g1
  obtain ⟨A, hA⟩ := hH.1 x
  have jG (v : E) : (1 - gamma) * ‖v‖ ^ 2 ≤ g1.inner x (e v) (e v) := by
    have h := bSa g0 H x A hA ![e v, e v]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      jOQ g0 x e he] at h
    have hb := mul_le_mul_of_nonneg_right hbound (mul_self_nonneg ‖v‖)
    change |g1.inner x (e v) (e v) - g0.inner x (e v) (e v)| ≤ _ at h
    rw [he, real_inner_self_eq_norm_sq] at h
    nlinarith [(abs_le.mp h).1]
  have hnorm := pIf g1 x e
    (show gamma < 1 by linarith) jG
  have htwo : (1 - gamma)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1 - gamma)).mpr
    linarith
  have hn := hnorm.trans htwo
  refine ⟨hn, fun i j => ?_⟩
  exact (pIe _ i j).trans hn
theorem xvl {g0 g1 : RiemannianMetric 3 E}
    (D0 : aO g0) (x : E) (e : E ≃L[ℝ] E)
    (he : ∀ v w : E, g0.inner x (e v) (e w) = inner ℝ v w)
    (hzero : ∀ u v : E, D0.aeZ u v x = 0)
    {gamma : ℝ} (kN : 0 ≤ gamma) (cQ : gamma ≤ 1 / 2)
    (aYE : g0.acp (fun y (v : Fin 2 → Qc (𝓡 3) y) =>
      g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)) x ≤ gamma)
    (bIo : g0.acp (D0.j7
      (fun y (v : Fin 2 → Qc (𝓡 3) y) =>
        g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1))) x ≤ gamma)
    (i j k : Fin 3) :
    |fderiv ℝ (fun y => M04.aXd g1 y e.toContinuousLinearMap i j) x
      (e (EuclideanSpace.basisFun (Fin 3) ℝ k))| ≤ 36 * gamma := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let G : E → E →L[ℝ] E := fun y => M04.aSO g1 y e.toContinuousLinearMap
  let H : r6 3 E 2 :=
    fun y v => g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)
  have hH : vX H := cCk g0 g1
  have hH1 := M04.aBA D0 hH
  have hG : DifferentiableAt ℝ G x :=
    (gHO g1 e.toContinuousLinearMap).differentiable (by simp) x
  have hdG : ‖fderiv ℝ G x (e (b k))‖ ≤ 9 * gamma := by
    apply xxn _ kN
    intro a c
    rw [real_inner_comm]
    have yA := pIg (g1 := g1) D0 e x hzero (e (b k)) (b c) (b a)
    change inner ℝ (fderiv ℝ G x (e (b k)) (b c)) (b a) = _ at yA
    rw [yA]
    exact gHo g0 x e he (D0.j7 H) hH1
      bIo ![k, c, a]
  have yQ := (lXy x e he cQ aYE).1
  have hd := xxo G hG
    (M04.c0v g1 x e) (by norm_num : (0 : ℝ) ≤ 2)
    yQ (e (b k))
  have fIM : ‖fderiv ℝ (fun y => (G y).inverse) x (e (b k))‖ ≤ 36 * gamma := by
    nlinarith only [hd, hdG]
  rw [pIh g1 e x]
  have yA := iv7 G hG
    (M04.c0v g1 x e) (e (b k))
  change |inner ℝ (b i) ((-((G x).inverse * (fderiv ℝ G x (e (b k))) *
    (G x).inverse)) (b j))| ≤ _
  rw [← yA]
  exact (pIe _ i j).trans fIM
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
private theorem xPi {R C : ℝ} (hR : 0 < R) (hC : 0 < C) :
    2 * C * (R / 2) ^ (-1 / 2 : ℝ) ≤ 4 * C * R ^ (-1 / 2 : ℝ) := by
  have heq : (R / 2) ^ (-1 / 2 : ℝ) = Real.sqrt 2 * R ^ (-1 / 2 : ℝ) := by
    have h := (lWr
      (Q := 2) (by norm_num) (half_pos hR)).symm
    rw [show 2 * (R / 2) = R by ring] at h
    exact h
  rw [heq]
  have hs : Real.sqrt 2 ≤ 2 := by norm_num
  have hm := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hR.le (-1 / 2))
  have hm' := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * C)
  calc
    2 * C * (Real.sqrt 2 * R ^ (-1 / 2 : ℝ)) ≤
        2 * C * (2 * R ^ (-1 / 2 : ℝ)) := hm'
    _ = 4 * C * R ^ (-1 / 2 : ℝ) := by ring
theorem xPj
    {ι : Type*}
    {M : ℕ → Type u} [∀ k, Qb (M k)] [∀ k, Qe E (M k)]
    [∀ k, Qf (𝓡 3) ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, T3Space (M k)]
    [∀ k, MeasurableSpace (M k)] [∀ k, BorelSpace (M k)]
    {X : Type v} [Qb X] [Qe E X]
    [Qf (𝓡 3) ∞ X] [T2Space X] [T3Space X]
    (g : ∀ k, RiemannianMetric 3 (M k)) (Q : ℕ → ℝ) (hQ : ∀ k, 0 < Q k)
    (h : RiemannianMetric 3 X) (D : aO h)
    (U : ℕ → Set X) (hU : ∀ k, IsOpen (U k)) (hmono : Monotone U)
    (bjv : (⋃ k, U k) = univ) (hcompact : ∀ j, Qg (closure (U j)))
    (p : X) (hp : ∀ j, p ∈ U j)
    (phi : ∀ k, Qh (𝓡 3) (𝓡 3) X (M k) ∞)
    (hsource : ∀ k, (phi k).source = U k)
    (c : ι → Qh (𝓡 3) (𝓡 3) X E ∞)
    (aJM : ∀ x : X, ∃ i, x ∈ (c i).source)
    (nQ : ∀ i j K, Qg K → K ⊆ (c i).target → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ j ((ac3 (g k) (Q k) (hQ k)).c7
        (phi k ∘ (c i).symm)))
      (iteratedFDeriv ℝ j (h.c7 (c i).symm)) atTop K)
    (x : X) (bIW : 0 < D.aF x)
    (ahJ : ∀ R : ℝ, 0 < R → ∃ j, ∀ᶠ k in atTop,
      (ac3 (g k) (Q k) (hQ k)).ball (phi k x) R ⊆ phi k '' U j)
    {epsilon C : ℝ} (hepsilon : 0 < epsilon) (cQ : 2 * epsilon < 1 / 2)
    (hC : 0 < C) :
    ∀ᶠ k in atTop, ∀ N : nJ (g k), N.epsilon = epsilon →
      N.aan ≤ C → phi k x ∈ N.core →
      ∃ W : d9 h,
        W.epsilon = 2 * epsilon ∧ W.connection = D ∧
        W.center = (phi k).symm N.j9.center ∧
        D.aF x ≤ (4 * max 1 C) * D.aF W.center ∧
        h.edist x W.center < ENNReal.ofReal (4 * C * D.aF x ^ (-1 / 2 : ℝ)) ∧
        W.cO = (phi k).symm ∘ N.j9.cO := by
  classical
  let H := D.aF x / 2
  have hH : 0 < H := half_pos bIW
  have hR : 0 < C * H ^ (-1 / 2 : ℝ) := mul_pos hC (Real.rpow_pos_of_pos hH _)
  obtain ⟨j, hj⟩ := ahJ (C * H ^ (-1 / 2 : ℝ)) hR
  have d7 := pFx
    (fun k => ac3 (g k) (Q k) (hQ k)) h U hU hmono bjv
    phi hsource c aJM (fun i K hK hKt => nQ i 0 K hK hKt)
      (closure (U j)) (hcompact j)
  have hscalar := gHl
    (fun k => ac3 (g k) (Q k) (hQ k)) h D U hU hmono bjv
    phi hsource c aJM nQ x hH
  have ach := pFq g Q hQ h D
    U hU hmono bjv hcompact p hp phi hsource c aJM nQ x bIW ahJ
      hepsilon cQ hC
  obtain ⟨jx, hjx⟩ := (isCompact_singleton (x := x)).elim_directed_cover U hU
    (by rw [bjv]; exact subset_univ _) hmono.directed_le
  filter_upwards [ach, hscalar, d7, hj, eventually_ge_atTop jx]
    with k ecf b2h d26 ddt fW7 N hN hNC hx
  let DQ := asA (g k) N.connection (Q k) (hQ k)
  have hfloor : H ≤ DQ.aF (phi k x) := by
    have zL := (abs_lt.mp (b2h DQ)).1
    dsimp only [H] at zL ⊢
    linarith
  have aar : Q k * H ≤ N.connection.aF (phi k x) := by
    have h := hfloor
    simp only [DQ, bnW] at h
    have hh := (le_div_iff₀ (hQ k)).mp
      (show H ≤ N.connection.aF (phi k x) / Q k by
        simpa only [div_eq_mul_inv, mul_comm] using h)
    simpa only [mul_comm] using hh
  have hUj : U j ⊆ (phi k).source := by
    rw [hsource k]
    exact subset_closure.trans d26.1
  have lYZ := pFI N (hQ k) hNC hH hx hfloor
  obtain ⟨a1K, yQ, _⟩ := lWa
    (phi k) hUj (hcompact j) (lYZ.trans ddt)
  have ax7 : x ∈ (phi k).source := by
    rw [hsource k]
    exact hmono fW7 (hjx (mem_singleton x))
  have azo := xOf h N (phi k)
    (hQ k) hNC hH ax7 hx aar a1K
    (fun z hz w => d26.2 _
      (subset_closure (yQ (mem_image_of_mem (phi k).symm hz))) w)
  obtain ⟨W, hWe, hWD, bkS, dB2, fW8⟩ := ecf N hN hNC hx
  refine ⟨W, hWe, hWD, bkS, dB2, ?_, fW8⟩
  rw [bkS]
  exact azo.trans_le (ENNReal.ofReal_le_ofReal (xPi bIW hC))
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.je
private theorem xO6
    {F : uO.{u}} {C : l5.{u}}
    {origin scale B eta : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : abI F C origin scale I U) (hU : IsOpen U)
    (hzero : (0 : ℝ) ∈ I)
    (hbound : ∀ s hs x, x ∈ U →
      |F.aPX (e.aaF s hs x)| ≤ B * scale)
    (abH : ∀ s hs x, x ∈ U →
      (F.connection (origin + s / scale)).agn
        (e.forward s hs x) ≤ eta * scale) :
    ∀ Y : Set (F.slice (origin + 0 / scale)).carrier,
      (∀ y ∈ Y, ∃ x ∈ U,
        e.aaF 0 hzero x = (⟨origin + 0 / scale, y⟩ : F.point)) →
      ∃ d : abI F (F.slice (origin + 0 / scale))
          origin scale I Y,
        (∀ hs y, y ∈ Y →
          d.aaF 0 hs y = (⟨origin + 0 / scale, y⟩ : F.point)) ∧
        (∀ s hs y, y ∈ Y → |F.aPX (d.aaF s hs y)| ≤ B * scale) ∧
        (∀ s hs y, y ∈ Y →
          (F.connection (origin + s / scale)).agn
            (d.forward s hs y) ≤ eta * scale) := by
  intro Y capture
  let chart := l1Z e hU 0 hzero
  have hY : Y ⊆ chart.target := by
    intro y hy
    obtain ⟨x, hx, hpoint⟩ := capture y hy
    exact ⟨x, hx, eq_of_heq (Sigma.mk.inj hpoint).2⟩
  have hmaps : MapsTo chart.symm Y U := fun _ hy => chart.symm.map_source (hY hy)
  let d := xMY e chart.symm Y hY hmaps
  refine ⟨d, ?_, ?_, ?_⟩
  · intro hs y hy
    change (⟨origin + 0 / scale, e.forward 0 hs (e.inverse 0 hzero y)⟩ : F.point) = _
    exact congrArg (fun x => (⟨origin + 0 / scale, x⟩ : F.point))
      (e.z7 0 hzero (hY hy))
  · intro s hs y hy
    exact hbound s hs (chart.symm y) (hmaps hy)
  · intro s hs y hy
    exact abH s hs (chart.symm y) (hmaps hy)
variable (F : ℕ → kW.{u}) (W : ∀ k, al9 (F k))
  (H : ∀ k, apc (W k)) (t : ℕ → ℝ)
  (ht : ∀ k, t k ∈ (H k).generalized.interval)
  (x : ∀ k, ((H k).generalized.slice (t k)).carrier)
  (al4 : ∀ k, 0 < ((F k).connection (t k)).aF
    ((H k).history.forward (t k) (ht k) (x k)))
  (alf : Tendsto (fun k => ((F k).connection (t k)).aF
    ((H k).history.forward (t k) (ht k) (x k))) atTop atTop)
local notation "V" => aDa F W H t ht x al4 alf
theorem xO7
    (k : ℕ) {C : l5.{u}} {U : Set C.carrier}
    {A T b c B eta : ℝ} (hT : 0 < T) (hb : b < -T) (hU : IsOpen U)
    (E : rJ (F k) C (t k) ((V).scale k) (Icc b 0) U)
    (e0 : abI (H k).generalized C (t k) ((V).scale k) (Icc c 0) U)
    (hzero : (0 : ℝ) ∈ Icc c 0)
    (aMu : ∀ s (hs : s ∈ Icc c 0) (hs' : s ∈ Icc b 0), ∀ z ∈ U,
      E.forward s hs' z = (H k).history.forward (t k + s / (V).scale k)
        (((H k).generalized.aXf _).mp ⟨e0.forward s hs z⟩)
        (e0.forward s hs z))
    (hbound : ∀ s hs z, z ∈ U →
      |((F k).connection (t k + s / (V).scale k)).iQ
        (E.forward s hs z)| ≤ B * (V).scale k)
    (abH : ∀ s hs z, z ∈ U →
      ((F k).connection (t k + s / (V).scale k)).agn
        (E.forward s hs z) ≤ eta * (V).scale k)
    (capture : ∀ y ∈ (V).aj2 k A, ∃ z ∈ U,
      e0.aaF 0 hzero z = (⟨t k, y⟩ : (H k).generalized.point)) :
    Nonempty (aJN V k A T B eta) := by
  obtain ⟨htime, d, hmap, _hmetric, hagree, _hmetricAgree⟩ :=
    pOh (H k) (ht k) hT hb hU E e0 aMu
  let zero : (0 : ℝ) ∈ Icc (-T) 0 := ⟨neg_nonpos.mpr hT.le, le_rfl⟩
  have lgM (s : ℝ) (hs : s ∈ Icc (-T) 0) (z : C.carrier) (hz : z ∈ U) :
      |(H k).generalized.aPX (d.aaF s hs z)| ≤ B * (V).scale k := by
    change |((H k).generalized.connection (t k + s / (V).scale k)).iQ
      (d.forward s hs z)| ≤ _
    rw [← (H k).dqx _ (htime s hs), hmap s hs z hz]
    exact hbound s _ z hz
  have xO8 (s : ℝ) (hs : s ∈ Icc (-T) 0) (z : C.carrier) (hz : z ∈ U) :
      ((H k).generalized.connection (t k + s / (V).scale k)).agn
        (d.forward s hs z) ≤ eta * (V).scale k := by
    rw [← (H k).ewU _ (htime s hs), hmap s hs z hz]
    exact abH s _ z hz
  have z8 := xO6 d hU zero lgM xO8
  rw [show t k + 0 / (V).scale k = t k by simp] at z8
  obtain ⟨based, agZ, hnorm, hneg⟩ := z8 ((V).aj2 k A) (by
    intro y hy
    obtain ⟨z, hz, hpoint⟩ := capture y hy
    refine ⟨z, hz, ?_⟩
    exact (congrArg
      (fun w => (⟨t k + 0 / (V).scale k, w⟩ : (H k).generalized.point))
      (hagree 0 hzero zero z hz)).trans hpoint)
  exact ⟨{ embedding := based
           aL2 := agZ
           apC := hnorm
           bA1 := hneg }⟩
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Topology ENNReal
universe u
namespace PoincareMT.je
theorem bei
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) (k : ℕ) (t : ℝ)
    (ht : t ∈ Icc (-G.exhaustion.time k) 0) :
    (S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k) ∈
      (S.flow (G.subsequence k)).interval := by
  apply ((S.flow (G.subsequence k)).aXf _).mp
  exact ⟨(G.embedding k).forward t ht G.limit.base⟩
theorem pNS
    {S : aew.{u}} {H : ℝ≥0∞}
    (hfinite : H ≠ ⊤)
    (G : ab9 S (acV H))
    (aKe : ∀ k, (S.flow k).interval ⊆ Ici 0)
    (t : ℝ) (ht : t ∈ acV H) :
    ∀ᶠ k : ℕ in atTop,
      t ∈ Icc (-G.exhaustion.time k) 0 ∧
      (S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k) ∈
        (S.flow (G.subsequence k)).interval ∧
      0 < (S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k) := by
  have ht' : -H.toReal < t ∧ t ≤ 0 := by
    rwa [chS hfinite] at ht
  let a := (t - H.toReal) / 2
  have hat : a < t := by dsimp [a]; linarith
  have ha : a ∈ acV H := by
    rw [chS hfinite]
    dsimp [a]
    constructor <;> linarith
  have hpair : ({a, t} : Set ℝ) ⊆ acV H := by
    intro s hs
    rcases mem_insert_iff.mp hs with rfl | hs
    · exact ha
    · exact mem_singleton_iff.mp hs ▸ ht
  filter_upwards [G.exhaustion.bJr {a, t}
    ((isCompact_singleton : Qg ({t} : Set ℝ)).insert a) hpair] with k hk
  have hak : a ∈ Icc (-G.exhaustion.time k) 0 := hk (by simp)
  have htk : t ∈ Icc (-G.exhaustion.time k) 0 := hk (by simp)
  refine ⟨htk, bei G k t htk, ?_⟩
  have hnonneg := aKe (G.subsequence k)
    (bei G k a hak)
  have hdiv := (div_lt_div_iff_of_pos_right (G.embedding k).iO).mpr hat
  change 0 ≤ (S.base (G.subsequence k)).1 + a / S.scale (G.subsequence k) at hnonneg
  linarith
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aKp
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {J : Set ℝ}
def xng (F : bY 3 M J)
    {a b : ℝ} (hab : a < b) (hI : Ico a b ⊆ J) : bY 3 M (Ico 0 (b - a)) where
  metric s := F.metric (a + s)
  connection s := F.connection (a + s)
  interval := ordConnected_Ico
  nontrivial := ⟨0, ⟨le_rfl, sub_pos.mpr hab⟩,
    (b - a) / 2, ⟨by linarith, by linarith⟩, by linarith⟩
  smooth := by
    have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun p : ℝ × M => (a + p.1, p.2)) :=
      (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd
    exact F.smooth.comp hs.contMDiffOn (fun p hp =>
      ⟨hI ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩)
  equation s hs x v w := by
    have htime : a + s ∈ J := hI ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hshift : HasDerivWithinAt (fun t : ℝ => a + t) 1 (Ico 0 (b - a)) s := by
      simpa only [id_eq] using ((hasDerivAt_id s).const_add a).hasDerivWithinAt
    have h := (F.equation (a + s) htime x v w).comp s hshift
      (fun t ht => hI ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    convert! h using 1
    simp only [mul_one]
theorem xnh
    [CompactSpace M] [ConnectedSpace M] [T3Space M] [SecondCountableTopology M]
    (hC : kD.{u}) (F : bY 3 M J)
    {a b : ℝ} (hab : a < b) (hI : Ico a b ⊆ J)
    (hpos : ∀ x : M, ∀ v w : Qc (𝓡 3) x,
      aO.afl (F.metric a) x v w →
        0 < (F.connection a).oH x v w)
    (aBT : ∀ L s : ℝ, s < b → ∃ t ∈ Ioo (max a s) b, ∃ x : M,
      L < (F.connection t).iQ x) :
    ∀ L : ℝ, ∃ s ∈ Ico a b, ∀ t ∈ Ioo s b, ∀ x : M,
      L ≤ (F.connection t).aF x := by
  let G := xng F hab hI
  have d9C : ∀ x : M, ∀ v w : Qc (𝓡 3) x,
      aO.afl (G.metric 0) x v w →
        0 < (G.connection 0).oH x v w := by
    change ∀ x : M, ∀ v w : TangentSpace (𝓡 3) x,
      aO.afl (F.metric (a + 0)) x v w →
        0 < (F.connection (a + 0)).oH x v w
    exact (congrArg (fun t => ∀ x : M, ∀ v w : Qc (𝓡 3) x,
      aO.afl (F.metric t) x v w →
        0 < (F.connection t).oH x v w) (add_zero a)).mpr hpos
  have lVW : ∀ L s : ℝ, s < b - a → ∃ t ∈ Ioo (max 0 s) (b - a), ∃ x : M,
      L < (G.connection t).iQ x := by
    intro L s hs
    obtain ⟨t, ht, x, hx⟩ := aBT L (a + s) (by linarith)
    have hta := (le_max_left a (a + s)).trans_lt ht.1
    have hts := (le_max_right a (a + s)).trans_lt ht.1
    refine ⟨t - a, ⟨max_lt (by linarith) (by linarith), by linarith [ht.2]⟩, x, ?_⟩
    change L < (F.connection (a + (t - a))).iQ x
    exact (congrArg (fun z => L < (F.connection z).iQ x)
      (show a + (t - a) = t by ring)).mpr hx
  intro L
  obtain ⟨s, hs0, hsb, hfloor⟩ :=
    jSU hC M (b - a) (sub_pos.mpr hab) G d9C lVW L
  refine ⟨a + s, ⟨by linarith, by linarith⟩, ?_⟩
  intro t ht x
  have h := hfloor (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x
  change L ≤ (F.connection (a + (t - a))).aF x at h
  exact (congrArg (fun z => L ≤ (F.connection z).aF x)
    (show a + (t - a) = t by ring)).mp h
theorem xni
    [CompactSpace M] [T3Space M] [SecondCountableTopology M]
    (hC : kD.{u}) (F : bY 3 M J) (p : M)
    {a b : ℝ} (hab : a < b) (hI : Ico a b ⊆ J)
    (hpos : ∀ x ∈ connectedComponent p, ∀ v w : Qc (𝓡 3) x,
      aO.afl (F.metric a) x v w →
        0 < (F.connection a).oH x v w)
    (aBT : ∀ L s : ℝ, s < b → ∃ t ∈ Ioo (max a s) b,
      ∃ x ∈ connectedComponent p, L < (F.connection t).iQ x) :
    ∀ L : ℝ, ∃ s ∈ Ico a b, ∀ t ∈ Ioo s b, ∀ x ∈ connectedComponent p,
      L ≤ (F.connection t).aF x := by
  let U := Poincare.atD (Qa ℝ (Fin 3)) p
  let : CompactSpace U := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  let G := F.baq p
  have d9C : ∀ x : U, ∀ v w : Qc (𝓡 3) x,
      aO.afl (G.metric a) x v w →
        0 < (G.connection a).oH x v w := by
    intro x
    exact (Proofs.wI.fWZ (G.connection a) (F.connection a)
      (f := (Subtype.val : U → M)) isOpen_univ contMDiff_subtype_val.contMDiffOn
      (fun y _ v w => F.uRl p a y v w) (mem_univ x)).mpr (hpos x x.2)
  have lVW : ∀ L s : ℝ, s < b → ∃ t ∈ Ioo (max a s) b, ∃ x : U,
      L < (G.connection t).iQ x := by
    intro L s hs
    obtain ⟨t, ht, x, hx, kq⟩ := aBT L s hs
    refine ⟨t, ht, ⟨x, hx⟩, ?_⟩
    simpa only [G, F.ffA] using kq
  intro L
  obtain ⟨s, hs, hfloor⟩ := xnh hC G hab hI d9C lVW L
  refine ⟨s, hs, ?_⟩
  intro t ht x hx
  simpa only [G, F.c0u] using hfloor t ht ⟨x, hx⟩
end PoincareMT.aKp
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.je
open Proofs.wI
theorem xIy
    (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p)
    {nO cutoff rho : ℝ} (params : dqM S p rho)
    {F : kW.{u}} {O : adG F}
    (inputs : a4C p nO cutoff F O)
    (caps : cCv p O inputs.old params.A params.eta params.theta) :
    ∀ (t : ℝ) (hT : t ∈ F.lG) [Nonempty (F.slice t).carrier],
      t ∈ abg O → wO (p.i - 1) ≤ t →
      ∀ i : Fin (F.event t hT).w6,
      ∀ y ∈ ((F.event t hT).caps i).carrier,
        params.c / (2 * (F.parameters.h t) ^ 2) ≤ (F.connection t).aF y := by
  intro t hT hn ht hstart i
  have z5 : F.n5 = S.n5 := by
    rw [inputs.old.alW, hp.ayk, S.brb]
  have bjw : HEq p.setup.anT S.apM.agW.flow := by
    rw [hp.ayk]
    exact S.b6Y
  have oq : HEq (O.aUS inputs.old.alW).anT
      S.apM.agW.flow :=
    (b2q O inputs.old.alW).trans bjw
  have lX : 0 < params.theta := by linarith [params.fYa]
  have hA : F.n5.s9.radius + 5 < params.A := by
    rw [z5]
    linarith [params.gIf, params.A_pos]
  apply fm5
    (O.aUS inputs.old.alW) hT i lX hA ht.2
    (fun J U e initial comparison => params.gIg F z5 _ oq
      t hT hn i J U e initial comparison
        (F.parameters.h_pos t (F.ao7 (F.aiI hT))))
  exact caps t hT ht hstart i
theorem l0i
    (P : aBn.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p)
    {nO rho : ℝ} (aqL : 0 < nO)
    (akr : nO ≤ p.r (Fin.last p.i)) (jD : 0 < rho)
    (params : dqM S p rho) :
    ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
      cutoff ≤ bwj p.setup.epsilon params.c nO ∧
      ∀ (F : kW.{u}) (O : adG F)
        (inputs : a4C p nO cutoff F O),
        cCv p O inputs.old params.A params.eta params.theta ∧
        (∀ (t : ℝ) (hT : t ∈ F.lG) [Nonempty (F.slice t).carrier],
          t ∈ abg O → wO (p.i - 1) ≤ t →
          ∀ i : Fin (F.event t hT).w6,
          ∀ y ∈ ((F.event t hT).caps i).carrier,
            params.c / (2 * (F.parameters.h t) ^ 2) ≤
              (F.connection t).aF y) ∧
        ∀ (T r : ℝ) (hT : 0 < T) (hTF : T ∈ F.vO)
          (x : (F.slice T).carrier) (H : cJ5 T hT hTF x r),
          wO p.i ≤ T → T ≤ O.H →
          fYb H rho params.bXV params.cvc →
            ∃ C : blj H.e9.geometry.toacL T
              (wO (p.i - 1))
              ((H.e9.geometry.ag2 T).identification H.center).val,
                C.barrier = aPZ p := by
  have lX : 0 < params.theta := by linarith [params.fYa]
  obtain ⟨c2F, xIz, hlast, adJ⟩ :=
    l0j S p hp nO aqL akr
      params.A params.eta params.theta params.A_pos params.aIP lX params.theta_one
  let aHt := min (bwj p.setup.epsilon params.c (rho / 2))
    (bwj p.setup.epsilon params.c nO)
  let cutoff := min c2F aHt
  have cQ : cutoff ≤ c2F := min_le_left _ _
  have hscalar : cutoff ≤ bwj p.setup.epsilon params.c (rho / 2) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have aqD : cutoff ≤ bwj p.setup.epsilon params.c nO :=
    (min_le_right _ _).trans (min_le_right _ _)
  have aix : 0 < cutoff := lt_min xIz
    (lt_min (gIh p.setup.epsilon_pos params.c_pos (half_pos jD))
      (gIh p.setup.epsilon_pos params.c_pos aqL))
  refine ⟨cutoff, aix, cQ.trans hlast, aqD, ?_⟩
  intro F O inputs
  let larger := inputs.cb3 cQ
  have caps : cCv p O inputs.old params.A params.eta params.theta :=
    adJ F O inputs.b62 inputs.old inputs.admissible inputs.amQ
      larger.scales inputs.canonical larger.overlap
  refine ⟨caps, xIy S p hp params inputs caps, ?_⟩
  intro T r hT hTF x H hnew hTH safe
  exact xIA P S p hp akr jD params hscalar
    inputs H hnew hTH safe caps
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
open wI
theorem xJQ
    (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p) :
    ∃ k : ℝ, 0 < k ∧ ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
      ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          a4C p nO cutoff F O →
          ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier),
            t ∈ abg O → wO (p.i - 1) ≤ t →
            ∀ (i : Fin (F.event t hT).w6) (H r : ℝ),
              0 < r → H * r ^ 2 ≤ 1 →
              ∀ z ∈ ((F.event t hT).caps i).carrier,
                (F.connection t).aF z ≤ 4 * H →
              ∀ q : (F.slice t).carrier,
                (F.metric t).edist z q ≤ ENNReal.ofReal (2 * r) →
                ∀ s : ℝ, 0 < s → s ≤ r →
                  ENNReal.ofReal (k * s ^ 3) ≤
                    m7 (F.metric t) ((F.metric t).ball q s) := by
  obtain ⟨l0W⟩ := S.apM.eba
  obtain ⟨c, hc, apU⟩ := l0W.clO
  obtain ⟨A, k, hA, hk, hdensity⟩ :=
    pMz S.n5 hc (by norm_num : (0 : ℝ) < 1)
  obtain ⟨eta, jh, a5R, hfloor⟩ := pMA
    S.apM hc (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hA apU
  have agt : 0 < A := by linarith [S.n5.s9.radius_pos]
  refine ⟨k, hk, ?_⟩
  intro nO aqL akr
  obtain ⟨cutoff, aix, hlast, adJ⟩ :=
    l0j S p hp nO aqL akr A eta (1 / 2)
      agt jh (by norm_num) (by norm_num)
  refine ⟨cutoff, aix, hlast, ?_⟩
  intro F O inputs t hT hn ht hstart i H r hr aed z hz aR9 q hdist s hs hsr
  have z5 : F.n5 = S.n5 := by
    rw [inputs.old.alW, hp.ayk, S.brb]
  have bjw : HEq p.setup.anT S.apM.agW.flow := by
    rw [hp.ayk]
    exact S.b6Y
  have oq : HEq (O.aUS inputs.old.alW).anT
      S.apM.agW.flow :=
    (b2q O inputs.old.alW).trans bjw
  have caps := adJ F O inputs.b62 inputs.old inputs.admissible inputs.amQ
    inputs.scales inputs.canonical inputs.overlap
  have aSc := caps t hT ht hstart i
  have hscalar := hfloor F z5 (O.aUS inputs.old.alW)
    oq t hT hn i ht.2 aSc z hz
  exact hdensity F z5 (O.aUS inputs.old.alW) t hT hn i
    eta (1 / 2) jh a5R (by norm_num) ht.2 aSc H r hr aed z hz hscalar
    aR9 q hdist s hs hsr
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
open wI
theorem xJM
    (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p) :
    ∃ k : ℝ, 0 < k ∧ ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
      ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          O.H ≤ wO (p.i + 1) →
          apF p F O → ayj F → ai7 F →
          aJk p F O nO cutoff →
          apl F (abg O) nO →
          (∀ t ∈ abg O ∩ aOG p,
            F.parameters.delta t ≤ cutoff) →
          ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier),
            t ∈ abg O → wO (p.i - 1) ≤ t →
            ∀ (i : Fin (F.event t hT).w6) (H r : ℝ),
              0 < r → H * r ^ 2 ≤ 1 →
              ∀ z ∈ ((F.event t hT).caps i).carrier,
                (F.connection t).aF z ≤ 4 * H →
              ∀ q : (F.slice t).carrier,
                (F.metric t).edist z q ≤ ENNReal.ofReal (2 * r) →
                ∀ s : ℝ, 0 < s → s ≤ r →
                  ENNReal.ofReal (k * s ^ 3) ≤
                    m7 (F.metric t) ((F.metric t).ball q s) := by
  obtain ⟨l0W⟩ := S.apM.eba
  obtain ⟨c, hc, apU⟩ := l0W.clO
  obtain ⟨A, k, hA, hk, hdensity⟩ :=
    pMz S.n5 hc (by norm_num : (0 : ℝ) < 1)
  obtain ⟨eta, jh, a5R, hfloor⟩ := pMA
    S.apM hc (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hA apU
  have agt : 0 < A := by linarith [S.n5.s9.radius_pos]
  refine ⟨k, hk, ?_⟩
  intro nO aqL akr
  obtain ⟨cutoff, aix, hlast, daK⟩ :=
    PoincareMT.je.pKU S.apM
      S.gH8 p
      (by simpa only [hp.ayk] using S.brb)
      nO aqL akr A eta (1 / 2) agt jh (by norm_num) (by norm_num)
  refine ⟨cutoff, aix, hlast, ?_⟩
  intro F O hH old admissible amQ scales canonical overlap
    t hT hn ht hstart i H r hr aed z hz aR9 q hdist s hs hsr
  have z5 : F.n5 = S.n5 := by
    rw [old.alW, hp.ayk, S.brb]
  have bjw : HEq p.setup.anT S.apM.agW.flow := by
    rw [hp.ayk]
    exact S.b6Y
  have oq : HEq (O.aUS old.alW).anT
      S.apM.agW.flow :=
    (b2q O old.alW).trans bjw
  have caps := daK F O hH old admissible amQ scales canonical overlap
  have aSc := caps t hT ht hstart i
  have hscalar := hfloor F z5 (O.aUS old.alW)
    oq t hT hn i ht.2 aSc z hz
  exact hdensity F z5 (O.aUS old.alW) t hT hn i
    eta (1 / 2) jh a5R (by norm_num) ht.2 aSc H r hr aed z hz hscalar
    aR9 q hdist s hs hsr
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.Proofs.je
theorem xJb {A tau B : ℝ}
    (hA : 0 < A) (kB : 0 < tau) (hB : 0 ≤ B) :
    ∃ rho : ℝ, 0 < rho ∧ rho ≤ A ∧ rho ^ 2 ≤ tau ∧ B ≤ rho⁻¹ ^ 2 := by
  obtain ⟨r, hr, htime, hbound⟩ := xJc kB hB
  let rho := min A r
  have mo : 0 < rho := lt_min hA hr
  have hle : rho ≤ r := min_le_right _ _
  have yQ : r⁻¹ ≤ rho⁻¹ := (inv_le_inv₀ hr mo).mpr hle
  refine ⟨rho, mo, min_le_left _ _, ?_, ?_⟩
  · exact (pow_le_pow_left₀ mo.le hle 2).trans htime
  · exact hbound.trans (pow_le_pow_left₀ (inv_pos.mpr hr).le yQ 2)
theorem xJa
    (F : ℕ → kW.{u}) (W : ∀ n, al9 (F n))
    (H : ∀ n, apc (W n)) (t : ℕ → ℝ)
    (ht : ∀ n, t n ∈ (H n).generalized.interval)
    (x : ∀ n, ((H n).generalized.slice (t n)).carrier)
    (al4 : ∀ n, 0 < ((F n).connection (t n)).aF
      ((H n).history.forward (t n) (ht n) (x n)))
    (alf : Tendsto (fun n => ((F n).connection (t n)).aF
      ((H n).history.forward (t n) (ht n) (x n))) atTop atTop)
    {k A tau B epsilon : ℝ} (hk : 0 < k) (hA : 0 < A)
    (kB : 0 < tau) (hB : 0 ≤ B) (hepsilon : 0 < epsilon)
    (bm6 : ∀ n, (F n).parameters.epsilon = epsilon)
    (J : ℕ → Set ℝ)
    (xJd : ∀ᶠ n in atTop,
      cu2 (F n) (J n) k (fun _ _ => True) ∧ t n ∈ J n) :
    let V := PoincareMT.je.aDa F W H t ht x al4 alf
    (∀ᶠ n in atTop,
      ∃ e : rJ (F n) ((F n).slice (t n)) (t n) (V.scale n)
          (Icc (-tau) 0) (((F n).metric (t n)).ball
            ((H n).history.forward (t n) (ht n) (x n)) (A / Real.sqrt (V.scale n))),
        (∀ h y, y ∈ ((F n).metric (t n)).ball
          ((H n).history.forward (t n) (ht n) (x n)) (A / Real.sqrt (V.scale n)) →
            HEq (e.forward 0 h y) y) ∧
        ∀ s hs y, y ∈ ((F n).metric (t n)).ball
            ((H n).history.forward (t n) (ht n) (x n)) (A / Real.sqrt (V.scale n)) →
          ((F n).connection (t n + s / V.scale n)).iQ
            (e.forward s hs y) ≤ B * V.scale n) →
    ∃ rho v : ℝ, 0 < rho ∧ 0 < v ∧ ∀ᶠ n in atTop,
      ENNReal.ofReal (v / (Real.sqrt (V.scale n)) ^ 3) ≤
        m7 ((V.flow n).metric (V.base n).1) (V.aj2 n rho) := by
  intro V cylinders
  obtain ⟨rho, jD, xJe, htime, hbound⟩ :=
    xJb hA kB hB
  refine ⟨rho, k * rho ^ 3, jD, mul_pos hk (pow_pos jD _), ?_⟩
  have cQ := xJf jD hepsilon V.scale V.bts
  filter_upwards [xJd, cylinders, cQ] with n hn he hs
  obtain ⟨e, hbase, kq⟩ := he
  have oD : ((F n).metric (t n)).ball
      ((H n).history.forward (t n) (ht n) (x n)) (rho / Real.sqrt (V.scale n)) ⊆
      ((F n).metric (t n)).ball
      ((H n).history.forward (t n) (ht n) (x n)) (A / Real.sqrt (V.scale n)) := by
    intro y hy
    exact hy.trans_le (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right xJe (Real.sqrt_nonneg _)))
  let l0K := e.restrict (Subset.refl (Icc (-tau) 0)) ordConnected_Icc oD
  have aao : rho / Real.sqrt (V.scale n) ≤ (F n).parameters.epsilon :=
    (bm6 n).symm ▸ hs.2
  exact xJg (H n) hn.1 hn.2 (ht n) hs.1 jD htime hbound
    aao (x n) l0K (fun h y hy => hbase h y (oD hy))
    (fun s hs y hy => kq s hs y (oD hy))
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Function MeasureTheory
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.je
open Proofs.wI
theorem xKy
    {K : agd} (p : afC K)
    {nO cutoff a : ℝ} (ha : 0 < a)
    (akr : nO ≤ p.r (Fin.last p.i))
    (ixG : cutoff ≤ 1)
    (ixH : cutoff ≤ Real.sqrt a / (2 * p.setup.epsilon))
    {F : kW.{u}} {O : adG F}
    (inputs : a4C p nO cutoff F O)
    {t : ℝ} (ht : t ∈ abg O)
    (aR4 : wO (p.i - 1) ≤ t) :
    (F.parameters.h t) ^ 2 ≤ a / 4 := by
  have scales := inputs.old.eTx inputs.b62.2 akr
    inputs.scales inputs.overlap
  have hdelta := scales.bcC t ⟨ht, aR4⟩
  have hd0 := (F.parameters.avI t ht.1).le
  have hd1 := hdelta.trans ixG
  have c7G : (F.parameters.delta t) ^ 2 ≤ F.parameters.delta t := by
    nlinarith only [hd0, hd1]
  have htime := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2)
    p.setup.epsilon_pos)).mp (hdelta.trans ixH)
  have hde : F.parameters.delta t * F.parameters.epsilon ≤ Real.sqrt a / 2 := by
    rw [inputs.old.aaX]
    nlinarith only [htime]
  have hh : F.parameters.h t ≤ Real.sqrt a / 2 := calc
    _ ≤ (F.parameters.delta t) ^ 2 * F.parameters.r t := F.parameters.h_le t ht.1
    _ ≤ F.parameters.delta t * F.parameters.r t :=
      mul_le_mul_of_nonneg_right c7G (F.parameters.r_pos t ht.1).le
    _ ≤ F.parameters.delta t * F.parameters.epsilon :=
      mul_le_mul_of_nonneg_left (F.parameters.bd5 t ht.1) hd0
    _ ≤ _ := hde
  nlinarith only [hh, (F.parameters.h_pos t ht.1).le,
    Real.sqrt_nonneg a, Real.sq_sqrt ha.le]
theorem xKz
    (P : aBn.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p)
    {nO cutoff rho : ℝ} (akr : nO ≤ p.r (Fin.last p.i))
    (params : dqM S p rho)
    (ixG : cutoff ≤ 1)
    (ixH : cutoff ≤ Real.sqrt params.bXV / (2 * p.setup.epsilon))
    {F : kW.{u}} {O : adG F}
    (inputs : a4C p nO cutoff F O)
    {T r : ℝ} {hT : 0 < T} {hTF : T ∈ F.vO} {x : (F.slice T).carrier}
    (H : cJ5 T hT hTF x r) (hTH : T ≤ O.H)
    (caps : cCv p O inputs.old params.A params.eta params.theta)
    {t : ℝ} (ht : t ∈ Ico (wO (p.i - 1)) T)
    (b2s : t ∈ F.lG) (aR4 : t < T - 2 * params.bXV) :
    ∃ K : Set H.e9.history.generalized.point, Qg K ∧
      (∀ v ∈ dFe H.e9.geometry.toacL T
        (wO (p.i - 1))
        ((H.e9.geometry.ag2 T).identification H.center).val
        (aPZ p), v.1 = t → v ∈ K) ∧
      ∃ N : Set H.e9.history.generalized.point, Qg N ∧
        ∃ delta : ℝ, 0 < delta ∧
          ∀ v ∈ dFe H.e9.geometry.toacL T
            (wO (p.i - 1))
            ((H.e9.geometry.ag2 T).identification H.center).val
            (aPZ p), v.1 ∈ Icc t (t + delta) → v ∈ N := by
  classical
  have aR9 : T ≤ wO (p.i + 1) := hTH.trans inputs.b62.2
  have ko : Icc 0 T ⊆ H.e9.history.generalized.interval := by
    rw [H.e9.history.aPg]
    exact fun _ hs => hs
  have z5 : F.n5 = S.n5 := by
    rw [inputs.old.alW, hp.ayk, S.brb]
  have bjw : HEq p.setup.anT S.apM.agW.flow := by
    rw [hp.ayk]
    exact S.b6Y
  have oq : HEq (O.aUS inputs.old.alW).anT
      S.apM.agW.flow :=
    (b2q O inputs.old.alW).trans bjw
  have lX : 0 < params.theta := by linarith [params.fYa]
  have adr : F.n5.s9.radius + 5 < params.A / 2 := by
    rw [z5]
    exact params.gIf
  have ht0 : 0 ≤ t := F.ao7 (F.aiI b2s)
  have htime : t ∈ H.e9.history.generalized.interval := ko ⟨ht0, ht.2.le⟩
  have cnO : t ∈ abg O := ⟨ht0, ht.2.trans_le hTH⟩
  have hn : Nonempty (F.slice t).carrier :=
    (F.fkU T hT hTF ⟨x⟩).cm9 t ⟨ht0, ht.2.le⟩
  let : CompactSpace (F.slice t).carrier :=
    isCompact_univ_iff.mp (F.aLV t (F.aiI b2s))
  have hh : 0 < F.parameters.h t := F.parameters.h_pos t ht0
  have ju := xKy p params.cvc akr
    ixG ixH inputs cnO ht.1
  have ixh (i : Fin (F.event t b2s).w6) :
      ∃ Q : cvd H.e9.geometry (F.slice t) (F.metric t)
        ((F.event t b2s).caps i).tip t T params.A (F.parameters.h t)
        params.c params.mu params.theta,
          Nonempty (ddF H.e9.history Q) := by
    apply pLT H.e9.history H.e9.geometry
      P.m13 (O.aUS inputs.old.alW) b2s i ht.2 hTH
      lX ko
    · intro J U e initial comparison hzero s hs hst y hy v
      exact params.jUH F z5 _ oq t J U e initial.chart comparison
        hzero s hs hst y hy v
    · intro J U e initial comparison s hs hst y hy
      exact params.gIg F z5 _ oq t b2s hn i J U e initial comparison
        hh s hs hst y hy
    · exact caps t b2s cnO ht.1 i
  choose Q hQ using ixh
  let origin := fun i => Classical.choice (hQ i)
  have htop (i) : (Q i).top ≤ T - params.bXV := by
    have xKA := mul_le_mul_of_nonneg_right params.theta_one.le
      (sq_nonneg (F.parameters.h t))
    nlinarith only [(Q i).gIo, xKA, ju, aR4, params.cvc]
  let Z := dFe H.e9.geometry.toacL T
    (wO (p.i - 1))
    ((H.e9.geometry.ag2 T).identification H.center).val (aPZ p)
  have kO : ∀ v ∈ Z, ∀ i, v ∉ (Q i).gIj := by
    rintro v ⟨tau, kB, hbound, y, path, afT, b, hb, rfl⟩ i ⟨w, hi, aBW, heq⟩
    have aed := ixd P p H inputs.amQ aR9
      path hbound afT
    exact pMT (Q i) P.m12 params.cJD params.A_pos hh
      params.c_pos params.theta_one (exv p).le params.cvc
      params.fYg params.fYh (htop i) path aed hb w hi aBW heq.symm
  have ahL : ∀ y : (H.e9.history.generalized.slice t).carrier,
      (⟨t, y⟩ : H.e9.history.generalized.point) ∈ Z →
        H.e9.history.history.forward t htime y ∈
          fYi F t b2s (params.A / 2) := by
    intro y hy hbad
    obtain ⟨i, hi⟩ := mem_iUnion.mp hbad
    obtain ⟨tau, kB, hbound, z, path, afT, b, hb, heq⟩ := hy
    have aed := ixd P p H inputs.amQ aR9
      path hbound afT
    have lB : T - b = t := by
      have abf := path.ay6 b hb
      change (path.curve b).1 = T - b at abf
      exact abf.symm.trans (congrArg Sigma.fst heq)
    have hbpos : 0 < b := by linarith [ht.2]
    have hi' : H.e9.history.history.forward t htime y ∈
        (F.metric t).ball ((F.event t b2s).caps i).tip
          (params.A * F.parameters.h t / 2) := by
      have hrad : params.A / 2 * F.parameters.h t = params.A * F.parameters.h t / 2 := by
        ring
      simpa only [hrad] using hi
    exact xKB H.e9.history (Q i) (origin i) P.m12
      params.cJD params.A_pos hh params.c_pos params.theta_one
      (exv p).le params.cvc params.fYg
      params.fYh (htop i) path aed ⟨hbpos, hb.2⟩ lB htime y hi' heq
  obtain ⟨hK, l7⟩ := jUI F t b2s adr
  obtain ⟨hcompact, w7⟩ := l0t H.e9.history htime hK l7
  refine ⟨_, hcompact, ?_, ?_⟩
  · rintro ⟨s, y⟩ hv lB
    change s = t at lB
    subst s
    exact w7 y (ahL y hv)
  · exact l0u H.e9.history H.e9.geometry
      b2s ht.2 ko adr Q origin kO ahL
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
noncomputable def cCn
    (S : afB.{u})
    (B : aG5.{u} S.setup.C) (K : ℝ) : ℝ :=
  (256 * aTJ S B * (2 * K))⁻¹
theorem jTs
    (S : afB.{u})
    (B : aG5.{u} S.setup.C) {K : ℝ} (hK : 1 ≤ K) :
    0 < cCn S B K ∧
      cCn S B K ≤ 1 ∧
      64 * aTJ S B * (2 * K) *
        (2 * cCn S B K) ≤ 1 := by
  have hA : 1 ≤ aTJ S B := le_max_left _ _
  have agt := dqy S B
  have hL : 1 ≤ 2 * K := by linarith
  have alq : 0 < 2 * K := by linarith
  have hprod : 1 ≤ aTJ S B * (2 * K) := by
    simpa only [one_mul] using mul_le_mul hA hL zero_le_one agt.le
  have hden : 0 < 256 * aTJ S B * (2 * K) := by positivity
  refine ⟨inv_pos.mpr hden, (inv_le_one₀ hden).mpr (by nlinarith), ?_⟩
  have heq : 64 * aTJ S B * (2 * K) *
      (2 * cCn S B K) = 1 / 2 := by
    unfold cCn
    field_simp [agt.ne', alq.ne']
    ring
  rw [heq]
  norm_num
theorem xtw
    (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    {K : ℝ} (hK : 1 ≤ K) (p : afC S.constants)
    {F : kW.{u}} (O : adG F)
    (awR : F.n5 = S.setup.n5)
    (aPY : F.aj5 = S.constants) (hC : F.parameters.C = S.setup.C)
    {base Q r a eta : ℝ} (hBase : base ∈ Ico (wO p.i) O.H)
    (aN1 : 64 * (2 * cCn S B K + 1) ≤ Q)
    (aAE : B.bo6 ≤ Q) (aCi : r⁻¹ ^ 2 ≤ Q)
    (awX : ai7 F)
    (auz : apl F (abg O ∩ Iio base) r)
    (aGp : ∀ t ∈ abg O ∩
        Ico (wO (p.i - 1)) O.H,
      F.parameters.delta t ≤ B.delta S.setup.n5 S.constants)
    (P : aBn.{u}) {Z : l5.{u}} {U : Set Z.carrier}
    (e : rJ F Z base Q (Icc a 0) U)
    (ha : a ∈ Icc (-2 * cCn S B K) 0)
    (bGm : ∀ x ∈ U, (F.connection (base + 0 / Q)).aF
      (e.forward 0 ⟨ha.2, le_rfl⟩ x) ≤ (2 * K) * Q)
    (jh : 0 < eta) (bT5 : bP8 (8 * K) eta ≤ Q) :
    ∀ s (hs : s ∈ Icc a 0), ∀ x ∈ U,
      (F.connection (base + s / Q)).aF (e.forward s hs x) ≤ (8 * K) * Q ∧
      |(F.connection (base + s / Q)).iQ (e.forward s hs x)| ≤
        (13 * max (8 * K) 1) * Q ∧
      (F.connection (base + s / Q)).agn (e.forward s hs x) ≤ eta * Q := by
  have hd := jTs S B hK
  have hdelta := hd.1
  have hA := dqy S B
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hT : 0 ≤ 2 * cCn S B K := by positivity
  have haT : -(2 * cCn S B K) ≤ a := by linarith [ha.1]
  have hL : 1 ≤ 2 * K := by linarith
  have tO : 64 * aTJ S B * (2 * K) * (-a) ≤ 1 := by
    apply le_trans _ hd.2.2
    apply mul_le_mul_of_nonneg_left (by linarith [ha.1])
    positivity
  have ab5 : bP8 (4 * (2 * K)) eta ≤ Q := by
    simpa only [show 4 * (2 * K) = 8 * K by ring] using bT5
  intro s hs x hx
  have hscalar := lW3 S B p O awR aPY hC
    hBase hT aN1 aAE aCi awX auz aGp
    ⟨P.m04, P.m13.a4h⟩ e ha.2 haT hx hL (bGm x hx) tO s hs
  have kq := xtx S B p O awR aPY hC
    hBase hT aN1 aAE aCi awX auz aGp
    P e ha.2 haT hx hL (bGm x hx) tO jh ab5 s hs
  exact ⟨by nlinarith only [hscalar], by
    simpa only [show 4 * (2 * K) = 8 * K by ring] using kq⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem pFo
    {ι : Type*} (F : ℕ → kW.{u}) (t Q : ℕ → ℝ) (hQ : ∀ k, 0 < Q k)
    {X : Type v} [Qb X] [Qe E X]
    [Qf (𝓡 3) ∞ X] [T2Space X] [T3Space X] [ConnectedSpace X]
    (h : RiemannianMetric 3 X) (D : aO h)
    (U : ℕ → Set X) (hU : ∀ k, IsOpen (U k)) (hmono : Monotone U)
    (bjv : (⋃ k, U k) = univ) (hcompact : ∀ j, Qg (closure (U j)))
    (p : X) (hp : ∀ j, p ∈ U j)
    (phi : ∀ k, Qh (𝓡 3) (𝓡 3) X ((F k).slice (t k)).carrier ∞)
    (hsource : ∀ k, (phi k).source = U k)
    (c : ι → Qh (𝓡 3) (𝓡 3) X E ∞)
    (aJM : ∀ x : X, ∃ i, x ∈ (c i).source)
    (nQ : ∀ i j K, Qg K → K ⊆ (c i).target → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ j
        ((ac3 ((F k).metric (t k)) (Q k) (hQ k)).c7
          (phi k ∘ (c i).symm)))
      (iteratedFDeriv ℝ j (h.c7 (c i).symm)) atTop K)
    (x : X) (bIW : 0 < D.aF x)
    (ahJ : ∀ R : ℝ, 0 < R → ∃ j, ∀ᶠ k in atTop,
      (ac3 ((F k).metric (t k)) (Q k) (hQ k)).ball (phi k x) R ⊆ phi k '' U j)
    {epsilon C : ℝ} (hepsilon : 0 < epsilon) (cQ : 2 * epsilon < 1 / 2)
    (eUN : epsilon ≤ 1 / 200) (hC : 0 < C)
    (ae8 : ∀ᶠ k in atTop,
      ajR (F k) (t k) (phi k x) epsilon C) :
    (∃ W : d9 h, W.connection = D ∧ W.epsilon = 2 * epsilon ∧
      D.aF x ≤ (4 * max 1 C) * D.aF W.center) ∨
        Qg (univ : Set X) := by
  let g := fun k => (F k).metric (t k)
  let gQ := fun k => ac3 (g k) (Q k) (hQ k)
  have ach := pFp
    gQ h D U hU hmono bjv hcompact p hp phi hsource c aJM nQ x bIW ahJ
      hepsilon cQ
  have hcap := pFq
    g Q hQ h D U hU hmono bjv hcompact p hp phi hsource c aJM nQ
      x bIW ahJ hepsilon cQ hC
  have xO := pFg
    g Q hQ h D U hU hmono bjv phi hsource c aJM nQ x bIW ahJ hC
  have aeV := pFh
    g Q hQ h D U hU hmono bjv phi hsource c aJM nQ x bIW ahJ eUN
  obtain ⟨k, ecf, b5e, lWe, lWf, lWg⟩ :=
    (ach.and (hcap.and (xO.and (aeV.and ae8)))).exists
  cases lWg with
  | b9 N hx =>
      obtain ⟨W, dET, dEU, bkS, _⟩ :=
        ecf (N.b9.rescale (Q k) (hQ k)) N.aaX hx
      refine Or.inl ⟨W, dEU, dET, ?_⟩
      rw [bkS]
      have hA : (1 : ℝ) ≤ 4 * max 1 C := by linarith [le_max_left (1 : ℝ) C]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hA bIW.le
  | cap N he hNC _ hx =>
      obtain ⟨W, dET, dEU, _, dB2, _⟩ := b5e N he hNC hx
      exact Or.inl ⟨W, dEU, dET, dB2⟩
  | component N hx => exact Or.inr (lWe ((F k).connection (t k)) N hx)
  | round N hx => exact Or.inr (lWf ((F k).connection (t k)) N hx)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem pF6
    {F : kW.{u}} {W : al9 F}
    (H : apc W) {base Q tau R r : ℝ}
    (hbase : base ∈ H.generalized.interval) (kB : 0 < tau)
    (x : (H.generalized.slice base).carrier) (hr : 0 ≤ r) (hrR : r < R)
    (e : rJ F (F.slice base) base Q (Icc (-tau) 0)
      ((F.metric base).ball (H.history.forward base hbase x) R))
    (agZ : ∀ hs y, y ∈ (F.metric base).ball (H.history.forward base hbase x) R →
      HEq (e.forward 0 hs y) y) :
    (F.metric base).ball (H.history.forward base hbase x) R ⊆
        range (H.history.forward base hbase) ∧
      Qg (closure ((H.generalized.metric base).ball x r)) ∧
      m7 (H.generalized.metric base)
          ((H.generalized.metric base).ball x r) =
        m7 (F.metric base)
          ((F.metric base).ball (H.history.forward base hbase x) r) := by
  let h0 : (0 : ℝ) ∈ Icc (-tau) 0 := ⟨neg_nonpos.mpr kB.le, le_rfl⟩
  have l7 := e.dds h0
    ⟨-tau, ⟨le_rfl, neg_nonpos.mpr kB.le⟩, neg_lt_zero.mpr kB⟩
  have hball : (F.metric base).ball (H.history.forward base hbase x) R ⊆
      range (H.history.forward base hbase) := by
    rw [H.b2n]
    intro y hy
    have he : (⟨base + 0 / Q, e.forward 0 h0 y⟩ : Σ t, (F.slice t).carrier) =
        ⟨base, y⟩ := Sigma.ext (by simp) (agZ h0 y hy)
    exact (congrArg (fun p : Σ t, (F.slice t).carrier =>
      p.2 ∈ aUP F p.1) he).mp (l7 ⟨y, hy, rfl⟩)
  let phi := lVw H base hbase
  have hm (y : (H.generalized.slice base).carrier)
      (v w : Qc (𝓡 3) y) :
      (H.generalized.metric base).inner y v w = (F.metric base).inner (phi y)
        (mfderiv (𝓡 3) (𝓡 3) phi y v) (mfderiv (𝓡 3) (𝓡 3) phi y w) :=
    (H.history.amg base hbase y v w).symm
  let a := (R - r) / 2
  have ha : 0 < a := by dsimp only [a]; linarith
  have hcenter : H.history.forward base hbase x ∈
      (F.metric base).ball (H.history.forward base hbase x) a := by
    change (F.metric base).edist _ _ < ENNReal.ofReal a
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr ha
  have hcl : closure ((F.metric base).ball (H.history.forward base hbase x) r) ⊆
      (F.metric base).ball (H.history.forward base hbase x) R :=
    (F.metric base).gE9 ha.le hr
      (by dsimp only [a]; linarith) hcenter
  have hcompact := F.aLV base (H.history.afN hbase)
  refine ⟨hball, ?_, ?_⟩
  · exact pGb (H.generalized.metric base) (F.metric base)
      phi rfl hm x r (hcompact.of_isClosed_subset isClosed_closure (subset_univ _))
      (hcl.trans hball)
  · apply H.pGc base hbase x r
    rw [← H.b2n base hbase]
    intro y hy
    exact hball (hy.trans_le (ENNReal.ofReal_le_ofReal hrR.le))
variable (F : ℕ → kW.{u}) (W : ∀ n, al9 (F n))
  (H : ∀ n, apc (W n)) (t : ℕ → ℝ)
  (ht : ∀ n, t n ∈ (H n).generalized.interval)
  (x : ∀ n, ((H n).generalized.slice (t n)).carrier)
  (al4 : ∀ n, 0 < ((F n).connection (t n)).aF
    ((H n).history.forward (t n) (ht n) (x n)))
  (alf : Tendsto (fun n => ((F n).connection (t n)).aF
    ((H n).history.forward (t n) (ht n) (x n))) atTop atTop)
local notation "V" => aDa F W H t ht x al4 alf
theorem xrz
    (A tau : ℕ → ℝ) (kB : ∀ j, 0 < tau j)
    (hA : ∀ a : ℝ, 0 < a → ∃ j, a < A j)
    (agz : ∀ j, ∀ᶠ n in atTop,
      ∃ e : rJ (F n) ((F n).slice (t n)) (t n) ((V).scale n)
          (Icc (-(tau j)) 0) (((F n).metric (t n)).ball
            ((H n).history.forward (t n) (ht n) (x n)) (A j / Real.sqrt ((V).scale n))),
        ∀ hs y, y ∈ ((F n).metric (t n)).ball
            ((H n).history.forward (t n) (ht n) (x n)) (A j / Real.sqrt ((V).scale n)) →
          HEq (e.forward 0 hs y) y) :
    bT0 V := by
  intro a ha
  obtain ⟨j, hj⟩ := hA a ha
  filter_upwards [agz j] with n hn
  obtain ⟨e, he⟩ := hn
  have hroot : 0 < Real.sqrt ((V).scale n) := Real.sqrt_pos.mpr ((V).aez n)
  exact (pF6 (H n) (ht n) (kB j) (x n)
    (div_pos ha hroot).le (div_lt_div_of_pos_right hj hroot) e he).2.1
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M51
open auj
theorem bq9.complete
    {S : afB.{u}}
    {N : aKm S} {C : a0R S N}
    {n : ℕ} {F : kW.{u}} (X : bq9 S N C n F)
    (aiz : bfZ S) (P : btn.{u})
    (d : ℝ) (hd : (schedule S N C).Delta 0 ≤ d)
    (count : ∀ (B : ℝ) (V₀ : ℝ≥0∞) (hMin : ℝ),
      0 < B → V₀ ≠ (⊤ : ℝ≥0∞) → 0 < hMin →
      ∃ bound : ℕ, ∀ (G : kW.{u}) (O : adG G),
        G.n5 = S.setup.n5 → G.aj5 = S.constants →
        O.H ≤ B → ea4 G O →
        m7 (G.metric 0) univ ≤ V₀ →
        (∀ t ∈ G.lG ∩ abg O,
          G.parameters.delta t ≤ d ∧ hMin ≤ G.parameters.h t) →
        ∀ A : Finset ℝ,
          (↑A : Set ℝ) ⊆ G.lG ∩ abg O → A.card ≤ bound)
    (delta : ℝ → ℝ)
    (hdelta : ∀ t, 0 ≤ t → F.parameters.delta t = delta t)
    (bk3 : ∀ j t, t ∈ auk j → 0 ≤ t →
      F.parameters.r t = (schedule S N C).r j ∧
      F.parameters.kappa t = (schedule S N C).kappa j ∧
      F.parameters.h t = S.setup.selector.h (delta t * F.parameters.r t) (delta t))
    (j8 : ∀ j t, t ∈ auk j → 0 ≤ t →
      delta t ≤ (schedule S N C).Delta j) :
    ∃ Y : bq9 S N C n F,
      Y.observation.H = wO ((aFf S N C n).i + 1) := by
  obtain ⟨bound, hbound⟩ := wDV S N C n F P.m13
    d hd count delta hdelta j8
  exact X.wDW aiz P delta hdelta bk3 j8 bound hbound
end PoincareMT.M51
namespace PoincareMT.dpH
variable {M : Type u} [Qb M] [MeasurableSpace M] [BorelSpace M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [CompactSpace M] [Nonempty M]
theorem wC2 (S : afB.{u})
    (N : aKm S) (C : a0R S N)
    (I : aPs (M := M))
    (hRP : dnf (M := M))
    (delta : ℝ → ℝ) (hmono : AntitoneOn delta (Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < delta t)
    (j8 : ∀ j t, t ∈ auk j → 0 ≤ t →
      delta t ≤ (auj.schedule S N C).Delta j) :
    ∃ F : kW.{u},
      F.n5 = S.setup.n5 ∧
      F.aj5 = S.constants ∧
      F.parameters = (auj.schedule S N C).parameters delta hmono hpos ∧
      (∃ e : Qi (𝓡 3) (𝓡 3) M (F.slice 0).carrier ∞,
        ∀ x v w, (F.metric 0).inner (e x)
          (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w) =
            I.metric.inner x v w) ∧
      ∃ X : M51.bq9 S N C 0 F, X.extension = aC8.refl F := by
  obtain ⟨F, hstd, hK, hP, _hslice, hS, _hAd, b5o, hshape, oC,
      O, hstart, j6, _hStd, hprefix, _hcontrols, _hnoncollapsed, cW, _hslab⟩ :=
    wCu S N C I hRP delta hmono hpos j8
  have policy : aIo F F.vO := by
    constructor
    · intro t _ht hs
      exact (Set.notMem_empty t (hS ▸ hs)).elim
    · intro t _ht hs
      exact (Set.notMem_empty t (hS ▸ hs)).elim
  have htail : M51.dD4 F := by
    rcases hshape with ahv | ⟨T, hT, hJ, L, _hL⟩
    · exact Or.inl ahv
    · exact Or.inr ⟨T, (by linarith only [hT]), hJ, ⟨L⟩⟩
  have hleft : wO (auj.aFf S N C 0).i ≤ O.H := by
    norm_num [auj.bv6, wO]
    exact hstart.le
  have hright : O.H ≤ wO ((auj.aFf S N C 0).i + 1) := by
    norm_num [auj.bv6, wO]
    exact j6
  refine ⟨F, hstd, hK, hP, oC,
    M51.bq9.lJ1 O hprefix b5o policy htail hleft hright ?_, rfl⟩
  intro h
  apply (cW ?_).1
  norm_num [auj.bv6, wO] at h
  exact h
end PoincareMT.dpH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.M08
export PoincareMT.acL (axc)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (eWk)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (bJE)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
private noncomputable local instance : Qj (Qa ℝ (Fin 3) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance : NormedSpace ℝ (Qa ℝ (Fin 3) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance :
    Qj (Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance :
    NormedSpace ℝ (Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem pZ2
    (j5 : aaM.{u} 3) (j : G.jN.index)
    (x0 : G.jN.wA j) {T a b : ℝ} (hab : a ≤ b)
    (theta : ℝ → (G.oZ.interval (G.jN.interval j)).Point)
    (lX : Qk theta (Icc a b))
    (lB : ∀ s ∈ Icc a b, (theta s).val = T - s ^ 2)
    (alpha : ℝ → G.jN.wA j) (aal : Qk alpha (Icc a b))
    (w : M08.axc (Qa ℝ (Fin 3)) a b)
    (d : ℝ → Qa ℝ (Fin 3))
    (hd : (w : ℝ → Qa ℝ (Fin 3)) =ᵐ[volume.restrict (Icc a b)] d) :
    b67 j theta alpha w = ∫ s in a..b,
      k6.cuf (G.jN.wA j) (G.jN.metric j).metric
        T x0 (s, (alpha s).val) (d s) (d s) / 2 +
      k6.cgL j theta x0 (s, (alpha s).val) := by
  let B := k6.cuf (G.jN.wA j)
    (G.jN.metric j).metric T x0
  let V := k6.cgL j theta x0
  have htime (s : ℝ) (hs : s ∈ Icc a b) :
      T - s ^ 2 ∈ (G.jN.interval j).domain := by
    rw [← lB s hs]
    exact (theta s).property
  have hB := (k6.gAE (G.jN.wA j)
    (G.jN.metric j).metric (G.jN.metric j).smooth T x0 htime).continuousOn
  have r7 : Qk (fun s => (s, (alpha s).val)) (Icc a b) :=
    continuousOn_id.prodMk (continuous_subtype_val.comp_continuousOn aal)
  have hBc : Qk (fun s => B (s, (alpha s).val)) (Icc a b) :=
    hB.comp r7 (fun _ hs => ⟨hs, (alpha _).property⟩)
  have aOh : IntervalIntegrable (fun s => B (s, (alpha s).val) (w s) (w s) / 2)
      volume a b :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (M08.eWk _ (M08.bJE hBc) w)).div_const 2
  have lC (s : ℝ) :
      (chartAt (Qa ℝ (Fin 3)) x0).symm (alpha s).val = alpha s := by
    change (chartAt (EuclideanSpace ℝ (Fin 3)) x0).symm
      ((chartAt (Qa ℝ (Fin 3)) x0) (alpha s)) = alpha s
    apply (chartAt (Qa ℝ (Fin 3)) x0).left_inv
    rw [(G.jN.wA j).bAE]
    exact mem_univ _
  have hVeq (s : ℝ) : V (s, (alpha s).val) = 2 * s ^ 2 *
      afA G.wC
        ((G.jN.cylinder j).tol9 (theta s, alpha s)) := by
    simp only [V, k6.cgL, lC]
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  have hVc : Qk (fun s => V (s, (alpha s).val)) (Icc a b) := by
    simp only [hVeq]
    have hscalar := H.bdO.continuous.comp (G.jN.cylinder j).smooth.continuous
    exact (continuousOn_const.mul (continuousOn_id.pow 2)).mul
      (hscalar.comp_continuousOn (lX.prodMk aal))
  have heq : b67 j theta alpha w =
      (∫ s in a..b, B (s, (alpha s).val) (w s) (w s) / 2) +
        ∫ s in a..b, V (s, (alpha s).val) := by
    unfold b67
    congr 1
    · apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hab] at hs
      simp only [B, k6.fQK, lB s hs]
      ring
    · exact intervalIntegral.integral_congr (fun s _ => (hVeq s).symm)
  rw [heq, ← intervalIntegral.integral_add aOh (hVc.intervalIntegrable_of_Icc hab)]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le hab]
  filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hd] with s hs
  rw [hs]
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.M08
export PoincareMT.acL (axc)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
theorem pZS (j : G.jN.index)
    (theta : ℝ → (G.oZ.interval (G.jN.interval j)).Point)
    (alpha : ℝ → G.jN.wA j) (g : ℝ → G.Point) {C : Set ℝ} {s : ℝ}
    (hC : C ∈ 𝓝 s)
    (heq : g =ᶠ[𝓝 s] fun r => (G.jN.cylinder j).tol9 (theta r, alpha r))
    (lX : MDifferentiableAt (𝓘(ℝ, ℝ)) (𝓡∂ 1) theta s)
    (aal : MDifferentiableAt (𝓘(ℝ, ℝ)) (𝓡 3) alpha s) :
    k6.a4q G g C s =
      2 * s ^ 2 * afA G.wC
        ((G.jN.cylinder j).tol9 (theta s, alpha s)) +
      (1 / 2 : ℝ) * ((G.jN.metric j).metric (theta s).val).inner (alpha s)
        (deriv (fun r => (alpha r).val) s) (deriv (fun r => (alpha r).val) s) := by
  have hd := heq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := gI 3)
  unfold k6.a4q k6.bcs
  rw [mfderivWithin_of_mem_nhds (I := 𝓘(ℝ, ℝ)) (I' := gI 3) hC,
    hd, heq.eq_of_nhds]
  change 2 * s ^ 2 * afA G.wC _ + (1 / 2 : ℝ) *
    G.e9.q8.inner _
      (k6.aEb G
        (fun r => (G.jN.cylinder j).tol9 (theta r, alpha r)) s)
      (k6.aEb G
        (fun r => (G.jN.cylinder j).tol9 (theta r, alpha r)) s) = _
  rw [k6.iiU j theta alpha lX aal,
    ← (G.jN.metric j).ahN]
theorem ynG (j5 : aaM.{u} 3)
    (j : G.jN.index) {a b : ℝ} (hab : a ≤ b)
    (theta : ℝ → (G.oZ.interval (G.jN.interval j)).Point)
    (alpha : ℝ → G.jN.wA j) (g : ℝ → G.Point) {C : Set ℝ}
    (hsub : Icc a b ⊆ C)
    (lX : Qd (𝓘(ℝ, ℝ)) (𝓡∂ 1) 1 theta (Icc a b))
    (aal : Qd (𝓘(ℝ, ℝ)) (𝓡 3) 1 alpha (Icc a b))
    (heq : EqOn g (fun r => (G.jN.cylinder j).tol9 (theta r, alpha r))
      (Icc a b))
    (hint : IntervalIntegrable (k6.a4q G g C) volume a b)
    (v : M08.axc (Qa ℝ (Fin 3)) a b)
    (hv : (v : ℝ → Qa ℝ (Fin 3)) =ᵐ[volume.restrict (Icc a b)]
      deriv (fun r => (alpha r).val)) :
    b67 j theta alpha v = ∫ s in a..b, k6.a4q G g C s := by
  let V := fun s => 2 * s ^ 2 * afA G.wC
    ((G.jN.cylinder j).tol9 (theta s, alpha s))
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  have hscalar := H.bdO.continuous.comp
    (G.jN.cylinder j).smooth.continuous
  have hV : Qk V (Icc a b) :=
    (continuousOn_const.mul (continuousOn_id.pow 2)).mul
      (hscalar.comp_continuousOn (lX.continuousOn.prodMk aal.continuousOn))
  have csq : IntervalIntegrable V volume a b := hV.intervalIntegrable_of_Icc hab
  have aOh : (∫ s in a..b, (1 / 2 : ℝ) *
      ((G.jN.metric j).metric (theta s).val).inner (alpha s) (v s) (v s)) =
      ∫ s in a..b, k6.a4q G g C s - V s := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    have hmem : ∀ᵐ s ∂volume.restrict (Icc a b), s ∈ Ioo a b := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hv, hmem] with s hs hsI
    have hsg : C ∈ 𝓝 s := mem_of_superset (isOpen_Ioo.mem_nhds hsI)
      (Ioo_subset_Icc_self.trans hsub)
    have hrec : g =ᶠ[𝓝 s] fun r =>
        (G.jN.cylinder j).tol9 (theta r, alpha r) := by
      filter_upwards [isOpen_Ioo.mem_nhds hsI] with r hr
      exact heq (Ioo_subset_Icc_self hr)
    have ht := ((lX s (Ioo_subset_Icc_self hsI)).contMDiffAt
      (Icc_mem_nhds hsI.1 hsI.2)).mdifferentiableAt (by simp)
    have ha := ((aal s (Ioo_subset_Icc_self hsI)).contMDiffAt
      (Icc_mem_nhds hsI.1 hsI.2)).mdifferentiableAt (by simp)
    rw [pZS j theta alpha g hsg hrec ht ha, hs]
    exact (add_sub_cancel_left _ _).symm
  unfold b67
  rw [aOh, intervalIntegral.integral_sub hint csq]
  exact sub_add_cancel _ _
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
theorem pZ3 {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : Monotone t)
    (hab : t 0 < t (Fin.last m)) (gamma : ℝ → G.Point) (kN : Continuous gamma)
    (T : ℝ) (lB : ∀ s ∈ Icc (t 0) (t (Fin.last m)),
      G.e9.rW (gamma s) = T - s ^ 2)
    (e : Fin m → cvp G) (l r : Fin m → ℝ)
    (aPA : ∀ i, Icc (l i) (r i) ⊆ Icc (t 0) (t (Fin.last m)))
    (lP : ∀ i, Icc (t i.castSucc) (t i.succ) ⊆ Icc (l i) (r i))
    (iJ : ∀ i s, s ∈ Icc (t i.castSucc) (t i.succ) →
      Icc (l i) (r i) ∈ 𝓝[Icc (t 0) (t (Fin.last m))] s)
    (hsrc : ∀ i, MapsTo gamma (Icc (l i) (r i)) (e i).source)
    (alpha : ∀ i, ℝ → G.jN.wA (e i).index)
    (aal : ∀ i, ContMDiff (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (alpha i))
    (hleft : ∀ i, alpha i (t i.castSucc) = ((e i).lift (gamma (t i.castSucc))).2)
    (hright : ∀ i, alpha i (t i.succ) = ((e i).lift (gamma (t i.succ))).2)
    (f0g : ∀ i, alpha i =ᶠ[𝓝 (t i.castSucc)]
      fun _ => ((e i).lift (gamma (t i.castSucc))).2)
    (gKn : ∀ i, alpha i =ᶠ[𝓝 (t i.succ)]
      fun _ => ((e i).lift (gamma (t i.succ))).2) :
    ∃ g : ℝ → G.Point,
      Qd (𝓘(ℝ, ℝ)) (gI 3) ∞ g (Icc (t 0) (t (Fin.last m))) ∧
      (∀ i s, s ∈ Icc (t i.castSucc) (t i.succ) →
        g s = (G.jN.cylinder (e i).index).tol9
          (((e i).lift (gamma s)).1, alpha i s)) ∧
      g (t 0) = gamma (t 0) ∧ g (t (Fin.last m)) = gamma (t (Fin.last m)) ∧
      ∀ s ∈ Icc (t 0) (t (Fin.last m)),
        G.e9.rW (g s) = T - s ^ 2 := by
  classical
  let A := Icc (t 0) (t (Fin.last m))
  let beta (i : Fin m) (s : ℝ) := (G.jN.cylinder (e i).index).tol9
    (((e i).lift (gamma s)).1, alpha i s)
  have aam (i : Fin m) :
      Qd (𝓘(ℝ, ℝ)) (gI 3) ∞ (beta i) (Icc (l i) (r i)) :=
    (G.jN.cylinder (e i).index).smooth.comp_contMDiffOn
      ((iBe (e i) gamma T (hsrc i)
        (fun s hs => lB s (aPA i hs))).prodMk (aal i).contMDiffOn)
  have aj4 (i : Fin m) : t i.castSucc ≤ t i.succ := ht (Fin.castSucc_le_succ i)
  have pZ5 (i : Fin m) : beta i (t i.castSucc) = gamma (t i.castSucc) := by
    change (G.jN.cylinder (e i).index).tol9
      (((e i).lift (gamma (t i.castSucc))).1, alpha i (t i.castSucc)) = _
    rw [hleft i]
    exact (e i).right_inv _ (hsrc i (lP i ⟨le_rfl, aj4 i⟩))
  have yny (i : Fin m) : beta i (t i.succ) = gamma (t i.succ) := by
    change (G.jN.cylinder (e i).index).tol9
      (((e i).lift (gamma (t i.succ))).1, alpha i (t i.succ)) = _
    rw [hright i]
    exact (e i).right_inv _ (hsrc i (lP i ⟨aj4 i, le_rfl⟩))
  have hpair {i j : Fin m} (hij : i < j)
      (hi : t i.castSucc < t i.succ) (hj : t j.castSucc < t j.succ)
      {c : ℝ} (hci : c ∈ Icc (t i.castSucc) (t i.succ))
      (hcj : c ∈ Icc (t j.castSucc) (t j.succ)) :
      beta i =ᶠ[𝓝 c] beta j := by
    obtain ⟨dVr, ynz, hc⟩ := ynA t ht hij hi hj hci hcj
    have hiG : beta i =ᶠ[𝓝 c] fun s => (G.jN.cylinder (e i).index).tol9
        (((e i).lift (gamma s)).1, ((e i).lift (gamma c)).2) := by
      rw [dVr]
      filter_upwards [gKn i] with s hs
      exact congrArg (fun z => (G.jN.cylinder (e i).index).tol9
        (((e i).lift (gamma s)).1, z)) hs
    have hjG : beta j =ᶠ[𝓝 c] fun s => (G.jN.cylinder (e j).index).tol9
        (((e j).lift (gamma s)).1, ((e j).lift (gamma c)).2) := by
      rw [ynz]
      filter_upwards [f0g j] with s hs
      exact congrArg (fun z => (G.jN.cylinder (e j).index).tol9
        (((e j).lift (gamma s)).1, z)) hs
    exact (hiG.trans (ynD (e i) (e j) gamma kN lB hc
      (hsrc i (lP i hci)) (hsrc j (lP j hcj)))).trans hjG.symm
  let Active := {i : Fin m // t i.castSucc < t i.succ}
  have hcover (s : ℝ) (hs : s ∈ A) :
      ∃ i : Active, s ∈ Icc (t i.val.castSucc) (t i.val.succ) := by
    obtain ⟨i, hi, hsi⟩ := l96 t ht hab hs
    exact ⟨⟨i, hi⟩, hsi⟩
  let : Nonempty Active := ⟨Classical.choose (hcover (t 0) ⟨le_rfl, hab.le⟩)⟩
  obtain ⟨g, hg, aiE, _⟩ := ynE A
    (fun i : Active => Icc (t i.val.castSucc) (t i.val.succ)) (fun _ => isClosed_Icc)
    hcover (fun i => beta i.val)
    (fun i s _ hs => (aam i.val s (lP i.val hs)).mono_of_mem_nhdsWithin
      (iJ i.val s hs)) (fun i j s _ hi hj => by
      rcases lt_trichotomy i.val j.val with hij | hij | hji
      · exact (hpair hij i.property j.property hi hj).filter_mono nhdsWithin_le_nhds
      · simpa only [hij] using (Filter.EventuallyEq.rfl : beta j.val =ᶠ[𝓝[A] s] beta j.val)
      · exact (hpair hji j.property i.property hj hi).symm.filter_mono nhdsWithin_le_nhds)
  have cak (k : Fin (m + 1)) : g (t k) = gamma (t k) := by
    have hk : t k ∈ A := ⟨ht (Fin.zero_le k), ht (Fin.le_last k)⟩
    obtain ⟨i, hi⟩ := hcover (t k) hk
    rw [aiE i ⟨hk, hi⟩]
    rcases ynF t ht k i.val hi with hl | hr
    · rw [hl, pZ5]
    · rw [hr, yny]
  refine ⟨g, hg, ?_, cak 0, cak (Fin.last m), ?_⟩
  · intro i s hs
    by_cases hi : t i.castSucc < t i.succ
    · exact aiE ⟨i, hi⟩ ⟨aPA i (lP i hs), hs⟩
    · have heq : t i.castSucc = t i.succ := le_antisymm (aj4 i) (le_of_not_gt hi)
      have hs' : s = t i.castSucc := le_antisymm (hs.2.trans heq.symm.le) hs.1
      change g s = beta i s
      rw [hs', cak, pZ5]
  · intro s hs
    obtain ⟨i, hi⟩ := hcover s hs
    rw [aiE i ⟨hs, hi⟩]
    change G.e9.rW ((G.jN.cylinder (e i.val).index).tol9
      (((e i.val).lift (gamma s)).1, alpha i.val s)) = _
    rw [(G.jN.cylinder (e i.val).index).asE,
      (e i.val).clock (gamma s) (hsrc i.val (lP i.val hi))]
    exact lB s hs
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.M08
export PoincareMT.acL (axc)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
theorem yn6 (j5 : aaM.{u} 3)
    {T tau : ℝ} {x y : G.Point} (p : ℕ → zH G T 0 tau x y)
    (gamma : ℝ → G.Point) (kN : Continuous gamma)
    {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : Monotone t)
    (hta : t 0 = 0) (htb : t (Fin.last m) = Real.sqrt tau)
    (e : Fin m → cvp G) (K : Fin m → Set G.Point)
    (hK : ∀ i, IsCompact (K i)) (hKU : ∀ i, K i ⊆ (e i).source)
    (arf : ∀ i k, MapsTo (fun s => (p k).curve (s ^ 2))
      (Icc (t i.castSucc) (t i.succ)) (K i))
    (ccd : ∀ i, MapsTo gamma (Icc (t i.castSucc) (t i.succ)) (K i))
    (hlim :
      let : Bundle.RiemannianBundle (TangentSpace (gI 3) : G.Point → Type _) :=
        ⟨(k6.bCY G.e9).toRiemannianMetric⟩
      let : EMetricSpace G.Point := .ofRiemannianMetric (gI 3) G.Point
      TendstoUniformlyOn (fun k s => (p k).curve (s ^ 2)) gamma atTop (Icc 0 (Real.sqrt tau)))
    {D L : ℝ} (zQ : ∀ k,
      IntervalIntegrable (k6.aFz (p k)) volume 0 (Real.sqrt tau) ∧
      (∫ s in 0..Real.sqrt tau, k6.aFz (p k) s) ≤ D)
    (afT : Tendsto (fun k => ag5 G (p k)) atTop (𝓝 L)) :
    ∃ w : ∀ i : Fin m, M08.axc (EuclideanSpace ℝ (Fin 3)) (t i.castSucc) (t i.succ),
      (∀ i s, s ∈ Icc (t i.castSucc) (t i.succ) →
        ((e i).lift (gamma s)).2.val = ((e i).lift (gamma (t i.castSucc))).2.val +
          ∫ r in t i.castSucc..s, w i r) ∧
      (∑ i, dFL (e i) gamma (w i)) ≤ L := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (gI 3) : G.Point → Type _) :=
    ⟨(k6.bCY G.e9).toRiemannianMetric⟩
  let : EMetricSpace G.Point := .ofRiemannianMetric (gI 3) G.Point
  have ha (i : Fin m) : 0 ≤ t i.castSucc := hta ▸ ht (Fin.zero_le _)
  have hb (i : Fin m) : t i.succ ≤ Real.sqrt tau := htb ▸ ht (Fin.le_last _)
  have hab (i : Fin m) : t i.castSucc ≤ t i.succ := ht (Fin.castSucc_le_succ i)
  have hsub (i : Fin m) : Icc (t i.castSucc) (t i.succ) ⊆ Icc 0 (Real.sqrt tau) :=
    Icc_subset_Icc (ha i) (hb i)
  obtain ⟨v, w, B, phi, jw, hv, hw, anz, aaj⟩ := ynJ
    e (fun i => t i.castSucc) (fun i => t i.succ) ha hb hab K hK hKU p gamma
    arf ccd (fun i s hs => hlim.tendsto_at (hsub i hs)) zQ
  refine ⟨w, anz, ?_⟩
  have hC (i : Fin m) : 0 ≤ B i := (norm_nonneg (w i)).trans (hw i)
  have jvi (i : Fin m) : TendstoUniformlyOn
      (fun k s => (p (phi k)).curve (s ^ 2)) gamma atTop
        (Icc (t i.castSucc) (t i.succ)) := by
    intro U hU
    exact jw.tendsto_atTop.eventually ((hlim.mono (hsub i)) U hU)
  apply ynU j5 e (fun i => t i.castSucc) (fun i => t i.succ)
    hab K hK hKU (fun k s => (p (phi k)).curve (s ^ 2)) gamma
    (fun i k => (k6.cug (p (phi k))).mono
      (by simpa only [nU, Real.sqrt_zero] using hsub i))
    (fun _ => kN.continuousOn) (fun i k => arf i (phi k)) ccd jvi
    (fun i k => v i (phi k)) w B hC (fun i k => (hv i (phi k)).1) aaj
    (fun k => ag5 G (p (phi k))) L (afT.comp jw.tendsto_atTop)
  intro k
  exact (ynR j5 (p (phi k)) t ht hta htb e
    (fun i s hs => hKU i (arf i (phi k) hs)) (fun i => v i (phi k))
    (fun i => (hv i (phi k)).2)).le
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Bundle
open scoped Topology Manifold ContDiff
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem pYr
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (Z : G.Horizontal x)
    {sk : ℕ → ℝ} {s : ℝ} (hs : 0 < s) (hsk : Tendsto sk atTop (𝓝 s))
    (akt : ∀ k, (Z, sk k) ∈ E.domain)
    (hbelow : ∀ᶠ k in atTop, 0 < sk k ∧ sk k < s)
    (z : TotalSpace (Qa ℝ (Fin n)) G.Horizontal)
    (fjd : MapClusterPt z atTop (fun k => brt E Z (sk k))) :
    ∃ r : ℝ, s ≤ r ∧
      Icc 0 r ∈ 𝓝[{w | 0 ≤ w ∧ T - w ^ 2 ∈ I.domain}] s ∧
      (Z, r) ∈ E.domain := by
  have htime : Continuous G.e9.rW :=
    (show ContMDiff (gI n) 𝓘(ℝ, ℝ) ∞ G.e9.rW
      from G.e9.bdJ).continuous
  have yh8 : Continuous
      (fun z : TotalSpace (Qa ℝ (Fin n)) G.Horizontal =>
        G.e9.rW z.proj) :=
    htime.comp (FiberBundle.continuous_proj _ _)
  have yh9 := fjd.continuousAt_comp yh8.continuousAt
  have yia : Tendsto
      (fun k => G.e9.rW (brt E Z (sk k)).proj)
      atTop (𝓝 (T - s ^ 2)) := by
    have heq : (fun k => G.e9.rW (brt E Z (sk k)).proj) =
        fun k => T - (sk k) ^ 2 := funext (fun k => E.clock Z (sk k) (akt k))
    rw [heq]
    exact tendsto_const_nhds.sub (hsk.pow 2)
  have lB : G.e9.rW z.proj = T - s ^ 2 :=
    eq_of_nhds_neBot (yh9.clusterPt.mono yia).neBot
  have hT : T ∈ I.domain := by
    rw [← G.e9.ct9]
    exact ⟨x, E.a0H⟩
  obtain ⟨l, r, hl, hls, hsr, iJ, bql⟩ :=
    yib jo j5 hT hs z lB
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.mp bql
  have yic : Tendsto sk atTop
      (𝓝[{w | 0 ≤ w ∧ T - w ^ 2 ∈ I.domain}] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hsk, Eventually.of_forall (fun k => E.cII (akt k))⟩
  have fZ9 := yic.eventually hA
  have yid : ∀ᶠ k in atTop, l < sk k := hsk.eventually (Ioi_mem_nhds hls)
  obtain ⟨k, hBk, hAk, hlk, hkpos, hks⟩ :=
    ((fjd.frequently hB).and_eventually (fZ9.and (yid.and hbelow))).exists
  obtain ⟨q₀, q₁, p, R, extension, aCz, hpoint, abx⟩ :=
    (hAB (show (sk k, brt E Z (sk k)) ∈ A ×ˢ B from ⟨hAk, hBk⟩)).2
      (E.clock Z (sk k) (akt k))
  let P : aIj G T ((sk k) ^ 2) x (E.gamma Z (sk k)) Z := {
    path := E.path Z (sk k) (akt k) hkpos
    adZ := E.adZ Z (sk k) (akt k) hkpos
    extension := E.c0O Z (sk k) (akt k) hkpos
    euler := E.da5 Z (sk k) (akt k) hkpos
    bSZ := E.eO0 Z (sk k) (akt k) hkpos
  }
  have zW := yh2 E (akt k) hkpos
  have yie : (brt E Z (sk k)).proj = P.adZ.curve (sk k) :=
    congrArg TotalSpace.proj zW
  have yif : HEq (brt E Z (sk k)).2
      (P.adZ.zP (sk k)) := (TotalSpace.ext_iff.mp zW).2
  obtain ⟨q, Q, _⟩ := yig jo j5 hl.le hlk
    (hks.trans_le hsr) P R extension aCz (hpoint.trans yie) (abx.trans yif)
  exact ⟨r, hsr, mem_of_superset iJ (Icc_subset_Icc hl.le le_rfl),
    (E.dnr Z r (hs.trans_le hsr)).mpr ⟨q, ⟨Q⟩⟩⟩
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.M08
export PoincareMT.acL (axc)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
theorem pZM (e : cvp G)
    {gamma : ℝ → G.Point} {J : Set ℝ}
    (kN : Qd (𝓘(ℝ, ℝ)) (gI 3) 1 gamma J)
    (hsource : MapsTo gamma J e.source) :
    ContDiffOn ℝ 1 (fun s => (e.lift (gamma s)).2.val) J := by
  have hpair := (e.smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp kN hsource
  have ag1 : Qd (𝓘(ℝ, ℝ)) (𝓡 3) 1
      (fun s => (e.lift (gamma s)).2) J := fun s hs => (hpair s hs).snd
  have hval : ContMDiff (𝓡 3) (𝓡 3) 1
      (Subtype.val : G.jN.wA e.index → Qa ℝ (Fin 3)) :=
    contMDiff_subtype_val
  exact (hval.comp_contMDiffOn ag1).contDiffOn
theorem ylU {a c b : ℝ}
    (hab : a < b) (_hac : a ≤ c) (_hcb : c ≤ b)
    (gamma : ℝ → G.Point) (kN : Continuous gamma)
    (hleft : Qd (𝓘(ℝ, ℝ)) (gI 3) 1 gamma (Icc a c))
    (hright : Qd (𝓘(ℝ, ℝ)) (gI 3) 1 gamma (Icc c b)) :
    ∃ R : cTO gamma a b,
      ∀ i, (R.velocity i : ℝ → Qa ℝ (Fin 3))
        =ᵐ[volume.restrict (Icc (R.node i.castSucc) (R.node i.succ))]
          deriv (fun s => ((R.gauge i).lift (gamma s)).2.val) := by
  classical
  have hlim :
      let : Bundle.RiemannianBundle (Qc (gI 3) : G.Point → Type _) :=
        ⟨(k6.bCY G.e9).toRiemannianMetric⟩
      let : EMetricSpace G.Point := .ofRiemannianMetric (gI 3) G.Point
      TendstoUniformlyOn (fun _ : ℕ => gamma) gamma atTop (Icc a b) := by
    let : Bundle.RiemannianBundle (Qc (gI 3) : G.Point → Type _) :=
      ⟨(k6.bCY G.e9).toRiemannianMetric⟩
    let : EMetricSpace G.Point := .ofRiemannianMetric (gI 3) G.Point
    change TendstoUniformlyOn (fun _ : ℕ => gamma) gamma atTop (Icc a b)
    intro U hU
    exact Eventually.of_forall (fun _ _ _ => refl_mem_uniformity hU)
  obtain ⟨m, t, e, l, r, K, N, _, ht, hta, htb, hp, _⟩ :=
    ymm hab gamma kN (fun _ : ℕ => gamma) hlim
  have aPA (i : Fin m) : Icc (l i) (r i) ⊆ Icc a b :=
    Icc_subset_Icc (hp i).1 (hp i).2.2.1
  have lP (i : Fin m) : Icc (t i.castSucc) (t i.succ) ⊆ Icc (l i) (r i) :=
    Icc_subset_Icc (hp i).2.2.2.1 (hp i).2.2.2.2.1
  have hsrc (i : Fin m) : MapsTo gamma (Icc (l i) (r i)) (e i).source := by
    intro s hs
    exact (hp i).2.2.2.2.2.2.2.1 (interior_subset
      ((hp i).2.2.2.2.2.2.1 (mem_image_of_mem gamma hs)))
  have anz (i : Fin m) :
      ∃ v : M08.axc (Qa ℝ (Fin 3)) (t i.castSucc) (t i.succ),
        (v : ℝ → Qa ℝ (Fin 3))
          =ᵐ[volume.restrict (Icc (t i.castSucc) (t i.succ))]
            deriv (fun s => ((e i).lift (gamma s)).2.val) ∧
        ∀ s ∈ Icc (t i.castSucc) (t i.succ),
          ((e i).lift (gamma s)).2.val = ((e i).lift (gamma (t i.castSucc))).2.val +
            ∫ z in t i.castSucc..s, v z := by
    apply ymk (c := c) (ht (Fin.castSucc_le_succ i))
    · apply pZM (e i)
      · exact hleft.mono (fun _ hs => ⟨(aPA i (lP i hs.1)).1, hs.2⟩)
      · exact fun _ hs => hsrc i (lP i hs.1)
    · apply pZM (e i)
      · exact hright.mono (fun _ hs => ⟨hs.2, (aPA i (lP i hs.1)).2⟩)
      · exact fun _ hs => hsrc i (lP i hs.1)
  choose v hv hprim using anz
  let R : cTO gamma a b := {
    count := m
    node := t
    monotone := ht
    first := hta
    last := htb
    gauge := e
    left := l
    right := r
    eWj := aPA
    bem := lP
    near := fun i => (hp i).2.2.2.2.2.2.2.2
    source := hsrc
    velocity := v
    primitive := hprim }
  exact ⟨R, hv⟩
end PoincareMT.Proofs.wI
end
section
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aaI
theorem pTy
    (n d : ℕ) (K Z : ℕ → ℝ) (hK : ∀ j, 0 ≤ K j)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {M : Type*} [Qb M] [T2Space M]
        [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
        {s T : ℝ} (F : bY n M (Ioc s T))
        {U : Set (Qa ℝ (Fin n))}, IsOpen U →
        ∀ {e : Qa ℝ (Fin n) → M}, Qd (𝓡 n) (𝓡 n) ∞ e U →
        (∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible) →
        ∀ {t : ℝ}, s < t → t < T → T - t ≤ 1 →
        ∀ {x : Qa ℝ (Fin n)}, x ∈ U →
        (∀ r ∈ Ico t T, ∀ v,
          a * ‖v‖ ^ 2 ≤ (F.metric r).c7 e x v v ∧
          (F.metric r).c7 e x v v ≤ b * ‖v‖ ^ 2) →
        (∀ j ≤ d, ∀ r ∈ Ico t T,
          (F.connection r).aah j (e x) ≤ K j) →
        (∀ j ≤ d, ‖iteratedFDeriv ℝ j ((F.metric t).c7 e) x‖ ≤ Z j) →
        ∀ r ∈ Icc t T, ∀ j ≤ d,
          ‖iteratedFDeriv ℝ j ((F.metric r).c7 e) x -
            iteratedFDeriv ℝ j ((F.metric t).c7 e) x‖ ≤ B * (r - t) := by
  obtain ⟨B, hB, htime⟩ := pSP n d K Z hK ha hb
  refine ⟨B, hB, ?_⟩
  intro M _ _ _ _ s T F U hU e he hi t hst htT hlen x hx hell kq oC r hr j hj
  obtain rfl | htr := hr.1.eq_or_lt
  · simp
  · let Fr := Poincare.Geometry.bY.ad8.asr F
      (show Ioc s r ⊆ Ioc s T from fun q hq => ⟨hq.1, hq.2.trans hr.2⟩)
      ordConnected_Ioc
      (show (Ioc s r).Nontrivial from
        ⟨t, ⟨hst, htr.le⟩, r, ⟨hst.trans htr, le_rfl⟩, htr.ne⟩)
    exact htime Fr hU he hi hst htr (by linarith [hr.2]) hx
      (fun q hq => hell q ⟨hq.1, hq.2.trans_le hr.2⟩)
      (fun k hk q hq => kq k hk q ⟨hq.1, hq.2.trans_le hr.2⟩) oC j hj
end PoincareMT.aaI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN
theorem w7G (P : kD.{0}) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ delta →
        ∀ T : ℝ, 1 / 2 ≤ T → T ≤ 1 →
        ∀ (F : bY 3 cZ (Icc 0 T)) (x : cZ)
          (N : ah5 epsilon⁻¹ x), mC (F.metric 0) →
          (∀ s ∈ Icc (0 : ℝ) T,
            acF epsilon (s - T) (oP (F.metric s) N.coordinate)) →
          (F.connection T).aah k x ≤ C := by
  obtain ⟨delta, hdelta, hbound⟩ := w7D
  refine ⟨min delta (1 / 24), lt_min hdelta (by norm_num), fun k => ?_⟩
  obtain ⟨C, hC, axL⟩ := P.bfE 3 k 2 2 (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have aoK : 0 < (1 / 2 : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨C / (1 / 2 : ℝ) ^ ((k : ℝ) / 2), div_pos hC aoK,
    fun epsilon he bWZ T gGC d8M F x N hcomplete lZ => ?_⟩
  have hT : 0 < T := lt_of_lt_of_le (by norm_num) gGC
  have aZV : epsilon ≤ 1 / 24 := bWZ.trans (min_le_right _ _)
  have jRp : epsilon ≤ delta := bWZ.trans (min_le_left _ _)
  have hball : (F.metric 0).ball x (1 / 2) ⊆ N.carrier :=
    N.w7H (F.metric 0) he aZV
      ⟨by linarith, by linarith⟩ (lZ 0 ⟨le_rfl, hT.le⟩)
  have kq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T)
      (y : cZ) (hy : y ∈ (F.metric 0).ball x (1 / 2)) :
      (F.connection s).iQ y ≤ 2 :=
    (hbound epsilon he jRp (s - T) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      (F.metric s) (F.connection s) x N (lZ s hs) y (hball hy)).le
  have hcompact : Qg (closure ((F.metric 0).ball x (1 / 2))) :=
    Proofs.M09.bri (F.metric 0) hcomplete x (1 / 2)
  have hx : x ∈ (F.metric 0).ball x ((1 / 2) / 2) := by
    change (F.metric 0).edist x x < ENNReal.ofReal ((1 / 2) / 2)
    rw [← RiemannianMetric.toEMetricSpace_edist]
    have hz := @edist_self cZ
      (F.metric 0).toEMetricSpace.toPseudoEMetricSpace x
    rw [hz]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have h := axL cZ T hT (by norm_num; exact d8M) F x
    hcompact kq T ⟨hT, le_rfl⟩ x hx
  apply h.trans
  exact div_le_div_of_nonneg_left hC.le aoK
    (Real.rpow_le_rpow (by norm_num) gGC (by positivity))
end PoincareMT.lN
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
local notation "E3" => EuclideanSpace ℝ (Fin 3)
theorem w7O (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace E3 L.limit.carrier.carrier := L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    ∀ (coordinate : e8 → L.limit.rS.carrier)
      (delta epsilon : ℝ) (_hd : 0 < delta) (_he : 0 < epsilon)
      (_hde : delta ≤ epsilon / 4)
      (_hcoord : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ coordinate
        (univ ×ˢ Ioo (-delta⁻¹) delta⁻¹))
      (j : ℕ) (_hspace : MapsTo coordinate (univ ×ˢ Ioo (-delta⁻¹) delta⁻¹)
        (L.exhaustion.space j))
      (I J : Set ℝ) (_hJ : IsCompact J) (_hJt : J ⊆ Iic 0) (_hIJ : I ⊆ J)
      (_hC : aiP delta I
        (fun u => oP (L.limit.flow.metric u) coordinate)),
      let F (k : ℕ) (z : L.limit.rS.carrier) :=
        ((L.embedding k).forward 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
      let Q (k : ℕ) := (afJ P E t x ht hR).scale (L.subsequence k)
      ∃ N : ℕ, ∀ k ≥ N, aiP epsilon I
        (fun u z v w => Q k *
          oP (E.flow.metric (t (L.subsequence k) + u / Q k))
            (F k ∘ coordinate) z v w) := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace E3 L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  intro coordinate delta epsilon hd he hde jU j oD I J hJ hJt hIJ hC
  let F (k : ℕ) (z : L.limit.rS.carrier) :=
    ((L.embedding k).forward 0
      ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
  let Q (k : ℕ) := (afJ P E t x ht hR).scale (L.subsequence k)
  let B (k : ℕ) (u : ℝ) : abl := fun z v w => Q k *
    oP (E.flow.metric (t (L.subsequence k) + u / Q k))
      (F k ∘ coordinate) z v w
  have hinv : epsilon⁻¹ < delta⁻¹ := inv_strictAnti₀ hd (by linarith)
  have lU : (univ : Set aZ) ×ˢ Icc (-epsilon⁻¹) epsilon⁻¹ ⊆
      univ ×ˢ Ioo (-delta⁻¹) delta⁻¹ := by
    intro z hz
    exact ⟨mem_univ _, (neg_lt_neg hinv).trans_le hz.2.1, hz.2.2.trans_lt hinv⟩
  have hsmooth (k : ℕ) (hk : j ≤ k) (u : ℝ) :
      akJ delta (B k u) := by
    have htime : t (L.subsequence k) + 0 / Q k ∈ Ico 0 E.flow.base.lifetime :=
      ((L.embedding k).forward 0
        ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ L.limit.base).property
    have hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (F k) (L.exhaustion.space k) :=
      (ase htime).contMDiff.comp_contMDiffOn
        ((L.embedding k).aa6 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩)
    exact ewM _ _ delta (Q k)
      (hF.comp jU (fun z hz => L.exhaustion.avu hk (oD hz)))
  have fWp (D : abl) (hD : akJ delta D)
      (q : aZ) (s : ℝ) (hs : s ∈ Icc (-epsilon⁻¹) epsilon⁻¹) (a b : Fin 3) :
      ContDiffAt ℝ ∞ (fun y => vh D
        (chartAt (EuclideanSpace ℝ (Fin 2)) q) y a b) (0, s) := by
    apply (hD q a b).contDiffAt
    apply ((chartAt (EuclideanSpace ℝ (Fin 2)) q).open_target.prod isOpen_Ioo).mem_nhds
    exact ⟨by rw [bVK]; trivial,
      (neg_lt_neg hinv).trans_le hs.1, hs.2.trans_lt hinv⟩
  have bPr (u : ℝ) : akJ delta
      (oP (L.limit.flow.metric u) coordinate) := by
    simpa only [one_mul] using
      ewM (L.limit.flow.metric u) coordinate delta 1 jU
  obtain ⟨N, hN⟩ := pzB ⌊epsilon⁻¹⌋₊ J hJ
    (fun u hu => (hJt hu).trans_lt zero_lt_one) epsilon⁻¹
    (fun k => B (k + j))
    (fun _ u => oP (L.limit.flow.metric u) coordinate)
    (fun k u _ => fWp _ (hsmooth (k + j) (Nat.le_add_left _ _) u))
    (fun _ u _ => fWp _ (bPr u)) (by
      intro r _ a b eta jh
      obtain ⟨K, hK⟩ := pzC P E t x ht hR L
        coordinate (univ ×ˢ Ioo (-delta⁻¹) delta⁻¹) (isOpen_univ.prod isOpen_Ioo)
        jU epsilon⁻¹ lU j (fun q s hs => oD (lU ⟨mem_univ q, hs⟩))
        J hJ hJt r a b eta jh
      exact ⟨K, fun k hk => hK (k + j) (hk.trans (Nat.le_add_right _ _))⟩)
    (epsilon ^ 2 / 8) (by positivity)
  refine ⟨N + j, fun k hk => ?_⟩
  have hjk : j ≤ k := by omega
  have hkj : N ≤ k - j := by omega
  apply hC.pzD (eta := epsilon ^ 2 / 8) hd (by linarith)
    (fun u hu => (hJt (hIJ hu)).trans_lt zero_lt_one)
  · intro u _ q a b
    exact (hsmooth k hjk u q a b).mono
      (prod_mono subset_rfl (Ioo_subset_Ioo (neg_le_neg hinv.le) hinv.le))
  · have hsq := pow_le_pow_left₀ hd.le hde 2
    nlinarith [sq_pos_of_pos he]
  · intro u hu z hz
    have h := (hN (k - j) hkj u (hIJ hu) z ⟨hz.1.le, hz.2.le⟩).le
    simpa only [Nat.sub_add_cancel hjk] using h
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.lN
private theorem w7y {X : Type*} [Qb X]
    {U K : Set X} (hU : IsOpen U) (hK : IsClosed K) (hUK : U ⊆ K)
    (gamma : ℝ → X) (kN : Qk gamma (Icc 0 1))
    (hzero : gamma 0 ∈ U) (hone : gamma 1 ∉ U) :
    ∃ t ∈ Ioc (0 : ℝ) 1, MapsTo gamma (Icc 0 t) K ∧ gamma t ∉ U := by
  let T := Icc (0 : ℝ) 1 ∩ gamma ⁻¹' Uᶜ
  have hT : Qg T := isCompact_Icc.of_isClosed_subset
    (kN.preimage_isClosed_of_isClosed isClosed_Icc hU.isClosed_compl) inter_subset_left
  obtain ⟨t, ht, hmin⟩ := hT.exists_isMinOn
    ⟨1, ⟨⟨by norm_num, le_rfl⟩, hone⟩⟩ continuousOn_id
  have htpos : 0 < t := by
    by_contra h
    have heq : t = 0 := le_antisymm (le_of_not_gt h) ht.1.1
    exact ht.2 (heq ▸ hzero)
  have aeP : MapsTo gamma (Ico 0 t) U := by
    intro s hs
    by_contra hout
    exact (not_lt_of_ge (hmin ⟨⟨hs.1, hs.2.le.trans ht.1.2⟩, hout⟩)) hs.2
  have ebX : gamma t ∈ K := by
    have hc : ContinuousWithinAt gamma (Ico 0 t) t :=
      (kN t ht.1).mono (fun s hs => ⟨hs.1, hs.2.le.trans ht.1.2⟩)
    have hcl : t ∈ closure (Ico 0 t) := by
      rw [closure_Ico htpos.ne]
      exact ⟨htpos.le, le_rfl⟩
    exact hK.closure_eq ▸ hc.mem_closure hcl (fun _ hs => hUK (aeP hs))
  refine ⟨t, ⟨htpos, ht.1.2⟩, ?_, ht.2⟩
  intro s hs
  rcases hs.2.eq_or_lt with rfl | hst
  · exact ebX
  · exact hUK (aeP ⟨hs.1, hst⟩)
variable {M N : Type*} [Qb M] [Qb N]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qe (Qa ℝ (Fin 3)) N]
  [Qf (𝓡 3) ∞ M] [Qf (𝓡 3) ∞ N]
theorem pzv
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (phi : Qh (𝓡 3) (𝓡 3) M N ∞) (A : ℝ)
    (hbound : ∀ x ∈ phi.source, ∀ v : Qc (𝓡 3) x,
      g.cV x v ≤ A * h.cV (phi x) (mfderiv (𝓡 3) (𝓡 3) phi x v)) :
    ∀ y ∈ phi.target, ∀ v : Qc (𝓡 3) y,
      g.cV (phi.invFun y) (mfderiv (𝓡 3) (𝓡 3) phi.invFun y v) ≤
        A * h.cV y v := by
  intro y hy v
  have hsource := phi.map_target hy
  have hi : MDifferentiableAt (𝓡 3) (𝓡 3) phi.invFun y :=
    phi.symm.mdifferentiableAt (by simp) hy
  have hf : MDifferentiableAt (𝓡 3) (𝓡 3) phi (phi.invFun y) :=
    phi.mdifferentiableAt (by simp) hsource
  have heq : (phi ∘ phi.invFun) =ᶠ[𝓝 y] id :=
    Filter.eventuallyEq_of_mem (phi.open_target.mem_nhds hy) (fun _ hz => phi.right_inv hz)
  have hd : (mfderiv (𝓡 3) (𝓡 3) phi (phi.invFun y))
      (mfderiv (𝓡 3) (𝓡 3) phi.invFun y v) = v := by
    have h : mfderiv (𝓡 3) (𝓡 3) (phi ∘ phi.invFun) y =
        mfderiv (𝓡 3) (𝓡 3) (id : N → N) y := heq.mfderiv_eq
    rw [mfderiv_comp y hf hi, mfderiv_id] at h
    exact congrArg (fun B : Qa ℝ (Fin 3) →L[ℝ]
      Qa ℝ (Fin 3) => B v) h
  have hnorm := congrArg₂ (fun z : N => fun w : Qa ℝ (Fin 3) => h.cV z w)
    (phi.right_inv hy) hd
  exact (hbound (phi.invFun y) hsource _).trans_eq (congrArg (fun z : ℝ => A * z) hnorm)
theorem w7z [T3Space M] [T2Space N]
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (phi : Qh (𝓡 3) (𝓡 3) M N ∞) {A r : ℝ}
    (hA : 0 < A) (hr : 0 < r) (x : M)
    (hcompact : Qg (closure (g.ball x r)))
    (hsource : closure (g.ball x r) ⊆ phi.source)
    (hbound : ∀ z ∈ phi.source, ∀ v : Qc (𝓡 3) z,
      g.cV z v ≤ A * h.cV (phi z) (mfderiv (𝓡 3) (𝓡 3) phi z v)) :
    h.ball (phi x) (r / A) ⊆ phi '' g.ball x r := by
  let : EMetricSpace M := g.toEMetricSpace
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  have hball : IsOpen (g.ball x r) := by
    change IsOpen {y : M | edist x y < ENNReal.ofReal r}
    exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have hx : x ∈ g.ball x r := by
    change edist x x < ENNReal.ofReal r
    simpa only [edist_self] using ENNReal.ofReal_pos.mpr hr
  have ax7 := hsource (subset_closure hx)
  let U := phi '' g.ball x r
  let K := phi '' closure (g.ball x r)
  have hU : IsOpen U := phi.toOpenPartialHomeomorph.isOpen_image_of_subset_source hball
    (fun _ hy => hsource (subset_closure hy))
  have hK : IsClosed K := (hcompact.image_of_continuousOn
    (phi.contMDiffOn_toFun.continuousOn.mono hsource)).isClosed
  have hUK : U ⊆ K := image_mono subset_closure
  have aWm : K ⊆ phi.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact phi.map_source (hsource hz)
  intro y hy
  by_contra hout
  obtain ⟨gamma, hzero, hone, hsmooth, uj⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt hy
  have aO7 : gamma 0 ∈ U := hzero.symm ▸ ⟨x, hx, rfl⟩
  obtain ⟨s, hs, abf, bqV⟩ := w7y hU hK hUK gamma hsmooth.continuousOn
    aO7 (hone ▸ hout)
  have cQ : Icc (0 : ℝ) s ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hs.2
  have hmaps : MapsTo gamma (Icc (0 : ℝ) s) phi.target := fun _ ht => aWm (abf ht)
  have nW : ENNReal.ofReal r ≤ g.edist (phi.invFun (gamma 0)) (phi.invFun (gamma s)) := by
    have dA2 : phi.invFun (phi x) = x := phi.left_inv ax7
    rw [hzero, dA2]
    apply le_of_not_gt
    intro hdist
    exact bqV ⟨phi.invFun (gamma s), hdist, phi.right_inv (hmaps ⟨hs.1.le, le_rfl⟩)⟩
  have hlift : Qd 𝓘(ℝ, ℝ) (𝓡 3) 1 (phi.invFun ∘ gamma) (Icc 0 s) :=
    (phi.contMDiffOn_invFun.of_le (by simp)).comp (hsmooth.mono cQ) hmaps
  have hd : g.edist (phi.invFun (gamma 0)) (phi.invFun (gamma s)) ≤
      g.pathELength (phi.invFun ∘ gamma) 0 s :=
    Manifold.riemannianEDist_le_pathELength hlift rfl rfl hs.1.le
  have hlen := eS1 h g phi.invFun phi.open_target
    phi.contMDiffOn_invFun hA.le (pzv g h phi A hbound)
      gamma 0 s (hsmooth.mono cQ) hmaps
  have ajC : g.edist (phi.invFun (gamma 0)) (phi.invFun (gamma s)) ≤
      ENNReal.ofReal A * h.pathELength gamma 0 1 :=
    hd.trans (hlen.trans (mul_le_mul' le_rfl (Manifold.pathELength_mono le_rfl hs.2)))
  have hstrict : ENNReal.ofReal A * h.pathELength gamma 0 1 < ENNReal.ofReal r := by
    calc
      ENNReal.ofReal A * h.pathELength gamma 0 1 <
          ENNReal.ofReal A * ENNReal.ofReal (r / A) :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hA).ne' ENNReal.ofReal_ne_top uj
      _ = ENNReal.ofReal (A * (r / A)) := (ENNReal.ofReal_mul hA.le).symm
      _ = ENNReal.ofReal r := congrArg ENNReal.ofReal (by field_simp [hA.ne'])
  exact (not_lt_of_ge nW) (ajC.trans_lt hstrict)
end PoincareMT.lN
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.lN.aiF
theorem w7j (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) (j : ℕ) (eta : ℝ) (jh : 0 < eta) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
    letI : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    letI : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
    letI : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
    ∀ N : nJ (L.limit.flow.metric 0), IsCompact (closure N.carrier) →
      closure N.carrier ⊆ L.exhaustion.space j →
      ∃ k₀ : ℕ, j ≤ k₀ ∧ ∀ k ≥ k₀,
        let f : L.limit.rS.carrier → cZ :=
          fun z => ((L.embedding k).forward 0
            ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
        aog (E.flow.metric (t (L.subsequence k))) (f '' N.carrier) <
          ENNReal.ofReal (Real.sqrt ((1 + eta) /
            (afJ P E t x ht hR).scale (L.subsequence k)) *
              (N.aan * aem (L.limit.flow.metric 0)
                N.connection N.carrier ^ (-1 / 2 : ℝ))) := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  intro N hcompact hU
  obtain ⟨k₀, dp2, acM⟩ := fWl
    P E t x ht hR L j (closure N.carrier) hcompact hU eta jh
  refine ⟨k₀, dp2, ?_⟩
  intro k hk
  let Q := (afJ P E t x ht hR).scale (L.subsequence k)
  have hQ : 0 < Q := (L.embedding k).iO
  let f : L.limit.rS.carrier → cZ :=
    fun z => ((L.embedding k).forward 0
      ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
  have hzero : (0 : ℝ) ∈ Icc (-L.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩
  have htime := ((L.embedding k).forward 0 hzero L.limit.base).property
  have hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f N.carrier :=
    ((ase htime).contMDiff.comp_contMDiffOn
      ((L.embedding k).aa6 0 hzero)).mono
        (fun _ hy => L.exhaustion.avu (dp2.trans hk) (hU (subset_closure hy)))
  have hA : 0 < 1 + eta := by positivity
  have hC : 0 < Real.sqrt ((1 + eta) / Q) := Real.sqrt_pos.mpr (div_pos hA hQ)
  have oM (y : L.limit.rS.carrier) (hy : y ∈ N.carrier)
      (v : TangentSpace (𝓡 3) y) :
      (E.flow.metric (t (L.subsequence k))).cV (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y v) ≤
          Real.sqrt ((1 + eta) / Q) * (L.limit.flow.metric 0).cV y v := by
    apply gGB (L.limit.flow.metric 0)
      (E.flow.metric (t (L.subsequence k))) f y v hQ hA.le
    have h := (abs_le.mp (acM k hk y (subset_closure hy) v)).2
    change Q * (E.flow.metric (t (L.subsequence k))).inner (f y)
      (mfderiv (𝓡 3) (𝓡 3) f y v) (mfderiv (𝓡 3) (𝓡 3) f y v) -
        (L.limit.flow.metric 0).inner y v v ≤ eta * (L.limit.flow.metric 0).inner y v v at h
    exact (sub_le_iff_le_add.mp h).trans_eq (by
      simpa only [add_mul, one_mul] using
        add_comm (eta * (L.limit.flow.metric 0).inner y v v)
          ((L.limit.flow.metric 0).inner y v v))
  have hdiam := pzu (L.limit.flow.metric 0)
    (E.flow.metric (t (L.subsequence k))) f N.rO hf hC oM
  have hstrict := ENNReal.mul_lt_mul_right
    (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top N.aPT
  exact (hdiam.trans_lt hstrict).trans_eq (ENNReal.ofReal_mul hC.le).symm
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
private theorem w7n {S r : ℝ}
    (hS : 0 ≤ S) (hr : 0 ≤ r) (hSr : S ≤ 2 * r) :
    S ^ (3 / 2 : ℝ) ≤ 4 * r ^ (3 / 2 : ℝ) := by
  have htwo : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    have h := Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 / 2 : ℝ) ≤ 2)
    norm_num only [Real.rpow_two, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] at h
    exact h
  calc
    S ^ (3 / 2 : ℝ) ≤ (2 * r) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hS hSr (by norm_num)
    _ = 2 ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ) := Real.mul_rpow (by norm_num) hr
    _ ≤ 4 * r ^ (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hr _)
theorem w7o (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) (j : ℕ) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
    letI : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    letI : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
    letI : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
    ∀ N : nJ (L.limit.flow.metric 0), N.connection = L.limit.flow.connection 0 →
      IsCompact (closure N.carrier) → closure N.carrier ⊆ L.exhaustion.space j →
      ∃ k₀ : ℕ, j ≤ k₀ ∧ ∀ k ≥ k₀, ∀ y ∈ closure N.carrier,
        let z := ((L.embedding k).forward 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ y).val
        aje (E.flow.metric (t (L.subsequence k)))
          (E.flow.connection (t (L.subsequence k))) z < 8 * N.aan *
            (E.flow.connection (t (L.subsequence k))).aF z ^ (3 / 2 : ℝ) ∧
        |(E.flow.connection (t (L.subsequence k))).laplacian
            (E.flow.connection (t (L.subsequence k))).aF z +
              2 * (E.flow.connection (t (L.subsequence k))).z6 z| <
          8 * N.aan * (E.flow.connection (t (L.subsequence k))).aF z ^ 2 := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  intro N aeS hcompact hU
  have hsmooth := Proofs.M09.b1D P.curvature N.connection
  have hscalar := hsmooth.continuous
  have w7p := lR9 N.connection hsmooth
  have w7q : Continuous (fun y => N.connection.laplacian N.connection.aF y +
      2 * N.connection.z6 y) := by
    simpa only [aeS] using
      lSa P L.limit.flow L.limit.zero_mem
  have aoK : Continuous (fun y => N.connection.aF y ^ (3 / 2 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).comp hscalar
  have oR : ∀ y ∈ closure N.carrier,
      aje (L.limit.flow.metric 0) N.connection y ≤
        N.aan * N.connection.aF y ^ (3 / 2 : ℝ) := by
    obtain ⟨B, hB, hbound⟩ := N.aND
    apply closure_minimal
    · intro y hy
      exact (hbound y hy).trans (mul_le_mul_of_nonneg_right hB.le
        (Real.rpow_nonneg (N.ahx y hy).le _))
    · exact isClosed_le w7p (continuous_const.mul aoK)
  have aoC : ∀ y ∈ closure N.carrier,
      |N.connection.laplacian N.connection.aF y +
        2 * N.connection.z6 y| ≤ N.aan * N.connection.aF y ^ 2 := by
    obtain ⟨B, hB, hbound⟩ := N.aUC
    apply closure_minimal
    · intro y hy
      exact (hbound y hy).trans (mul_le_mul_of_nonneg_right hB.le (sq_nonneg _))
    · exact isClosed_le w7q.abs (continuous_const.mul (hscalar.pow 2))
  obtain ⟨a, _, ha, _, hfloor⟩ := N.lSn hscalar
  let delta := min (N.aan * a ^ (3 / 2 : ℝ)) (N.aan * a ^ 2)
  have hdelta : 0 < delta := lt_min
    (mul_pos N.axN (Real.rpow_pos_of_pos ha _))
    (mul_pos N.axN (sq_pos_of_pos ha))
  obtain ⟨Ns, hjs, hs⟩ := itU
    P E t x ht hR L j (closure N.carrier) hcompact hU (a / 2) (by positivity)
  obtain ⟨No, _, ho⟩ := py6
    P E t x ht hR L j (closure N.carrier) hcompact hU delta hdelta
  refine ⟨max Ns No, hjs.trans (le_max_left _ _), ?_⟩
  intro k hk y hy
  let z := ((L.embedding k).forward 0
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ y).val
  let Q := (afJ P E t x ht hR).scale (L.subsequence k)
  let R := (E.flow.connection (t (L.subsequence k))).aF z
  let S := N.connection.aF y
  let r := R / Q
  let G := aje (E.flow.metric (t (L.subsequence k)))
    (E.flow.connection (t (L.subsequence k))) z / (Q * Real.sqrt Q)
  let O := ((E.flow.connection (t (L.subsequence k))).laplacian
    (E.flow.connection (t (L.subsequence k))).aF z +
      2 * (E.flow.connection (t (L.subsequence k))).z6 z) / Q ^ 2
  let O₀ := N.connection.laplacian N.connection.aF y +
    2 * N.connection.z6 y
  have hQ : 0 < Q := (L.embedding k).iO
  have hS : a ≤ S := (hfloor y hy).1
  have aAO : 0 < S := ha.trans_le hS
  have zL : |r - S| < a / 2 := by
    simpa only [r, S, R, Q, z, aeS] using
      hs k ((le_max_left _ _).trans hk) y hy
  have hrpos : 0 < r := by linarith [(abs_lt.mp zL).1]
  have hSr : S ≤ 2 * r := by linarith [(abs_lt.mp zL).1]
  have aja : 0 < R := by
    simpa only [zero_mul] using (lt_div_iff₀ hQ).mp hrpos
  have cF3 : |G - aje (L.limit.flow.metric 0) N.connection y| < delta ∧
      |O - O₀| < delta := by
    simpa only [G, O, O₀, Q, z, aeS] using
      ho k ((le_max_right _ _).trans hk) y hy
  have hdg : delta ≤ N.aan * S ^ (3 / 2 : ℝ) :=
    (min_le_left _ _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ha.le hS (by norm_num)) N.axN.le)
  have hde : delta ≤ N.aan * S ^ 2 :=
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
      (by nlinarith : a ^ 2 ≤ S ^ 2) N.axN.le)
  have w7r : G < 8 * N.aan * r ^ (3 / 2 : ℝ) := by
    have hg := oR y hy
    have lZ := (abs_lt.mp cF3.1).2
    have afcQ := mul_le_mul_of_nonneg_left
      (w7n aAO.le hrpos.le hSr) N.axN.le
    nlinarith
  have w7s : |O| < 8 * N.aan * r ^ 2 := by
    have adp : |O| ≤ |O - O₀| + |O₀| := by
      simpa only [sub_add_cancel] using abs_add_le (O - O₀) O₀
    have hbound := aoC y hy
    have hsq : S ^ 2 ≤ 4 * r ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsq N.axN.le
    linarith [cF3.2]
  have w7t : Q ^ (3 / 2 : ℝ) = Q * Real.sqrt Q := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hQ,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  constructor
  · change _ < 8 * N.aan * R ^ (3 / 2 : ℝ)
    apply (div_lt_div_iff_of_pos_right (mul_pos hQ (Real.sqrt_pos.2 hQ))).mp
    simpa only [G, r, Real.div_rpow aja.le hQ.le, w7t, mul_div_assoc] using w7r
  · change _ < 8 * N.aan * R ^ 2
    apply (div_lt_div_iff_of_pos_right (sq_pos_of_pos hQ)).mp
    simpa only [O, r, abs_div, abs_of_pos (sq_pos_of_pos hQ), div_pow,
      mul_div_assoc] using w7s
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.ah5
theorem pzP {epsilon u ell : ℝ}
    {x : cZ} (N : ah5 epsilon⁻¹ x)
    (g : RiemannianMetric 3 cZ) (he : 0 < epsilon)
    (aZV : epsilon ≤ 1 / 24) (hu : u ∈ Icc (-1) 0)
    (hell : 0 < ell) (atN : ell < epsilon⁻¹)
    (lZ : acF epsilon u (oP g N.coordinate)) :
    g.ball x (ell / 2) ⊆ N.carrier := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : cZ → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hcenter : (N.inverse x).2 = 0 := by
    obtain ⟨q, hq⟩ := N.brd
    have hdom : (q, (0 : ℝ)) ∈ univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ :=
      ⟨mem_univ _, ⟨neg_neg_of_pos N.length_pos, N.length_pos⟩⟩
    have hi := N.aZ1 hdom
    rw [hq] at hi
    exact congrArg Prod.snd hi
  intro y hy
  by_contra hout
  obtain ⟨gamma, hzero, hone, hsmooth, uj⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt hy
  obtain ⟨t, ht, abC, bqV⟩ := N.lSu hell atN
    gamma hsmooth.continuousOn hzero (hone ▸ hout)
  let clock : ℝ → ℝ := fun s => t * s
  let eta := gamma ∘ clock
  have lB : ContDiff ℝ 1 clock := contDiff_const.mul contDiff_id
  have cuX : MapsTo clock (Icc (0 : ℝ) 1) (Icc 0 t) := by
    intro s hs
    exact ⟨mul_nonneg ht.1.le hs.1,
      (mul_le_mul_of_nonneg_left hs.2 ht.1.le).trans_eq (mul_one t)⟩
  have cQ : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc le_rfl ht.2
  have jh : Qd 𝓘(ℝ, ℝ) (𝓡 3) 1 eta (Icc 0 1) :=
    (hsmooth.mono cQ).comp lB.contMDiff.contMDiffOn cuX
  have himage : MapsTo eta (Icc (0 : ℝ) 1) N.carrier :=
    fun s hs => N.fWq atN (abC _ (cuX hs))
  have hmon : MonotoneOn clock (Icc (0 : ℝ) 1) := by
    intro a _ b _ hab
    exact mul_le_mul_of_nonneg_left hab ht.1.le
  have hd : MDifferentiableOn 𝓘(ℝ, ℝ) (𝓡 3) gamma (Icc (clock 0) (clock 1)) := by
    simpa only [clock, mul_zero, mul_one] using
      (hsmooth.mono cQ).mdifferentiableOn one_ne_zero
  have u7 : g.pathELength eta 0 1 = g.pathELength gamma 0 t := by
    have h := Manifold.pathELength_comp_of_monotoneOn (I := 𝓡 3) zero_le_one
      hmon (lB.differentiable one_ne_zero).differentiableOn hd
    convert! h using 1
    simp only [clock, mul_zero, mul_one]
    rfl
  have ebY : g.pathELength eta 0 1 ≤ g.pathELength gamma 0 1 :=
    u7.le.trans (Manifold.pathELength_mono le_rfl ht.2)
  have hax := N.lSr g he aZV hu lZ eta jh himage
  have dAU : eta 0 = x := by simpa only [eta, Function.comp_apply, clock, mul_zero] using hzero
  have d7k : eta 1 = gamma t := by simp only [eta, Function.comp_apply, clock, mul_one]
  rw [dAU, d7k, hcenter, edist_dist, Real.dist_eq, zero_sub, abs_neg, bqV] at hax
  have hstrict : 2 * g.pathELength eta 0 1 < ENNReal.ofReal ell := by
    calc
      2 * g.pathELength eta 0 1 ≤ 2 * g.pathELength gamma 0 1 := mul_le_mul_right ebY 2
      _ < 2 * ENNReal.ofReal (ell / 2) :=
        ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) uj
      _ = ENNReal.ofReal (2 * (ell / 2)) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      _ = ENNReal.ofReal ell := by congr 1; ring
  exact (not_lt_of_ge hax) hstrict
theorem w8o {epsilon u ell : ℝ}
    {x : cZ} (N : ah5 epsilon⁻¹ x)
    (g : RiemannianMetric 3 cZ) (he : 0 < epsilon)
    (aZV : epsilon ≤ 1 / 24) (hu : u ∈ Icc (-1) 0)
    (hell : 0 < ell) (atN : ell < epsilon⁻¹)
    (lZ : acF epsilon u (oP g N.coordinate))
    (q : aZ) : g.ball (N.coordinate (q, 0)) (ell / 2) ⊆ N.carrier := by
  let N' : ah5 epsilon⁻¹ (N.coordinate (q, 0)) :=
    { N with brd := ⟨q, rfl⟩ }
  exact N'.pzP g he aZV hu hell atN lZ
end PoincareMT.ah5
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
noncomputable section
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "B" => V →L[ℝ] V →L[ℝ] ℝ
local instance afdt : Qj (V →L[ℝ] ℝ) :=
  inferInstance
local instance afdu : NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance
local instance afdv : Qj B := inferInstance
local instance afdw : NormedSpace ℝ B := inferInstance
theorem pAk
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    ∀ (coordinate : V → L.limit.rS.carrier)
      (_hc : ContMDiff (𝓡 3) (𝓡 3) ∞ coordinate)
      (adQ : ℕ → V) (p : V) (_hp : Tendsto adQ atTop (𝓝 p))
      (sigma : ℕ → ℕ) (_hsigma : Tendsto sigma atTop atTop)
      (aa1 : ℕ → RiemannianMetric 3 V) (g : RiemannianMetric 3 V),
      let F (k : ℕ) (z : L.limit.rS.carrier) :=
        ((L.embedding (sigma k)).forward 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 (sigma k)).le, le_rfl⟩ z).val
      let Q (k : ℕ) := (afJ P E t x ht hR).scale (L.subsequence (sigma k))
      (∀ᶠ k in atTop, (aa1 k).jd =ᶠ[𝓝 (adQ k)]
        fun y => Q k • (E.flow.metric (t (L.subsequence (sigma k)))).c7
          (F k ∘ coordinate) y) →
      (g.jd =ᶠ[𝓝 p]
        (L.limit.flow.metric 0).c7 coordinate) →
      ∀ r : ℕ, Tendsto (fun k => iteratedFDeriv ℝ r (aa1 k).jd (adQ k))
        atTop (𝓝 (iteratedFDeriv ℝ r g.jd p)) := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace V L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  intro coordinate jU adQ p hp sigma oO aa1 g
  dsimp only
  intro hcoeff abE r
  let F (k : ℕ) (z : L.limit.rS.carrier) :=
    ((L.embedding (sigma k)).forward 0
      ⟨neg_nonpos.mpr (L.exhaustion.af7 (sigma k)).le, le_rfl⟩ z).val
  let Q (k : ℕ) := (afJ P E t x ht hR).scale (L.subsequence (sigma k))
  let a := coordinate p
  let c := extChartAt (𝓡 3) a
  let z := c a
  have ha : a ∈ c.source := mem_extChartAt_source a
  have hz : z ∈ c.target := mem_extChartAt_target a
  have hcz : c.symm z = a := c.left_inv ha
  have hcover : a ∈ ⋃ j, L.exhaustion.space j :=
    (congrArg (fun U : Set L.limit.rS.carrier => a ∈ U)
      L.exhaustion.bDj).mpr (mem_univ a)
  obtain ⟨j, haj⟩ := mem_iUnion.mp hcover
  let W := c.target ∩ c.symm ⁻¹' L.exhaustion.space j
  have hW : IsOpen W := (continuousOn_extChartAt_symm a).isOpen_inter_preimage
    (isOpen_extChartAt_target a) (L.exhaustion.ak0 j)
  have hzW : z ∈ W := by
    refine ⟨hz, ?_⟩
    change c.symm z ∈ L.exhaustion.space j
    rwa [hcz]
  obtain ⟨δ, hδ, hδW⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds hzW)
  let K : Set (ℝ × V) := ({0} : Set ℝ) ×ˢ Metric.closedBall z δ
  have hK : IsCompact K := isCompact_singleton.prod (isCompact_closedBall z δ)
  have hKU : K ⊆ {b | b ∈ aXr L.limit a ∧
      c.symm b.2 ∈ L.exhaustion.space j} := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    have hs0 : s = 0 := mem_singleton_iff.mp hs
    subst s
    refine ⟨⟨?_, (hδW hy).1⟩, (hδW hy).2⟩
    simp [acV]
  have hcp : ContDiffAt ℝ ∞ (c ∘ coordinate) p := by
    have lC : a ∈ (chartAt V a).source := mem_chart_source V a
    exact ((contMDiffAt_extChartAt' (I := 𝓡 3) (n := ∞) lC).comp p (jU p)).contDiffAt
  have hsource : ∀ᶠ k in atTop, coordinate (adQ k) ∈ c.source :=
    ((jU p).continuousAt.tendsto.comp hp).eventually
      ((isOpen_extChartAt_source (I := 𝓡 3) a).mem_nhds ha)
  have aAW : ∀ᶠ k in atTop, c (coordinate (adQ k)) ∈ Metric.closedBall z δ :=
    (hcp.continuousAt.tendsto.comp hp).eventually (Metric.closedBall_mem_nhds z hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsource.and aAW)
  let eUA (k : ℕ) := if N ≤ k then adQ k else p
  have pAY : eUA =ᶠ[atTop] adQ := by
    filter_upwards [eventually_ge_atTop N] with k hk
    exact if_pos hk
  have hp' : Tendsto eUA atTop (𝓝 p) := hp.congr' pAY.symm
  have xdw (k : ℕ) : coordinate (eUA k) ∈ c.source := by
    by_cases hk : N ≤ k
    · simpa only [eUA, if_pos hk] using (hN k hk).1
    · simpa only [eUA, if_neg hk] using ha
  have xdx (k : ℕ) : (0, c (coordinate (eUA k))) ∈ K := by
    refine ⟨mem_singleton 0, ?_⟩
    by_cases hk : N ≤ k
    · simpa only [eUA, if_pos hk] using (hN k hk).2
    · simpa only [eUA, if_neg hk] using Metric.mem_closedBall_self hδ.le
  apply jRm adQ p
  intro i j'
  let v := EuclideanSpace.basisFun (Fin 3) ℝ i
  let w := EuclideanSpace.basisFun (Fin 3) ℝ j'
  let H (y : V) := (L.limit.flow.metric 0).c7 coordinate y v w
  let apT (k : ℕ) (y : V) :=
    Q k * (E.flow.metric (t (L.subsequence (sigma k)))).c7
      (F k ∘ coordinate) y v w
  have hH (y : V) : ContDiffAt ℝ ∞ H y :=
    (((L.limit.flow.metric 0).aii (jU y)).clm_apply
      contDiffAt_const).clm_apply contDiffAt_const
  have zL : Tendsto (fun k => iteratedFDeriv ℝ r
      (fun y => apT k y - H y) (adQ k)) atTop (𝓝 0) := by
    have hh := xds P E t x ht hR L
      coordinate jU eUA p hp' a ha xdw j K hK hKU sigma oO xdx r v w
    apply hh.congr'
    filter_upwards [pAY] with k hk
    exact congrArg (iteratedFDeriv ℝ r (fun y => apT k y - H y)) hk
  have hlim : (fun y => g.inner y v w) =ᶠ[𝓝 p] H :=
    abE.mono fun y hy => congrArg (fun b : B => b v w) hy
  rw [(hlim.iteratedFDeriv ℝ r).self_of_nhds]
  have hr : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
  have oq := ((hH p).continuousAt_iteratedFDeriv hr).tendsto.comp hp
  have hsum := zL.add oq
  simp only [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [hcoeff] with k hk
  have hBk : (fun y => (aa1 k).inner y v w - H y) =ᶠ[𝓝 (adQ k)]
      (fun y => apT k y - H y) := by
    filter_upwards [hk] with y hy
    have hval := congrArg (fun b : B => b v w) hy
    exact congrArg (fun z : ℝ => z - H y) hval
  have hgs : ContDiffAt ℝ ∞ (fun y => (aa1 k).inner y v w) (adQ k) :=
    (((aa1 k).afL (adQ k)).clm_apply
      contDiffAt_const).clm_apply contDiffAt_const
  have hd := (hBk.iteratedFDeriv ℝ r).self_of_nhds
  rw [fun_iteratedFDeriv_sub_apply (hgs.of_le hr) ((hH (adQ k)).of_le hr)] at hd
  exact (congrArg (fun A => A + iteratedFDeriv ℝ r H (adQ k)) hd.symm).trans
    (sub_add_cancel _ _)
end
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.lN.aiF
theorem xbw (P : aov)
    {J : Set ℝ} (F : bY 3 cZ J) {t : ℝ} (ht : t ∈ J)
    (U : Set cZ) :
    aem (metric F t) (connection F t) ((ase ht).symm '' U) =
      aem (F.metric t) (F.connection t) U := by
  unfold aem
  congr 1
  ext a
  constructor
  · rintro ⟨⟨_, ⟨x, hx, rfl⟩⟩, ha⟩
    exact ⟨⟨x, hx⟩, (scalar_eq P F ht x).symm.trans ha⟩
  · rintro ⟨⟨x, hx⟩, ha⟩
    exact ⟨⟨(ase ht).symm x, ⟨x, hx, rfl⟩⟩,
      (scalar_eq P F ht x).trans ha⟩
theorem lTi (P : aov)
    {J : Set ℝ} (F : bY 3 cZ J) {t : ℝ} (ht : t ∈ J)
    (x : cZ) (r : ℝ) :
    (ase ht).symm '' (F.metric t).ball x r =
      (metric F t).ball ((ase ht).symm x) r := by
  let e := ase ht
  have heq (a b : cZ) : (metric F t).edist (e.symm a) (e.symm b) =
      (F.metric t).edist a b := edist_eq P F ht a b
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    change (metric F t).edist (e.symm x) (e.symm z) < ENNReal.ofReal r
    rw [heq]
    exact hz
  · intro hy
    refine ⟨e y, ?_, e.symm_apply_apply y⟩
    change (F.metric t).edist x (e y) < ENNReal.ofReal r
    rw [← heq]
    change (metric F t).edist (e.symm x) y < ENNReal.ofReal r at hy
    simpa only [e.symm_apply_apply] using hy
theorem pAy (P : aov)
    {J : Set ℝ} (F : bY 3 cZ J) {t : ℝ} (ht : t ∈ J)
    (x : cZ) (r : ℝ) :
    (ase ht).symm '' closure ((F.metric t).ball x r) =
      closure ((metric F t).ball ((ase ht).symm x) r) := by
  calc
    _ = closure ((ase ht).symm '' (F.metric t).ball x r) :=
      (ase ht).symm.toHomeomorph.image_closure _
    _ = _ := congrArg closure (lTi P F ht x r)
theorem xby (P : aov)
    {J : Set ℝ} (F : bY 3 cZ J) {t : ℝ} (ht : t ∈ J)
    (x : cZ) :
    aje (metric F t) (connection F t) ((ase ht).symm x) =
      aje (F.metric t) (F.connection t) x := by
  exact (py8 (F.connection t) (connection F t)
    (ase ht).symm.contMDiffAt
    (M13.dNE (ase ht).symm x)
    (fun v w => (amg F ht x v w).symm)
    (Proofs.M09.b1D P.curvature (connection F t)).contMDiffAt
    (Eventually.of_forall (fun y => (scalar_eq P F ht y).symm))).symm
theorem xbx
    {J : Set ℝ} (F : bY 3 cZ J) {t : ℝ} (ht : t ∈ J)
    {U : Set cZ} (hU : IsOpen U) :
    aog (metric F t) ((ase ht).symm '' U) ≤
      aog (F.metric t) U := by
  have h := pzu (F.metric t) (metric F t)
    (ase ht).symm hU (ase ht).symm.contMDiff.contMDiffOn
    (C := 1) zero_lt_one (fun x _ v => by
      change Real.sqrt ((metric F t).inner ((ase ht).symm x)
        (mfderiv (𝓡 3) (𝓡 3) (ase ht).symm x v)
        (mfderiv (𝓡 3) (𝓡 3) (ase ht).symm x v)) ≤
          1 * Real.sqrt ((F.metric t).inner x v v)
      rw [amg, one_mul])
  simpa only [ENNReal.ofReal_one, one_mul] using h
theorem xaJ
    {J : Set ℝ} (F : bY 3 cZ J) {t : ℝ} (ht : t ∈ J)
    (coordinate : e8 → cZ) :
    oP (metric F t) ((ase ht).symm ∘ coordinate) =
      oP (F.metric t) coordinate := by
  funext z v w
  unfold oP
  rw [(ase ht).symm.mfderiv_comp (by simp)]
  exact amg F ht (coordinate z)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z v)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z w)
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.lN
theorem pAC
    {M N : Type*} [Qb M] [Qb N]
    [Qe (Qa ℝ (Fin 3)) M]
    [Qe (Qa ℝ (Fin 3)) N]
    [Qf (𝓡 3) ∞ M] [Qf (𝓡 3) ∞ N]
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N) (f : M → N)
    {U : Set M} (hU : IsOpen U) (hf : Qd (𝓡 3) (𝓡 3) ∞ f U)
    {C r : ℝ} (hC : 0 < C) (x : M) (hball : g.ball x r ⊆ U)
    (hbound : ∀ z ∈ U, ∀ v : Qc (𝓡 3) z,
      h.cV (f z) (mfderiv (𝓡 3) (𝓡 3) f z v) ≤ C * g.cV z v) :
    f '' g.ball x r ⊆ h.ball (f x) (C * r) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨gamma, hzero, hone, hsmooth, uj⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt hy
  have hmaps : MapsTo gamma (Icc (0 : ℝ) 1) U := by
    intro s hs
    apply hball
    have hd := Manifold.riemannianEDist_le_pathELength
      (hsmooth.mono (Icc_subset_Icc le_rfl hs.2)) hzero rfl hs.1
    exact (hd.trans (Manifold.pathELength_mono le_rfl hs.2)).trans_lt uj
  have eOV := eS1
    g h f hU hf hC.le hbound gamma 0 1 hsmooth hmaps
  have hd : h.edist (f x) (f y) ≤ h.pathELength (f ∘ gamma) 0 1 :=
    Manifold.riemannianEDist_le_pathELength
      ((hf.of_le (by simp)).comp hsmooth hmaps)
      (congrArg f hzero) (congrArg f hone) zero_le_one
  apply (hd.trans eOV).trans_lt
  rw [ENNReal.ofReal_mul hC.le]
  exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hC).ne'
    ENNReal.ofReal_ne_top uj
end PoincareMT.lN
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
theorem pzZ
    (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace E3 L.limit.carrier.carrier := L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    ∀ (N : d9 (L.limit.flow.metric 0)) (_he : N.epsilon ≤ 1 / 24)
      (_hcompact : IsCompact (closure N.carrier))
      (j : ℕ) (_hstage : closure N.carrier ⊆ L.exhaustion.space j)
      (I : Set ℝ) (_hI : IsCompact I) (_hIt : I ⊆ Iic 0)
      (r : ℕ) (_hr : r ≤ ⌊N.epsilon⁻¹⌋₊) (a b : Fin 3) (eta : ℝ) (_heta : 0 < eta),
      let F (k : ℕ) (z : L.limit.rS.carrier) :=
        ((L.embedding k).forward 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
      let Q (k : ℕ) := (afJ P E t x ht hR).scale (L.subsequence k)
      ∃ K : ℕ, ∀ k ≥ K, ∀ u ∈ I, ∀ q : aZ,
        ∀ s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹,
        ‖iteratedFDeriv ℝ r (fun y : n6 =>
          vh (fun z v w => Q k *
            oP (E.flow.metric (t (L.subsequence k) + u / Q k))
              (F k ∘ N.cO) z v w) (chartAt E2 q) y a b -
          vh
            (oP (L.limit.flow.metric u) N.cO)
            (chartAt E2 q) y a b) (0, s)‖ < eta := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace E3 L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : SecondCountableTopology L.limit.carrier.carrier := L.limit.carrier.abd
  have : FirstCountableTopology L.limit.carrier.carrier :=
    TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
  intro N he hcompact j agz I hI hIt r hr a b eta jh
  classical
  dsimp only
  by_contra hnot
  push Not at hnot
  choose sigma oO u hu q s hs hbad using hnot
  have hsig : Tendsto sigma atTop atTop := tendsto_atTop_mono oO tendsto_id
  have a6E (k : ℕ) : N.cO (q k, s k) ∈ closure N.carrier :=
    subset_closure (N.cCb.map_source ⟨mem_univ _, hs k⟩)
  obtain ⟨z₀, hz₀, pick, bmn, himage⟩ := hcompact.tendsto_subseq a6E
  let c := extChartAt (𝓡 3) (show L.limit.carrier.carrier from z₀)
  obtain ⟨gB, W, hW, hzW, _hWtarget, d7⟩ :=
    (L.limit.flow.metric 0).w9I
      (N.scale⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr N.iO)) z₀
  let V := c.target ∩ c.symm ⁻¹' L.exhaustion.space j
  have hV : IsOpen V := (continuousOn_extChartAt_symm
    (show L.limit.carrier.carrier from z₀)).isOpen_inter_preimage
      (isOpen_extChartAt_target (show L.limit.carrier.carrier from z₀))
      (L.exhaustion.ak0 j)
  have hzV : c z₀ ∈ V := ⟨mem_extChartAt_target (show L.limit.carrier.carrier from z₀),
    (congrArg (fun z : L.limit.rS.carrier => z ∈ L.exhaustion.space j)
      (c.left_inv (mem_extChartAt_source (show L.limit.carrier.carrier from z₀)))).mpr
        (agz hz₀)⟩
  obtain ⟨C, hC, hzC, hCV⟩ := exists_compact_between isCompact_singleton (hV.inter hW)
    (singleton_subset_iff.mpr ⟨hzV, hzW⟩)
  have lC : ContinuousAt c z₀ :=
    (contMDiffAt_extChartAt (I := 𝓡 3) (n := ∞) (x := z₀)).continuousAt
  have iJ : ∀ᶠ k in atTop, N.cO (q (pick k), s (pick k)) ∈ c.source ∧
      c (N.cO (q (pick k), s (pick k))) ∈ interior C :=
    (himage.eventually ((isOpen_extChartAt_source
      (show L.limit.carrier.carrier from z₀)).mem_nhds
        (mem_extChartAt_source (show L.limit.carrier.carrier from z₀)))).and
      ((lC.tendsto.comp himage).eventually
        (isOpen_interior.mem_nhds (hzC (mem_singleton _))))
  obtain ⟨K, hK⟩ := eventually_atTop.mp iJ
  let tail (k : ℕ) := pick (k + K)
  have htail : Tendsto tail atTop atTop := bmn.tendsto_atTop.comp (tendsto_add_atTop_nat K)
  have hret (k : ℕ) : N.cO (q (tail k), s (tail k)) ∈ c.source ∧
      c (N.cO (q (tail k), s (tail k))) ∈ C :=
    ⟨(hK (k + K) (Nat.le_add_left _ _)).1,
      interior_subset (hK (k + K) (Nat.le_add_left _ _)).2⟩
  have hBj (k : ℕ) : ∀ᶠ y in 𝓝 (c (N.cO (q (tail k), s (tail k)))),
      gB.jd y = N.scale⁻¹ ^ 2 •
        (L.limit.flow.metric 0).c7 c.symm y := by
    filter_upwards [hW.mem_nhds (hCV (hret k).2).2] with y hy
    exact d7 y hy
  have qO := N.xba he
    (q ∘ tail) (s ∘ tail) (fun k => hs (tail k)) z₀ (fun k => (hret k).1)
    C hC (fun k => (hret k).2) gB hBj
  have aj7 : akd (⌊N.epsilon⁻¹⌋₊ + 1)
      (fun _ : ℕ => wP.symm) (fun k => (0, s (tail k))) := by
    intro m _
    have eHd : IsCompact (({0} : Set E2) ×ˢ Icc (-N.epsilon⁻¹) N.epsilon⁻¹) :=
      isCompact_singleton.prod isCompact_Icc
    have hl : ContDiff ℝ ∞ (wP.symm : n6 → E3) :=
      wP.symm.contDiff
    have nQ : Continuous (fun y => iteratedFDeriv ℝ m
        (wP.symm : n6 → E3) y) :=
      hl.continuous_iteratedFDeriv (by exact_mod_cast le_top (a := (m : ℕ∞)))
    obtain ⟨B, hB⟩ := eHd.exists_bound_of_continuousOn nQ.continuousOn
    exact ⟨B, fun k => hB _ ⟨mem_singleton _,
      ⟨(hs (tail k)).1.le, (hs (tail k)).2.le⟩⟩⟩
  have l7 (k : ℕ) : ContDiffAt ℝ ∞
      (c ∘ N.cO ∘ ak1 (q (tail k)))
      (wP.symm (0, s (tail k))) := by
    have hcenter : ak1 (q (tail k))
        (wP.symm (0, s (tail k))) = (q (tail k), s (tail k)) := by
      have hq := (chartAt E2 (q (tail k))).left_inv (mem_chart_source E2 (q (tail k)))
      rw [aLa] at hq
      simp only [ak1, ContinuousLinearEquiv.apply_symm_apply, hq]
    have hc : N.cO (ak1 (q (tail k))
        (wP.symm (0, s (tail k)))) ∈ (chartAt E3 z₀).source := by
      rw [hcenter, ← extChartAt_source (I := 𝓡 3)]
      exact (hret k).1
    have u7 : ContMDiffAt (𝓡 3) (𝓡 3) ∞
        (N.cO ∘ ak1 (q (tail k)))
        (wP.symm (0, s (tail k))) :=
      (N.gGD (q (tail k)) (by
        simpa only [ContinuousLinearEquiv.apply_symm_apply] using hs (tail k))).1
    exact ((contMDiffAt_extChartAt' (I := 𝓡 3) (n := ∞) hc).comp
      (wP.symm (0, s (tail k))) u7).contDiffAt
  have xcJ : akd (r + 1)
      (fun (k : ℕ) (y : n6) =>
        c (N.cO ((chartAt E2 (q (tail k))).symm y.1, y.2)))
      (fun k => (0, s (tail k))) := by
    have hh := aj7.comp qO
      (fun _ => wP.symm.contDiff.contDiffAt) l7
    have hh' := hh.b4F (Nat.add_le_add_right hr 1)
    simpa only [Function.comp_def, ak1,
      ContinuousLinearEquiv.apply_symm_apply] using hh'
  have hKU : I ×ˢ C ⊆ {p | p ∈ aXr L.limit z₀ ∧
      c.symm p.2 ∈ L.exhaustion.space j} := by
    intro p hp
    refine ⟨⟨?_, (hCV hp.2).1.1⟩, (hCV hp.2).1.2⟩
    simpa [acV] using hIt hp.1
  have hlim := w8v P E t x ht hR L
    N.cO (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (isOpen_univ.prod isOpen_Ioo) N.acz
    (q ∘ tail) (s ∘ tail) (fun k => ⟨mem_univ _, hs (tail k)⟩)
    z₀ (fun k => (hret k).1) j (I ×ˢ C) (hI.prod hC) hKU
    (sigma ∘ tail) (hsig.comp htail) (u ∘ tail)
    (fun k => ⟨hu (tail k), (hret k).2⟩) r a b xcJ
  have hnorm := hlim.norm
  rw [norm_zero] at hnorm
  exact (not_le.mpr jh) (ge_of_tendsto hnorm
    (Eventually.of_forall (fun k => hbad (tail k))))
end PoincareMT.lN.aiF
end
section
open Set Filter MeasureTheory Topology
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
open abq ah8
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
theorem sNl (g : RiemannianMetric n M)
    (f : aW → M) (hh : enL g f) (a : aW) (s : ℝ) :
    enL g (fun z => f (a + s • z)) := by
  intro p z hz
  have he := hh p (a + s • z) hz
  let U := extChartAt (𝓡 n) p ∘ f
  let Gamma := aaZ (g.c7 (extChartAt (𝓡 n) p).symm)
  have h := nTb Gamma U (fun _ => 0) (fun _ => le_rfl) a s 1 1 z
  simp only [sub_self, Real.rpow_zero, one_smul, mul_one] at h
  change _ = s ^ 2 • (∑ i : Fin 2, aco Gamma U
    (fun y => fderiv ℝ U y (e i)) (e i) (a + s • z)) at h
  rw [show (∑ i : Fin 2, aco Gamma U
    (fun y => fderiv ℝ U y (e i)) (e i) (a + s • z)) = 0 from he, smul_zero] at h
  exact h
theorem sNc [CompactSpace M] [T2Space M]
    (g : RiemannianMetric n M)
    (regular : fDZ g)
    (equation : ∀ (p : M) (u : aW → E) (V : Fin 2 → aW → E)
      (center : aW) (radius : ℝ),
      aRJ g p 1 u V center radius → ContDiffAt ℝ ∞ u center →
      ∑ i : Fin 2, aco
        (aaZ (g.c7 (extChartAt (𝓡 n) p).symm)) u
        (fun y => fderiv ℝ u y (e i)) (e i) center = 0)
    (alpha : ℕ → ℝ) (f : ℕ → aZ → M)
    (hf : ∀ j, ContMDiff (𝓡 2) (𝓡 n) ∞ (f j))
    (hn : ∀ j, ¬ aFp (f j))
    (ha : Tendsto alpha atTop (𝓝 1)) (har : ∀ j, 1 ≤ alpha j ∧ alpha j ≤ 2)
    (heq : ∀ j, dxD g (alpha j) (f j))
    (ajC : Tendsto (fun j => aOV g (f j)) atTop
      (𝓝 (sInf (aGY g ''
        {h | ContMDiff (𝓡 2) (𝓡 n) 1 h ∧ ¬ aFp h}))))
    {B : ℝ} (hbound : ∀ j p, 2 * aPv g (f j) p ≤ B) :
    Nonempty (jho g f) := by
  obtain ⟨d, obs, auN, hemb, yA⟩ := fEa (n := n) (M := M)
  obtain ⟨f0, k, hk, hn0, hlim⟩ := sNa g f hf hn hbound
  obtain ⟨s, hs, hs1, hnorm⟩ := sNm g f hf hbound
  have hlocal (p : aZ) := sNn g regular equation
    obs auN hemb yA (alpha ∘ k) (f ∘ k) (fun j => hf (k j))
    (ha.comp hk.tendsto_atTop) (fun j => har (k j)) (fun j => heq (k j)) f0 hlim
    (ajC.comp hk.tendsto_atTop) hs hs1 p
    (fun j z => (hnorm (k j) p).1 z) (fun j z => (hnorm (k j) p).2 z)
  have hf0 : ContMDiff (𝓡 2) (𝓡 n) ∞ f0 := by
    intro p
    let c := chartAt aW p
    let v := fun z => f0 (c.symm (s • z))
    have hv : ContMDiff (𝓡 2) (𝓡 n) ∞ v := (hlocal p).1
    have hc : ContMDiffAt (𝓡 2) (𝓡 2) ∞ c p :=
      contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds (mem_chart_source aW p))
    have jg : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun x : aW => s⁻¹ • x) (c p) :=
      (contDiff_id.const_smul s⁻¹).contMDiff.contMDiffAt
    apply ((hv _).comp p (jg.comp p hc)).congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds (mem_chart_source aW p)] with y hy
    change f0 y = f0 (c.symm (s • (s⁻¹ • c y)))
    rw [smul_inv_smul₀ hs.ne', c.left_inv hy]
  let p0 := -aF6
  let v := fun z => f0 ((chartAt aW p0).symm (s • z))
  have hvh : enL g v := (hlocal p0).2.1
  have adH : (fun z => v ((0 : aW) + s⁻¹ • z)) = f0 ∘ aeJ := by
    funext z
    simp only [v, zero_add, smul_inv_smul₀ hs.ne', aeJ,
      cOB, Function.comp_apply, p0]
  have hh := sNl g v hvh 0 s⁻¹
  rw [adH] at hh
  have ai3 : ceB g f0 := by
    intro p z hz
    simpa only [Fin.sum_univ_two] using hh p z hz
  have aYE : aOV g f0 ≤ sInf (aGY g ''
      {h | ContMDiff (𝓡 2) (𝓡 n) 1 h ∧ ¬ aFp h}) := by
    rw [← (jhv g (hf0.of_le (by simp)) p0 hs).2]
    exact (hlocal p0).2.2.2
  have g86 : ∃ p q : aZ, f0 p ≠ f0 q := by
    by_contra! hc
    apply hn0
    refine ⟨f0.continuous, f0 aF6, ?_⟩
    have he : f0 = ContinuousMap.const aZ (f0 aF6) :=
      ContinuousMap.ext fun p => hc p aF6
    change ContinuousMap.Homotopic f0 (ContinuousMap.const aZ (f0 aF6))
    rw [he]
    exact ContinuousMap.Homotopic.refl _
  exact ⟨⟨d, obs, auN, hemb, yA, f0, hf0, g86, ai3, aYE, Or.inl hn0⟩⟩
end PoincareMT.q6
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open ahp adw Poincare.Geometry.Euclidean
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
theorem qxF
    {X : Type*} [Qb X] [CompactSpace X] {ι : Type*}
    {h : X → Real} (hh : Continuous h) {b r : Real} (hr : 0 < r)
    (C : ι → Ql (S1 × Real) X)
    (hCs : ∀ i, (C i).source = univ ×ˢ Ioo (-r) r)
    (hCh : ∀ i q z, z ∈ Ioo (-r) r → h (C i (q, z)) = b + z)
    (hcover : {x | h x = b} ⊆ ⋃ i, range (fun q : S1 => C i (q, 0))) :
    ∃ δ : Real, 0 < δ ∧ δ < r ∧ ∀ z ∈ Icc (-δ) δ,
      {x | h x = b + z} = ⋃ i, range (fun q : S1 => C i (q, z)) := by
  let U : Set X := ⋃ i, (C i).target
  have hU : IsOpen U := isOpen_iUnion (fun i => (C i).open_target)
  have hzero : b ∉ h '' Uᶜ := by
    rintro ⟨x, hx, hxb⟩
    obtain ⟨i, q, rfl⟩ := mem_iUnion.mp (hcover hxb)
    apply hx
    exact mem_iUnion.mpr ⟨i, (C i).map_source (by rw [hCs]; exact ⟨mem_univ _, by constructor <;> linarith⟩)⟩
  have hclosed : IsClosed (h '' Uᶜ) := (hU.isClosed_compl.isCompact.image hh).isClosed
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl b hzero
  let δ := min ε r / 2
  have hδ : 0 < δ := half_pos (lt_min hε hr)
  have hδε : δ < ε := by dsimp [δ]; linarith [min_le_left ε r]
  have hδr : δ < r := by dsimp [δ]; linarith [min_le_right ε r]
  refine ⟨δ, hδ, hδr, ?_⟩
  intro z hz
  have hzr : z ∈ Ioo (-r) r := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  ext x
  constructor
  · intro hx
    have hxU : x ∈ U := by
      by_contra hxU
      have hb : b + z ∈ ball b ε := by
        rw [mem_ball, Real.dist_eq, add_sub_cancel_left]
        exact (abs_le.mpr hz).trans_lt hδε
      exact hball hb ⟨x, hxU, hx⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
    let q := (C i).symm x
    have hq : q ∈ (C i).source := (C i).map_target hi
    have hqz : q.2 = z := by
      have ht := hCh i q.1 q.2 (by rw [hCs] at hq; exact hq.2)
      rw [(C i).right_inv hi] at ht
      change h x = b + z at hx
      linarith
    exact mem_iUnion.mpr ⟨i, q.1, by rw [← hqz]; exact (C i).right_inv hi⟩
  · rintro hx
    obtain ⟨i, q, rfl⟩ := mem_iUnion.mp hx
    exact hCh i q z hzr
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Ql E2 S2}
private theorem cDg (data : ayn M P p e) (y : E3) :
    data.toalJ.flatten y 2 = inner Real (M.v : E3) y :=
  (data.bjF (data.D y)).trans (data.brz y)
theorem frw (data : ayn M P p e) (y : E3) :
    data.toalJ.flatten y ∈ data.toalJ.aqh ↔
      y ∈ data.toalJ.aa7 '' sphere (0 : E3) 1 ∧
        inner Real (M.v : E3) y ∈ data.toalJ.I := by
  let d := data.toalJ
  have hc (z : E3) : Saddle.toE3 (Saddle.toE2 z) (z 2) = z := by
    ext k
    fin_cases k <;> rfl
  change d.flatten y ∈ ⋃ z ∈ d.I, Saddle.slice (d.B z) z ↔ _
  simp only [mem_iUnion]
  constructor
  · rintro ⟨z, hz, hy, hyz⟩
    subst z
    change Saddle.toE3 (Saddle.toE2 (d.flatten y)) (d.flatten y 2) ∈
      d.flatten '' (d.aa7 '' sphere (0 : E3) 1) at hy
    rw [hc] at hy
    obtain ⟨x, hx, heq⟩ := hy
    exact ⟨d.flatten.injective heq ▸ hx, (cDg data y) ▸ hz⟩
  · rintro ⟨hy, hh⟩
    refine ⟨inner Real (M.v : E3) y, hh, ?_, cDg data y⟩
    change Saddle.toE3 (Saddle.toE2 (d.flatten y)) (inner Real (M.v : E3) y) ∈
      d.flatten '' (d.aa7 '' sphere (0 : E3) 1)
    rw [← cDg data, hc]
    exact mem_image_of_mem _ hy
theorem zPa
    (data : ayn M P p e)
    (Φ : Real → Real → Qi (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Qi (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh) :
    {q : S2 | inner Real (M.v : E3) (data.toalJ.aa7 q) =
        data.ends.adT} =
      ⋃ j : data.ends.aE1,
        data.am9 (data.labels.symm (.inl j)) '' sphere (0 : E2) 1 := by
  let d := data.toalJ
  have hb : data.ends.adT ∈ d.I := ⟨le_rfl, data.ends.bwz.le⟩
  ext q
  constructor
  · intro hq
    have hy : d.flatten (d.aa7 q) ∈ d.aqh := by
      refine mem_iUnion.mpr ⟨data.ends.adT, mem_iUnion.mpr ⟨hb, ?_⟩⟩
      refine ⟨?_, (cDg data _).trans hq⟩
      change Saddle.toE3 (Saddle.toE2 (d.flatten (d.aa7 q))) data.ends.adT ∈
        d.flatten '' (d.aa7 '' sphere (0 : E3) 1)
      have hc : Saddle.toE3 (Saddle.toE2 (d.flatten (d.aa7 q))) data.ends.adT =
          d.flatten (d.aa7 q) := by
        rw [← hq, ← cDg data]
        ext k
        fin_cases k <;> rfl
      rw [hc]
      exact mem_image_of_mem _ (mem_image_of_mem _ q.property)
    rw [← eY1 data Φ χ H hH hχ apm] at hy
    obtain ⟨y, hy, hHy⟩ := hy
    obtain ⟨z, hz⟩ := mem_iUnion.mp hy
    obtain ⟨hzI, hy⟩ := mem_iUnion.mp hz
    obtain ⟨w, ⟨a, rfl⟩, hw⟩ := hy.1
    have hwy : d.flatten (g a) = y := by
      rw [hw]
      ext k
      fin_cases k
      · rfl
      · rfl
      · exact hy.2.symm
    have ha : inner Real (M.v : E3) (g a) = data.ends.adT := by
      have ht := congrArg (fun x : E3 => x 2) hHy
      rw [hH] at ht
      change y 2 = d.flatten (d.aa7 q) 2 at ht
      rw [← hwy, cDg, cDg] at ht
      exact ht.trans hq
    have hac : a ∈ ⋃ j, range (data.ends.bhT j) := by
      rw [data.ends.ezM]
      exact ha
    obtain ⟨j, c, rfl⟩ := mem_iUnion.mp hac
    let i := data.labels.symm (.inl j)
    have agN : data.labels i = .inl j := data.labels.apply_symm_apply _
    have lW : d.flatten (d.aa7 q) ∈
        range (fun c : S1 => d.flatten (d.aa7 (data.am9 i c))) := by
      rw [← iI6 data Φ χ H hH hχ apm ae0 i]
      refine ⟨c, ?_⟩
      simp only [a01, agN]
      change H (d.flatten (g (data.ends.bhT j c))) = _
      rw [hwy]
      exact hHy
    obtain ⟨x, hx⟩ := lW
    exact mem_iUnion.mpr ⟨j, x, x.property,
      Subtype.val_injective (d.aa7.injective (d.flatten.injective hx))⟩
  · intro hq
    obtain ⟨j, x, hx, rfl⟩ := mem_iUnion.mp hq
    exact (j70 data Φ χ H hH hχ apm ae0
      (data.labels.symm (.inl j)) j (data.labels.apply_symm_apply _)).2 x hx
theorem zPb
    (data : ayn M P p e)
    (Φ : Real → Real → Qi (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Qi (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh)
    {r : Real} (hr : 0 < r)
    (Q : Qi (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hQ : ∀ y, inner Real (M.v : E3) (Q y) = inner Real (M.v : E3) y)
    (C : data.ends.aE1 → Ql (S1 × Real) S2)
    (hCs : ∀ j, (C j).source = univ ×ˢ Ioo (-r) r)
    (aAA : ∀ j q z, z ∈ Ioo (-r) r →
      Q (data.toalJ.aa7 (C j (q, z))) =
        (data.ends.adT + z) • (M.v : E3) +
          ((Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
            (data.toalJ.aa7 (C j (q, 0))) : E3))
    (bwB : ∀ j, range (fun q : S1 => C j (q, 0)) =
      data.am9 (data.labels.symm (.inl j)) '' sphere (0 : E2) 1) :
    ∃ δ : Real, 0 < δ ∧ δ < r ∧ ∀ z ∈ Icc (-δ) δ,
      (fun q : S2 => Q (data.toalJ.aa7 q)) ''
        {q : S2 | inner Real (M.v : E3) (data.toalJ.aa7 q) =
          data.ends.adT + z} =
      ⋃ j, range (fun q : S1 => (data.ends.adT + z) • (M.v : E3) +
        ((Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
          (data.toalJ.aa7 (C j (q, 0))) : E3)) := by
  let m : S2 → E3 := fun q => data.toalJ.aa7 q
  let h : S2 → Real := fun q => inner Real (M.v : E3) (m q)
  have hh : Continuous h := continuous_const.inner
    (data.toalJ.aa7.contMDiff.continuous.comp continuous_subtype_val)
  have hCh (j) (q : S1) (z : Real) (hz : z ∈ Ioo (-r) r) :
      h (C j (q, z)) = data.ends.adT + z := by
    have ht := congrArg Prod.fst ((aDg (norm_eq_of_mem_sphere M.v)).symm_apply_apply
      (data.ends.adT + z, (Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
        (m (C j (q, 0)))))
    change inner Real (M.v : E3) ((data.ends.adT + z) • (M.v : E3) +
      ((Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto (m (C j (q, 0))) : E3)) = _ at ht
    change inner Real (M.v : E3) (m (C j (q, z))) = _
    rw [← hQ, aAA j q z hz]
    exact ht
  have hcover : {q | h q = data.ends.adT} ⊆ ⋃ j, range (fun q : S1 => C j (q, 0)) := by
    change {q : S2 | inner Real (M.v : E3) (data.toalJ.aa7 q) = _} ⊆ _
    rw [zPa data Φ χ H hH hχ apm ae0]
    exact iUnion_mono (fun j => (bwB j).ge)
  obtain ⟨δ, hδ, hδr, ao2⟩ := qxF hh hr C hCs hCh hcover
  refine ⟨δ, hδ, hδr, ?_⟩
  intro z hz
  change (fun q => Q (m q)) '' {q | h q = data.ends.adT + z} = _
  rw [ao2 z hz, image_iUnion]
  apply iUnion_congr
  intro j
  rw [← range_comp]
  apply congrArg range
  funext q
  exact aAA j q z ⟨by linarith [hz.1], by linarith [hz.2]⟩
theorem zO5
    (data : ayn M P p e)
    (Φ : Real → Real → Qi (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Qi (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh)
    {r : Real} (hr : 0 < r)
    (Q : Qi (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hQ : ∀ y, inner Real (M.v : E3) (Q y) = inner Real (M.v : E3) y)
    (C : data.ends.aE1 → Ql (S1 × Real) S2)
    (hCs : ∀ j, (C j).source = univ ×ˢ Ioo (-r) r)
    (aAA : ∀ j q z, z ∈ Ioo (-r) r →
      Q (data.toalJ.aa7 (C j (q, z))) =
        (data.ends.adT + z) • (M.v : E3) +
          ((Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
            (data.toalJ.aa7 (C j (q, 0))) : E3))
    (bwB : ∀ j, range (fun q : S1 => C j (q, 0)) =
      data.am9 (data.labels.symm (.inl j)) '' sphere (0 : E2) 1) :
    ∃ δ : Real, 0 < δ ∧ δ < r ∧ δ < data.ends.adM - data.ends.adT ∧
      ∀ z ∈ Icc 0 δ,
        (Q '' (data.toalJ.flatten.symm ''
          data.toalJ.aqh)) ∩
            {y | inner Real (M.v : E3) y = data.ends.adT + z} =
        ⋃ j, range (fun q : S1 => (data.ends.adT + z) • (M.v : E3) +
          ((Hemisphere.Plane (M.v : E3)).orthogonalProjectionOnto
            (data.toalJ.aa7 (C j (q, 0))) : E3)) := by
  obtain ⟨ε, hε, hεr, ao2⟩ :=
    zPb data Φ χ H hH hχ apm ae0
      hr Q hQ C hCs aAA bwB
  let δ := min ε (data.ends.adM - data.ends.adT) / 2
  have o8 : 0 < data.ends.adM - data.ends.adT := sub_pos.mpr data.ends.bwz
  have hδ : 0 < δ := half_pos (lt_min hε o8)
  have hδε : δ < ε := by dsimp [δ]; linarith [min_le_left ε (data.ends.adM - data.ends.adT)]
  have mvv : δ < data.ends.adM - data.ends.adT := by
    dsimp [δ]; linarith [min_le_right ε (data.ends.adM - data.ends.adT)]
  refine ⟨δ, hδ, hδε.trans hεr, mvv, ?_⟩
  intro z hz
  rw [← ao2 z ⟨by linarith [hz.1], hz.2.trans hδε.le⟩]
  ext y
  constructor
  · rintro ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, hy⟩
    have hx' : data.toalJ.flatten
        (data.toalJ.flatten.symm x) ∈
          data.toalJ.aqh := by simpa only [Diffeomorph.apply_symm_apply] using hx
    obtain ⟨⟨q, hq, heq⟩, _⟩ := (frw data _).mp hx'
    refine ⟨⟨q, hq⟩, ?_, congrArg Q heq⟩
    change inner Real (M.v : E3) (data.toalJ.aa7 q) = _
    rw [heq, ← hQ]
    exact hy
  · rintro ⟨q, hq, rfl⟩
    refine ⟨⟨data.toalJ.aa7 q, ?_, rfl⟩, ?_⟩
    · refine ⟨data.toalJ.flatten
        (data.toalJ.aa7 q), ?_, Diffeomorph.symm_apply_apply _ _⟩
      apply (frw data _).mpr
      refine ⟨mem_image_of_mem _ q.property, ?_⟩
      change data.ends.adT ≤ _ ∧ _ ≤ data.ends.adM
      rw [hq]
      constructor <;> linarith [hz.1, hz.2]
    · change inner Real (M.v : E3) (Q (data.toalJ.aa7 q)) = _
      rw [hQ]
      exact hq
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
