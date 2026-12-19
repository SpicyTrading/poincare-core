/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import PoincareCore.Part424
import PoincareCore.Part423
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => IsCompact
local notation:max "Qd" => ContMDiffOn
local notation:max "Qe" => EuclideanSpace
local notation:max "Qf" => NormedAddCommGroup
local notation:max "Qg" => ChartedSpace
local notation:max "Qh" => MeasurableSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qg (Qe ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem vrQ (N : d9 g) {a : ℝ}
    (ha : a ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    ContMDiff (𝓡 2) (𝓡 3) ∞ (fun q : aZ => N.cO (q, a)) := by
  intro q
  exact (N.acz.contMDiffAt
    (N.aJf.mem_nhds ⟨mem_univ q, ha⟩)).comp q
    (contMDiffAt_id.prodMk contMDiffAt_const)
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qg (Qe ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem rT0 (N N' : d9 g)
    {z : e8} (hz : z ∈ N.acG)
    (hx' : N.cO z ∈ N'.carrier) :
    N'.scale * mvfderiv (𝓡 3) (fun y => (N'.dD y).2)
      (N.cO z) (N.aMA (N.cO z)) =
      (N'.scale / N.scale) *
        deriv (fun r => (N'.dD (N.cO (z.1, r))).2) z.2 := by
  let D : e8 → (Qe ℝ (Fin 2) × ℝ) →L[ℝ]
      Qe ℝ (Fin 3) :=
    fun w => mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO w
  let L := mvfderiv (𝓡 3) (fun y => (N'.dD y).2) (N.cO z)
  have hm := (N.acz.contMDiffAt
    (N.aJf.mem_nhds hz)).mdifferentiableAt (by simp)
  have hi := (N'.afX.contMDiffAt
    (N'.rO.mem_nhds hx')).mdifferentiableAt (by simp)
  have hl : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ)
      (fun y => (N'.dD y).2) (N.cO z) :=
    mdifferentiableAt_snd.comp (N.cO z) hi
  have hp : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun r : ℝ => (z.1, r)) z.2 := mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hd : deriv (fun r => (N'.dD (N.cO (z.1, r))).2) z.2 =
      L (D z (0, 1)) := by
    have hc := mfderiv_comp_apply z.2 hl (hm.comp z.2 hp) (1 : ℝ)
    rw [mfderiv_eq_fderiv] at hc
    change deriv (fun r => (N'.dD (N.cO (z.1, r))).2) z.2 =
      L (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (N.cO ∘ (fun r : ℝ => (z.1, r))) z.2 1) at hc
    rw [mfderiv_comp_apply z.2 hm hp, mfderiv_prod_right] at hc
    exact hc
  have ha : (N.aMA (N.cO z) : Qe ℝ (Fin 3)) =
      N.scale⁻¹ • D z (0, 1) := by
    change N.scale⁻¹ • D (N.dD (N.cO z)) (0, 1) = _
    rw [N.aib hz]
  change N'.scale * L (N.aMA (N.cO z)) = _
  rw [ha, map_smul, smul_eq_mul, hd, div_eq_mul_inv, mul_assoc]
theorem adjJ (N N' : d9 g) :
    ContinuousOn (fun z : e8 =>
      N'.scale * mvfderiv (𝓡 3) (fun y => (N'.dD y).2)
        (N.cO z) (N.aMA (N.cO z)))
      (N.acG ∩ N.cO ⁻¹' N'.carrier) := by
  let U := N.acG ∩ N.cO ⁻¹' N'.carrier
  let H : e8 → ℝ :=
    fun z => (N'.dD (N.cO z)).2
  have hU : IsOpen U := N.acz.continuousOn.isOpen_inter_preimage
    N.aJf N'.rO
  have hH : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ H U :=
    contMDiff_snd.comp_contMDiffOn (N'.afX.comp
      (N.acz.mono inter_subset_left) (fun _ hz => hz.2))
  have hD : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : e8 => deriv (fun r => H (z.1, r)) z.2) U := by
    intro z hz
    exact ((hH.contMDiffAt (hU.mem_nhds hz)).rQU).contMDiffWithinAt
  have abK := hD.continuousOn.const_mul (N'.scale / N.scale)
  exact abK.congr (fun z hz => N.rT0 N' hz.1 hz.2)
theorem e56 {η : ℝ} (hη : η ∈ Ioc 0 (1 / 2)) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qg (Qe ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [Qh M] [BorelSpace M] [T3Space M]
      {g : RiemannianMetric 3 M}, ∀ (N N' : d9 g),
      N.epsilon ≤ oB → N'.epsilon ≤ oB →
      ∀ S : Set e8, IsPreconnected S →
      S ⊆ N.acG ∩ N.cO ⁻¹' N'.carrier →
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z ∈ S,
        |1 - σ * N'.scale * mvfderiv (𝓡 3) (fun y => (N'.dD y).2)
          (N.cO z) (N.aMA (N.cO z))| < η := by
  obtain ⟨ε, hpos, hcap, adh⟩ := ieC.{u} hη.1
  refine ⟨ε, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g N N' hN hN' S hS hsub
  have hpoint (z : e8) (hz : z ∈ S) :
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        |1 - σ * (N'.scale * mvfderiv (𝓡 3) (fun y => (N'.dD y).2)
          (N.cO z) (N.aMA (N.cO z)))| < η := by
    obtain ⟨σ, hσ, hc⟩ := adh N N' hN hN' (N.cO z)
      (N.acj (hsub hz).1) (hsub hz).2
    exact ⟨σ, hσ, by simpa only [mul_assoc] using hc⟩
  obtain ⟨σ, hσ, hc⟩ := hS.adc1
    ((N.adjJ N').mono hsub) (by linarith [hη.2]) hpoint
  exact ⟨σ, hσ, fun z hz => by simpa only [mul_assoc] using hc z hz⟩
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.d9
theorem gfQ :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qg (Qe ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [Qh M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (A B D : d9 g),
      A.epsilon ≤ oB → B.epsilon ≤ oB → D.epsilon ≤ oB →
      ∀ x : M, x ∈ A.carrier → x ∈ B.carrier → x ∈ D.carrier →
        0 < B.scale * mvfderiv (𝓡 3) (fun y => (B.dD y).2) x
          (A.aMA x) →
        0 < D.scale * mvfderiv (𝓡 3) (fun y => (D.dD y).2) x
          (B.aMA x) →
        0 < D.scale * mvfderiv (𝓡 3) (fun y => (D.dD y).2) x
            (A.aMA x) ∧
          0 < A.scale * mvfderiv (𝓡 3) (fun y => (A.dD y).2) x
            (D.aMA x) := by
  obtain ⟨oB, hpos, hcap, adh⟩ :=
    lmB.{u} (α := (1 / 1000 : ℝ)) (by norm_num)
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g A B D hA hB hD x hxA hxB hxD hAB hBD
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let a (E : d9 g) : TangentSpace (𝓡 3) x := E.aMA x
  let ell (E : d9 g) : TangentSpace (𝓡 3) x →ₗ[ℝ] ℝ :=
    E.scale • (mvfderiv (𝓡 3) (fun y => (E.dD y).2) x).toLinearMap
  have hnorm (v : TangentSpace (𝓡 3) x) : ‖v‖ = g.cV x v :=
    norm_eq_sqrt_real_inner v
  have hself (E : d9 g) (hxE : x ∈ E.carrier) : ell E (a E) = 1 :=
    E.ePq hxE
  have hbound (E : d9 g) (hxE : x ∈ E.carrier)
      (v : TangentSpace (𝓡 3) x) : |ell E v| ≤ 2 * ‖v‖ := by
    have abK : Real.sqrt (1 - E.epsilon) * |ell E v| ≤ g.cV x v := by
      calc
        _ = E.scale * Real.sqrt (1 - E.epsilon) *
            |mvfderiv (𝓡 3) (fun y => (E.dD y).2) x v| := by
          change Real.sqrt (1 - E.epsilon) *
            |E.scale * mvfderiv (𝓡 3) (fun y => (E.dD y).2) x v| = _
          rw [abs_mul, abs_of_pos E.iO]
          ring
        _ ≤ g.cV x v := E.es4 hxE v
    rw [← hnorm v] at abK
    have kF : (1 : ℝ) / 2 < Real.sqrt (1 - E.epsilon) :=
      (Real.lt_sqrt (by norm_num)).mpr (by linarith [E.aiJ])
    have hmul := mul_le_mul_of_nonneg_right kF.le (abs_nonneg (ell E v))
    linarith only [abK, hmul]
  have rT2 (E F : d9 g)
      (he : E.epsilon ≤ oB) (hf : F.epsilon ≤ oB)
      (hxE : x ∈ E.carrier) (hxF : x ∈ F.carrier)
      (hEF : 0 < ell F (a E)) : ‖a F - a E‖ < (1 / 1000 : ℝ) := by
    obtain ⟨tau, kB, lZ⟩ := adh E F he hf x hxE hxF
    have hc : ‖a F - tau • a E‖ < (1 / 1000 : ℝ) := by
      rw [hnorm]
      exact lZ
    rcases kB with rfl | rfl
    · simpa only [one_smul] using hc
    · have hsum : ‖a F + a E‖ < (1 / 1000 : ℝ) := by
        simpa only [neg_one_smul, sub_neg_eq_add] using hc
      have cQ : |ell F (a F + a E)| < (2 / 1000 : ℝ) :=
        (hbound F hxF (a F + a E)).trans_lt (by linarith only [hsum])
      rw [map_add, hself F hxF] at cQ
      have nW : 1 + ell F (a E) ≤ |1 + ell F (a E)| := le_abs_self _
      exfalso
      linarith only [cQ, nW, hEF]
  have hab : ‖a B - a A‖ < (1 / 1000 : ℝ) :=
    rT2 A B hA hB hxA hxB hAB
  have hbd : ‖a D - a B‖ < (1 / 1000 : ℝ) :=
    rT2 B D hB hD hxB hxD hBD
  have had : ‖a D - a A‖ < (2 / 1000 : ℝ) := by
    calc
      _ = ‖(a D - a B) + (a B - a A)‖ := by congr 1; abel
      _ ≤ ‖a D - a B‖ + ‖a B - a A‖ := norm_add_le _ _
      _ < (2 / 1000 : ℝ) := by linarith only [hbd, hab]
  change 0 < ell D (a A) ∧ 0 < ell A (a D)
  constructor
  · have h : |ell D (a D - a A)| < (4 / 1000 : ℝ) :=
      (hbound D hxD (a D - a A)).trans_lt (by linarith only [had])
    rw [map_sub, hself D hxD] at h
    linarith only [(abs_lt.mp h).2]
  · have h : |ell A (a D - a A)| < (4 / 1000 : ℝ) :=
      (hbound A hxA (a D - a A)).trans_lt (by linarith only [had])
    rw [map_sub, hself A hxA] at h
    linarith only [(abs_lt.mp h).1]
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Metric
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ
theorem adfz
    (hS : ca5) (hD : cgn)
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C1 C2 : bnP g)
    (P : PoincareMT.ata
      M C1.puncture C1.carrier)
    (eFk : C2.aqJ = bkU.euclidean)
    (hcompact : IsCompact (C1.carrier ∪ C2.carrier)) :
    let H := C1.epsilon⁻¹
    let Omega : Set e8 := univ ×ˢ Ioo (-H) H
    let Y := C1.carrier ∪ C2.carrier
    let N := C1
    let K : ℝ → Set M := fun s => C1.carrier \ N.region s H
    let V : ℝ → Set M := fun s => interior (K s)
    let W : ℝ → Set M := fun s => Y \ K s
    ∃ (p0 : vG) (F : e8 → vG),
      (Quotient.mk' p0 : akp) = C1.puncture ∧
      MapsTo F Omega (aAL C1.puncture) ∧
      EqOn (P.cover ∘ F) N.cO Omega ∧
      IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ F Omega ∧
      InjOn F Omega ∧
      Disjoint (F '' Omega) ((fun z => -F z) '' Omega) ∧
      (∀ s ∈ Ioo (-H) H,
        let T : Set vG := F '' (univ ×ˢ Ioo s H)
        let Sigma : Set vG := F '' (univ ×ˢ ({s} : Set ℝ))
        let B : Set vG := T ∪ {p0}
        IsOpen B ∧ IsConnected B ∧ IsCompact (closure B) ∧
        closure B = B ∪ Sigma ∧ interior (closure B) = B ∧
        frontier (closure B) = Sigma ∧
        Disjoint (closure B)
          ((fun x : vG => -x) '' closure B) ∧
        aAL C1.puncture ∩ P.cover ⁻¹' K s =
          (B ∪ (fun x : vG => -x) '' B)ᶜ) ∧
      let B : ℝ → Set vG :=
        fun s => F '' (univ ×ˢ Ioo s H) ∪ {p0}
      ∃ v ∈ Ioo (-H) H, (Y \ C2.carrier) ⊆ V v ∧
        let c := (v + H) / 2
        let h := (H - v) / 4
        let a := c - h * (3 / 4)
        let b := c - h * (1 / 2)
        let L : Set vG := F '' (univ ×ˢ Ioo a b)
        let U0 : Set vG :=
          aAL C1.puncture ∩ P.cover ⁻¹' V b
        0 < h ∧ v < c - h ∧ c + h < H ∧ v < a ∧ a < b ∧ b < H ∧
        ∃ G : OpenPartialHomeomorph vG M,
          G.source = B a ∧ G.target = W a ∧
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ G G.source ∧
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ G.symm G.target ∧
          V b ∪ G.target = Y ∧ V b ∩ G.target = N.region a b ∧
          EqOn G P.cover L ∧
          (∀ (q : aZ) (t : ℝ), t ∈ Ico (1 / 2) (3 / 4) →
            F (q, c - h * t) ∈ G.source ∧
            G (F (q, c - h * t)) = N.cO (q, c - h * t) ∧
            G.symm (N.cO (q, c - h * t)) = F (q, c - h * t)) ∧
          G '' L = N.region a b ∧ G.symm '' N.region a b = L ∧
          G.source ∩ G ⁻¹' N.region a b = L ∧
          IsOpen U0 ∧
          (∀ x : vG, -x ∈ U0 ↔ x ∈ U0) ∧
          Disjoint G.source ((fun x : vG => -x) '' G.source) ∧
          U0 ∪ G.source ∪ (fun x : vG => -x) '' G.source = univ ∧
          U0 ∩ G.source = L ∧
          U0 ∩ (fun x : vG => -x) '' G.source =
            (fun x : vG => -x) '' L := by
  classical
  let H := C1.epsilon⁻¹
  let Omega : Set e8 := univ ×ˢ Ioo (-H) H
  let Y := C1.carrier ∪ C2.carrier
  let N := C1
  let K : ℝ → Set M := fun s => C1.carrier \ N.region s H
  let V : ℝ → Set M := fun s => interior (K s)
  let W : ℝ → Set M := fun s => Y \ K s
  obtain ⟨v, hv, aHg, hh, hleft, hright, hva, hab, hbH,
    aYu, e2, S2, J2, _, _, _, _, _, _, fdl, _, _,
    i6s, ggs, hJ2, npW, _, _, hcover, hinter, i6t, _, adfA⟩ :=
    rSb hS C1 C2 eFk hcompact
  let c := (v + H) / 2
  let h := (H - v) / 4
  let a := c - h * (3 / 4)
  let b := c - h * (1 / 2)
  change v ∈ Ioo (-H) H at hv
  change 0 < h at hh
  change v < c - h at hleft
  change c + h < H at hright
  change v < a at hva
  change a < b at hab
  change b < H at hbH
  obtain ⟨p0, F, hp0, hFD, hFc, cDt, awv, bt9, rP,
    dzs, S1, J1, _, _, _, npX, ggu, hJ1, npY, _, _, _,
    npZ, _, i6u, _⟩ :=
    rRR hS C1 P c h hh
      (hv.1.trans hleft) hright
  let B : ℝ → Set vG := fun s => F '' (univ ×ˢ Ioo s H) ∪ {p0}
  let L : Set vG := F '' (univ ×ˢ Ioo a b)
  let U0 : Set vG := aAL C1.puncture ∩ P.cover ⁻¹' V b
  obtain ⟨Z, hZs, hZt, hZ, hZi, _, _, np0, _, ggr, _⟩ :=
    aY1.rRy hD S1 S2 dzs fdl
  let J := J1.trans' Z (ggu.trans hZs.symm)
  let G := J.trans' J2.symm (hZt.trans ggs.symm)
  have hGs : G.source = B a := npX
  have hGt : G.target = W a := i6s
  have i6v {x : vG} (hx : x ∈ J1.source) : J1 x ∈ Z.source :=
    hZs.symm ▸ ggu ▸ J1.map_source hx
  have np1 {x : vG} (hx : x ∈ J1.source) : Z (J1 x) ∈ J2.target :=
    ggs.symm ▸ hZt ▸ Z.map_source (i6v hx)
  have i6w {x : M} (hx : x ∈ J2.source) : J2 x ∈ Z.target :=
    hZt.symm ▸ ggs ▸ J2.map_source hx
  have np2 {x : M} (hx : x ∈ J2.source) : Z.symm (J2 x) ∈ J1.target :=
    ggu.symm ▸ hZs ▸ Z.map_target (i6w hx)
  have hG : ContMDiffOn (𝓡 3) (𝓡 3) ∞ G G.source := by
    change ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun x => J2.symm (Z (J1 x))) J1.source
    exact npW.comp (hZ.comp hJ1 (fun _ hx => i6v hx)) (fun _ hx => np1 hx)
  have hGi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ G.symm G.target := by
    change ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun x => J1.symm (Z.symm (J2 x))) J2.source
    exact npY.comp (hZi.comp hJ2 (fun _ hx => i6w hx)) (fun _ hx => np2 hx)
  have kxa (q : aZ) (t : ℝ) (ht : t ∈ Ico (1 / 2 : ℝ) (3 / 4)) :
      F (q, c - h * t) ∈ G.source ∧
      G (F (q, c - h * t)) = N.cO (q, c - h * t) ∧
      G.symm (N.cO (q, c - h * t)) = F (q, c - h * t) := by
    have ht' : t ∈ Ico (1 / 4 : ℝ) (3 / 4) := ⟨by linarith [ht.1], ht.2⟩
    have hx : F (q, c - h * t) ∈ G.source := (i6u q t ht').1
    have heq : G (F (q, c - h * t)) = N.cO (q, c - h * t) := by
      change J2.symm (Z (J1 (F (q, c - h * t)))) = _
      rw [(i6u q t ht').2, np0 q t ⟨ht.1, ht.2.le⟩]
      exact adfA q t ⟨ht.1, ht.2.le⟩
    exact ⟨hx, heq, heq ▸ G.left_inv hx⟩
  have haH : a ∈ Ioo (-H) H := ⟨hv.1.trans hva, hab.trans hbH⟩
  have np3 : b ∈ Ioo (-H) H := ⟨haH.1.trans hab, hbH⟩
  have i6x : univ ×ˢ Ioo a b ⊆ Omega := fun _ hz =>
    ⟨mem_univ _, haH.1.trans hz.2.1, hz.2.2.trans hbH⟩
  have hLs : L ⊆ G.source := by
    rintro x ⟨z, hz, rfl⟩
    rw [hGs]
    exact Or.inl ⟨z, ⟨mem_univ _, hz.2.1, hz.2.2.trans hbH⟩, rfl⟩
  have np4 : EqOn G P.cover L := by
    rintro x ⟨⟨q, s⟩, hz, rfl⟩
    have ht : (c - s) / h ∈ Ico (1 / 2 : ℝ) (3 / 4) := by
      constructor
      · apply le_of_lt
        apply (lt_div_iff₀ hh).mpr
        dsimp only [b] at hz
        linarith [hz.2.2]
      · apply (div_lt_iff₀ hh).mpr
        dsimp only [a] at hz
        linarith [hz.2.1]
    have hcs : c - h * ((c - s) / h) = s := by field_simp; ring
    have heq := (kxa q ((c - s) / h) ht).2.1
    rw [hcs] at heq
    exact heq.trans (hFc (i6x hz)).symm
  have i6y : N.region a b ⊆ J2.source := by
    intro x hx
    have hmem : x ∈ V b ∩ J2.source := hinter.symm ▸ hx
    exact hmem.2
  have np5 : J2.symm ''
      {z : E3 | S2.radial (1 / 2) < ‖z‖ ∧ ‖z‖ < S2.radial (3 / 4)} =
        N.region a b := by
    apply Subset.antisymm
    · rintro y ⟨z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := i6t.symm ▸ hz
      rw [J2.left_inv (i6y hx)]
      exact hx
    · intro x hx
      exact ⟨J2 x, i6t ▸ mem_image_of_mem J2 hx, J2.left_inv (i6y hx)⟩
  have a15 : G '' L = N.region a b := by
    calc
      G '' L = J2.symm '' (Z '' (J1 '' L)) := by
        symm
        calc
          J2.symm '' (Z '' (J1 '' L)) = (J2.symm ∘ Z) '' (J1 '' L) :=
            image_image _ _ _
          _ = ((J2.symm ∘ Z) ∘ J1) '' L := image_image _ _ _
          _ = G '' L := rfl
      _ = N.region a b := by rw [npZ, ggr, np5]
  have adfB : G.symm '' N.region a b = L := by
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      obtain ⟨z, hz, rfl⟩ := a15.symm ▸ hx
      rw [G.left_inv (hLs hz)]
      exact hz
    · intro x hx
      exact ⟨G x, a15 ▸ mem_image_of_mem G hx, G.left_inv (hLs hx)⟩
  have i6z : G.source ∩ G ⁻¹' N.region a b = L := by
    apply Subset.antisymm
    · rintro x ⟨hxs, hx⟩
      obtain ⟨y, hy, heq⟩ := a15.symm ▸ hx
      exact (G.injOn (hLs hy) hxs heq) ▸ hy
    · intro x hx
      exact ⟨hLs hx, a15 ▸ mem_image_of_mem G hx⟩
  obtain ⟨_, _, _, hVb, _, _, _⟩ := C1.bNQ np3
  change V b = C1.vQ ∪ N.region (-H) b at hVb
  have hKsub : K a ⊆ V b := by
    intro x hx
    rw [hVb]
    by_cases hxN : x ∈ N.aB4.target
    · have hxI : (N.dD x).2 ∈ Ioo (-H) H :=
        (N.aa3 x hxN).2
      have hxa : (N.dD x).2 ≤ a := by
        by_contra hlt
        exact hx.2 ⟨hxN, lt_of_not_ge hlt, hxI.2⟩
      exact Or.inr ⟨hxN, hxI.1, hxa.trans_lt hab⟩
    · apply Or.inl
      rw [C1.al8]
      exact ⟨hx.1, hxN⟩
  have np6 : IsOpen U0 :=
    P.aHq.contMDiffOn.continuousOn.isOpen_inter_preimage
      (i5M C1.puncture) isOpen_interior
  have cox (x : vG) (hx : x ∈ U0) : -x ∈ U0 := by
    refine ⟨(dKR C1.puncture x).mpr hx.1, ?_⟩
    change P.cover (-x) ∈ V b
    rw [ata.d07 P hx.1]
    exact hx.2
  have i6A (x : vG) : -x ∈ U0 ↔ x ∈ U0 := by
    constructor
    · intro hx
      simpa only [neg_neg] using cox (-x) hx
    · exact cox x
  obtain ⟨_, _, _, _, _, _, avM, fIp⟩ := rP a haH
  have e0d : Disjoint G.source ((fun x : vG => -x) '' G.source) := by
    rw [hGs]
    exact avM.mono subset_closure (image_mono subset_closure)
  have oL : U0 ∪ G.source ∪ (fun x : vG => -x) '' G.source = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ G.source
    · exact Or.inl (Or.inr hx)
    by_cases hxn : x ∈ (fun y : vG => -y) '' G.source
    · exact Or.inr hxn
    have hout : x ∈ (B a ∪ (fun y : vG => -y) '' B a)ᶜ := by
      rw [← hGs]
      exact fun hmem => hmem.elim hx hxn
    have hpre : x ∈ aAL C1.puncture ∩ P.cover ⁻¹' K a :=
      fIp.symm ▸ hout
    exact Or.inl (Or.inl ⟨hpre.1, hKsub hpre.2⟩)
  have dKQ {z : e8} (hz : z ∈ Omega) :
      z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := hz.2
  have cMW : U0 ∩ G.source = L := by
    apply Subset.antisymm
    · rintro x ⟨hxU, hxG⟩
      have hxB : x ∈ B a := hGs ▸ hxG
      rcases hxB with hxB | hxB
      · obtain ⟨⟨q, s⟩, hz, rfl⟩ := hxB
        have hzO : (q, s) ∈ Omega := ⟨mem_univ _, haH.1.trans hz.2.1, hz.2.2⟩
        have hxN : N.cO (q, s) ∈ N.aB4.target :=
          N.acj ⟨mem_univ _, dKQ hzO⟩
        have hxV : P.cover (F (q, s)) ∈ V b := hxU.2
        have ggv : P.cover (F (q, s)) = N.cO (q, s) := hFc hzO
        rw [ggv, hVb] at hxV
        have hsb : s < b := by
          rcases hxV with aj8 | caF
          · rw [C1.al8] at aj8
            exact (aj8.2 hxN).elim
          · have hlt := caF.2.2
            rwa [N.aon (q, s) (dKQ hzO)] at hlt
        exact ⟨(q, s), ⟨mem_univ _, hz.2.1, hsb⟩, rfl⟩
      · have hx0 : x = p0 := mem_singleton_iff.mp hxB
        subst x
        exact (hxU.1 hp0).elim
    · rintro x ⟨z, hz, rfl⟩
      have hzO := i6x hz
      refine ⟨⟨hFD hzO, ?_⟩, hLs ⟨z, hz, rfl⟩⟩
      change P.cover (F z) ∈ V b
      have ggv : P.cover (F z) = N.cO z := hFc hzO
      rw [ggv, hVb]
      refine Or.inr ⟨N.acj ⟨mem_univ _, dKQ hzO⟩, ?_⟩
      rw [N.aon z (dKQ hzO)]
      exact ⟨hzO.2.1, hz.2.2⟩
  have adfC : U0 ∩ (fun x : vG => -x) '' G.source =
      (fun x : vG => -x) '' L := by
    apply Subset.antisymm
    · rintro x ⟨hxU, y, hy, rfl⟩
      exact ⟨y, cMW ▸ ⟨(i6A y).mp hxU, hy⟩, rfl⟩
    · rintro x ⟨y, hy, rfl⟩
      have hmem : y ∈ U0 ∩ G.source := cMW.symm ▸ hy
      exact ⟨(i6A y).mpr hmem.1, y, hmem.2, rfl⟩
  exact ⟨p0, F, hp0, hFD, hFc, cDt, awv, bt9, rP,
    v, hv, aHg, hh, hleft, hright, hva, hab, hbH,
    G, hGs, hGt, hG, hGi, hcover, hinter, np4, kxa,
    a15, adfB, i6z, np6, i6A, e0d,
    oL, cMW, adfC⟩
end PoincareMT.M25.abJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Metric
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ
variable {M : Type u} [Qb M] [Qg E3 M]
  [IsManifold (𝓡 3) ∞ M] [Qh M] [BorelSpace M]
  [T3Space M] {g : RiemannianMetric 3 M} {C1 C2 : bnP g}
  {P2 : PoincareMT.ata M C2.puncture C2.carrier}
theorem e6v.adeF
    (hS : ca5) (hD : cgn)
    (P1 : PoincareMT.ata
      M C1.puncture C1.carrier)
    (d : e6v C1 C2 P2) :
    let ell := C1.epsilon⁻¹
    let c := (d.v + ell) / 2
    let h := (ell - d.v) / 4
    let a := c - h * (3 / 4)
    let b := c - h * (1 / 2)
    let V := interior (C1.carrier \ C1.region b ell)
    ∃ (F : e8 → vG)
      (G : OpenPartialHomeomorph vG M),
      let L := F '' (univ ×ˢ Ioo a b)
      let U0 := aAL C1.puncture ∩ P1.cover ⁻¹' V
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ G G.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ G.symm G.target ∧
      V ∪ G.target = C1.carrier ∪ C2.carrier ∧
      V ∩ G.target = C1.region a b ∧
      EqOn G P1.cover L ∧
      G.source ∩ G ⁻¹' C1.region a b = L ∧
      IsOpen U0 ∧
      (∀ x : vG, -x ∈ U0 ↔ x ∈ U0) ∧
      Disjoint G.source ((fun x : vG => -x) '' G.source) ∧
      U0 ∪ G.source ∪ (fun x : vG => -x) '' G.source = univ ∧
      U0 ∩ G.source = L := by
  classical
  let H := C1.epsilon⁻¹
  let Omega : Set e8 := univ ×ˢ Ioo (-H) H
  let Y := C1.carrier ∪ C2.carrier
  let N := C1
  let K : ℝ → Set M := fun s => C1.carrier \ N.region s H
  let V : ℝ → Set M := fun s => interior (K s)
  let W : ℝ → Set M := fun s => Y \ K s
  let c := (d.v + H) / 2
  let h := (H - d.v) / 4
  let a := c - h * (3 / 4)
  let b := c - h * (1 / 2)
  have hv : d.v ∈ Ioo (-H) H := d.v_mem
  have hh : 0 < h := by dsimp [h]; linarith [hv.2]
  have hleft : d.v < c - h := by dsimp [c, h]; linarith [hv.2]
  have hright : c + h < H := by dsimp [c, h]; linarith [hv.2]
  have hva : d.v < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hbH : b < H := by dsimp [b]; linarith
  obtain ⟨J2, i6s, ggs, hJ2, npW, _, adeL, i6t⟩ := d.adeG
  obtain ⟨_, _, hcover, hinter, _⟩ := d.cuts a b hva hab hbH
  change V b ∪ W a = Y at hcover
  change V b ∩ W a = N.region a b at hinter
  change J2.source = W a at i6s
  obtain ⟨p0, F, hp0, hFD, hFc, _, awv, _, rP,
    dzs, S1, J1, _, _, _, npX, ggu, hJ1, npY, _, _, _,
    npZ, _, i6u, _⟩ :=
    rRR hS C1 P1 c h hh
      (hv.1.trans hleft) hright
  let B : ℝ → Set vG := fun s => F '' (univ ×ˢ Ioo s H) ∪ {p0}
  let L : Set vG := F '' (univ ×ˢ Ioo a b)
  let U0 : Set vG := aAL C1.puncture ∩ P1.cover ⁻¹' V b
  obtain ⟨Z, hZs, hZt, hZ, hZi, _, _, np0, _, ggr, _⟩ :=
    aY1.rRy hD S1 d.S dzs d.collar
  let J := J1.trans' Z (ggu.trans hZs.symm)
  let G := J.trans' J2.symm (hZt.trans ggs.symm)
  have hGs : G.source = B a := npX
  have hGt : G.target = W a := i6s
  have i6v {x : vG} (hx : x ∈ J1.source) : J1 x ∈ Z.source :=
    hZs.symm ▸ ggu ▸ J1.map_source hx
  have np1 {x : vG} (hx : x ∈ J1.source) : Z (J1 x) ∈ J2.target :=
    ggs.symm ▸ hZt ▸ Z.map_source (i6v hx)
  have i6w {x : M} (hx : x ∈ J2.source) : J2 x ∈ Z.target :=
    hZt.symm ▸ ggs ▸ J2.map_source hx
  have np2 {x : M} (hx : x ∈ J2.source) : Z.symm (J2 x) ∈ J1.target :=
    ggu.symm ▸ hZs ▸ Z.map_target (i6w hx)
  have hG : ContMDiffOn (𝓡 3) (𝓡 3) ∞ G G.source := by
    change ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun x => J2.symm (Z (J1 x))) J1.source
    exact npW.comp (hZ.comp hJ1 (fun _ hx => i6v hx)) (fun _ hx => np1 hx)
  have hGi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ G.symm G.target := by
    change ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun x => J1.symm (Z.symm (J2 x))) J2.source
    exact npY.comp (hZi.comp hJ2 (fun _ hx => i6w hx)) (fun _ hx => np2 hx)
  have kxa (q : aZ) (t : ℝ) (ht : t ∈ Ico (1 / 2 : ℝ) (3 / 4)) :
      F (q, c - h * t) ∈ G.source ∧
      G (F (q, c - h * t)) = N.cO (q, c - h * t) := by
    have ht' : t ∈ Ico (1 / 4 : ℝ) (3 / 4) := ⟨by linarith [ht.1], ht.2⟩
    refine ⟨(i6u q t ht').1, ?_⟩
    change J2.symm (Z (J1 (F (q, c - h * t)))) = _
    rw [(i6u q t ht').2, np0 q t ⟨ht.1, ht.2.le⟩]
    exact (adeL q t ⟨ht.1, ht.2.le⟩).1
  have haH : a ∈ Ioo (-H) H := ⟨hv.1.trans hva, hab.trans hbH⟩
  have np3 : b ∈ Ioo (-H) H := ⟨haH.1.trans hab, hbH⟩
  have i6x : univ ×ˢ Ioo a b ⊆ Omega := fun _ hz =>
    ⟨mem_univ _, haH.1.trans hz.2.1, hz.2.2.trans hbH⟩
  have hLs : L ⊆ G.source := by
    rintro x ⟨z, hz, rfl⟩
    rw [hGs]
    exact Or.inl ⟨z, ⟨mem_univ _, hz.2.1, hz.2.2.trans hbH⟩, rfl⟩
  have np4 : EqOn G P1.cover L := by
    rintro x ⟨⟨q, s⟩, hz, rfl⟩
    have ht : (c - s) / h ∈ Ico (1 / 2 : ℝ) (3 / 4) := by
      constructor
      · apply le_of_lt
        apply (lt_div_iff₀ hh).mpr
        dsimp only [b] at hz
        linarith [hz.2.2]
      · apply (div_lt_iff₀ hh).mpr
        dsimp only [a] at hz
        linarith [hz.2.1]
    have hcs : c - h * ((c - s) / h) = s := by field_simp; ring
    have heq := (kxa q ((c - s) / h) ht).2
    rw [hcs] at heq
    exact heq.trans (hFc (i6x hz)).symm
  have i6y : N.region a b ⊆ J2.source := by
    intro x hx
    have hmem : x ∈ V b ∩ W a := hinter.symm ▸ hx
    exact i6s.symm ▸ hmem.2
  have np5 : J2.symm ''
      {z : E3 | d.S.radial (1 / 2) < ‖z‖ ∧ ‖z‖ < d.S.radial (3 / 4)} =
        N.region a b := by
    apply Subset.antisymm
    · rintro y ⟨z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := i6t.symm ▸ hz
      rw [J2.left_inv (i6y hx)]
      exact hx
    · intro x hx
      exact ⟨J2 x, i6t ▸ mem_image_of_mem J2 hx, J2.left_inv (i6y hx)⟩
  have a15 : G '' L = N.region a b := by
    calc
      G '' L = J2.symm '' (Z '' (J1 '' L)) := by
        symm
        calc
          J2.symm '' (Z '' (J1 '' L)) = (J2.symm ∘ Z) '' (J1 '' L) :=
            image_image _ _ _
          _ = ((J2.symm ∘ Z) ∘ J1) '' L := image_image _ _ _
          _ = G '' L := rfl
      _ = N.region a b := by rw [npZ, ggr, np5]
  have i6z : G.source ∩ G ⁻¹' N.region a b = L := by
    apply Subset.antisymm
    · rintro x ⟨hxs, hx⟩
      obtain ⟨y, hy, heq⟩ := a15.symm ▸ hx
      exact (G.injOn (hLs hy) hxs heq) ▸ hy
    · intro x hx
      exact ⟨hLs hx, a15 ▸ mem_image_of_mem G hx⟩
  obtain ⟨_, _, _, hVb, _, _, _⟩ := C1.bNQ np3
  change V b = C1.vQ ∪ N.region (-H) b at hVb
  have hKsub : K a ⊆ V b := by
    intro x hx
    rw [hVb]
    by_cases hxN : x ∈ N.aB4.target
    · have hxI : (N.dD x).2 ∈ Ioo (-H) H :=
        (N.aa3 x hxN).2
      have hxa : (N.dD x).2 ≤ a := by
        by_contra hlt
        exact hx.2 ⟨hxN, lt_of_not_ge hlt, hxI.2⟩
      exact Or.inr ⟨hxN, hxI.1, hxa.trans_lt hab⟩
    · apply Or.inl
      rw [C1.al8]
      exact ⟨hx.1, hxN⟩
  have np6 : IsOpen U0 :=
    P1.aHq.contMDiffOn.continuousOn.isOpen_inter_preimage
      (i5M C1.puncture) isOpen_interior
  have cox (x : vG) (hx : x ∈ U0) : -x ∈ U0 := by
    refine ⟨(dKR C1.puncture x).mpr hx.1, ?_⟩
    change P1.cover (-x) ∈ V b
    rw [ata.d07 P1 hx.1]
    exact hx.2
  have i6A (x : vG) : -x ∈ U0 ↔ x ∈ U0 := by
    constructor
    · intro hx
      simpa only [neg_neg] using cox (-x) hx
    · exact cox x
  obtain ⟨_, _, _, _, _, _, avM, fIp⟩ := rP a haH
  have e0d : Disjoint G.source ((fun x : vG => -x) '' G.source) := by
    rw [hGs]
    exact avM.mono subset_closure (image_mono subset_closure)
  have oL : U0 ∪ G.source ∪ (fun x : vG => -x) '' G.source = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ G.source
    · exact Or.inl (Or.inr hx)
    by_cases hxn : x ∈ (fun y : vG => -y) '' G.source
    · exact Or.inr hxn
    have hout : x ∈ (B a ∪ (fun y : vG => -y) '' B a)ᶜ := by
      rw [← hGs]
      exact fun hmem => hmem.elim hx hxn
    have hpre : x ∈ aAL C1.puncture ∩ P1.cover ⁻¹' K a :=
      fIp.symm ▸ hout
    exact Or.inl (Or.inl ⟨hpre.1, hKsub hpre.2⟩)
  have dKQ {z : e8} (hz : z ∈ Omega) :
      z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := hz.2
  have cMW : U0 ∩ G.source = L := by
    apply Subset.antisymm
    · rintro x ⟨hxU, hxG⟩
      have hxB : x ∈ B a := hGs ▸ hxG
      rcases hxB with hxB | hxB
      · obtain ⟨⟨q, s⟩, hz, rfl⟩ := hxB
        have hzO : (q, s) ∈ Omega := ⟨mem_univ _, haH.1.trans hz.2.1, hz.2.2⟩
        have hxN : N.cO (q, s) ∈ N.aB4.target :=
          N.acj ⟨mem_univ _, dKQ hzO⟩
        have hxV : P1.cover (F (q, s)) ∈ V b := hxU.2
        have ggv : P1.cover (F (q, s)) = N.cO (q, s) := hFc hzO
        rw [ggv, hVb] at hxV
        have hsb : s < b := by
          rcases hxV with aj8 | caF
          · rw [C1.al8] at aj8
            exact (aj8.2 hxN).elim
          · have hlt := caF.2.2
            rwa [N.aon (q, s) (dKQ hzO)] at hlt
        exact ⟨(q, s), ⟨mem_univ _, hz.2.1, hsb⟩, rfl⟩
      · have hx0 : x = p0 := mem_singleton_iff.mp hxB
        subst x
        exact (hxU.1 hp0).elim
    · rintro x ⟨z, hz, rfl⟩
      have hzO := i6x hz
      refine ⟨⟨hFD hzO, ?_⟩, hLs ⟨z, hz, rfl⟩⟩
      change P1.cover (F z) ∈ V b
      have ggv : P1.cover (F z) = N.cO z := hFc hzO
      rw [ggv, hVb]
      refine Or.inr ⟨N.acj ⟨mem_univ _, dKQ hzO⟩, ?_⟩
      rw [N.aon z (dKQ hzO)]
      exact ⟨hzO.2.1, hz.2.2⟩
  refine ⟨F, G, hG, hGi, ?_, ?_, np4, i6z, np6,
    i6A, e0d, oL, cMW⟩
  · rw [hGt]
    exact hcover
  · rw [hGt]
    exact hinter
end PoincareMT.M25.abJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Metric
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ
theorem adfI
    (hS : ca5) (hD : cgn)
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C1 C2 : bnP g)
    (ggz : C1.aqJ = bkU.euclidean)
    (eFk : C2.aqJ = bkU.euclidean)
    (hcompact : IsCompact (C1.carrier ∪ C2.carrier)) :
    let U : TopologicalSpace.Opens M :=
      ⟨C1.carrier ∪ C2.carrier, C1.rO.union C2.rO⟩
    Nonempty (Diffeomorph (𝓡 3) (𝓡 3) U vG ∞) := by
  classical
  let L := C1.epsilon⁻¹
  let Y := C1.carrier ∪ C2.carrier
  let N := C1
  let Cut : ℝ → Set M := fun s => C1.carrier \ N.region s L
  let V : ℝ → Set M := fun s => interior (Cut s)
  obtain ⟨v, hv, _, z4⟩ :=
    rSb hS C1 C2 eFk hcompact
  let c := (v + L) / 2
  let h := (L - v) / 4
  let a := c - h * (3 / 4)
  let b := c - h * (1 / 2)
  rcases z4 with ⟨hh, hleft, hright, hva, hab, hbL, aYu, e, S, J,
    _, _, _, _, _, _, aad, _, _, hJs, hJt, hJ, hJi, _, _, hcover,
    adq, _, adfJ, _⟩
  change 0 < h at hh
  change v < c - h at hleft
  change c + h < L at hright
  change v < a at hva
  change a < b at hab
  change b < L at hbL
  change J.source = Y \ Cut a at hJs
  change V b ∪ J.source = Y at hcover
  change V b ∩ J.source = N.region a b at adq
  obtain ⟨dQ, A, r0, sigma, I, hr0, hss, hst, oO, _, nqr, lvL,
    _, _, hIs, hIt, hI, hIi, _, _, rSe, adfK⟩ :=
    adfL
      hS hD C1 ggz hv hva hab hbL
  have hsmem {s : ℝ} (hs : s ∈ Ioo v L) : s ∈ sigma.source := hss.symm ▸ hs
  have agR {s : ℝ} (hs : s ∈ Ioo v L) : 0 < sigma s := by
    have hr : r0 < sigma s := by
      simpa only [hst, mem_Ioi] using sigma.map_source (hsmem hs)
    exact hr0.trans hr
  have ha : a ∈ Ioo v L := ⟨hva, hab.trans hbL⟩
  have hb : b ∈ Ioo v L := ⟨hva.trans hab, hbL⟩
  have hsa : 0 < sigma a := agR ha
  have hsb : 0 < sigma b := agR hb
  have hsab : sigma a < sigma b := nqr (hsmem ha) (hsmem hb) hab
  let diL := 4 / sigma a
  have dfd : 0 < diL := div_pos (by norm_num) hsa
  have ad7 : 4 < sigma b * diL := by
    change 4 < sigma b * (4 / sigma a)
    rw [← mul_div_assoc, lt_div_iff₀ hsa]
    nlinarith
  obtain ⟨pole, bdt⟩ :=
    (NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin 4))).mpr
      (show (0 : ℝ) ≤ 1 by norm_num)
  obtain ⟨B, c0, c1, _, _, _, _, _, _, _, e6e, kwx, dDR,
    hc0, hc1, e0I, hci1, hcts, hctf⟩ :=
    adfN ⟨pole, bdt⟩ hsb dfd ad7
  let O := A.trans B
  let OD : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ :=
    O.toContinuousLinearEquiv.toDiffeomorph
  let R := S.radial (3 / 4)
  let m := S.radial (3 / 8)
  let mid := S.radial (1 / 2)
  obtain ⟨tau, k, hm, rSf, adfO, _, _, a0z, bdG, kB, cWp,
    _, adfP, _, bSO, _, hmatch, _, _, _, fzK, hcenter, i6h, _, _⟩ :=
    S.adfQ aad sigma hh hleft hright hr0
      (show (0 : ℝ) < 4 by norm_num) hss hst oO lvL
  have hmR : m < R := rSf.trans adfO
  have hR : 0 < R := hm.trans hmR
  have adfR : m ∈ tau.source := by
    rw [a0z]
    exact ⟨(neg_neg_of_pos hR).trans hm, hmR⟩
  have hnS : tau m < diL := (bdG ▸ tau.map_source adfR).2
  obtain ⟨P, hPs, hPt, hPf, _, hP, hPi, _, _, _, _, _, _, _⟩ :=
    tau.rQT (E := E3) (R := R) (S := diL)
      (m := m) (n := tau m) (k := k) hR dfd hm hmR fzK hnS
      a0z bdG kB cWp (adfP.mono Ioo_subset_Icc_self) bSO
      (fun r hr => hcenter r ⟨(neg_nonpos.mpr hm.le).trans hr.1, hr.2⟩)
      (fun r hr => i6h r ⟨(neg_nonpos.mpr fzK.le).trans hr.1, hr.2⟩)
  have hPM : ContMDiffOn (𝓡 3) (𝓡 3) ∞ P P.source := hP.contMDiffOn
  have hPiM : ContMDiffOn (𝓡 3) (𝓡 3) ∞ P.symm P.target := hPi.contMDiffOn
  obtain ⟨D⟩ := hD S.amf
  obtain ⟨d, hdnorm, kw7, _, _, _, adfT, _, _⟩ :=
    D.rRF hm rSf
  let Jd := J.transHomeomorph d.symm.toHomeomorph
  have hJdP : Jd.target = P.source := by
    change d ⁻¹' J.target = P.source
    rw [hJt, hPs]
    ext z
    simp only [mem_preimage, mem_ball_zero_iff, hdnorm, R]
  let Jp := Jd.trans' P hJdP
  let K := Jp.transHomeomorph OD.toHomeomorph
  have hKs : K.source = J.source := rfl
  have hKt : K.target = ball 0 diL := by
    change O.symm ⁻¹' P.target = ball 0 diL
    rw [hPt]
    ext z
    simp only [mem_preimage, mem_ball_zero_iff, O.symm.norm_map]
  have hKf : (K : M → E3) = (fun x => O (P (d.symm (J x)))) := rfl
  have hKi : (K.symm : E3 → M) = (fun z => J.symm (d (P.symm (O.symm z)))) := rfl
  have hdP {x : M} (hx : x ∈ J.source) : d.symm (J x) ∈ P.source := by
    rw [hPs, mem_ball_zero_iff, kw7]
    exact mem_ball_zero_iff.mp (hJt ▸ J.map_source hx)
  have hK : ContMDiffOn (𝓡 3) (𝓡 3) ∞ K K.source := by
    change ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun x => OD (P (d.symm (J x)))) J.source
    exact OD.contMDiff.comp_contMDiffOn
      (hPM.comp (d.symm.contMDiff.comp_contMDiffOn hJ) (fun _ hx => hdP hx))
  have hOP {z : E3} (hz : z ∈ K.target) : O.symm z ∈ P.target := by
    rw [hPt, mem_ball_zero_iff, O.symm.norm_map]
    exact mem_ball_zero_iff.mp (hKt ▸ hz)
  have hdJ {z : E3} (hz : z ∈ K.target) : d (P.symm (O.symm z)) ∈ J.target := by
    rw [hJt, mem_ball_zero_iff, hdnorm]
    exact mem_ball_zero_iff.mp (hPs ▸ P.map_target (hOP hz))
  have hKiM : ContMDiffOn (𝓡 3) (𝓡 3) ∞ K.symm K.target := by
    rw [hKi]
    exact hJi.comp (d.contMDiff.comp_contMDiffOn
      (hPiM.comp OD.symm.contMDiff.contMDiffOn (fun _ hz => hOP hz)))
      (fun _ hz => hdJ hz)
  have adfW (q : aZ) (t : ℝ) (ht : t ∈ Ico (1 / 2 : ℝ) (3 / 4)) :
      N.cO (q, c - h * t) ∈ K.source ∧
      K (N.cO (q, c - h * t)) =
        (4 / sigma (c - h * t)) • B (A q.val) := by
    have ht' : t ∈ Ico (1 / 4 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hpos : 0 < S.radial t := S.bqT t ht'
    have hmid : mid ≤ S.radial t :=
      S.bjd.monotoneOn (by norm_num) ht' ht.1
    obtain ⟨hx, hJx⟩ := adfJ q t ⟨by linarith [ht.1], ht.2⟩
    change J (N.cO (q, c - h * t)) = S.radial t • (S.amf q).val at hJx
    refine ⟨hKs.symm ▸ hx, ?_⟩
    simp only [hKf, hJx, adfT q (S.radial t) hmid, hPf]
    have hnorm : ‖S.radial t • q.val‖ = S.radial t := by
      rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp q.property,
        mul_one, abs_of_pos hpos]
    rw [hnorm, smul_smul, div_mul_cancel₀ _ hpos.ne', hmatch t ⟨ht.1, ht.2.le⟩]
    exact O.map_smul _ _
  have nqs : I.source ∪ K.source = Y := by
    rw [hIs, hKs]
    exact hcover
  have rSg : I.source ∩ K.source = N.region a b := by
    rw [hIs, hKs]
    exact adq
  have nqt : (I.symm.trans K).source =
      {z : E3 | sigma a < ‖z‖ ∧ ‖z‖ < sigma b} := by
    have heq : (I.symm.trans K).source = I '' (I.source ∩ K.source) := by
      ext z
      change (z ∈ I.target ∧ I.symm z ∈ K.source) ↔ z ∈ I '' (I.source ∩ K.source)
      constructor
      · rintro ⟨hz, hx⟩
        exact ⟨I.symm z, ⟨I.map_target hz, hx⟩, I.right_inv hz⟩
      · rintro ⟨x, ⟨hxI, hxK⟩, rfl⟩
        exact ⟨I.map_source hxI, by simpa only [I.left_inv hxI] using hxK⟩
    rw [heq, rSg]
    exact rSe
  have adfX (z : E3) (hz : z ∈ (I.symm.trans K).source) :
      K (I.symm z) = (4 / ‖z‖ ^ 2) • B z := by
    have lII : z ∈ I '' N.region a b := by
      rw [rSe]
      exact nqt ▸ hz
    obtain ⟨x, hx, hIx⟩ := lII
    let q := (N.dD x).1
    let s := (N.dD x).2
    have hs : s ∈ Ioo a b := hx.2
    have cIF : x = N.cO (q, s) := (N.an7 hx.1).symm
    have hxI : x ∈ I.source := (rSg.symm ▸ hx).1
    have hIz : I.symm z = x := by rw [← hIx, I.left_inv hxI]
    have dPW : z = sigma s • A q.val := by
      rw [← hIx, cIF]
      exact (adfK q s hs).2.1
    have rSh : 0 < sigma s := agR ⟨hva.trans hs.1, hs.2.trans hbL⟩
    have hnorm : ‖z‖ = sigma s := by
      rw [dPW, norm_smul, Real.norm_eq_abs, A.norm_map,
        mem_sphere_zero_iff_norm.mp q.property, mul_one, abs_of_pos rSh]
    let t := (c - s) / h
    have ht : t ∈ Ico (1 / 2 : ℝ) (3 / 4) := by
      constructor
      · apply le_of_lt
        apply (lt_div_iff₀ hh).2
        have c11 : s < c - h * (1 / 2) := hs.2
        linarith
      · apply (div_lt_iff₀ hh).2
        have j1d : c - h * (3 / 4) < s := hs.1
        linarith
    have ju : c - h * t = s := by dsimp only [t]; field_simp [hh.ne']; ring
    have hKx := (adfW q t ht).2
    rw [ju] at hKx
    rw [hIz, cIF, hKx, hnorm, dPW, B.map_smul, smul_smul]
    congr 1
    field_simp [rSh.ne']
  let U : TopologicalSpace.Opens M :=
    ⟨C1.carrier ∪ C2.carrier, C1.rO.union C2.rO⟩
  let hU : Nonempty U := ⟨⟨(dQ.symm 0).val, Or.inl (dQ.symm 0).property⟩⟩
  have ebj (e' : OpenPartialHomeomorph M E3)
      (hsub : e'.source ⊆ (U : Set M))
      (he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e' e'.source)
      (hei : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e'.symm e'.target) :
      let er := e'.subtypeRestr hU
      er.source = (Subtype.val : U → M) ⁻¹' e'.source ∧
      er.target = e'.target ∧
      (er : U → E3) = (fun x => e' x.val) ∧
      (∀ z ∈ er.target, (er.symm z).val = e'.symm z) ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ er er.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ er.symm er.target := by
    let er := e'.subtypeRestr hU
    have hrs : er.source = (Subtype.val : U → M) ⁻¹' e'.source :=
      e'.subtypeRestr_source hU
    have hrt : er.target = e'.target := by
      change (e'.subtypeRestr hU).target = e'.target
      rw [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_target,
        U.openPartialHomeomorphSubtypeCoe_target]
      exact inter_eq_left.mpr (fun z hz => hsub (e'.map_target hz))
    have hri (z : E3) (hz : z ∈ er.target) : (er.symm z).val = e'.symm z :=
      e'.subtypeRestr_symm_apply hU hz
    refine ⟨hrs, hrt, rfl, hri, ?_, ?_⟩
    · exact he.comp contMDiff_subtype_val.contMDiffOn (fun x hx => hrs ▸ hx)
    · have hcomp : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (Subtype.val ∘ er.symm) er.target :=
        (hei.mono (fun _ hz => hrt ▸ hz)).congr hri
      intro z hz
      exact (ContMDiffWithinAt.subtypeVal_comp_iff U er.symm er.target z).mp (hcomp z hz)
  let e0 := I.subtypeRestr hU
  let e1 := K.subtypeRestr hU
  obtain ⟨e6b, cXo, g55, e6c, he0, dAo⟩ := ebj I
    (fun x hx => by change x ∈ Y; rw [← nqs]; exact Or.inl hx) hI hIi
  obtain ⟨e6d, i5x, rPp, _, he1, nnO⟩ := ebj K
    (fun x hx => by change x ∈ Y; rw [← nqs]; exact Or.inr hx) hK hKiM
  have eS0 : e0.source ∪ e1.source = univ := by
    rw [e6b, e6d, ← preimage_union, nqs]
    exact eq_univ_of_forall (fun x => x.property)
  have aMX : (e0.symm.trans e1).source = (I.symm.trans K).source := by
    ext z
    change (z ∈ e0.target ∧ e0.symm z ∈ e1.source) ↔
      (z ∈ I.target ∧ I.symm z ∈ K.source)
    constructor
    · rintro ⟨hz, hx⟩
      refine ⟨cXo ▸ hz, ?_⟩
      have hx' : e0.symm z ∈ (Subtype.val : U → M) ⁻¹' K.source := e6d ▸ hx
      change (e0.symm z).val ∈ K.source at hx'
      rwa [e6c z hz] at hx'
    · rintro ⟨hz, hx⟩
      have hz' : z ∈ e0.target := cXo.symm ▸ hz
      refine ⟨hz', ?_⟩
      rw [e6d]
      change (e0.symm z).val ∈ K.source
      rw [e6c z hz']
      exact hx
  have aCV : 4 / diL = sigma a := by
    dsimp only [diL]
    field_simp [hsa.ne']
  have adx : OpenPartialHomeomorph.EqOnSource (e0.symm.trans e1) (c0.symm.trans c1) := by
    refine ⟨?_, ?_⟩
    · rw [aMX, nqt, hcts, aCV]
    · intro z hz
      have hzI : z ∈ e0.target := hz.1
      change K (e0.symm z).val = c1 (c0.symm z)
      rw [e6c z hzI]
      have hz' : z ∈ (I.symm.trans K).source := aMX ▸ hz
      rw [adfX z hz']
      apply (hctf z ?_).symm
      rw [hcts, aCV]
      exact nqt ▸ hz'
  obtain ⟨F, _, _, _, _⟩ :=
    OpenPartialHomeomorph.rPs e0 e1 c0 c1
      eS0 dDR (cXo.trans (hIt.trans e6e.symm))
      (i5x.trans (hKt.trans kwx.symm)) he0 he1 dAo nnO hc0 hc1 e0I hci1 adx
  exact ⟨F⟩
end PoincareMT.M25.abJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem aduS :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qg (Qe ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [Qh M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A B : d9 g),
        A.epsilon ≤ ε₀ → B.epsilon ≤ ε₀ →
        ∀ s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹,
        (∀ q : aZ, B.cO (q, s) ∈ A.carrier) →
        ∃ (r : ℝ) (D : Diffeomorph CylModel CylModel
            e8 e8 ∞),
          0 < r ∧ (∀ p : e8, (D p).2 = p.2) ∧
          ∀ t : ℝ, |t| < r →
            s + t ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ ∧
            (∀ q : aZ, B.cO (q, s + t) ∈ A.carrier) ∧
            ∀ q : aZ,
              (D (q, t)).1 = (A.dD (B.cO (q, s + t))).1 := by
  obtain ⟨ε₀, hε₀, bvP, aAx⟩ := rWU.{u}
  refine ⟨ε₀, hε₀, bvP, ?_⟩
  intro M _ _ _ _ _ _ _ g A B hA hB s hs hc
  obtain ⟨R, hR, ad6⟩ := A.lr7 B hs hc
  let r := R / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : 2 * r < R := by dsimp [r]; linarith
  let b : ContDiffBump (0 : ℝ) := ⟨r, 2 * r, hr, by linarith⟩
  let σ : ℝ → ℝ := fun t => s + t * b t
  have hσ : ContDiff ℝ ∞ σ := contDiff_const.add (contDiff_id.mul b.contDiff)
  have bCU (t : ℝ) (ht : |t| < r) : σ t = s + t := by
    have hb : b t = 1 := b.one_of_mem_closedBall
      (by simpa [Metric.mem_closedBall, Real.dist_eq] using ht.le)
    simp only [σ, hb, mul_one]
  have aWY (t : ℝ) : |t * b t| < R := by
    by_cases ht : |t| < 2 * r
    · have hle : |t * b t| ≤ |t| := by
        rw [abs_mul, abs_of_nonneg b.nonneg]
        nlinarith [b.le_one (x := t), abs_nonneg t]
      exact hle.trans_lt (ht.trans hrR)
    · have hb : b t = 0 := b.zero_of_le_dist
        (by simpa [Real.dist_eq] using le_of_not_gt ht)
      simpa only [hb, mul_zero, abs_zero] using hR
  have hbound (t : ℝ) : σ t ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ := by
    obtain ⟨q⟩ := (inferInstance : Nonempty aZ)
    exact (ad6 q (t * b t) (aWY t)).1
  have aor (t : ℝ) (q : aZ) : B.cO (q, σ t) ∈ A.carrier :=
    (ad6 q (t * b t) (aWY t)).2
  choose f hf using fun t => aAx A B hA hB (hbound t) (aor t)
  have bMa : ContMDiff CylModel (𝓡 2) ∞
      (fun p : e8 => f p.2 p.1) := by
    have heq : (fun p : e8 => f p.2 p.1) =
        fun p => (A.dD (B.cO (p.1, σ p.2))).1 :=
      funext fun p => hf p.2 p.1
    rw [heq]
    have jU : ContMDiff CylModel CylModel ∞
        (fun p : e8 => A.dD
          (B.cO (p.1, σ p.2))) := by
      intro p
      apply (A.afX.contMDiffAt
        (A.rO.mem_nhds (aor p.2 p.1))).comp p
      apply (B.acz.contMDiffAt
        (B.aJf.mem_nhds ⟨mem_univ _, hbound p.2⟩)).comp p
      exact (contMDiff_fst.prodMk (hσ.contMDiff.comp contMDiff_snd)).contMDiffAt
    exact contMDiff_fst.comp jU
  obtain ⟨D, hD⟩ := aOB.igO f bMa
  refine ⟨r, D, hr, ?_, ?_⟩
  · intro p
    rw [hD]
  · intro t ht
    refine ⟨bCU t ht ▸ hbound t, ?_, ?_⟩
    · intro q
      simpa only [bCU t ht] using aor t q
    · intro q
      rw [hD]
      simpa only [bCU t ht] using hf t q
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
theorem gDf :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qg (Qe ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [Qh M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A B : d9 g),
        A.epsilon ≤ ε₀ → B.epsilon ≤ ε₀ →
        ∀ {s : ℝ}, s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ →
        (∀ q : aZ, B.cO (q, s) ∈ A.carrier) →
        ∃ h : aZ → ℝ,
          ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h ∧
          (∀ q, h q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹) ∧
          range (fun q : aZ => B.cO (q, s)) =
            range (fun q : aZ => A.cO (q, h q)) ∧
          at2 A.carrier A.lK
            (range (fun q : aZ => B.cO (q, s))) := by
  obtain ⟨ε₀, hε₀, cQ, aAx⟩ := rWU.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g A B hA hB s hs hc
  obtain ⟨e, he⟩ := aAx A B hA hB hs hc
  let h : aZ → ℝ :=
    fun q => (A.dD (B.cO (e.symm q, s))).2
  have hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h := by
    have jU : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun q => A.dD (B.cO (e.symm q, s))) := by
      intro q
      exact (A.afX.contMDiffAt
        (A.rO.mem_nhds (hc (e.symm q)))).comp q
        ((B.dRR hs).comp e.symm.contMDiff q)
    exact contMDiff_snd.comp jU
  have hdom (q : aZ) : h q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ :=
    (A.aa3 _ (hc (e.symm q))).2
  have r7 (q : aZ) :
      A.cO (q, h q) = B.cO (e.symm q, s) := by
    have jU : (q, h q) = A.dD (B.cO (e.symm q, s)) := by
      refine Prod.ext ?_ (show h q = _ from rfl)
      rw [← he, e.apply_symm_apply]
    rw [jU, A.aif (hc (e.symm q))]
  have hrange : range (fun q : aZ => B.cO (q, s)) =
      range (fun q : aZ => A.cO (q, h q)) := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨e q, by simpa only [e.symm_apply_apply] using r7 (e q)⟩
    · rintro ⟨q, rfl⟩
      exact ⟨e.symm q, (r7 q).symm⟩
  refine ⟨h, hh, hdom, hrange, ?_⟩
  have hzero (q : aZ) : (0 : ℝ) ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr A.epsilon_pos), inv_pos.mpr A.epsilon_pos⟩
  have bvO := A.fhK (fun _ => 0) h contMDiff_const hh hzero hdom
  rwa [A.bkT, ← hrange] at bvO
end PoincareMT.d9
end
section
noncomputable section
open Set PoincareMT
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
private theorem zuz
    (c : Qa e8 E3)
    (hc : Qd CylModel (𝓡 3) ∞ c c.source)
    (hci : Qd (𝓡 3) CylModel ∞ c.symm c.target)
    {K : Set E3} (hK : ∀ y ∈ c.target, y ∈ K ↔ 0 ≤ (c.symm y).2)
    {x : E3} (hx : x ∈ c.target) :
    ∃ e : Qa E3 E3, x ∈ e.source ∧
      Qd (𝓡 3) (𝓡 3) ∞ e e.source ∧
      Qd (𝓡 3) (𝓡 3) ∞ e.symm e.target ∧
      e.IsImage K {y | 0 ≤ y 0} := by
  let p := (c.symm x).1
  let e := (c.symm.trans
    ((chartAt E2 p).prod (OpenPartialHomeomorph.refl ℝ))).trans
      (RiemannianMetric.alu 2).toHomeomorph.toOpenPartialHomeomorph
  refine ⟨e, ⟨⟨hx, mem_chart_source E2 p, mem_univ _⟩, mem_univ _⟩, ?_, ?_, ?_⟩
  · apply (RiemannianMetric.alu 2).contDiff.contMDiff.comp_contMDiffOn
    apply ContMDiffOn.prodMk_space
    · apply (contMDiffOn_chart (I := 𝓡 2) (x := p)).comp
      · exact contMDiff_fst.comp_contMDiffOn (hci.mono (fun y hy => hy.1.1))
      · intro y hy
        exact hy.1.2.1
    · exact contMDiff_snd.comp_contMDiffOn (hci.mono (fun y hy => hy.1.1))
  · apply hc.comp
    · apply ContMDiffOn.prodMk
      · apply (contMDiffOn_chart_symm (I := 𝓡 2) (x := p)).comp
        · exact (contDiff_fst.comp
            (RiemannianMetric.alu 2).symm.contDiff).contMDiff.contMDiffOn
        · intro y hy
          exact hy.2.1.1
      · exact (contDiff_snd.comp
          (RiemannianMetric.alu 2).symm.contDiff).contMDiff.contMDiffOn
    · intro y hy
      exact hy.2.2
  · intro y hy
    change 0 ≤ (c.symm y).2 ↔ y ∈ K
    exact (hK y hy.1.1).symm
theorem qnq
    {K : Set E3} (hK : Qc K) (l7 : closure (interior K) = K)
    (c : Qa e8 E3)
    (hc : Qd CylModel (𝓡 3) ∞ c c.source)
    (hci : Qd (𝓡 3) CylModel ∞ c.symm c.target)
    {δ : ℝ} (hδ : 0 < δ) (hsource : univ ×ˢ Ioo (-δ) δ ⊆ c.source)
    (cW : frontier K = range (fun q : aZ => c (q, 0)))
    (kH : ∀ y ∈ c.target, y ∈ K ↔ 0 ≤ (c.symm y).2) :
    ∃ b : Qa E3 E3,
      Metric.closedBall 0 1 ⊆ b.source ∧ K ⊆ b.target ∧
      Qd (𝓡 3) (𝓡 3) ∞ b b.source ∧
      Qd (𝓡 3) (𝓡 3) ∞ b.symm b.target ∧
      b '' Metric.closedBall 0 1 = K := by
  let : ConnectedSpace aZ := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (E := E3) (by rw [← Module.finrank_eq_rank]; norm_num)
      0 zero_le_one)
  have hzero (q : aZ) : (q, (0 : ℝ)) ∈ c.source :=
    hsource ⟨mem_univ _, neg_lt_zero.mpr hδ, hδ⟩
  have himage : c.symm.IsImage K (univ ×ˢ Ici (0 : ℝ)) := by
    intro y hy
    simpa only [mem_prod, mem_univ, true_and, mem_Ici] using (kH y hy).symm
  have hinterior (y : E3) (hy : y ∈ c.target) :
      y ∈ interior K ↔ 0 < (c.symm y).2 := by
    simpa only [interior_prod_eq, interior_univ, interior_Ici,
      mem_prod, mem_univ, true_and, mem_Ioi] using (himage.interior hy).symm
  have j48 : frontier (interior K) = frontier K := by
    rw [frontier, l7, interior_interior, hK.isClosed.frontier_eq]
  let U := c '' (univ ×ˢ Ioo (-δ) δ)
  have hU : IsOpen U := c.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo) hsource
  have hpos : interior K ∩ U = c '' (univ ×ˢ Ioo 0 δ) := by
    ext y
    constructor
    · rintro ⟨hy, z, hz, rfl⟩
      have ht := (hinterior _ (c.map_source (hsource hz))).mp hy
      rw [c.left_inv (hsource hz)] at ht
      exact ⟨z, ⟨mem_univ _, ht, hz.2.2⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ∈ univ ×ˢ Ioo (-δ) δ :=
        ⟨mem_univ _, (neg_lt_zero.mpr hδ).trans hz.2.1, hz.2.2⟩
      refine ⟨(hinterior _ (c.map_source (hsource hz'))).mpr ?_, z, hz', rfl⟩
      rw [c.left_inv (hsource hz')]
      exact hz.2.1
  have hconn : IsConnected (interior K) := by
    apply Poincare.Topology.eSw isOpen_interior hU
    · rw [hpos]
      apply ((isConnected_univ : IsConnected (univ : Set aZ)).prod
        (isConnected_Ioo hδ)).image _
      apply c.continuousOn.mono
      intro z hz
      exact hsource ⟨mem_univ _, (neg_lt_zero.mpr hδ).trans hz.2.1, hz.2.2⟩
    · rw [j48, cW]
      rintro _ ⟨q, rfl⟩
      exact ⟨(q, 0), ⟨mem_univ _, neg_lt_zero.mpr hδ, hδ⟩, rfl⟩
    · intro hall
      exact NormedSpace.unbounded_univ ℝ E3 (hall ▸ hK.isBounded.subset interior_subset)
  have abp : ∀ x : K, ∃ e : Qa E3 E3,
      x.val ∈ e.source ∧ Qd (𝓡 3) (𝓡 3) ∞ e e.source ∧
      Qd (𝓡 3) (𝓡 3) ∞ e.symm e.target ∧ e.IsImage K {y | 0 ≤ y 0} := by
    intro x
    by_cases hx : x.val ∈ interior K
    · obtain ⟨e, he, hes, hei, himg⟩ :=
        Poincare.Manifold.kFZ
          (E := E3) (n := 2) (by simp) (f := fun _ : E3 => (1 : ℝ))
          continuous_const 0 x.val (by norm_num)
      refine ⟨e.restrOpen (interior K) isOpen_interior, ⟨he, hx⟩,
        hes.mono inter_subset_left, hei.mono inter_subset_left, ?_⟩
      intro y hy
      exact iff_of_true ((himg hy.1).mpr (by norm_num)) (interior_subset hy.2)
    · have hxf : x.val ∈ frontier K := ⟨subset_closure x.property, hx⟩
      rw [cW] at hxf
      obtain ⟨q, hq⟩ := hxf
      exact zuz c hc hci kH (hq ▸ c.map_source (hzero q))
  choose amb bpR using abp
  obtain ⟨CS, _, _, _, cj2, hemb⟩ :=
    Poincare.Manifold.kFS
      (n := 2) (by simp) K amb bpR
  let := CS
  let := cj2
  obtain ⟨D⟩ := Poincare.Manifold.jdY
    hK (l7 ▸ hconn.closure) hemb
  have hsf := Poincare.qnr c hc hci hzero
  simpa only [l7] using D.jKr
    (fun q : aZ => c (q, 0)) hsf (j48.trans cW).symm
end Poincare.Manifold.kG
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
theorem aaCm
    {X E ι κ : Type*} [MetricSpace X] [Finite κ] [DecidableEq κ]
    [Qf E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {f : X → E} {R Q₀ : Set X}
    (O₀ S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (W₀ : ∀ i, (S i × unitInterval) ≃ₜ closure (O₀ i))
    (a7a : Q₀ = R \ ⋃ i, O₀ i) (hQ₀ : Qc Q₀) (aVX : j3 e Q₀)
    (hO₀ : ∀ i, IsOpen (O₀ i)) (aYm : ∀ i, closure (O₀ i) ⊆ interior R)
    (a2c : Pairwise fun i j => Disjoint (closure (O₀ i)) (closure (O₀ j)))
    (aEU : ∀ i z, (W₀ i z : X) ∈ O₀ i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (aKi : ∀ i z, (W₀ i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    (aQz : ∀ i, S i ⊆ closure (O₀ i))
    (B₀ : κ × Bool → Set X) (sB₀ : ∀ i, oG e (B₀ i))
    (a3r : Pairwise fun i j => Disjoint (B₀ i) (B₀ j))
    (a7b : ∀ i, B₀ i ⊆ closure (O₀ i.1))
    (aJg : frontier Q₀ = frontier R ∪ ⋃ i, B₀ i)
    (hno : ank e f Q₀)
    (hR : Qc R) (he : j3 e R) (hSR : ∀ i, S i ⊆ interior R)
    (K : SimplicialComplex ℝ E) (g : E → X)
    (hf : ∀ j, k7 (f ∘ (e j).symm) (e j).target)
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hreal : ∀ x ∈ R, f x ∈ K.space ∧ g (f x) = x)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (J : SimplicialComplex ℝ V3) (hJ : J.faces.Finite) (hJQ : J.space ⊆ Q.target)
    (bze : Convex ℝ J.space) (hJR : MapsTo Q.symm J.space (interior R))
    (H : V3 ≃ᴬ[ℝ] P3) (t : ℝ)
    (hpres : asa
      ((Q '' ((⋃ i, S i) ∩ Q.source) ∩ J.space) ∩ {x | (H x).2 = t}))
    (lU : ((Q '' ((⋃ i, S i) ∩ Q.source) ∩ J.space) ∩ {x | (H x).2 = t}) ⊆ interior J.space)
    (mD : ∀ w ∈ (Q '' ((⋃ i, S i) ∩ Q.source) ∩ J.space) ∩ {x | (H x).2 = t},
      ∀ V : Set V3, IsOpen V → w ∈ V → ∃ B : Qa V3 P3,
        w ∈ B.source ∧ B.source ⊆ V ∩ interior J.space ∧ B w = 0 ∧
        k7 B B.source ∧ k7 B.symm B.target ∧
        (∀ x ∈ B.source, Q.symm x ∈ ⋃ i, S i ↔ (B x).2 = 0) ∧
        ∀ x ∈ B.source, (H x).2 - t = (B x).1.1)
    (hne : ((Q '' ((⋃ i, S i) ∩ Q.source) ∩ J.space) ∩ {x | (H x).2 = t}).Nonempty) :
    ∃ (S' : κ → Set X) (_sS' : ∀ i, oG e (S' i)),
      Pairwise (fun i j => Disjoint (S' i) (S' j)) ∧ (∀ i, S' i ⊆ interior R) ∧
      (⋃ i, S' i) ⊆ (⋃ i, S i) ∪ Q.symm '' interior J.space ∧
      asa
        ((Q '' ((⋃ i, S' i) ∩ Q.source) ∩ J.space) ∩ {x | (H x).2 = t}) ∧
      ((Q '' ((⋃ i, S' i) ∩ Q.source) ∩ J.space) ∩ {x | (H x).2 = t}) ⊆
        ((Q '' ((⋃ i, S i) ∩ Q.source) ∩ J.space) ∩ {x | (H x).2 = t}) ∧
      Nat.card (ConnectedComponents ↥((Q '' ((⋃ i, S' i) ∩ Q.source) ∩ J.space) ∩ {x | (H x).2 = t})) <
        Nat.card (ConnectedComponents ↥((Q '' ((⋃ i, S i) ∩ Q.source) ∩ J.space) ∩ {x | (H x).2 = t})) ∧
      (∀ w ∈ (Q '' ((⋃ i, S' i) ∩ Q.source) ∩ J.space) ∩ {x | (H x).2 = t},
        ∀ V : Set V3, IsOpen V → w ∈ V → ∃ B : Qa V3 P3,
          w ∈ B.source ∧ B.source ⊆ V ∩ interior J.space ∧ B w = 0 ∧
          k7 B B.source ∧ k7 B.symm B.target ∧
          (∀ x ∈ B.source, Q.symm x ∈ ⋃ i, S' i ↔ (B x).2 = 0) ∧
          ∀ x ∈ B.source, (H x).2 - t = (B x).1.1) ∧
      ∃ (O' : κ → Set X) (W' : ∀ i, (S' i × unitInterval) ≃ₜ closure (O' i))
        (B' : κ × Bool → Set X) (_sB' : ∀ i, oG e (B' i)),
        (∀ i, IsOpen (O' i) ∧ closure (O' i) ⊆ interior R) ∧
        Pairwise (fun i j => Disjoint (closure (O' i)) (closure (O' j))) ∧
        (∀ i z, (W' i z : X) ∈ O' i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) ∧
        (∀ i z, (W' i z : X) ∈ S' i ↔ (z.2 : ℝ) = 1/2) ∧
        (∀ i, S' i ⊆ closure (O' i)) ∧
        Qc (R \ ⋃ i, O' i) ∧ j3 e (R \ ⋃ i, O' i) ∧
        ank e f (R \ ⋃ i, O' i) ∧
        Pairwise (fun i j => Disjoint (B' i) (B' j)) ∧
        (∀ i, B' i ⊆ closure (O' i.1)) ∧ frontier (R \ ⋃ i, O' i) = frontier R ∪ ⋃ i, B' i := by
  classical
  obtain ⟨i,n,L,rho,hLi,hL,hLS,awd,hρ,hρi,hρJ,hρS,qRP,e0A,e0B⟩ :=
    aaCo S sS hdis he.cover Q hQ
      J hJ hJQ bze H t hpres lU mD hne
  let region := rho '' (Disk ×ˢ Icc (-1 : ℝ) 1)
  have mIK : Qc region :=
    ((isCompact_closedBall (0 : V2) 1).prod isCompact_Icc).image_of_continuousOn hρ.continuousOn
  have mE3 : IsConnected region :=
    ((isConnected_closedBall (x := (0 : V2)) zero_le_one).prod
      (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1))).image rho hρ.continuousOn
  have mE2 : region ⊆ interior R := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨y,hy,heq⟩ := hρJ hz
    exact heq ▸ hJR (interior_subset hy)
  have nZ : (S i ∩ region).Nonempty := by
    let z : V2 := fun _ => 1
    have hz : z ∈ Rim := by simp [z]
    have ht0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    exact ⟨rho (z,0),(hρS _ ⟨sphere_subset_closedBall hz,ht0⟩).mpr hz,
      mem_image_of_mem rho ⟨sphere_subset_closedBall hz,ht0⟩⟩
  obtain ⟨aXC,B,sB,O,W,a,aoW,hQc,akn,cVd,hO,blM,hW,bkS,hSC,cW,
      avM,hBsub,hCc,bgj,aXy,dXI,dXF,lcw,Kopp,eBL,P,k,q,b,caps,U,WU,σ,
      aasN,aasO,aasP,dHX,c4A,iNa,b0D,hk,hkd,bqR,adJ,
      hσ,aBp,hU,c4z,hUsub,hUC,cv1,e0y,dge,e0z⟩ :=
    hno.qOk O₀ S W₀ a7a hQ₀ aVX
      hO₀ aYm a2c aEU aKi aQz B₀ sB₀ a3r a7b aJg sS hdis
      hR he hSR K g hf hg hgi hreal i mIK mE3 mE2 qRP nZ
      rho hρ hρi (fun z hz => mem_image_of_mem rho hz) hρS
  let new : Bool → Set X := fun c => (sS i).map '' k c ∪ P.adB c
  let F := Q.symm '' (Q.target ∩ {x | (H x).2 = t})
  have f6c (c : Bool) : ((sS i).map '' k c) ∩ P.wR = P.aw0 c :=
    (hk c).2.2.2.2.trans (hk c).2.2.2.1
  have cLz (c : Bool) : Disjoint (P.adB c) F := by
    simpa only [uY.adB,dHX] using e0A c
  have b4n : (P.map '' (Rim ×ˢ Icc (-(1/2 : ℝ)) (1/2))) ∩ F = Q.symm '' L.boundary ℝ := by
    simpa only [dHX] using e0B
  obtain ⟨cDl,abY,blA,_,aa9⟩ := P.mES
    (fun c => (sS i).map '' k c) hkd f6c bqR iNa cLz b4n
  have qRQ : P.wR ⊆ region := by
    rintro _ ⟨z,hz,rfl⟩
    rw [dHX]
    exact mem_image_of_mem rho ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have qRR (j : κ) (hji : j ≠ i) : Disjoint P.wR (S j) :=
    (qRP j hji).mono_left qRQ
  have mIL (c : Bool) : new c ⊆ S i ∪ P.wR := by
    rintro x (hx | hx)
    · left
      apply bqR.subset
      left
      cases c
      · exact Or.inr hx
      · exact Or.inl hx
    · right
      apply P.b7y
      rw [P.aZb]
      cases c
      · exact Or.inl hx
      · exact Or.inr hx
  have mET (c : Bool) (j : κ) (hji : j ≠ i) : Disjoint (new c) (S j) :=
    ((hdis hji.symm).union_left (qRR j hji)).mono_left (mIL c)
  have aaCY : (⋃ j, Function.update S i (new b) j) ⊆
      (⋃ j, S j) ∪ Q.symm '' interior J.space := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    by_cases hji : j = i
    · subst j
      rw [Function.update_self] at hj
      rcases mIL b hj with hs | hs
      · exact Or.inl (mem_iUnion.mpr ⟨i,hs⟩)
      · obtain ⟨z,hz,rfl⟩ := qRQ hs
        exact Or.inr (hρJ hz)
    · rw [Function.update_of_ne hji] at hj
      exact Or.inl (mem_iUnion.mpr ⟨j,hj⟩)
  let height : V3 →ᴬ[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap.comp H.toContinuousAffineMap
  have hLS' : L.boundary ℝ ⊆ (Q '' (S i ∩ Q.source) ∩ J.space) ∩ {x | height x = t} :=
    fun _ hx => ⟨⟨(hLS hx).1.1,interior_subset (hLS hx).1.2⟩,(hLS hx).2⟩
  obtain ⟨iho,hlt,hsubset⟩ := aaCh S sS hdis i Q hQ J hJ hJQ
    height t hpres L hLi hL hLS' awd new caps cDl mET blA b
  have aaC0 (c : Bool) : Disjoint (new c ∩ F) P.wR := by
    apply disjoint_left.mpr
    rintro x ⟨hx,hxF⟩ mIM
    rcases hx with hx | hx
    · exact disjoint_left.mp (cLz c)
        (P.cwi c ((f6c c).subset ⟨hx,mIM⟩)) hxF
    · exact disjoint_left.mp (cLz c) hx hxF
  obtain ⟨V,hV,dr5,hagree⟩ := qRk S i hdis new
    (fun c => (caps c).isCompact.isClosed) cDl P.wR F aa9.isClosed
    qRR abY mIL aaC0 b
  have bn2 := aaBJ Q hJQ height.toAffineMap t
    hV dr5 hagree mD
  obtain ⟨Oc,Hc,sS',W',B',sB',_,_,_,_,hO',mE6,hW',mE7,eAM,_,mE4,
      mE8,mE9,dgi,iNb,iNc,arA⟩ :=
    e0z.mFa O S W hR he
      (aoW ▸ akn) (fun k => (hO k).1) (fun k => (hO k).2.2.2) blM hW bkS hSC
      sS B sB avM hBsub (aoW ▸ cW) i a hCc aXy (caps b) WU σ hσ aBp b
      (cv1.trans hU.isClosed.frontier_subset) hUC e0y dge K g hf hg hgi hreal
  exact ⟨Function.update S i (new b),sS',mE4,fun j x hx => (hO' j).2 (eAM j hx),
    aaCY,iho,hsubset,hlt,bn2,Function.update O i Oc,W',B',sB',hO',mE6,hW',mE7,eAM,
    mE8,mE9,dgi,iNb,iNc,arA⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem aaId
    {X α : Type*} [MetricSpace X]
    {e : α → Qa X V3} {R T : Set X}
    (f : V2 → X)
    (ai4 : ∀ k : V2 → X,
      e5 e k D2 → IsEmbedding (fun x : D2 => k x) →
      MapsTo k D2 R → (∀ x : D2,k x ∈ frontier R ↔ (x : V2) ∈ Q2) →
      (¬∃ F : C(D2,frontier R),∀ x : Q2,
        (F ⟨x,sphere_subset_closedBall x.property⟩ : X) = k x) →
      (∀ y ∈ T ∩ frontier R,y ∈ k '' D2 →
        ∃ C : aes e T (k '' D2) y true,
          (∀ v ∈ C.coordinates.source,C.chart.symm v ∈ R ↔ 0 ≤ (C.coordinates v).1.2) ∧
          ∀ v ∈ C.coordinates.source,C.chart.symm v ∈ frontier R ↔ (C.coordinates v).1.2 = 0) →
      (∀ y ∈ T ∩ interior R,y ∈ k '' D2 →
        Nonempty (aes e T (k '' D2) y false)) →
      Nat.card (ConnectedComponents (D2 ∩ f ⁻¹' T : Set V2)) ≤
        Nat.card (ConnectedComponents (D2 ∩ k ⁻¹' T : Set V2)))
    (J : SimplicialComplex ℝ P2)
    (hJs : J.space = (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) '' D2)
    (k : P2 → X) (hk : e5 e k J.space)
    (hki : IsEmbedding (fun x : J.space => k x)) (hkR : MapsTo k J.space R)
    (aRx : ∀ x ∈ J.space,k x ∈ frontier R ↔ x ∈ frontier J.space)
    (f66 : ¬∃ F : C(J.space,frontier R),∀ x : J.space,
      (x : P2) ∈ frontier J.space → (F x : X) = k x)
    (fq : ∀ x ∈ J.space,k x ∈ T → k x ∈ frontier R →
      ∃ C : aes e (k '' J.space) T (k x) true,
        (∀ v ∈ C.coordinates.source,C.chart.symm v ∈ R ↔ 0 ≤ (C.coordinates v).1.2) ∧
        ∀ v ∈ C.coordinates.source,C.chart.symm v ∈ frontier R ↔ (C.coordinates v).1.2 = 0)
    (hinterior : ∀ x ∈ J.space,k x ∈ T → k x ∈ interior R →
      Nonempty (aes e (k '' J.space) T (k x) false)) :
    Nat.card (ConnectedComponents
      (J.space ∩ (f ∘ (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm) ⁻¹' T : Set P2)) ≤
      Nat.card (ConnectedComponents (J.space ∩ k ⁻¹' T : Set P2)) := by
  let a := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  change J.space = a '' D2 at hJs
  have yI (x : V2) (hx : x ∈ D2) : a x ∈ J.space := hJs.symm.subset ⟨x,hx,rfl⟩
  have wL (x : P2) (hx : x ∈ J.space) : a.symm x ∈ D2 := by
    obtain ⟨y,hy,rfl⟩ := hJs.subset hx
    simpa using hy
  have c0l : frontier J.space = a '' Q2 := by
    rw [hJs]
    change frontier (a.toHomeomorph '' D2) = a.toHomeomorph '' Q2
    rw [←a.toHomeomorph.image_frontier,frontier_closedBall _ (by norm_num : (1:ℝ) ≠ 0)]
  have gSu (x : P2) : x ∈ frontier J.space ↔ a.symm x ∈ Q2 := by
    rw [c0l]
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
    · intro hx
      exact ⟨a.symm x,hx,a.apply_symm_apply x⟩
  let k0 : V2 → X := k ∘ a
  have aMM : k0 '' D2 = k '' J.space := by rw [image_comp,←hJs]
  obtain ⟨J0,_,hJ0,iO2,_,_⟩ := (arl (ι := Fin 2)).aN8
  have hk0 : e5 e k0 D2 := by
    rw [←iO2]
    exact hk.afH J0 hJ0
      ((J0.wY a.toContinuousLinearMap.toContinuousAffineMap).afb hJ0)
      (fun x hx => yI x (iO2.subset hx))
  let H : D2 ≃ₜ J.space := (a.toHomeomorph.image D2).trans (Homeomorph.setCongr hJs.symm)
  have iO3 : IsEmbedding (fun x : D2 => k0 x) := hki.comp H.isEmbedding
  have mJ8 : MapsTo k0 D2 R := fun x hx => hkR (yI x hx)
  have mJ9 : ∀ x : D2,k0 x ∈ frontier R ↔ (x : V2) ∈ Q2 := by
    intro x
    exact (aRx (a x) (yI x x.property)).trans
      ((gSu (a x)).trans (by simp))
  have iO4 : ¬∃ F : C(D2,frontier R),∀ x : Q2,
      (F ⟨x,sphere_subset_closedBall x.property⟩ : X) = k0 x := by
    rintro ⟨F,hF⟩
    let G : C(J.space,frontier R) := F.comp ⟨H.symm,H.symm.continuous⟩
    refine f66 ⟨G,?_⟩
    intro x hx
    have hxQ := (gSu x).mp hx
    have hh := hF ⟨a.symm x,hxQ⟩
    change (F ⟨a.symm x,wL x x.property⟩ : X) = k x
    simpa only [k0,Function.comp_apply,a.apply_symm_apply] using hh
  have mKa : ∀ y ∈ T ∩ frontier R,y ∈ k0 '' D2 →
      ∃ C : aes e T (k0 '' D2) y true,
        (∀ v ∈ C.coordinates.source,C.chart.symm v ∈ R ↔ 0 ≤ (C.coordinates v).1.2) ∧
        ∀ v ∈ C.coordinates.source,C.chart.symm v ∈ frontier R ↔ (C.coordinates v).1.2 = 0 := by
    intro y hy hyk
    obtain ⟨x,hx,rfl⟩ := aMM.subset hyk
    obtain ⟨C,hCR,hCF⟩ := fq x hx hy.1 hy.2
    rw [aMM]
    exact C.ftG hCR hCF
  have mKb : ∀ y ∈ T ∩ interior R,y ∈ k0 '' D2 →
      Nonempty (aes e T (k0 '' D2) y false) := by
    intro y hy hyk
    obtain ⟨x,hx,rfl⟩ := aMM.subset hyk
    obtain ⟨C⟩ := hinterior x hx hy.1 hy.2
    simpa only [aMM] using (show Nonempty
      (aes e T (k '' J.space) (k x) false) from ⟨C.swap⟩)
  have hmin := ai4 k0 hk0 iO3 mJ8 mJ9 iO4 mKa mKb
  have ftT := keZ a.toHomeomorph D2 f T
  have f7g := keZ a.toHomeomorph D2 k0 T
  change Nat.card (ConnectedComponents ((a '' D2) ∩ (k0 ∘ a.symm) ⁻¹' T : Set P2)) = _ at f7g
  change Nat.card (ConnectedComponents ((a '' D2) ∩ (f ∘ a.symm) ⁻¹' T : Set P2)) = _ at ftT
  have fO3 : k0 ∘ a.symm = k := by
    funext x
    simp [k0]
  rw [fO3,←hJs] at f7g
  rw [←hJs] at ftT
  change Nat.card (ConnectedComponents (J.space ∩ (f ∘ a.symm) ⁻¹' T : Set P2)) ≤ _
  rw [ftT,f7g]
  exact hmin
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "Minus" => Set.prod (Set.prod (Icc (-1 : ℝ) 0) I) (Icc (0 : ℝ) 1)
local notation "Plus" => Set.prod (Set.prod (Icc (0 : ℝ) 1) I) (Icc (0 : ℝ) 1)
local notation "Base" => Set.prod (Set.prod ({0} : Set ℝ) I) (Icc (0 : ℝ) 1)
theorem oG.aaDC
    {X V ι : Type*} [Qb X] [T2Space X]
    [Qf V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ι → Qa X V3} {S W E F B Cap A Q T : Set X}
    (s : oG e S) (b : adW e Q T)
    (hW : j3 e W) (hWS : frontier W = S)
    (hQ : Q = B ∪ Cap) (hBE : B ⊆ E) (hQW : Q ⊆ W)
    (e1g : Cap ∩ E = A) (hBF : B ∩ F = A)
    {d q : Set V} (hd : c8 P2 d q)
    (p : V → X) (hp : e5 e p d) (hpi : InjOn p d)
    (kS : Q ∩ S = p '' d) (hdT : p '' d ⊆ T)
    (bYQ : (S \ p '' d).Nonempty) (bpp : (T \ p '' d).Nonempty)
    {u v : C3 → X}
    (hu : e5 e u Minus) (hui : InjOn u Minus)
    (hv : e5 e v Plus) (hvi : InjOn v Plus)
    (huE : MapsTo u Minus E) (hvE : ∀ z ∈ Plus,v z ∈ E ↔ z.1.1 = 0)
    (huv : EqOn u v Base)
    (c4J : ∀ z ∈ Minus,u z ∈ W ∧ (u z ∈ S ↔ z.2 = 0) ∧
      (u z ∈ F ↔ z.1.1 = 0) ∧ (u z ∈ B ↔ z.1.2 ≤ 0))
    (cVk : ∀ z ∈ Plus,v z ∈ W ∧ (v z ∈ S ↔ z.2 = 0) ∧
      (v z ∈ F ↔ z.1.1 = 0) ∧ (v z ∈ Cap ↔ z.1.2 ≤ 0))
    (H : Qa X V3) (hxH : u 0 ∈ H.source) (hHx : H (u 0) = 0)
    (hHe : ∀ i,(e i).symm.trans H ∈ jz V3)
    (hHS : ∀ y ∈ H.source,y ∈ S ↔ H y 1 = 0)
    (hHF : ∀ y ∈ H.source,y ∈ F ↔ H y 0 = 0) :
    ∃ G : Qa X V3,
      u 0 ∈ G.source ∧ G (u 0) = 0 ∧
      (∀ i,(e i).symm.trans G ∈ jz V3) ∧
      (∀ y ∈ G.source,y ∈ (S \ (p '' d \ p '' q)) ∪ (T \ (p '' d \ p '' q)) ↔ G y 1 = 0) ∧
      ∀ y ∈ G.source,y ∈ F ↔ G y 0 = 0 := by
  have hAB : A ⊆ B := hBF.symm.subset.trans inter_subset_left
  have hAC : A ⊆ Cap := e1g.symm.subset.trans inter_subset_left
  have huQ (z : C3) (hz : z ∈ Minus) : u z ∈ Q ↔ z.1.2 ≤ 0 := by
    rw [hQ]
    constructor
    · rintro (h | h)
      · exact (c4J z hz).2.2.2.mp h
      · exact (c4J z hz).2.2.2.mp (hAB (e1g.subset ⟨h,huE hz⟩))
    · exact fun h => Or.inl ((c4J z hz).2.2.2.mpr h)
  have hvQ (z : C3) (hz : z ∈ Plus) : v z ∈ Q ↔ z.1.2 ≤ 0 := by
    rw [hQ]
    constructor
    · rintro (h | h)
      · have hz0 := (hvE z hz).mp (hBE h)
        have hzF := (cVk z hz).2.2.1.mpr hz0
        exact (cVk z hz).2.2.2.mp (hAC (hBF.subset ⟨h,hzF⟩))
      · exact (cVk z hz).2.2.2.mp h
    · exact fun h => Or.inr ((cVk z hz).2.2.2.mpr h)
  obtain ⟨f,hf,hfi,_,_,hf0,kel⟩ :=
    aaDD hW.compatible hu hui hv hvi
      (image_subset_iff.mpr huE) hvE huv
      (fun z hz => ⟨(c4J z hz).1,(c4J z hz).2.1,(c4J z hz).2.2.1,huQ z hz⟩)
      (fun z hz => ⟨(cVk z hz).1,(cVk z hz).2.1,(cVk z hz).2.2.1,hvQ z hz⟩)
  have h0 : (0 : C3) ∈ Minus := by
    change (((0 : ℝ) ∈ Icc (-1) 0) ∧ ((0 : ℝ) ∈ I)) ∧ ((0 : ℝ) ∈ Icc 0 1)
    norm_num
  have hxS : u 0 ∈ S := (c4J 0 h0).2.1.mpr rfl
  obtain ⟨B0,L,hxB,hBx,_,hBe,hBW,hBS,hBF0⟩ :=
    aaDF hW hWS hxS H hxH hHx hHe hHS hHF
  obtain ⟨H0,hxH0,hH0x,hH0e,hH0S,hH0Q,kem⟩ :=
    aaDL B0 hBe L hxB hBx hQW hBW hBS hBF0
      f hf hfi hf0 (fun z hz => (kel z hz).1) (fun z hz => (kel z hz).2)
  obtain ⟨G,_,hxG,hGx,hGe,hGS,hGF⟩ := s.aaDM b
    hW.compatible hd p hp hpi kS hdT bYQ bpp H0 hH0e L hxH0 hH0x hH0S hH0Q kem
  exact ⟨G,hxG,hGx,hGe,hGS,hGF⟩
local notation "SideMinus" => Set.prod (Set.prod I I) (Icc (-1 : ℝ) 0)
local notation "SidePlus" => Set.prod (Set.prod I I) (Icc (0 : ℝ) 1)
local notation "SideBase" => Set.prod (Set.prod I I) ({0} : Set ℝ)
theorem adW.aaDN
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S E F B Cap A Q T Patch Rim : Set X}
    (b : adW e Q T)
    (he : ∀ i j,(e i).symm.trans (e j) ∈ jz V3)
    (hQ : Q = B ∪ Cap) (hBE : B ⊆ E)
    (e1g : Cap ∩ E = A) (hBF : B ∩ F = A)
    (hS : IsClosed S) (mIU : Patch ⊆ S)
    {u v : C3 → X}
    (hu : e5 e u SideMinus) (hui : InjOn u SideMinus)
    (hv : e5 e v SidePlus) (hvi : InjOn v SidePlus)
    (huE : MapsTo u SideMinus E) (hvE : ∀ z ∈ SidePlus,v z ∈ E ↔ z.2 = 0)
    (huv : EqOn u v SideBase) (hxS : u 0 ∉ S)
    (c4J : ∀ z ∈ SideMinus,(u z ∈ F ↔ z.2 = 0) ∧ (u z ∈ B ↔ z.1.1 ≤ 0))
    (cVk : ∀ z ∈ SidePlus,(v z ∈ F ↔ z.2 = 0) ∧ (v z ∈ Cap ↔ z.1.1 ≤ 0)) :
    ∃ G : Qa X V3,
      u 0 ∈ G.source ∧ G (u 0) = 0 ∧ G.source ⊆ Sᶜ ∧
      (∀ i,(e i).symm.trans G ∈ jz V3) ∧
      (∀ y ∈ G.source,y ∈ (S \ (Patch \ Rim)) ∪ (T \ (Patch \ Rim)) ↔ G y 1 = 0) ∧
      ∀ y ∈ G.source,y ∈ F ↔ G y 0 = 0 := by
  have hAB : A ⊆ B := hBF.symm.subset.trans inter_subset_left
  have hAC : A ⊆ Cap := e1g.symm.subset.trans inter_subset_left
  have huQ (z : C3) (hz : z ∈ SideMinus) : u z ∈ Q ↔ z.1.1 ≤ 0 := by
    rw [hQ]
    constructor
    · rintro (h | h)
      · exact (c4J z hz).2.mp h
      · exact (c4J z hz).2.mp (hAB (e1g.subset ⟨h,huE hz⟩))
    · exact fun h => Or.inl ((c4J z hz).2.mpr h)
  have hvQ (z : C3) (hz : z ∈ SidePlus) : v z ∈ Q ↔ z.1.1 ≤ 0 := by
    rw [hQ]
    constructor
    · rintro (h | h)
      · have hz0 := (hvE z hz).mp (hBE h)
        have hzF := (cVk z hz).1.mpr hz0
        exact (cVk z hz).2.mp (hAC (hBF.subset ⟨h,hzF⟩))
      · exact (cVk z hz).2.mp h
    · exact fun h => Or.inr ((cVk z hz).2.mpr h)
  exact b.aaDO hS mIU he hu hui hv hvi
    (image_subset_iff.mpr huE) hvE huv
    (ContinuousLinearEquiv.ofFinrankEq (by simp)) hxS
    (fun z hz => ⟨huQ z hz,(c4J z hz).1⟩)
    (fun z hz => ⟨hvQ z hz,(cVk z hz).1⟩)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
open PoincareMT.aY.dO.Annuli.ccZ
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "CY" => sphere (0 : Fin 2 → ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
local notation "I" => Icc (0 : ℝ) 1
theorem aiV.aaDm
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (p : P2 → lY ι κ L)
    (hp : e5 e p Ann) (hpi : InjOn p Ann)
    (cW : p '' Ann ⊆ frontier D)
    (kL : frontier D ∩ interior (p7 ι κ L) ⊆ p '' Ann)
    (hint : p '' {z | -1 < depth 8 z ∧ depth 8 z < 1} ⊆
      interior (p7 ι κ L))
    (rP : ∀ z : Ann, p z ∈ frontier (p7 ι κ L) ↔
      depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1)
    {n : ℕ} (P : Polygon P2 (n+3)) (hP : P.vH)
    (hPi : Function.Injective P)
    (ahb : ∀ x ∈ P.boundary ℝ, -1 < depth 8 x ∧ depth 8 x < 1)
        (beB : dO.aeD 8 1 ⊆ P.inside)
    {S : Set (lY ι κ L)} (s : oG e S)
    {A U C : Set P2} {f : P2 → lY ι κ L}
    {u0 u1 c d : P2} (hA : c8 P2 A (U ∪ C))
    (hU : c8 ℝ U {u0,u1}) (hC : c8 ℝ C {u0,u1})
    (hUC : U ∩ C = {u0,u1}) (hu : u0 ≠ u1)
    (hf : e5 e f A) (hfi : InjOn f A)
    (hS : f '' A ∩ S = f '' C)
    (hF : f '' A ∩ frontier (closure (p7 ι κ L \ D)) = f '' U)
    (hPS : p '' P.boundary ℝ ⊆ S)
    (hc : c ∈ P.boundary ℝ) (hd : d ∈ P.boundary ℝ) (hcd : c ≠ d)
    (h0 : f u0 = p c) (h1 : f u1 = p d)
    (hinter : f '' U ∩ p '' P.boundary ℝ = {f u0,f u1})
    (hSR : S ⊆ interior (p7 ι κ L))
    (m : ℕ) (ns : Fin m → ℕ) (Ps : ∀ i, Polygon P2 (ns i+3)) (k : Fin m)
    (hPk : (Ps k).boundary ℝ = P.boundary ℝ)
    (axW : p '' (⋃ i, (Ps i).boundary ℝ) = S ∩ frontier D)
    (hPs : ∀ i, Function.Injective (Ps i) ∧ (Ps i).vH)
    (hdisjoint : Pairwise (fun i j => Disjoint ((Ps i).boundary ℝ) ((Ps j).boundary ℝ)))
    (hstrict : ∀ i x, x ∈ (Ps i).boundary ℝ →
      -1 < depth 8 x ∧ depth 8 x < 1)
    (aZe : ∀ i, dO.aeD 8 1 ⊆ (Ps i).inside)
    (hAE : f '' A ⊆ closure (p7 ι κ L \ D)) :
    let E := closure (p7 ι κ L \ D)
    ∃ V W : Set P2, c8 ℝ V {c,d} ∧ c8 ℝ W {c,d} ∧
      V ∪ W = P.boundary ℝ ∧ V ∩ W = {c,d} ∧
      ∃ Z : Set P2, (Z = V ∨ Z = W) ∧
      ∃ j : (Fin 2 → ℝ) → lY ι κ L,
        e5 e j (closedBall 0 1) ∧ InjOn j (closedBall 0 1) ∧
        j '' closedBall 0 1 ⊆ frontier E ∧
        j '' sphere 0 1 = f '' U ∪ p '' Z ∧
        j '' closedBall 0 1 ∩ S = p '' Z ∧
        f '' A ∩ j '' closedBall 0 1 = f '' U ∧
        ∃ g : P2 → lY ι κ L,
          e5 e g whole ∧ InjOn g whole ∧
          g '' whole = f '' A ∪ j '' closedBall 0 1 ∧
          g '' frontier whole = f '' C ∪ p '' Z ∧
          g '' whole ⊆ E ∧ g '' whole ∩ S = g '' frontier whole ∧
          g '' whole ∩ frontier E = j '' closedBall 0 1 := by
  intro E
  obtain ⟨V,W,hV,hW,hVW,e1d,Z,ftD,j,hj,hji,hjF,hjr,hjS,hAj⟩ :=
    b.aaC6 he hdim hi p hp hpi
      cW kL hint rP P hP hPi ahb beB s hA hU hC hUC hu hf hfi
      hS hF hPS hc hd hcd h0 h1 hinter hSR m ns Ps k hPk axW hPs hdisjoint
      hstrict aZe
  have hZ : c8 ℝ Z {c,d} := ftD.elim
    (fun h => h.symm ▸ hV) (fun h => h.symm ▸ hW)
  have hZP : Z ⊆ P.boundary ℝ := by
    rcases ftD with rfl | rfl
    · exact subset_union_left.trans hVW.subset
    · exact subset_union_right.trans hVW.subset
  have gR4 : Z ⊆ Ann := fun z hz => arO.mpr
    ⟨(ahb z (hZP hz)).1.le,(ahb z (hZP hz)).2.le⟩
  have hpZ : e5 e p Z := by
    obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := hZ
    exact hKs ▸ hp.restrict_finite K hK (hKs.subset.trans gR4)
  have hUZ : f '' U ∩ p '' Z = {f u0,f u1} := by
    apply Subset.antisymm
    · exact (inter_subset_inter_right _ (image_mono hZP)).trans hinter.subset
    · intro x hx
      rcases mem_insert_iff.mp hx with rfl | hx
      · exact ⟨mem_image_of_mem f (hU.1 (by simp)),⟨c,hZ.1 (by simp),h0.symm⟩⟩
      · rw [mem_singleton_iff] at hx
        subst x
        exact ⟨mem_image_of_mem f (hU.1 (by simp)),⟨d,hZ.1 (by simp),h1.symm⟩⟩
  obtain ⟨g,hg,hgi,ax9,dtx,hgE,hgS,hgF⟩ :=
    aaF5 he.compatible isClosed_closure hA hU hC hUC hu
      hZ hf hfi hpZ (hpi.mono gR4) hj hji h0 h1 hjr hUZ hAj hS hjS hAE hjF hF
  exact ⟨V,W,hV,hW,hVW,e1d,Z,ftD,j,hj,hji,hjF,hjr,hjS,hAj,
    g,hg,hgi,ax9,dtx,hgE,hgS,hgF⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
theorem aasH
    {E X ι κ : Type*} [Qf E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [MetricSpace X] [Finite κ]
    {e : ι → Qa X V3} {R Q₀ Z : Set X} {f : X → E}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (K N : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hNK : N ≤ K)
    (g : E → X) (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hKR : g '' K.space ⊆ R) (hR : Qc R) (aZc : j3 e R)
    (hSR : ∀ i, S i ⊆ interior R) (f6f : frontier R ⊆ Z)
    (hZ : IsClosed Z) (hmark : ∀ x ∈ K.space, g x ∈ Z ↔ x ∈ N.space)
    (hf : ∀ a, k7 (f ∘ (e a).symm) (e a).target)
    (hreal : ∀ x ∈ R, f x ∈ K.space ∧ g (f x) = x)
    (O₀ : κ → Set X) (W₀ : ∀ i, (S i × unitInterval) ≃ₜ closure (O₀ i))
    (a7a : Q₀ = R \ ⋃ i, O₀ i) (hQ₀ : Qc Q₀) (aVX : j3 e Q₀)
    (hO₀ : ∀ i, IsOpen (O₀ i)) (aYm : ∀ i, closure (O₀ i) ⊆ interior R)
    (a2c : Pairwise fun i j => Disjoint (closure (O₀ i)) (closure (O₀ j)))
    (aEU : ∀ i z, (W₀ i z : X) ∈ O₀ i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (aKi : ∀ i z, (W₀ i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    (aQz : ∀ i, S i ⊆ closure (O₀ i))
    (B₀ : κ × Bool → Set X) (sB₀ : ∀ i, oG e (B₀ i))
    (a3r : Pairwise fun i j => Disjoint (B₀ i) (B₀ j))
    (a7b : ∀ i, B₀ i ⊆ closure (O₀ i.1))
    (aJg : frontier Q₀ = frontier R ∪ ⋃ i, B₀ i)
    (hno : ank e f Q₀)
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (Q : Qa X V3) (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    (G : SimplicialComplex ℝ V3) (hG : G.faces.Finite)
    (hGT : G.space ⊆ convexHull ℝ (A '' (s : Set E)) ∩ Q.target)
    (aar : Q.symm '' G.space = (⋃ i, S i) ∩ (g '' convexHull ℝ (s : Set E)))
    (hSZ : Disjoint (⋃ i, S i) Z) (hdim : ∀ a ∈ G.faces, a.card ≤ 2)
    (hfinite : (G.space ∩ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E)))).Finite)
    (hinterior : ∀ v : G.vertices,
      (v : V3) ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 2)
    (ayC : ∀ v : G.vertices,
      (v : V3) ∉ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 1)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (bbo : ∀ w ∈ G.space ∩ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))),
      ∀ V : Set V3, IsOpen V → w ∈ V →
        ∃ B : Qa V3 P3,
          w ∈ B.source ∧ B.source ⊆ V ∧ B w = 0 ∧
          k7 B B.source ∧ k7 B.symm B.target ∧
          (∀ x ∈ B.source, Q.symm x ∈ ⋃ i, S i ↔ (B x).2 = 0) ∧
          ∀ x ∈ B.source, x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (B x).1.1 = 0)
    (k9 : ∀ i a, a ∈ K.faces → a.card = 2 → apP e (S i) K g a)
    (agL : ∃ C : G.lJ.pZ.ConnectedComponent,
      C.toSimpleGraph.akK (fun v => (v.val : V3)) ∩
        intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E))) = ∅) :
    ∃ (S' : κ → Set X) (H : SimplicialComplex ℝ V3)
      (sS' : ∀ i, oG e (S' i)),
      (Pairwise fun i j => Disjoint (S' i) (S' j)) ∧
      Disjoint (⋃ i, S' i) Z ∧ (∀ i, S' i ⊆ interior R) ∧
      (∀ i a, a ∈ K.faces → a.card = 2 → apP e (S' i) K g a) ∧
      (∀ a ∈ K.faces, a.card ≤ 3 → a ≠ s →
        (⋃ i, S' i) ∩ (g '' convexHull ℝ (a : Set E)) ⊆
          (⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))) ∧
      H ≤ G ∧ H.faces.Finite ∧ H.faces.ncard < G.faces.ncard ∧
      H.space ⊆ convexHull ℝ (A '' (s : Set E)) ∩ Q.target ∧
      (∀ a ∈ H.faces, a.card ≤ 2) ∧
      Q.symm '' H.space = (⋃ i, S' i) ∩ (g '' convexHull ℝ (s : Set E)) ∧
      (∀ v : H.vertices, (v : V3) ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (H.lJ.pZ.neighborSet v).ncard = 2) ∧
      (∀ v : H.vertices, (v : V3) ∉ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (H.lJ.pZ.neighborSet v).ncard = 1) ∧
      (H.space ∩ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E)))).Finite ∧
      (∀ w ∈ H.space ∩ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))),
        ∀ V : Set V3, IsOpen V → w ∈ V →
          ∃ B : Qa V3 P3,
            w ∈ B.source ∧ B.source ⊆ V ∧ B w = 0 ∧
            k7 B B.source ∧ k7 B.symm B.target ∧
            (∀ x ∈ B.source, Q.symm x ∈ ⋃ i, S' i ↔ (B x).2 = 0) ∧
            ∀ x ∈ B.source, x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (B x).1.1 = 0) ∧
      (∀ a ∈ K.faces, a.card = 3 → a ≠ s →
        ∀ (Q' : Qa X V3) (A' : E →ᴬ[ℝ] V3),
          (b7G Q' (⋃ j, S j) g a A' →
            b7G Q' (⋃ j, S' j) g a A') ∧
          (a4S Q' (⋃ j, S j) g a A' →
            a4S Q' (⋃ j, S' j) g a A')) ∧
      ∃ (O' : κ → Set X) (W' : ∀ i, (S' i × unitInterval) ≃ₜ closure (O' i))
        (B' : κ × Bool → Set X) (_sB' : ∀ i, oG e (B' i)),
        (∀ i, IsOpen (O' i) ∧ closure (O' i) ⊆ interior R) ∧
        (Pairwise fun i j => Disjoint (closure (O' i)) (closure (O' j))) ∧
        (∀ i z, (W' i z : X) ∈ O' i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) ∧
        (∀ i z, (W' i z : X) ∈ S' i ↔ (z.2 : ℝ) = 1/2) ∧
        (∀ i, S' i ⊆ closure (O' i)) ∧
        Qc (R \ ⋃ i, O' i) ∧ j3 e (R \ ⋃ i, O' i) ∧
        ank e f (R \ ⋃ i, O' i) ∧
        (Pairwise fun i j => Disjoint (B' i) (B' j)) ∧
        (∀ i, B' i ⊆ closure (O' i.1)) ∧
        frontier (R \ ⋃ i, O' i) = frontier R ∪ ⋃ i, B' i := by
  classical
  let Zp := Z ∪ (interior R)ᶜ
  have hZp : IsClosed Zp := hZ.union isOpen_interior.isClosed_compl
  have aasI : ∀ x ∈ K.space, g x ∈ Zp ↔ x ∈ N.space := by
    intro x hx
    constructor
    · rintro (hZx | hRx)
      · exact (hmark x hx).mp hZx
      · exact (hmark x hx).mp (f6f ⟨subset_closure (hKR ⟨x,hx,rfl⟩),hRx⟩)
    · exact fun hn => Or.inl ((hmark x hx).mpr hn)
  have hSZp : Disjoint (⋃ i, S i) Zp := by
    apply disjoint_union_right.mpr
    refine ⟨hSZ,disjoint_left.mpr ?_⟩
    intro x hx hout
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact hout (hSR i hi)
  obtain ⟨C,n,L,i,V,afxK,hLi,hL,hLC,fdv,hV,hVQ,hrV,hVZ,aasK,qOu,
      _,_,_,_,_,_,_,_,oldk,oldq,afxN,rE,region,afxO,afxP,afxQ,
      ⟨ball⟩,mE1,afxR,afxS,_,Dc,rc,_,_,afxT,afxU,
      p,hp,anH,ao2,f5H,b4n,ρ,hρ,hρi,gRe,hρS,e0A,e0B,_⟩ :=
    aasL S sS hdis K N hK hNK g
      hg.continuousOn hgi hZp aasI hs hs3 Q A hmap hA G hG hGT aar hSZp
      hdim hfinite hinterior ayC he hcover hQ bbo agL
  have mE2 : region ⊆ interior R := by
    intro x hx
    by_contra hout
    exact disjoint_left.mp hVZ (mE1 hx) (Or.inr hout)
  have mE3 : IsConnected region := by
    rw [←ball.image_closedBall]
    exact (isConnected_closedBall (x := (0 : V3)) zero_le_one).image ball.map ball.afd.continuousOn
  have nZ : (S i ∩ region).Nonempty := by
    let z : V2 := fun _ => 1
    have hz : z ∈ sphere (0 : V2) 1 := by simp [z]
    have hzD := sphere_subset_closedBall hz
    have ht : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    exact ⟨ρ (z,0),(hρS _ ⟨hzD,ht⟩).mpr hz,gRe ⟨hzD,ht⟩⟩
  obtain ⟨aXC,B,sB,O,W,a,aoW,hQc,akn,cVd,hO,blM,hW,bkS,hSC,cW,
      avM,hBsub,hCc,bgj,aXy,dXI,dXF,lcw,Kopp,eBL,P,k,q,b,caps,U,WU,σ,
      aasN,aasO,aasP,dHX,c4A,iNa,b0D,hk,hkd,bqR,adJ,
      hσ,aBp,hU,c4z,hUsub,hUC,cv1,e0y,dge,e0z⟩ :=
    hno.qOk O₀ S W₀ a7a hQ₀ aVX
      hO₀ aYm a2c aEU aKi aQz B₀ sB₀ a3r a7b aJg sS hdis
      hR aZc hSR K g hf hg hgi hreal i ball.isCompact mE3 mE2
      (fun j hj => (qOu j hj).mono_left mE1) nZ ρ hρ hρi gRe hρS
  let new := fun b => (sS i).map '' k b ∪ P.adB b
  have kS (a : Bool) : ((sS i).map '' k a) ∩ P.wR = P.aw0 a :=
    (hk a).2.2.2.2.trans (hk a).2.2.2.1
  have hpV : MapsTo P.map (closedBall (0 : V2) 1 ×ˢ Icc (-1 : ℝ) 1) V := by
    rw [dHX]
    exact fun z hz => mE1 (gRe hz)
  have f6g (a : Bool) : Disjoint (P.adB a) (g '' convexHull ℝ (s : Set E)) := by
    simpa only [uY.adB,dHX] using e0A a
  have aasQ : (P.map '' (sphere (0 : V2) 1 ×ˢ Icc (-(1/2 : ℝ)) (1/2))) ∩
      (g '' convexHull ℝ (s : Set E)) =
      Q.symm '' C.toSimpleGraph.akK (fun v => (v.val : V3)) := by
    simpa only [dHX,hLC] using e0B
  obtain ⟨H,hHG,_,mE4,mE5,bQO,abY,abZ,n8,hH,hHT,bsr,aasR,
      hint',l3Y,cyb,hlt,bn2,kcU⟩ :=
    P.aasg S sS i hdis K g hs3 Q A G C hG hGT aar
      hdim hfinite hinterior ayC hSZ (hVZ.mono_right subset_union_left) aasK qOu
      hpV iNa (fun a => (sS i).map '' k a) hkd kS bqR caps f6g aasQ
      k9 bbo b
  obtain ⟨Oc,Hc,sS',W',B',sB',_,_,_,_,hO',mE6,hW',mE7,eAM,_,_,
      mE8,mE9,dgi,iNb,iNc,arA⟩ :=
    e0z.mFa O S W hR aZc
      (aoW ▸ akn) (fun k => (hO k).1) (fun k => (hO k).2.2.2) blM hW bkS hSC
      sS B sB avM hBsub (aoW ▸ cW) i a hCc aXy (caps b) WU σ hσ aBp b
      (cv1.trans hU.isClosed.frontier_subset) hUC e0y dge K g hf hg hgi hreal
  let S' := Function.update S i (new b)
  have c82 (k : κ) : S' k ⊆ interior R := by
    intro x hx
    exact (hO' k).2 (eAM k hx)
  exact ⟨S',H,sS',mE4,mE5,c82,bQO,abZ,
    hHG.trans (G.f6h C),hH,hlt,hHT,bsr,aasR,hint',l3Y,cyb,bn2,kcU,
    Function.update O i Oc,W',B',sB',hO',mE6,hW',mE7,eAM,mE8,mE9,dgi,
    iNb,iNc,arA⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry aoI
namespace PoincareMT.aY
universe u
local notation "P2" => (ℝ × ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (-(1/2 : ℝ)) (1/2)
private theorem aaRG
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [T2Space X] [Finite κ] [DecidableEq κ]
    {e : ι → OpenPartialHomeomorph X V3}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X) {R : Set X}
    (Q : K.acf 3 → OpenPartialHomeomorph X V3)
    (A : K.acf 3 → E →ᴬ[ℝ] V3)
    (S : κ → Set X) (i : κ) (new : Bool → Set X)
    (b7H : ∀ j, oG e (aS0 S i new j))
    (kL : Pairwise fun j k => Disjoint (aS0 S i new j)
      (aS0 S i new k))
    (oD : ∀ j, aS0 S i new j ⊆ g '' K.space)
    (lU : ∀ j, aS0 S i new j ⊆ interior R)
    (kO : Disjoint (⋃ j, aS0 S i new j) (g '' K.vertices))
    (hfinite : ∀ a ∈ K.faces, a.card = 2 →
      ((⋃ j, aS0 S i new j) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (k9 : ∀ j a, a ∈ K.faces → a.card = 2 →
      apP e (aS0 S i new j) K g a)
    (arx : ∀ s, a4S (Q s)
      (⋃ j, aS0 S i new j) g s.1 (A s))
    (aRe : ∀ selected : Set ({j : κ // j ≠ i} ⊕ Bool),
      cEq K hK g (⋃ j ∈ selected, aS0 S i new j) <
        cEq K hK g (⋃ j, S j)) (b : Bool) :
    let S' := bui S i new b
    Nonempty (∀ j, oG e (S' j)) ∧
      (∀ j, S' j ⊆ g '' K.space) ∧ (∀ j, S' j ⊆ interior R) ∧
      Pairwise (fun j k => Disjoint (S' j) (S' k)) ∧
      Disjoint (⋃ j, S' j) (g '' K.vertices) ∧
      (∀ a ∈ K.faces, a.card = 2 →
        ((⋃ j, S' j) ∩ (g '' convexHull ℝ (a : Set E))).Finite) ∧
      (∀ j a, a ∈ K.faces → a.card = 2 → apP e (S' j) K g a) ∧
      (∀ s, a4S (Q s) (⋃ j, S' j) g s.1 (A s)) ∧
      Nat.card (Set.range S') = Nat.card κ ∧
      cEq K hK g (⋃ j, S' j) <
        cEq K hK g (⋃ j, S j) := by
  classical
  obtain ⟨hs,hd,bqC,hsub,hcard⟩ :=
    qOq S i new b b7H kL kO
  refine ⟨hs,?_,?_,hd,bqC,?_,?_,?_,hcard,?_⟩
  · intro j
    rw [dXH]
    exact oD _
  · intro j
    rw [dXH]
    exact lU _
  · intro a ha ha2
    exact (hfinite a ha ha2).subset (inter_subset_inter_left _ hsub)
  · intro j a ha ha2
    rw [dXH]
    exact k9 _ a ha ha2
  · intro s
    exact (arx s).kcT S i new b b7H kL
  · have heq :
        (⋃ j ∈ Set.range (dIp i b), aS0 S i new j) =
          ⋃ j, bui S i new b j := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        obtain ⟨⟨k,rfl⟩,hxk⟩ := mem_iUnion.mp hj
        exact mem_iUnion.mpr ⟨k,(dXH S i new b k).symm.subset hxk⟩
      · intro hx
        obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨dIp i b j,
          mem_iUnion.mpr ⟨⟨j,rfl⟩,(dXH S i new b j).subset hj⟩⟩
    rw [←heq]
    exact aRe _
theorem ank.aaRD
    {E : Type u} {X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [MetricSpace X]
    [Finite κ] [DecidableEq κ]
    {e : ι → OpenPartialHomeomorph X V3} {f : X → E}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (Q : K.acf 3 → OpenPartialHomeomorph X V3)
    (hQ : ∀ s j, (e j).symm.trans (Q s) ∈ jz V3)
    (A : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (hA : ∀ s, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set E)))
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hS : ∀ i, S i ⊆ g '' K.space)
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (kO : Disjoint (⋃ i, S i) (g '' K.vertices))
    (u6 : ∀ i a, a ∈ K.faces → a.card = 2 → apP e (S i) K g a)
    (alO : ∀ a ∈ K.faces, a.card = 2 →
      ((⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (arx : ∀ s,
      a4S (Q s) (⋃ i, S i) g s.1 (A s))
    {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    {R Q₀ : Set X} (hR : IsCompact R) (aZc : j3 e R)
    (hSR : ∀ i, S i ⊆ interior R) (hTR : g '' convexHull ℝ (t : Set E) ⊆ R)
    (hf : ∀ j, k7 (f ∘ (e j).symm) (e j).target)
    (hreal : ∀ x ∈ R, f x ∈ K.space ∧ g (f x) = x)
    (O₀ : κ → Set X) (W₀ : ∀ i, (S i × unitInterval) ≃ₜ closure (O₀ i))
    (a7a : Q₀ = R \ ⋃ i, O₀ i) (hQ₀ : IsCompact Q₀) (aVX : j3 e Q₀)
    (hO₀ : ∀ i, IsOpen (O₀ i)) (aYm : ∀ i, closure (O₀ i) ⊆ interior R)
    (a2c : Pairwise fun i j => Disjoint (closure (O₀ i)) (closure (O₀ j)))
    (aEU : ∀ i z, (W₀ i z : X) ∈ O₀ i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (aKi : ∀ i z, (W₀ i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    (aQz : ∀ i, S i ⊆ closure (O₀ i))
    (B₀ : κ × Bool → Set X) (sB₀ : ∀ j, oG e (B₀ j))
    (a3r : Pairwise fun j k => Disjoint (B₀ j) (B₀ k))
    (a7b : ∀ j, B₀ j ⊆ closure (O₀ j.1))
    (aJg : frontier Q₀ = frontier R ∪ ⋃ j, B₀ j)
    (hno : ank e f Q₀)
    (mo : b3m (⋃ i, S i) (g '' convexHull ℝ (t : Set E))
      (g '' intrinsicFrontier ℝ (convexHull ℝ (t : Set E))) ≠ 0) :
    ∃ (i : κ) (replacement : Bool → Set X) (b : Bool),
      let S' := bui S i replacement b
      Nonempty (∀ j, oG e (S' j)) ∧
      (∀ j, S' j ⊆ g '' K.space) ∧ (∀ j, S' j ⊆ interior R) ∧
      Pairwise (fun j k => Disjoint (S' j) (S' k)) ∧
      Disjoint (⋃ j, S' j) (g '' K.vertices) ∧
      (∀ a ∈ K.faces, a.card = 2 →
        ((⋃ j, S' j) ∩ (g '' convexHull ℝ (a : Set E))).Finite) ∧
      (∀ j a, a ∈ K.faces → a.card = 2 → apP e (S' j) K g a) ∧
      (∀ s, a4S (Q s) (⋃ j, S' j) g s.1 (A s)) ∧
      Nat.card (Set.range S') = Nat.card κ ∧
      cEq K hK g (⋃ j, S' j) <
        cEq K hK g (⋃ j, S j) ∧
    ∃ (O : κ → Set X) (W : ∀ j, (S j × unitInterval) ≃ₜ closure (O j))
      (B : κ × Bool → Set X) (sB : ∀ j, oG e (B j)) (a : X),
      let restored := R \ ⋃ k : {k : κ // k ≠ i}, O k.val
      let C := connectedComponentIn restored a
      IsCompact (R \ ⋃ j, O j) ∧ j3 e (R \ ⋃ j, O j) ∧
      ank e f (R \ ⋃ j, O j) ∧
      (∀ j, IsOpen (O j) ∧ IsCompact (closure (O j)) ∧
        IsConnected (closure (O j)) ∧ closure (O j) ⊆ interior R) ∧
      Pairwise (fun j k => Disjoint (closure (O j)) (closure (O k))) ∧
      (∀ j z, (W j z : X) ∈ O j ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) ∧
      (∀ j z, (W j z : X) ∈ S j ↔ (z.2 : ℝ) = 1/2) ∧
      (∀ j, S j ⊆ closure (O j)) ∧
      frontier (R \ ⋃ j, O j) = frontier R ∪ ⋃ j, B j ∧
      Pairwise (fun j k => Disjoint (B j) (B k)) ∧
      (∀ j, B j ⊆ closure (O j.1)) ∧
      IsCompact C ∧ IsConnected C ∧ j3 e C ∧ S i ⊆ interior C ∧
      closure (O i) ⊆ interior C ∧
    ∃ (U : Set X) (WU : U ≃ₜ (frontier (aqr 1) ×ˢ Icc (0 : ℝ) 1 : Set (P3 × ℝ)))
      (σ : P3 × ℝ → X),
      e5 e σ (frontier (aqr 1) ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ z : (frontier (aqr 1) ×ˢ Icc (0 : ℝ) 1 : Set (P3 × ℝ)),
        σ z = (WU.symm z : X)) ∧
      IsCompact U ∧ j3 e U ∧ U ⊆ interior C ∧
      replacement b ⊆ frontier U ∧
      (∀ x : U, (x : X) ∈ replacement b ↔
        (WU x : P3 × ℝ).2 = if b then (1 : ℝ) else 0) ∧
      ank e f (C \ interior U) ∧
      ank e f (restored \ interior U) := by
  classical
  let he := aZc.compatible
  let T := convexHull ℝ (t : Set E)
  let F := intrinsicFrontier ℝ T
  have hTK : T ⊆ K.space := K.convexHull_subset_space ht
  obtain ⟨ball⟩ := bUI
    (dgI t (K.indep ht) ht4)
    (ContinuousLinearEquiv.refl ℝ V3) hg hTK hgi
  have hFT : g '' F ⊆ g '' T := image_mono
    (intrinsicFrontier_subset (t.finite_toSet.isCompact_convexHull ℝ).isClosed)
  have ayo : Disjoint (g '' F) (interior (g '' T)) := by
    rw [←ball.frontier_eq]
    exact disjoint_left.mpr (fun _ hx hy => hx.2 hy)
  obtain ⟨γ,hγ,C₀,hC₀,afyU,afyV,ao3,hcap⟩ :=
    aaRm he aZc.cover K hK g hg hgi Q hQ A hmap hA
      S sS hS hdis kO u6 alO arx ht ht4
  obtain ⟨c,hc,hcne⟩ := ao3 mo
  obtain ⟨n,polygon,d,i,hPi,hPe,hd,hdT,hdF,hdS,hri,ayR,aJy⟩ := hcap c hc hcne
  obtain ⟨H,ann,hH,hHi,hfix,hpres,hp,hpi,coU,bqY,f7K,ha,hai,haS,haT,
      dfr,o9,hinner,hrA,hqA,kS,mL4,bV1,
      v,q,braw,raw,hv,oL,hinter,lW,afyX,kfZ,afyY,afyZ,cQQ,kf0,
      hD,hDF,egc,aBz,fsR,afy0,xO,qWS,afy1,
      aKZ,afy2⟩ := aJy univ isOpen_univ (subset_univ _)
  obtain ⟨ρ,hρ,rim,old,cMa,point,apy,cwK,bG3,afy3,cVC,hcount⟩ := aKZ
  let : Finite ρ := hρ
  obtain ⟨d',r',hd',qWW,hdi,hri',afy4,afy5,afy6⟩ :=
    aaRH he K hK hg hgi hTK hd hp hpi
      (coU.trans interior_subset) bqY
  have fsZ : g '' r' ⊆ S i := by
    rw [hri']
    rintro _ ⟨z,hz,rfl⟩
    exact (hpres i (g z)).mpr (hri ⟨z,hz,rfl⟩)
  let V := interior (g '' T) ∩ (⋃ k : {k : κ // k ≠ i}, S k.val)ᶜ
  have hV : IsOpen V := isOpen_interior.inter
    (isClosed_iUnion_of_finite (fun k : {k : κ // k ≠ i} => (sS k.val).isCompact.isClosed)).isOpen_compl
  have qWX : g '' d' ⊆ V := by
    intro x hx
    refine ⟨coU (hdi.subset hx),?_⟩
    intro ho
    obtain ⟨k,hkx⟩ := mem_iUnion.mp ho
    have hr : x ∈ g '' r' := by
      rw [hri']
      exact bqY.subset ⟨hdi.subset hx,mem_iUnion.mpr ⟨k.val,hkx⟩⟩
    exact disjoint_left.mp (hdis k.property) hkx (fsZ hr)
  obtain ⟨J₀,_,hJ₀,dgJ,_,_⟩ := hd'.aN8
  have gr5 : e5 e g d' := dgJ ▸
    hg.restrict_finite J₀ hJ₀ (dgJ.subset.trans (qWW.trans hTK))
  have hg'd : InjOn g d' := hgi.mono (qWW.trans hTK)
  obtain ⟨aXC,B,sB,O,W,a,aoW,hQc,akn,cVd,hO,blM,hW,bkS,hSC,cW,f6b,
      hBsub,hCc,bgj,aXy,dXI,dXF,
      L,eBL,j,P,k,r,b,caps,U,WU,σ,hLc,ccQ,hLO,hjd,hjq,hP,hmark,hopen,hk,hkdis,bqR,
      adJ,hσ,aBp,hU,c4z,hUsub,hUi,cv1,e0y,dge,e0z⟩ :=
    hno.aawr O₀ S W₀ a7a hQ₀ aVX hO₀ aYm a2c
      aEU aKi aQz B₀ sB₀ a3r a7b aJg sS hdis hR aZc hSR
      K g hf hg hgi hreal i hd' g gr5 hg'd
      (fun x hx => interior_mono hTR (qWX hx).1)
      (by rw [hdi,hri']; exact bqY) fsZ hV qWX
  have bLk : MapsTo P.map (Disk ×ˢ I) (interior (g '' T)) :=
    fun _ hz => (hP hz).1.1.1
  have bWL : MapsTo P.map (Disk ×ˢ I) (⋃ k : {k : κ // k ≠ i}, S k.val)ᶜ :=
    fun _ hz => (hP hz).1.1.2
  have cQ : Disk ×ˢ J ⊆ Disk ×ˢ I := by
    rintro z ⟨hz,ht⟩
    exact ⟨hz,by constructor <;> linarith [ht.1,ht.2]⟩
  have sW : P.map '' (Rim ×ˢ J) ⊆ S i := by
    rintro _ ⟨z,hz,rfl⟩
    exact (hmark z (cQ ⟨sphere_subset_closedBall hz.1,hz.2⟩)).mpr hz.1
  have hcenter : P.map '' (Rim ×ˢ {(0 : ℝ)}) = (sS i).map '' q := by
    rw [lW,←hri',←hjq]
    apply Subset.antisymm
    · rintro _ ⟨⟨z,u⟩,⟨hz,hu⟩,rfl⟩
      rw [show u = 0 from hu,P.central z (sphere_subset_closedBall hz)]
      exact mem_image_of_mem j hz
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨(z,0),⟨hz,rfl⟩,P.central z (sphere_subset_closedBall hz)⟩
  have hmarks a : c8 P2 (k a) (r a) ∧ k a ⊆ sphere (0 : V3) 1 ∧
      (sS i).map '' r a = P.aw0 a ∧
      ((sS i).map '' k a) ∩ P.wR = (sS i).map '' r a :=
    ⟨(hk a).1,(hk a).2.1,(hk a).2.2.2.1,(hk a).2.2.2.2⟩
  obtain ⟨side,kH,aeF⟩ := P.aaRJ
    (sS i) he K hK hg hgi hTK bLk (hS i) v hv oL hinter sW hcenter
    hopen k r hmarks bqR
  have hret a : (sS i).map '' k a ⊆ S i := by
    rintro _ ⟨z,hz,rfl⟩
    rw [(sS i).map_eq ⟨z,(hk a).2.1 hz⟩]
    exact ((sS i).parametrization ⟨z,(hk a).2.1 hz⟩).property
  have iMn a : ((sS i).map '' k a) ∩ P.wR = P.aw0 a :=
    (hmarks a).2.2.2.trans (hmarks a).2.2.1
  let replacement := fun a => ((sS i).map '' k a) ∪ P.adB a
  have mL9 : P.wR ⊆ interior (g '' T) := by
    rintro _ ⟨z,hz,rfl⟩
    exact bLk (cQ hz)
  have qWY : IsClosed P.wR :=
    (P.brI (by norm_num : (1/2 : ℝ) ≤ 1)).isClosed
  have kf4 (s) (hs : s ∈ K.faces) (hscard : s.card ≤ 3) :
      Disjoint P.wR (g '' convexHull ℝ (s : Set E)) :=
    (mL1 K hg hgi ht ht4 hs hscard).mono_left mL9
  have coM (b) : P.adB b ⊆ P.wR := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨z,⟨hz.1,?_⟩,rfl⟩
    have hzt : z.2 = if b then (1/2 : ℝ) else -(1/2) := hz.2
    rw [hzt]
    cases b <;> norm_num
  have abY : (replacement true ∪ replacement false) \ P.wR = S i \ P.wR := by
    ext x
    constructor
    · rintro ⟨hx,bYz⟩
      refine ⟨?_,bYz⟩
      rcases hx with (hx | hx) | (hx | hx)
      · exact hret true hx
      · exact (bYz (coM true hx)).elim
      · exact hret false hx
      · exact (bYz (coM false hx)).elim
    · rintro ⟨hx,bYz⟩
      refine ⟨?_,bYz⟩
      rcases bqR.symm.subset hx with (ht | hf) | mMa
      · exact Or.inl (Or.inl ht)
      · exact Or.inr (Or.inl hf)
      · obtain ⟨z,hz,rfl⟩ := mMa
        exact (bYz ⟨z,⟨sphere_subset_closedBall hz.1,hz.2⟩,rfl⟩).elim
  have iPK :
      (⋃ a, Sum.elim (fun k : {k : κ // k ≠ i} => S k.val) replacement a) \ P.wR =
        (⋃ j, S j) \ P.wR := by
    ext x
    constructor
    · rintro ⟨hx,bYz⟩
      obtain ⟨a,ha⟩ := mem_iUnion.mp hx
      refine ⟨?_,bYz⟩
      cases a with
      | inl k => exact mem_iUnion.mpr ⟨k.val,ha⟩
      | inr b =>
        have aUm : x ∈ replacement true ∪ replacement false := by
          cases b
          · exact Or.inr ha
          · exact Or.inl ha
        exact mem_iUnion.mpr ⟨i,(abY.subset ⟨aUm,bYz⟩).1⟩
    · rintro ⟨hx,bYz⟩
      obtain ⟨j,hjx⟩ := mem_iUnion.mp hx
      refine ⟨?_,bYz⟩
      by_cases hji : j = i
      · subst j
        rcases (abY.symm.subset ⟨hjx,bYz⟩).1 with ht | hf
        · exact mem_iUnion.mpr ⟨Sum.inr true,ht⟩
        · exact mem_iUnion.mpr ⟨Sum.inr false,hf⟩
      · exact mem_iUnion.mpr ⟨Sum.inl ⟨j,hji⟩,hjx⟩
  have cDl := P.qWZ S i hdis
    (fun a => (sS i).map '' k a) hret hkdis iMn bWL
  have cU8 : Disjoint (replacement true) (replacement false) :=
    cDl (show (Sum.inr true : {k : κ // k ≠ i} ⊕ Bool) ≠ Sum.inr false by simp)
  have aRe := P.aaRK K hK hg hgi hTK hFT ayo
    S i (fun k => (sS k).isCompact.isClosed) hdis hS
    (fun a => (sS i).map '' v a) (fun a => (sS i).map '' k a) hret hkdis
    iMn caps bLk bWL side kH
    (fun a => by
      obtain ⟨hAi,hBi,f,hf,hfi,hfim,byU,aaRL,hfT,hG,hrest⟩ := aeF a
      exact ⟨hAi,hBi,f,aaRL,hG⟩) rim cMa point
    (fun a => (apy a).1) (fun a => (apy a).2.1) cwK bG3 cVC
    (fun a => (apy a).2.2.2) (by rw [hjd,hdi]; exact hcount)
  have b7H : ∀ j, oG e (aS0 S i replacement j) :=
    fun j => by cases j with | inl j => exact sS j.val | inr b => exact caps b
  have oD : ∀ j, aS0 S i replacement j ⊆ g '' K.space := by
    intro j
    cases j with
    | inl j => exact hS j.val
    | inr a => exact (aeF a).2.1.symm.subset.trans (image_mono inter_subset_left)
  have lU : ∀ j, aS0 S i replacement j ⊆ interior R := by
    intro j x hx
    cases j with
    | inl j => exact hSR j.val hx
    | inr a =>
      rcases hx with hx | hx
      · exact hSR i (hret a hx)
      · obtain ⟨z,hz,rfl⟩ := hx
        exact interior_mono hTR (bLk (uY.b7z a hz))
  have mL8 : ∀ s, a4S (Q s)
      (⋃ j, aS0 S i replacement j) g s.1 (A s) := by
    intro s
    exact (arx s).iM8 qWY
      (kf4 s.1 s.2.1 (by omega)) iPK
  have bqC : Disjoint (⋃ j, aS0 S i replacement j) (g '' K.vertices) := by
    apply disjoint_left.mpr
    rintro x hx ⟨z,hz,rfl⟩
    have e1O : ({z} : Finset E) ∈ K.faces := hz
    have ca6 : g z ∈ g '' convexHull ℝ (({z} : Finset E) : Set E) := by
      apply mem_image_of_mem
      simp
    have cv8 : g z ∉ P.wR := fun h => disjoint_left.mp
      (kf4 {z} e1O (by simp)) h ca6
    exact disjoint_left.mp kO (iPK.subset ⟨hx,cv8⟩).1 ⟨z,hz,rfl⟩
  have cyb : ∀ a ∈ K.faces, a.card = 2 →
      ((⋃ j, aS0 S i replacement j) ∩ (g '' convexHull ℝ (a : Set E))).Finite := by
    intro a ha ha2
    apply (alO a ha ha2).subset
    intro x hx
    have bYz : x ∉ P.wR := fun h => disjoint_left.mp
      (kf4 a ha (by omega)) h hx.2
    exact ⟨(iPK.subset ⟨hx.1,bYz⟩).1,hx.2⟩
  have bQO : ∀ j a, a ∈ K.faces → a.card = 2 →
      apP e (aS0 S i replacement j) K g a := by
    intro j a ha ha2
    cases j with
    | inl j => exact u6 j.val a ha ha2
    | inr b =>
      have hpair := (u6 i a ha ha2).qOp qWY
        (caps true).isCompact (caps false).isCompact cU8
        (kf4 a ha (by omega)) abY
      cases b
      · exact hpair.2
      · exact hpair.1
  have ajC : ∀ selected : Set ({k : κ // k ≠ i} ⊕ Bool),
      cEq K hK g
        (⋃ j ∈ selected, aS0 S i replacement j) <
      cEq K hK g (⋃ j, S j) := by
    intro selected
    apply aaRM he K hK g hg hgi
      Q A hmap hA S sS hS hdis kO arx ht ht4
      (aS0 S i replacement) b7H cDl ?_ selected (aRe selected)
    ext x
    constructor
    · intro hx
      exact ⟨(iPK.subset ⟨hx.1,fun h => hx.2 (mL9 h)⟩).1,hx.2⟩
    · intro hx
      exact ⟨(iPK.symm.subset ⟨hx.1,fun h => hx.2 (mL9 h)⟩).1,hx.2⟩
  obtain ⟨hs',fea,c82,aKY,hav',mMb,hcof',hpos',hcard',eIu⟩ :=
    aaRG K hK g Q A S i replacement b7H cDl
      oD lU bqC cyb bQO mL8 ajC b
  refine ⟨i,replacement,b,hs',fea,c82,aKY,hav',mMb,hcof',hpos',hcard',eIu,
    O,W,B,sB,a,?_,?_,?_,hO,blM,hW,bkS,hSC,?_,f6b,hBsub,
    hCc,bgj,aXy,dXI,dXF,U,WU,σ,hσ,aBp,hU,c4z,hUi,cv1,e0y,dge,e0z⟩
  all_goals rw [←aoW]
  · exact hQc
  · exact akn
  · exact cVd
  · exact cW
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "V3" => (Fin 3 → ℝ)
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem qX6
    {E X ι : Type*} [Qf E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Finite ι] [DecidableEq ι]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (D : ∀ f : ax2 K t, axw K g S f.1.1)
    (cut rim : ι → Set E) (j8 : ∀ i, c8 (ℝ × ℝ) (cut i) (rim i))
    (hsub : ∀ i, cut i ⊆ convexHull ℝ (t : Set E))
    (lW : ∀ i, cut i ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) = rim i)
    (hdis : Pairwise fun i j => Disjoint (cut i) (cut j))
    (aar : g '' (⋃ i, cut i) = S ∩ (g '' convexHull ℝ (t : Set E)))
    {B R : Set E} (hB : c8 V3 B R)
    (hR : R = B ∩ (intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) ∪ ⋃ i, cut i))
    (oL : ∀ i, (B ∩ cut i).Nonempty → cut i ⊆ R)
    (hcomp : ∀ x ∈ B \ g ⁻¹' S,
      connectedComponentIn (convexHull ℝ (t : Set E) \ g ⁻¹' S) x = B \ g ⁻¹' S)
    (l7 : ∀ (f : ax2 K t)
      (x : (convexHull ℝ (f.1.1 : Set E) \ ⋃ i, (D f).arc i : Set E)),
      (x : E) ∈ B → ConnectedComponents.mk x ∉ (D f).exceptional)
    (G : ∀ z : avy D B, Square ≃ₜ (D z.1.1).carrier z.1.2)
    (hG : ∀ z, (G z).f8)
    (hGW : ∀ z x, (G z x : E) ∈ (D z.1.1).arc ((D z.1.1).cap z.1.2 false) ↔ (x : ℝ × ℝ).2 = 0)
    (hGZ : ∀ z x, (G z x : E) ∈ (D z.1.1).arc ((D z.1.1).cap z.1.2 true) ↔ (x : ℝ × ℝ).2 = 1)
    (hGL : ∀ z b x, (G z x : E) ∈ (D z.1.1).side z.1.2 b ↔
      (x : ℝ × ℝ).1 = if b then 1 else 0)
    (mMZ : ∀ z b t, (G z (ag3 b t) : E) =
      AffineMap.lineMap (G z (ag3 b 0) : E) (G z (ag3 b 1) : E) (t : ℝ)) :
    ∃ i₀ i₁ : ι, i₀ ≠ i₁ ∧ cut i₀ ⊆ R ∧ cut i₁ ⊆ R ∧
      ∃ flip : avy D B → Bool,
      ∃ H : (cut i₀ ×ˢ I : Set (E × ℝ)) ≃ₜ B, H.f8 ∧
        (∀ (x : E) (hx : x ∈ cut i₀), (H ⟨(x,0),hx,le_rfl,zero_le_one⟩ : E) = x) ∧
        (∀ x, (H x : E) ∈ cut i₀ ↔ (x : E × ℝ).2 = 0) ∧
        (∀ x, (H x : E) ∈ cut i₁ ↔ (x : E × ℝ).2 = 1) ∧
        (∀ z x, (H x : E) ∈ (D z.1.1).carrier z.1.2 ↔
          (x : E × ℝ).1 ∈ (D z.1.1).arc ((D z.1.1).cap z.1.2 (flip z))) ∧
        ∀ (z : avy D B) (u t : I),
          (H.symm ⟨G z ⟨(u,afQ (flip z) t),u.property,(afQ (flip z) t).property⟩,
            z.2 (G z _).property⟩ : E × ℝ) =
            ((G z ⟨(u,afQ (flip z) 0),u.property,(afQ (flip z) 0).property⟩ : E),(t : ℝ)) := by
  classical
  obtain ⟨owner,ayR,hconn,kL,ae0⟩ := qX5
    K hK g hgi ht ht4 D cut rim j8 hsub lW hdis aar hB hR oL hcomp l7
  obtain ⟨qX9,aaUB,_,_,dIy⟩ := mMK
    K g hgi ht ht4 D cut rim j8 hsub lW hdis aar
  have heq : qX9 = owner := by
    funext f j
    obtain ⟨x,hx,_⟩ := ((D f).iPU j).sdiff_nonempty
    by_contra hne
    exact disjoint_left.mp (hdis hne) ((j8 _).1 (aaUB f j hx))
      ((j8 _).1 (ayR f j hx))
  subst qX9
  obtain ⟨x,hx⟩ := hconn.nonempty
  obtain ⟨z₀,hz₀⟩ := mem_iUnion.mp hx
  let i₀ := owner z₀.1.1 ((D z₀.1.1).cap z₀.1.2 false)
  let i₁ := owner z₀.1.1 ((D z₀.1.1).cap z₀.1.2 true)
  have hne : i₀ ≠ i₁ := (ae0 z₀).1
  have hi₀ : cut i₀ ⊆ R := ((ae0 z₀).2 i₀).mpr (Or.inl rfl)
  have hi₁ : cut i₁ ⊆ R := ((ae0 z₀).2 i₁).mpr (Or.inr rfl)
  have dHY (y : E) (hy : y ∈ convexHull ℝ (t : Set E)) :
      y ∈ (⋃ i, cut i) ↔ g y ∈ S :=
    c40 K g hgi ht (iUnion_subset hsub) aar hy
  have qYa := mMR hgi ht ht4 D
    hB.isCompact.isClosed hcomp hR dHY l7
  have hcover : (cut i₀ ∪ cut i₁) ∪
      (⋃ z : avy D B, (D z.1.1).carrier z.1.2) = R := by
    apply Subset.antisymm
    · exact union_subset (union_subset hi₀ hi₁) (fun y hy => qYa.symm.subset (Or.inr hy))
    · intro y hy
      rcases qYa.subset hy with ⟨hyB,hyC⟩ | hyU
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hyC
        rcases ((ae0 z₀).2 i).mp (oL i ⟨y,hyB,hi⟩) with he | he
        · refine Or.inl (Or.inl ?_)
          change y ∈ cut (owner z₀.1.1 ((D z₀.1.1).cap z₀.1.2 false))
          rwa [he]
        · refine Or.inl (Or.inr ?_)
          change y ∈ cut (owner z₀.1.1 ((D z₀.1.1).cap z₀.1.2 true))
          rwa [he]
      · exact Or.inr hyU
  have hpair (z w : avy D B) (hne : z ≠ w)
      (nZ : ((D z.1.1).carrier z.1.2 ∩ (D w.1.1).carrier w.1.2).Nonempty) :
      ∃ b c, (D z.1.1).side z.1.2 b = (D w.1.1).side w.1.2 c ∧
        (D z.1.1).carrier z.1.2 ∩ (D w.1.1).carrier w.1.2 = (D z.1.1).side z.1.2 b := by
    have n8 : z.1.1 ≠ w.1.1 := by
      rcases z with ⟨⟨f,k⟩,hk⟩
      rcases w with ⟨⟨u,l⟩,hl⟩
      intro hfu
      dsimp only at hfu
      subst u
      have hkl : k ≠ l := fun he => hne (Subtype.ext (by subst l; rfl))
      obtain ⟨x,hx,hx'⟩ := nZ
      exact disjoint_left.mp (kgh K g hgi ht ht4 D
        cut rim j8 hsub lW hdis aar hB hR oL f hk hl hkl) hx hx'
    obtain ⟨b,c,_,hinter,kH⟩ := mMM K g hgi ht ht4 D
      cut rim j8 hsub lW hdis aar hB hR oL hcomp l7
      z.1.1 w.1.1 n8 z.1.2 w.1.2 z.2 w.2 nZ
    exact ⟨b,c,kH,hinter⟩
  obtain ⟨flip,_,H,hH,hH0,hHB,hHC,hHM,oA⟩ := aaUC
    hK D (aaUt hB) cut rim j8 hdis owner dIy i₀ i₁ hne
    (fun z => ((ae0 z).2 i₀).mp hi₀) (fun z => ((ae0 z).2 i₁).mp hi₁)
    hcover (kL i₀ hi₀) hpair G hG hGW hGZ hGL mMZ
  exact ⟨i₀,i₁,hne,hi₀,hi₁,flip,H,hH,hH0,hHB,hHC,hHM,oA⟩
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
structure b3M {ι : Type*}
    (e : ι → Qa X0 V3) (R : Set X0) (phi : C(H0, H0)) (a b : ℝ) : Prop where
  aHW : ∀ side : Bool,
    let N := R ∩ wM phi ⁻¹'
      AddCircle.nV p (if side then b else a) (if side then a + p else b)
    j3 e N ∧ frontier N = (N ∩ frontier R) ∪
      ((R ∩ wM phi ⁻¹' {(a : C0)}) ∪
        (R ∩ wM phi ⁻¹' {(b : C0)})) ∧
    ∀ s ∈ ({a, b} : Set ℝ),
      ∃ hSN : R ∩ wM phi ⁻¹' {(s : C0)} ⊆ N,
        ∀ x, Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hSN) x)
  groups : ∀ s ∈ ({a, b} : Set ℝ),
    ∀ x : ↥(R ∩ wM phi ⁻¹' {(s : C0)}),
      Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥(R ∩ wM phi ⁻¹' {(s : C0)}), X0)) x) ∧
      Function.Injective (FundamentalGroup.map (bnJ phi R s) x)
private def fyd {ι κ : Type*}
    (e : ι → Qa X0 V3) (d : κ → Qa X0 V3)
    (R : Set X0) (phi : C(H0, H0)) (a b : ℝ) (n : ℕ) : Prop :=
  ∃ (eta : C(H0, H0)) (K : Set X0), Qc K ∧ K ⊆ interior R ∧
    (∀ x ∉ K, q5 eta x = q5 phi x) ∧
    rG eta = rG phi ∧
    aa8 e d (acD (Fin 0) (Fin 3) L0 eta) ∧
    Nonempty (phi.HomotopyRel eta B0) ∧ Nonempty ((ContinuousMap.id H0).HomotopyRel eta B0) ∧
    Nonempty ((q5 phi).HomotopyRel (q5 eta) (interior R)ᶜ) ∧
    b3M e R eta a b ∧
    ∃ M : Fin n → Set X0,
      (⋃ i, M i) = (R ∩ wM eta ⁻¹' {(a : C0)}) ∪
        (R ∩ wM eta ⁻¹' {(b : C0)}) ∧
      ∀ i, IsConnected (M i)
theorem ab64
    {ι κ : Type*} (e : ι → Qa X0 V3)
    (d : κ → Qa X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (aSF phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R A0 : Set X0} (hI : alo e R)
    (hA0 : Qc A0) (fxT : A0 ⊆ interior R)
    (cP4 : ∀ x ∉ A0, q5 phi x = q5 aSF x)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (hreg : ∀ theta ∈ ({a, b} : Set ℝ), bEk e R aSF (theta : C0))
    (geometry : b3M e R phi a b) :
    ∃ (eta : C(H0, H0)) (K : Set X0), Qc K ∧ K ⊆ interior R ∧
      (∀ x ∉ K, q5 eta x = q5 phi x) ∧
      rG eta = rG phi ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 eta) ∧
      Nonempty (phi.HomotopyRel eta B0) ∧ Nonempty ((ContinuousMap.id H0).HomotopyRel eta B0) ∧
      Nonempty ((q5 phi).HomotopyRel (q5 eta) (interior R)ᶜ) ∧
      b3M e R eta a b ∧
      ∀ theta ∈ ({a, b} : Set ℝ), ∀ S : Set X0, S.Nonempty →
        S ⊆ R ∩ wM eta ⁻¹' {(theta : C0)} →
        (∀ x ∈ S, connectedComponentIn
          (R ∩ wM eta ⁻¹' {(theta : C0)}) x = S) →
        (S ∩ frontier R).Nonempty := by
  classical
  let : Fact (0 < p) := ⟨by norm_num⟩
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  have hne : (a : C0) ≠ (b : C0) := by
    intro h
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show a ∈ Ico (0 : ℝ) (0 + p) by constructor <;> linarith)
      (show b ∈ Ico (0 : ℝ) (0 + p) by constructor <;> linarith)).mp h)
  obtain ⟨n0, M0, hM0, hc0⟩ := ab8r
    e aSF phi hI.1 hA0 fxT cP4 hne hreg
      (geometry.aHW false).1 (geometry.aHW false).2.1
  have hex : ∃ n, fyd e d R phi a b n := by
    refine ⟨n0, phi, ∅, isCompact_empty, empty_subset _, fun _ _ => rfl, rfl,
      jw, ⟨ContinuousMap.HomotopyRel.refl phi B0⟩, ⟨F⟩,
      ⟨ContinuousMap.HomotopyRel.refl _ _⟩, geometry, M0, hM0, hc0⟩
  obtain ⟨eta, K, hK, hKR, nT, hnormal, jh, ⟨buz⟩, ⟨bh8⟩, ⟨b3G⟩,
      bt1, M, hM, hcM⟩ := Nat.find_spec hex
  refine ⟨eta, K, hK, hKR, nT, hnormal, jh, ⟨buz⟩, ⟨bh8⟩, ⟨b3G⟩, bt1, ?_⟩
  intro theta lX S hSne hS xO
  by_contra lW
  have hdis : Disjoint S (frontier R) :=
    disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp lW)
  obtain ⟨psi, K', G, hK', iZS, fye, _, hzero, hone, cTx, _, _, aad,
      ⟨aXE⟩, ⟨auY⟩, ⟨naI⟩, dL1, _, dXu, aQt, aJO, bUb⟩ :=
    ab8s e d hd eta jh bh8 hI ha hab hb
      (fun side => ⟨(bt1.aHW side).1, (bt1.aHW side).2.1⟩)
      bt1.groups lX hSne hS xO hdis
  have nZ : (((R ∩ wM eta ⁻¹' {(a : C0)}) ∪
      (R ∩ wM eta ⁻¹' {(b : C0)})) ∩ K').Nonempty := by
    obtain ⟨x, hx⟩ := hSne
    refine ⟨x, ?_, interior_subset (fye hx)⟩
    rcases lX with rfl | rfl
    · exact Or.inl (hS hx)
    · exact Or.inr (hS hx)
  obtain ⟨m, U, hmn, hU, hcU⟩ := acr.m8V
    M hM hcM hK'.isClosed dXu nZ
  have iZT : ((R ∩ wM psi ⁻¹' {(a : C0)}) ∪
      (R ∩ wM psi ⁻¹' {(b : C0)})) =
      ((R ∩ wM eta ⁻¹' {(a : C0)}) ∪
        (R ∩ wM eta ⁻¹' {(b : C0)})) \ K' := by
    rw [aQt a (Or.inl rfl), aQt b (Or.inr rfl), union_sdiff_distrib]
  have hnew : fyd e d R phi a b m := by
    refine ⟨psi, K ∪ K', hK.union hK', union_subset hKR iZS, ?_,
      dL1.trans hnormal, aad, ⟨buz.trans aXE⟩, ⟨auY⟩,
      ⟨b3G.trans naI⟩, ⟨aJO, ?_⟩, U, hU.trans iZT.symm, hcU⟩
    · intro x hx
      exact ((hone x).symm.trans (cTx 1 x
        (fun hi => hx (Or.inr (interior_subset hi))))).trans
          (nT x (fun h => hx (Or.inl h)))
    · intro s hs x
      obtain ⟨_, _, kp9⟩ := bUb s hs
      exact ⟨(kp9 x).2.1, (kp9 x).2.2.1⟩
  exact (Nat.not_lt_of_ge (Nat.find_min' hex hnew)) hmn
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
theorem alo.connectedComponentIn
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X (Fin 3 → ℝ)} {R : Set X}
    (hI : alo e R) (hR : Qc R) {x : X} (hx : x ∈ R) :
    alo e (_root_.connectedComponentIn R x) := by
  refine ⟨hI.1.connectedComponentIn hR hx, ?_⟩
  intro S hS a4l
  obtain ⟨D, hDR, ⟨ball⟩⟩ := hI.2 S
    (hS.trans (interior_mono (connectedComponentIn_subset R x))) a4l
  obtain ⟨sphere⟩ := a4l
  obtain ⟨z, hz⟩ := sphere.isConnected.nonempty
  have hconn : IsPreconnected D := by
    rw [← ball.aJn]
    exact ball.cDZ.isPreconnected.closure
  have dlG := hconn.subset_connectedComponentIn (ball.aoY hz) hDR
  rw [← connectedComponentIn_eq (interior_subset (hS hz))] at dlG
  exact ⟨D, dlG, ⟨ball⟩⟩
private theorem rq3
    {X T ι : Type*} [Qb X] [T2Space X]
    [Qb T] [T1Space T]
    {e : ι → Qa X (Fin 3 → ℝ)} {R N : Set X}
    (q : C(X, T)) (theta other : T)
    (M : arQ e N (q ⁻¹' {theta}))
    (hR : IsClosed R) (cW : frontier R = q ⁻¹' {theta, other})
    {x : X}
    (bpA : frontier (connectedComponentIn R x) = connectedComponentIn R x ∩ frontier R)
    (nZ : (frontier (connectedComponentIn R x) ∩ q ⁻¹' {theta}).Nonempty) :
    ∃ i : Fin M.count, ∃ _z : M.components i,
      M.components i ⊆ frontier (connectedComponentIn R x) ∧
      ∀ y ∈ M.components i,
        connectedComponentIn (frontier (connectedComponentIn R x)) y = M.components i := by
  obtain ⟨z, hzF, e4I⟩ := nZ
  obtain ⟨i, hzi⟩ := mem_iUnion.mp (M.cover.symm.subset e4I)
  have hSF : q ⁻¹' {theta} ⊆ frontier R := by
    rw [cW]
    exact preimage_mono (singleton_subset_iff.mpr (by simp))
  have hiR := ((M.component i).2.2.1.trans hSF).trans hR.frontier_subset
  have hiP : M.components i ⊆ connectedComponentIn R x := by
    have h := (M.component i).2.1.isPreconnected.subset_connectedComponentIn hzi hiR
    rwa [← connectedComponentIn_eq ((bpA.subset hzF).1)] at h
  have hiF : M.components i ⊆ frontier (connectedComponentIn R x) := by
    rw [bpA]
    exact subset_inter hiP ((M.component i).2.2.1.trans hSF)
  refine ⟨i, ⟨z, hzi⟩, hiF, ?_⟩
  intro y hy
  apply subset_antisymm
  · have hsub : connectedComponentIn (frontier (connectedComponentIn R x)) y ⊆ q ⁻¹' {theta} := by
      intro w hw
      have heq := isPreconnected_connectedComponentIn.constant_of_mapsTo
        (Set.toFinite ({theta, other} : Set T)).isDiscrete q.continuous.continuousOn
        (show MapsTo q (connectedComponentIn (frontier (connectedComponentIn R x)) y)
            {theta, other} from fun v hv => by
          have hvF := (bpA.subset
            (connectedComponentIn_subset (frontier (connectedComponentIn R x)) y hv)).2
          rwa [cW] at hvF)
        hw (mem_connectedComponentIn (hiF hy))
      exact heq.trans ((M.component i).2.2.1 hy)
    have h := isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (hiF hy)) hsub
    rwa [(M.component i).2.2.2 y hy] at h
  · exact (M.component i).2.1.isPreconnected.subset_connectedComponentIn hy hiF
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
theorem ab3d
    {ι κ : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hI : alo e (p7 (Fin 0) (Fin 3) L0))
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {base phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (cWZ : base.HomotopyRel phi B0)
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {a b : ℝ} (ha : a ∈ Ioo (p / 4) (p / 3))
    (hb : b ∈ Ioo (2 * p / 3) (3 * p / 4))
    (he : j3 e (rG phi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (rG phi ⁻¹' AddCircle.nV p a b) =
      rG phi ⁻¹' {(a : C0), (b : C0)})
    (hinj : ∀ x : frontier (rG phi ⁻¹' AddCircle.nV p a b),
      Function.Injective (FundamentalGroup.map (VanKampen.inclusion _) x))
    {a7o a7p : Set X0}
    (lower : arQ e a7o (rG phi ⁻¹' {(a : C0)}))
    (upper : arQ e a7p (rG phi ⁻¹' {(b : C0)}))
    (cL9 : ∀ i, ¬ Nonempty (oG e (lower.components i)))
    (c51 : ∀ i, ¬ Nonempty (oG e (upper.components i)))
    (b8c : ∀ i (x : lower.components i), Nontrivial (FundamentalGroup (lower.components i) x))
    (b8d : ∀ i (x : upper.components i), Nontrivial (FundamentalGroup (upper.components i) x))
    (hmin : ∀ m, dKf e d base m →
      lower.count + upper.count ≤ m)
    (complementary : Bool)
    {E : Type*} [TopologicalSpace E] [T2Space E]
    (K : Bool → Set E) (hK : ∀ s, IsCompact (K s))
    (c : Bool → E × ℝ → X0) {r : ℝ} (hr : 0 < r)
    (hi : ∀ s, Topology.IsEmbedding
      (fun z : (K s ×ˢ Icc (-r) r : Set (E × ℝ)) => c s z))
    (hopen : ∀ s, IsOpen (c s '' (K s ×ˢ Ioo (-r) r))) :
    let l := if complementary then b else a
    let u := if complementary then a + p else b
    let R := rG phi ⁻¹' AddCircle.nV p l u
    let phase := fun s : Bool =>
      rG phi ⁻¹' {((if s then u else l : ℝ) : C0)}
    alo e R →
    (∀ z : R, Function.Injective (FundamentalGroup.map (VanKampen.inclusion R) z)) →
    (∀ s, ∀ z ∈ K s ×ˢ Icc (-r) r, c s z ∈ R ↔ 0 ≤ z.2) →
    (∀ s, ∀ z ∈ K s ×ˢ Icc (-r) 0, rG phi (c s z) =
      ((if s then u - z.2 else l + z.2 : ℝ) : C0)) →
    ∀ (H : ∀ s, K s ≃ₜ phase s) (g : ∀ s, C(K s, C0 × C0)),
      (∀ s, IsCoveringMap (g s)) →
      (∀ s (z : K s), c s (z, 0) = H s z) →
      (∀ s (z : K s), (Q0 (q5 phi (c s (z, 0)))).1 = g s z) →
      ∀ x ∈ R,
        let P := connectedComponentIn R x
        IsCompact P ∧ IsConnected P ∧ alo e P ∧
        (∀ z : P, Function.Injective (FundamentalGroup.map (VanKampen.inclusion P) z)) ∧
        ∃ (iA : Fin lower.count) (iB : Fin upper.count)
          (hAP : lower.components iA ⊆ P) (hBP : upper.components iB ⊆ P),
          Disjoint (lower.components iA) (upper.components iB) ∧
          lower.components iA ⊆ frontier P ∧ upper.components iB ⊆ frontier P ∧
          (∀ y ∈ lower.components iA, connectedComponentIn (frontier P) y = lower.components iA) ∧
          (∀ y ∈ upper.components iB, connectedComponentIn (frontier P) y = upper.components iB) ∧
          IsCoveringMap (cxn phi (lower.components iA)) ∧
          IsCoveringMap (cxn phi (upper.components iB)) ∧
          (∀ z : lower.components iA, Function.Injective
            (FundamentalGroup.map (ContinuousMap.inclusion hAP) z)) ∧
          (∀ z : upper.components iB, Function.Injective
            (FundamentalGroup.map (ContinuousMap.inclusion hBP) z)) ∧
          ∃ (xA : lower.components iA) (xB : upper.components iB),
            let ckd := ContinuousMap.inclusion hAP
            let buR := ContinuousMap.inclusion hBP
            (FundamentalGroup.map ckd xA).range.FiniteIndex ∧
            (FundamentalGroup.map buR xB).range.FiniteIndex ∧
            ∃ k : Path (ckd xA) (buR xB),
              (FundamentalGroup.map ckd xA).range.Commensurable
                (((FundamentalGroup.fundamentalGroupMulEquivOfPath k.symm).toMonoidHom).comp
                  (FundamentalGroup.map buR xB)).range ∧
              ∀ alpha : Path xA xA, ∃ n : ℕ, 0 < n ∧ ∃ beta : Path xB xB,
                ((cW0 alpha n).map ckd.continuous).Homotopic
                  (k.trans ((beta.map buR.continuous).trans k.symm)) := by
  intro l u R phase hIR a2j kH zW H g hg hzero azZ x hx P
  classical
  let : Fact (0 < p) := ⟨by norm_num⟩
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let : CompactSpace X0 := (Q0).symm.compactSpace
  have ha0 : 0 < a := by linarith [ha.1]
  have hab : a < b := by linarith [ha.2, hb.1]
  have hbp : b < p := by linarith [hb.2]
  have hcomp := ejM p (rG phi)
    ha0 hab hbp cW
  have bex : frontier R = rG phi ⁻¹' {(a : C0), (b : C0)} := by
    cases complementary
    · exact cW
    · simpa only [R, l, u, ↓reduceIte, hcomp] using he.compl_interior.2.trans cW
  have hPc : IsCompact P := Set.bnk hIR.1.closed.isCompact hx
  have bUU : IsConnected P := isConnected_connectedComponentIn_iff.mpr hx
  have hIP : alo e P := hIR.connectedComponentIn hIR.1.closed.isCompact hx
  have hPR : P ⊆ R := connectedComponentIn_subset R x
  have bpA : frontier P = P ∩ frontier R :=
    hIR.1.e42 hIR.1.closed.isCompact hx
  have amM : ∀ z : P, Function.Injective
      (FundamentalGroup.map (VanKampen.inclusion P) z) := by
    intro z
    have heq : VanKampen.inclusion P =
        (VanKampen.inclusion R).comp (ContinuousMap.inclusion hPR) := rfl
    rw [heq, FundamentalGroup.map_comp]
    exact (a2j _).comp (FundamentalGroup.e4S hPR
      (fun y hy => (connectedComponentIn_eq hy).symm) z)
  have eZr (s : Bool) : c s '' (K s ×ˢ ({0} : Set ℝ)) = phase s := by
    ext y
    constructor
    · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      have ht0 : t = 0 := ht
      subst t
      rw [hzero s ⟨z, hz⟩]
      exact (H s ⟨z, hz⟩).property
    · intro hy
      let z := (H s).symm ⟨y, hy⟩
      exact ⟨(z, 0), ⟨z.property, rfl⟩,
        (hzero s z).trans (congrArg Subtype.val ((H s).apply_symm_apply ⟨y, hy⟩))⟩
  have abZ (s : Bool) : ∃ y ∈ frontier P,
      rG phi y = ((if s then l else u : ℝ) : C0) := by
    obtain ⟨y, hy, heq, _⟩ := ab3e
      hI hd jw cWZ F ha hb he cW hinj lower upper cL9 c51 b8c b8d
      hmin complementary s (hK s) (c s) hr (hi s) (hopen s) (eZr s)
      (kH s) (zW s) x hx
    exact ⟨y, hy, heq⟩
  have lgs : (frontier P ∩ rG phi ⁻¹' {(a : C0)}).Nonempty := by
    cases complementary
    · obtain ⟨y, hy, heq⟩ := abZ true
      exact ⟨y, hy, heq⟩
    · obtain ⟨y, hy, heq⟩ := abZ false
      exact ⟨y, hy, by simpa [u, AddCircle.coe_add_period] using heq⟩
  have lgt : (frontier P ∩ rG phi ⁻¹' {(b : C0)}).Nonempty := by
    cases complementary
    · obtain ⟨y, hy, heq⟩ := abZ false
      exact ⟨y, hy, heq⟩
    · obtain ⟨y, hy, heq⟩ := abZ true
      exact ⟨y, hy, heq⟩
  obtain ⟨iA, xA, hAF, gdh⟩ := rq3
    (rG phi) (a : C0) (b : C0) lower hIR.1.closed bex bpA lgs
  have ab3f : frontier R = rG phi ⁻¹' {(b : C0), (a : C0)} := by
    simpa only [pair_comm] using bex
  obtain ⟨iB, xB, hBF, dHZ⟩ := rq3
    (rG phi) (b : C0) (a : C0) upper hIR.1.closed ab3f bpA lgt
  have hAP := hAF.trans hIP.1.closed.frontier_subset
  have hBP := hBF.trans hIP.1.closed.frontier_subset
  have hane : (a : C0) ≠ (b : C0) := by
    intro heq
    have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show a ∈ Ico (0 : ℝ) (0 + p) from ⟨ha0.le, by linarith⟩)
      (show b ∈ Ico (0 : ℝ) (0 + p) from ⟨by linarith, by linarith⟩)).mp heq
    exact hab.ne h
  have hdis : Disjoint (lower.components iA) (upper.components iB) :=
    disjoint_left.mpr fun y hyA hyB => hane
      (((lower.component iA).2.2.1 hyA).symm.trans ((upper.component iB).2.2.1 hyB))
  have kpS (s : Bool) : IsCoveringMap (cxn phi (phase s)) := by
    have hfun : (cxn phi (phase s) : phase s → C0 × C0) =
        g s ∘ (H s).symm := by
      funext y
      have hv := azZ s ((H s).symm y)
      rw [hzero, (H s).apply_symm_apply] at hv
      exact hv
    rw [hfun]
    exact (hg s).comp_homeomorph (H s).symm
  have frt : IsCoveringMap
      (cxn phi (lower.components iA)) := by
    apply lower.rq4 (cxn phi _) _ iA
    cases complementary
    · exact kpS false
    · have h := kpS true
      change IsCoveringMap (cxn phi
        (rG phi ⁻¹' {((a + p : ℝ) : C0)})) at h
      rw [AddCircle.coe_add_period p a] at h
      exact h
  have fru : IsCoveringMap
      (cxn phi (upper.components iB)) := by
    apply upper.rq4 (cxn phi _) _ iB
    cases complementary
    · exact kpS true
    · exact kpS false
  have kpT {S : Set X0} (hSF : S ⊆ frontier P)
      (oL : ∀ z ∈ S, connectedComponentIn (frontier P) z = S)
      (hSP : S ⊆ P) (z : S) :
      Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hSP) z) := by
    have hPF : frontier P ⊆ frontier R := fun y hy => (bpA.subset hy).2
    have m94 := hSF.trans hPF
    have ab3g (y : X0) (hy : y ∈ S) : connectedComponentIn (frontier R) y = S := by
      have hFR : frontier R ⊆ R := hIR.1.closed.frontier_subset
      have hCyP : connectedComponentIn (frontier R) y ⊆ P := by
        have h := connectedComponentIn_mono y hFR
        rwa [← connectedComponentIn_eq (hSP hy)] at h
      have ab3i : connectedComponentIn (frontier R) y ⊆ frontier P := by
        rw [bpA]
        exact subset_inter hCyP (connectedComponentIn_subset _ _)
      have h := isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (m94 hy)) ab3i
      rw [oL y hy] at h
      exact subset_antisymm h ((oL y hy).symm ▸ connectedComponentIn_mono y hPF)
    have ab3j : ∀ w : frontier R, Function.Injective
        (FundamentalGroup.map (VanKampen.inclusion (frontier R)) w) := by
      rw [bex.trans cW.symm]
      exact hinj
    have bpR : Function.Injective (FundamentalGroup.map (VanKampen.inclusion S) z) := by
      change Function.Injective (FundamentalGroup.map
        ((VanKampen.inclusion (frontier R)).comp (ContinuousMap.inclusion m94)) z)
      rw [FundamentalGroup.map_comp]
      exact (ab3j _).comp
        (FundamentalGroup.e4S m94 ab3g z)
    change Function.Injective (FundamentalGroup.map
      (ContinuousMap.inclusion hSP) z)
    have xg : VanKampen.inclusion S =
        (VanKampen.inclusion P).comp (ContinuousMap.inclusion hSP) := rfl
    rw [xg, FundamentalGroup.map_comp] at bpR
    exact Function.Injective.of_comp bpR
  refine ⟨hPc, bUU, hIP, amM, iA, iB, hAP, hBP, hdis, hAF, hBF,
    gdh, dHZ, frt, fru, kpT hAF gdh hAP,
    kpT hBF dHZ hBP, xA, xB, ?_⟩
  let ckd := ContinuousMap.inclusion hAP
  let buR := ContinuousMap.inclusion hBP
  let : CompactSpace (lower.components iA) := isCompact_iff_compactSpace.mp (lower.component iA).1
  let : CompactSpace (upper.components iB) := isCompact_iff_compactSpace.mp (upper.component iB).1
  let : ConnectedSpace P := isConnected_iff_connectedSpace.mp bUU
  let : LocallyPathConnectedSpace P := hIP.1.locallyPathConnectedSpace
  let : PathConnectedSpace P := PathConnectedSpace.of_locallyPathConnectedSpace
  let k : Path (ckd xA) (buR xB) := PathConnectedSpace.somePath _ _
  have hnormal : ∀ z : P, Function.Injective
      (FundamentalGroup.map (cxn phi P) z) := by
    intro z
    apply ab3a phi F
      (cut := if complementary then (a + b) / 2 else 0)
      (a := l) (b := u) _ _ _ hPR z (amM z)
    all_goals cases complementary <;> dsimp [l, u] <;> linarith
  have rq5 := rqX ckd
    (cxn phi P) frt xA (hnormal _)
  have rq6 := rqX buR
    (cxn phi P) fru xB (hnormal _)
  have hcomm := ab29 ckd buR xA xB rq5 rq6 k
  exact ⟨rq5, rq6, k, hcomm,
    fun alpha => rq7 ckd buR xA xB k hcomm alpha⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
theorem abXi
    {E X ι : Type*} [Qf E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Qb X]
    {e : ι → Qa X V3}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {P : Set X} (A : Ann ≃ₜ P) (q : P2 → X)
    (hq : e5 e q Ann) (hA : ∀ z : Ann, (A z : X) = q z)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (r : E → X) (hr : e5 e r K.space)
    (hrP : MapsTo r K.space P) :
    ∃ lift : E → P2, fF lift K.space ∧
      MapsTo lift K.space Ann ∧
      (∀ x : K.space, lift x = (A.symm ⟨r x, hrP x.property⟩ : P2)) ∧
      ∀ x ∈ K.space, q (lift x) = r x := by
  classical
  let lift : E → P2 := fun x =>
    if hx : x ∈ K.space then (A.symm ⟨r x, hrP hx⟩ : P2) else 0
  have hval (x : E) (hx : x ∈ K.space) :
      lift x = (A.symm ⟨r x, hrP hx⟩ : P2) := by simp only [lift, dif_pos hx]
  have hlift : ContinuousOn lift K.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun x : K.space =>
        (A.symm ⟨r x, hrP x.property⟩ : P2)) :=
      continuous_subtype_val.comp (A.symm.continuous.comp (hr.continuousOn.domRestrict.subtype_mk _))
    exact hc.congr (fun x => (hval x x.property).symm)
  have hmap : MapsTo lift K.space Ann := by
    intro x hx
    rw [hval x hx]
    exact (A.symm ⟨r x, hrP hx⟩).property
  have hcomp (x : E) (hx : x ∈ K.space) : q (lift x) = r x := by
    rw [hval x hx, ← hA]
    exact congrArg Subtype.val (A.apply_symm_apply ⟨r x, hrP hx⟩)
  have hqi : InjOn q Ann := by
    intro x hx y hy heq
    have hh : A ⟨x, hx⟩ = A ⟨y, hy⟩ := by
      apply Subtype.ext
      exact (hA ⟨x, hx⟩).trans (heq.trans (hA ⟨y, hy⟩).symm)
    exact congrArg Subtype.val (A.injective hh)
  refine ⟨lift, ?_, hmap, fun x => hval x x.property, hcomp⟩
  exact hq.a4T lV hqi K hK hlift hmap
    (hr.congr (fun x hx => (hcomp x hx).symm))
theorem abXj
    {E X Y ι κ : Type*} [Qf E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [Qb Y]
    {e : ι → Qa X V3} {d : κ → Qa Y V3}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {P : Set X} {Q : Set Y} (A : Ann ≃ₜ P) (A' : Ann ≃ₜ Q)
    (q : P2 → X) (q' : P2 → Y)
    (hq : e5 e q Ann) (hA : ∀ z : Ann, (A z : X) = q z)
    (hq' : e5 d q' Ann) (hA' : ∀ z : Ann, (A' z : Y) = q' z)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (r : E → X) (hr : e5 e r K.space) (hrP : MapsTo r K.space P)
    (f : E → Y)
    (hf : ∀ x : K.space, f x = ((A.symm.trans A') ⟨r x, hrP x.property⟩ : Y)) :
    e5 d f K.space := by
  obtain ⟨lift, hlift, hmap, hval, _⟩ :=
    abXi lV A q hq hA K hK r hr hrP
  apply (hq'.afH K hK hlift hmap).congr
  intro x hx
  change q' (lift x) = f x
  rw [hval ⟨x, hx⟩, hf ⟨x, hx⟩]
  exact (hA' (A.symm ⟨r x, hrP hx⟩)).symm
theorem abXf
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {P : Set X}
    (A : Ann ≃ₜ P) (q : P2 → X)
    (hq : e5 e q Ann) (hA : ∀ z : Ann, (A z : X) = q z)
    (twist : Ann ≃ₜ Ann) (m8J : twist.f8) :
    ∃ roH : P2 → X, e5 e roH Ann ∧
      ∀ z : Ann, ((twist.trans A) z : X) = roH z := by
  obtain ⟨f, hf, aeh⟩ := m8J
  obtain ⟨K, hK, hKs, q7⟩ := hf
  have hmap : MapsTo f K.space Ann := by
    intro x hx
    have e4M : x ∈ Ann := hKs.subset hx
    rw [← aeh ⟨x, e4M⟩]
    exact (twist ⟨x, e4M⟩).property
  have hPL : e5 e (q ∘ f) Ann :=
    hKs ▸ hq.afH K hK (q7.afb hK) hmap
  refine ⟨q ∘ f, hPL, ?_⟩
  intro z
  change (A (twist z) : X) = q (f z)
  rw [hA, ← aeh z]
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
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
local notation "E" => aoO (Fin 1) (Fin 2) L
private def fyd {α β : Type*}
    (e : α → Qa X V3) (d : β → Qa X V3)
    (phi : C(H, H)) (a b : ℝ) (n : ℕ) : Prop :=
  ∃ (eta : C(H, H)) (K : Set X), Qc K ∧ K ⊆ interior R ∧
    (∀ x : H, ((E).symm x : X) ∉ K → eta x = phi x) ∧
    aa8 e d (acD (Fin 1) (Fin 2) L eta) ∧
    Nonempty (phi.HomotopyRel eta B) ∧ Nonempty ((ContinuousMap.id H).HomotopyRel eta B) ∧
    eta ⁻¹' B = phi ⁻¹' B ∧ cxi e eta a b ∧
    ∃ M : Fin n → Set X,
      (⋃ i, M i) = v7 eta (a : C) ∪ v7 eta (b : C) ∧
      ∀ i, IsConnected (M i)
theorem abXZ
    {α β : Type*} (e : α → Qa X V3)
    (d : β → Qa X V3)
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (hI : alo e R)
    (F0 : (ContinuousMap.id H).HomotopyRel phi B) :
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      ∃ (eta : C(H, H)) (K : Set X) (_Feta : (ContinuousMap.id H).HomotopyRel eta B),
        Qc K ∧ K ⊆ interior R ∧
        (∀ x : H, ((E).symm x : X) ∉ K → eta x = phi x) ∧
        aa8 e d (acD (Fin 1) (Fin 2) L eta) ∧
        Nonempty (phi.HomotopyRel eta B) ∧ eta ⁻¹' B = phi ⁻¹' B ∧
        cxi e eta a b ∧
        ∀ theta ∈ ({a, b} : Set ℝ), ∀ S : Set X,
          S.Nonempty → S ⊆ v7 eta (theta : C) →
          (∀ x ∈ S, connectedComponentIn (v7 eta (theta : C)) x = S) →
          Disjoint S (frontier R) → False := by
  classical
  let : T2Space X := ((Homeomorph.refl (Fin 1 → ℝ)).prodCongr
    (aHc (Fin 2))).isEmbedding.t2Space
  obtain ⟨a, haI, b, hbI, adu, K0, hK0, hK0R, cP4, aqQ, abX1, ⟨roV⟩,
      hB0, roW⟩ := abXX e d hd phi jw F0
  have ha : 0 < a := by linarith [haI.1]
  have hab : a < b := by linarith [haI.2, hbI.1]
  have hb : b < p := by linarith [hbI.2]
  obtain ⟨n0, M0, hM0, abX2⟩ :=
    roW.abX3 aqQ roV ha hab hb
  have hex : ∃ n, fyd e d phi a b n :=
    ⟨n0, adu, K0, hK0, hK0R, cP4, aqQ, abX1, ⟨roV⟩, hB0, roW,
      M0, hM0, abX2⟩
  obtain ⟨eta, K, hK, hKR, nT, jh, ⟨buz⟩, ⟨bh8⟩, hB, geometry,
      M, hM, bNd⟩ := Nat.find_spec hex
  refine ⟨a, haI, b, hbI, eta, K, bh8, hK, hKR, nT, jh, ⟨buz⟩, hB,
    geometry, ?_⟩
  intro theta lX S hSne hS xO lW
  obtain ⟨psi, K', T, auY, hK', iZS, fye, aad, abX4, _, _, cTx,
      hB', _, _, iZT, dXu⟩ :=
    geometry.abX5 hd jh hI bh8 ha hab hb
      lX hSne hS xO lW
  have nZ : ((v7 eta (a : C) ∪ v7 eta (b : C)) ∩ K').Nonempty := by
    obtain ⟨x, hx⟩ := hSne
    refine ⟨x, ?_, interior_subset (fye hx)⟩
    rcases lX with rfl | rfl
    · exact Or.inl (hS hx)
    · exact Or.inr (hS hx)
  obtain ⟨m, U, hmn, hU, dhF⟩ :=
    m8V M hM bNd hK'.isClosed dXu nZ
  have hnew : fyd e d phi a b m := by
    refine ⟨psi, K ∪ K', hK.union hK', union_subset hKR iZS, ?_, aad,
      ⟨buz.trans T⟩, ⟨auY⟩, hB'.trans hB, abX4, U, hU.trans iZT.symm, dhF⟩
    intro x hx
    exact (cTx x (fun h => hx (Or.inr h))).trans (nT x (fun h => hx (Or.inl h)))
  exact (Nat.not_lt_of_ge (Nat.find_min' hex hnew)) hmn
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem keI (s₀ s₁ : Bool) (p : P2) :
    aBL s₀ (!s₁) ((p.2, -p.2), p.1) =
      aIu false (bDY s₀ p) ∧
    aBL s₀ (!s₁) ((p.2, p.2), p.1) =
      aIu true (bDY s₁ p) := by
  cases s₀ <;> cases s₁ <;>
    simp [aBL, bDY, aIu]
theorem keJ (s₀ s₁ : Bool) (z : C3) :
    ((aBL s₀ (!s₁) z).1.2 = (aBL s₀ (!s₁) z).1.1 ↔
      z.1.2 = -z.1.1) ∧
    ((aBL s₀ (!s₁) z).1.2 = -(aBL s₀ (!s₁) z).1.1 ↔
      z.1.2 = z.1.1) := by
  cases s₀ <;> cases s₁ <;> simp [aBL] <;>
    first
    | (constructor <;> constructor <;> intro h <;> linarith)
    | (constructor <;> intro h <;> linarith)
theorem acwm
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {R O : Set X}
    {S T C D D₀ B₀ D₁ B₁ U₀ V₀ U₁ V₁ : Set P2} {f₀ f₁ : P2 → X}
    (I : af0 e R O S T C D f₀ f₁)
    (hD₀ : c8 P2 D₀ (U₀ ∪ C))
    (hB₀ : c8 P2 B₀ (C ∪ V₀))
    (hD₁ : c8 P2 D₁ (U₁ ∪ D))
    (hB₁ : c8 P2 B₁ (D ∪ V₁))
    (a5N : S ⊆ D₀ ∪ B₀) (a8F : T ⊆ D₁ ∪ B₁)
    (cLX : D₀ ∩ B₀ = C) (c4M : D₁ ∩ B₁ = D) :
    ∃ (c₀ c₁ : P2 → P2) (τ : C3 → X),
      fF c₀ source ∧ fF c₁ source ∧
      IsEmbedding (fun p : source ↦ c₀ p) ∧ IsEmbedding (fun p : source ↦ c₁ p) ∧
      MapsTo c₀ source S ∧ MapsTo c₁ source T ∧
      c₀ '' source = I.first '' source ∧ c₁ '' source = I.second '' source ∧
      c₀ '' arm 0 = C ∧ c₁ '' arm 0 = D ∧
      c₀ '' aow true ⊆ D₀ ∧ c₀ '' aow false ⊆ B₀ ∧
      c₁ '' aow true ⊆ D₁ ∧ c₁ '' aow false ⊆ B₁ ∧
      e5 e τ iG ∧ IsEmbedding (fun z : iG ↦ τ z) ∧
      MapsTo τ iG R ∧ MapsTo τ iG O ∧ τ '' iG = I.map '' iG ∧
      (∀ p ∈ source, f₀ (c₀ p) = τ ((p.2, -p.2), p.1)) ∧
      (∀ p ∈ source, f₁ (c₁ p) = τ ((p.2, p.2), p.1)) ∧
      (∀ z ∈ iG, τ z ∈ f₀ '' S ↔ z.1.2 = -z.1.1) ∧
      (∀ z ∈ iG, τ z ∈ f₁ '' T ↔ z.1.2 = z.1.1) ∧
      (∀ z ∈ iG, τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1) := by
  have hfi : InjOn I.first source := fun x hx y hy h ↦
    congrArg Subtype.val (I.dgz.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) h)
  have hsi : InjOn I.second source := fun x hx y hy h ↦
    congrArg Subtype.val (I.dgA.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) h)
  obtain ⟨s₀, mJq, mJr⟩ := mJs hD₀ hB₀ I.cVp hfi
    (I.ciU.image_subset.trans a5N) (cLX.trans I.b3j.symm)
    (I.b3j.subset.trans subset_union_right) (I.b3j.subset.trans subset_union_left)
  obtain ⟨s₁, mJt, mJu⟩ := mJs hD₁ hB₁ I.cVq hsi
    (I.cEi.image_subset.trans a8F) (c4M.trans I.ciV.symm)
    (I.ciV.subset.trans subset_union_right) (I.ciV.subset.trans subset_union_left)
  let c₀ := I.first ∘ bDY s₀
  let c₁ := I.second ∘ bDY s₁
  let τ := I.map ∘ aBL s₀ (!s₁)
  have hc₀ : c₀ '' source = I.first '' source := by
    rw [image_comp, keE]
  have hc₁ : c₁ '' source = I.second '' source := by
    rw [image_comp, keE]
  refine ⟨c₀, c₁, τ, keF I.cVp s₀,
    keF I.cVq s₁,
    keG I.dgz s₀,
    keG I.dgA s₁,
    (fun p hp ↦ I.ciU ((dIg s₀ p).mpr hp)),
    (fun p hp ↦ I.cEi ((dIg s₁ p).mpr hp)),
    hc₀, hc₁, ?_, ?_, mJq, mJr, mJt, mJu,
    iOQ e I.pl s₀ (!s₁),
    qSX I.map I.embedding s₀ (!s₁),
    (fun z hz ↦ I.cwC ((brR s₀ (!s₁) z).mpr hz)),
    (fun z hz ↦ I.dX4 ((brR s₀ (!s₁) z).mpr hz)),
    iOR I.map s₀ (!s₁), ?_, ?_, ?_, ?_, ?_⟩
  · rw [image_comp, keH, I.b3j]
  · rw [image_comp, keH, I.ciV]
  · intro p hp
    dsimp only [c₀, τ, Function.comp_apply]
    rw [(keI s₀ s₁ p).1]
    exact I.cwD _ ((dIg s₀ p).mpr hp)
  · intro p hp
    dsimp only [c₁, τ, Function.comp_apply]
    rw [(keI s₀ s₁ p).2]
    exact I.cEj _ ((dIg s₁ p).mpr hp)
  · intro z hz
    exact (I.cVr _ ((brR s₀ (!s₁) z).mpr hz)).trans
      (keJ s₀ s₁ z).1
  · intro z hz
    exact (I.cVs _ ((brR s₀ (!s₁) z).mpr hz)).trans
      (keJ s₀ s₁ z).2
  · intro z hz
    change I.map (aBL s₀ (!s₁) z) ∈ frontier R ↔ _
    simpa only [eCg] using
      I.brS _ ((brR s₀ (!s₁) z).mpr hz)
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ _root_.dO
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "Q₀" => Set.ofPred (fun x : P2 => depth 8 x = -1)
local notation "Q₁" => Set.ofPred (fun x : P2 => depth 8 x = 1)
local notation "Rim" => Q₀ ∪ Q₁
theorem acqQ
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qa X V3} {R : Set X}
    (hR : Qc R) (he : j3 e R) {f g : P2 → X}
    (hf : e5 e f Ann) (hg : e5 e g Ann)
    (hfi : InjOn f Ann) (hgi : InjOn g Ann)
    (hfR : MapsTo f Ann R) (hgR : MapsTo g Ann R)
    (aBq : ∀ x ∈ Ann, f x ∈ frontier R ↔ x ∈ frontier Ann)
    (aQQ : ∀ x ∈ Ann, g x ∈ frontier R ↔ x ∈ frontier Ann)
    (C : aIt Ann Ann f g Rim)
    (D : aIt Ann Ann g f Rim)
    (a b : P2)
    (i2y : (Ann ∩ g ⁻¹' (f '' Ann)) ∩ Q₀ = {a})
    (i2z : (Ann ∩ f ⁻¹' (g '' Ann)) ∩ Q₀ = {b})
    (agL : ∃ i, Disjoint (C.pieces i) Rim)
    (abp : ∀ x ∈ Ann \ frontier Ann, f x ∈ g '' Ann →
      Nonempty (aes e (g '' Ann) (f '' Ann) (f x) false)) :
    ∃ k : P2 → X, e5 e k Ann ∧
      IsEmbedding (fun x : Ann => k x) ∧ MapsTo k Ann R ∧
      EqOn k f (frontier Ann) ∧
      (∀ x ∈ Ann, k x ∈ frontier R ↔ x ∈ frontier Ann) ∧
      Ann ∩ k ⁻¹' (g '' Ann) ⊆ Ann ∩ f ⁻¹' (g '' Ann) ∧
      (∀ x ∈ Ann ∩ k ⁻¹' (g '' Ann), k x = f x) ∧
      Nat.card (ConnectedComponents (Ann ∩ k ⁻¹' (g '' Ann) : Set P2)) <
        Nat.card (ConnectedComponents (Ann ∩ f ⁻¹' (g '' Ann) : Set P2)) ∧
      (∃ W : Set X, IsOpen W ∧ frontier R ⊆ W ∧
        ∀ z ∈ W, z ∈ k '' Ann ↔ z ∈ f '' Ann) ∧
      ∀ (y : X) (boundary : Bool), y ∈ (g '' Ann) ∩ (k '' Ann) →
        aes e (g '' Ann) (f '' Ann) y boundary →
        Nonempty (aes e (g '' Ann) (k '' Ann) y boundary) := by
  classical
  have apy : ∀ x ∈ Ann, ∀ y ∈ Ann, f x = g y → (x ∈ Rim ↔ y ∈ Rim) := by
    intro x hx y hy hxy
    change (depth 8 x = -1 ∨ depth 8 x = 1) ↔ (depth 8 y = -1 ∨ depth 8 y = 1)
    rw [← bzm,← bzm,
      ← aBq x hx,← aQQ y hy,hxy]
  obtain ⟨i,j,n,m,P,Q,hPi,hP,hQi,hQ,hPb,hQb,csv,bt4,b5o,cVt,himage,
    _,kO⟩ := acpJ
      C D apy a b i2y i2z agL
  have c4A : closure P.inside ⊆ interior Ann := by
    rw [dYt (by norm_num : 2 * (1 : ℝ) < 8)]
    exact b5o
  have ccC : closure Q.inside ⊆ interior Ann := by
    rw [dYt (by norm_num : 2 * (1 : ℝ) < 8)]
    exact cVt
  have hQC : Qc (Q.boundary ℝ) := hQb.symm ▸ (D.topology j).1
  have hPC : Qc (P.boundary ℝ) := hPb.symm ▸ (C.topology i).1
  have mJS : IsConnected (Q.boundary ℝ) := hQb.symm ▸ (D.topology j).2.1
  have iOY : MapsTo f (Q.boundary ℝ) (interior R) := by
    intro x hx
    have aJB := ccC (bt4.1 hx)
    rw [← self_sdiff_frontier]
    exact ⟨hfR (interior_subset aJB),fun hh =>
      ((aBq x (interior_subset aJB)).mp hh).2 aJB⟩
  have mJT : IsClosed ((Ann ∩ f ⁻¹' (g '' Ann)) \ Q.boundary ℝ) := by
    rw [hQb]
    exact D.gSn j
  have mJU : IsClosed ((Ann ∩ g ⁻¹' (f '' Ann)) \ P.boundary ℝ) := by
    rw [hPb]
    exact C.gSn i
  have mJV (x : P2) (hx : x ∈ Q.boundary ℝ) :
      Nonempty (aes e (f '' Ann) (g '' Ann) (f x) false) := by
    have aJB := ccC (bt4.1 hx)
    obtain ⟨y,hy,hyx⟩ := himage.symm.subset ⟨x,hx,rfl⟩
    obtain ⟨H⟩ := abp x ⟨interior_subset aJB,
      fun hh => hh.2 aJB⟩ ⟨y,interior_subset (c4A (csv.1 hy)),hyx⟩
    exact ⟨H.swap⟩
  obtain ⟨T⟩ := qTq he dJr
    dJr hf hg hfi hgi hfR hgR hQC hPC mJS
    (bt4.1.trans ccC) (csv.1.trans c4A) himage.symm iOY
    mJT mJU mJV (L := 8) (d := 1) (by norm_num) (by norm_num)
  obtain ⟨bjM,bKd,hinner⟩ := T.qTr Q P hQ hQi hP hPi
    rfl rfl ccC c4A kO
  have h5J : MapsTo g (closure T.cVu.inner.inside) (interior R) := by
    intro x hx
    have aJB := bKd (subset_closure (T.cVu.nested hx))
    rw [← self_sdiff_frontier]
    exact ⟨hgR (interior_subset aJB),fun hh =>
      ((aQQ x (interior_subset aJB)).mp hh).2 aJB⟩
  obtain ⟨J,hJ,hJs⟩ := duB
  let := D.dtC
  have hcover : ⋃ i, D.pieces i = J.space ∩ f ⁻¹' (g '' Ann) := by
    rw [hJs]
    exact D.cover.symm.trans D.bcY
  obtain ⟨k,hk,hki,hkR,aas,cW,kZ,hsource,hcount,mD⟩ :=
    qTs hR he J hJ T.depth_pos T.a7g T.ciW
      T.cVu f g dJr (hJs.symm ▸ hf) hg (hJs.symm ▸ hfi) hgi
      (hJs.symm ▸ hfR) (by simpa only [hJs] using aBq)
      (by simpa only [hJs] using bjM) (bKd.trans interior_subset) h5J
      T.iG T.iG_PL T.iG_interior T.iG_fibers (hJs.symm ▸ hinner)
      T.keP (hJs.symm ▸ T.keQ) T.keR T.keS D.pieces
      (fun i => (D.topology i).1.isClosed) D.disjoint hcover (fun i => (D.topology i).2.1)
  rw [hJs] at hk hki hkR aas cW kZ hsource hcount mD
  have hagree := qTt
    (T.ciW.outer.aK1
      T.ciW.aN9 T.ciW.aOa).isCompact bjM
    (subset_closure : T.ciW.outer.inside ⊆ closure T.ciW.outer.inside)
    hf.continuousOn hk.continuousOn aBq kZ aas
  refine ⟨k,hk,hki,hkR,cW,kZ,?_,?_,hcount,hagree,mD⟩
  · rw [hsource]
    exact sdiff_subset
  · intro x hx
    have hh := hsource.subset hx
    exact aas ⟨hh.1.1,hh.2⟩
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem acjB
    {w : ℝ} (hw : 0 < w) {g : P2 → P2}
    (hg : fF g (Icc (-w) w ×ˢ I))
    (hi : InjOn g (Icc (-w) w ×ˢ I))
    (hcenter : ∀ t ∈ I, g (0,t) = (t,0))
    (hzero : ∀ p ∈ Icc (-w) w ×ˢ I, (g p).2 = 0 ↔ p.1 = 0) :
    ((∀ p ∈ Ioc (0 : ℝ) w ×ˢ I, 0 < (g p).2) ∧
      (∀ p ∈ Ico (-w) 0 ×ˢ I, (g p).2 < 0)) ∨
    ((∀ p ∈ Ioc (0 : ℝ) w ×ˢ I, (g p).2 < 0) ∧
      (∀ p ∈ Ico (-w) 0 ×ˢ I, 0 < (g p).2)) := by
  have hp : Ioc (0 : ℝ) w ×ˢ I ⊆ Icc (-w) w ×ˢ I := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩
  have hn : Ico (-w) 0 ×ˢ I ⊆ Icc (-w) w ×ˢ I := by
    intro p hp
    exact ⟨⟨hp.1.1, by linarith [hp.1.2]⟩, hp.2⟩
  have ju : ContinuousOn (fun p ↦ (g p).2) (Icc (-w) w ×ˢ I) :=
    continuous_snd.comp_continuousOn hg.continuousOn
  have hpos := (isPreconnected_Ioc.prod isPreconnected_Icc).mapsTo_Ioi_or_Iio
    (ju.mono hp) (fun p hp' h ↦ (ne_of_gt hp'.1.1) ((hzero p (hp hp')).mp h))
  have hneg := (isPreconnected_Ico.prod isPreconnected_Icc).mapsTo_Ioi_or_Iio
    (ju.mono hn) (fun p hp' h ↦ (ne_of_lt hp'.1.2) ((hzero p (hn hp')).mp h))
  have hmid : (0, (1 / 2 : ℝ)) ∈ interior (Icc (-w) w ×ˢ I) := by
    rw [interior_prod_eq, interior_Icc, interior_Icc]
    constructor
    · exact ⟨neg_neg_of_pos hw, hw⟩
    · norm_num
  have iWq := hg.ciM rfl hi hmid
  rw [hcenter (1 / 2) (by norm_num)] at iWq
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ iWq
  have hex (s : ℝ) (hs : |s| < r) :
      ∃ p ∈ Icc (-w) w ×ˢ I, (g p).2 = s := by
    have iJ : ((1 / 2 : ℝ), s) ∈ ball ((1 / 2 : ℝ), 0) r := by
      simpa only [mem_ball, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero,
        sub_zero, max_eq_right (abs_nonneg s)] using hs
    obtain ⟨p, hp', hv⟩ := interior_subset (hball iJ)
    exact ⟨p, hp', congrArg Prod.snd hv⟩
  obtain ⟨p, hp', aVM⟩ := hex (r / 2) (by rw [abs_of_pos (half_pos hr)]; exact half_lt_self hr)
  obtain ⟨q, hq', a9a⟩ := hex (-(r / 2)) (by
    rw [abs_neg, abs_of_pos (half_pos hr)]
    exact half_lt_self hr)
  have hpv : 0 < (g p).2 := aVM.symm ▸ half_pos hr
  have hqv : (g q).2 < 0 := a9a.symm ▸ neg_neg_of_pos (half_pos hr)
  have hpn : p.1 ≠ 0 := fun hh ↦ (ne_of_gt hpv) ((hzero p hp').mpr hh)
  have hqn : q.1 ≠ 0 := fun hh ↦ (ne_of_lt hqv) ((hzero q hq').mpr hh)
  rcases hpos with hpos | hpos <;> rcases hneg with hneg | hneg
  · exfalso
    rcases lt_or_gt_of_ne hqn with hq | hq
    · exact (not_lt_of_ge hqv.le) (hneg ⟨⟨hq'.1.1, hq⟩, hq'.2⟩)
    · exact (not_lt_of_ge hqv.le) (hpos ⟨⟨hq, hq'.1.2⟩, hq'.2⟩)
  · exact Or.inl ⟨fun _ hp' ↦ hpos hp', fun _ hp' ↦ hneg hp'⟩
  · exact Or.inr ⟨fun _ hp' ↦ hpos hp', fun _ hp' ↦ hneg hp'⟩
  · exfalso
    rcases lt_or_gt_of_ne hpn with hp | hp
    · exact (not_lt_of_ge hpv.le) (hneg ⟨⟨hp'.1.1, hp⟩, hp'.2⟩)
    · exact (not_lt_of_ge hpv.le) (hpos ⟨⟨hp, hp'.1.2⟩, hp'.2⟩)
theorem acjC
    {w : ℝ} (hw : 0 < w) {g : P2 → P2}
    (hg : fF g (Icc (-w) w ×ˢ I))
    (hi : InjOn g (Icc (-w) w ×ˢ I))
    (hcenter : ∀ t ∈ I, g (0,t) = (t,0))
    (hzero : ∀ p ∈ Icc (-w) w ×ˢ I, (g p).2 = 0 ↔ p.1 = 0) :
    ∃ b : Bool,
      (∀ p ∈ Ioc (0 : ℝ) w ×ˢ I, 0 < aht.aAr.sign b * (g p).2) ∧
      (∀ p ∈ Ico (-w) 0 ×ˢ I, aht.aAr.sign b * (g p).2 < 0) := by
  rcases acjB hw hg hi hcenter hzero with ⟨hp, hn⟩ | ⟨hp, hn⟩
  · exact ⟨false, by simpa [aht.aAr.sign] using hp,
      by simpa [aht.aAr.sign] using hn⟩
  · exact ⟨true, by simpa [aht.aAr.sign] using hp,
      by simpa [aht.aAr.sign] using hn⟩
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aht
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem aclC {r : ℝ} (hr : 0 < r) : IsConnected (akT r) := by
  have h := ((isConnected_Ioo (show -r < r by linarith)).prod
    (isConnected_Ioo (show -r < r by linarith))).prod
    (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1))
  simpa only [akT,bbB,interior_prod_eq,interior_Icc] using h
theorem aclD {r : ℝ} (hr : 0 < r) : ((0,0),0) ∈ akT r := by
  simp only [akT,bbB,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo,mem_Icc]
  exact ⟨⟨⟨by linarith,hr⟩,⟨by linarith,hr⟩⟩,le_rfl,zero_le_one⟩
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
theorem af0.aclc
    (U : af0 e R W S T C D f₀ f₁)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    IsConnected (U.map '' akT r) :=
  (aclC hr).image U.map
    (U.pl.continuousOn.mono ((d0B r).trans (bHl hr1)))
theorem af0.acld
    (U : af0 e R W S T C D f₀ f₁)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ((U.map '' akT r) ∩ frontier R).Nonempty := by
  have h0 := aclD hr
  exact ⟨U.map ((0,0),0),⟨((0,0),0),h0,rfl⟩,
    (U.brS _ (bHl hr1 (d0B r h0))).mpr (Or.inl rfl)⟩
end PoincareMT.aY.dO.Annuli.aht
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aht.aAr
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
theorem ndV {r : ℝ} (hr : 0 ≤ r) (z : P2) :
    z ∈ frontier (bbB r) ↔
      z.1 ∈ Icc (-r) r ∧ z.2 ∈ Icc (-r) r ∧
      (z.1 = -r ∨ z.1 = r ∨ z.2 = -r ∨ z.2 = r) := by
  simp only [bbB,frontier_prod_eq,isClosed_Icc.closure_eq,
    frontier_Icc (by linarith : -r ≤ r)]
  simp only [mem_union,mem_prod,mem_insert_iff,mem_singleton_iff,mem_Icc]
  constructor
  · rintro (⟨hx,h | h⟩ | ⟨h | h,hy⟩) <;> subst_vars <;>
      simp_all only <;> aesop
  · rintro ⟨hx,hy,h | h | h | h⟩
    · exact Or.inr ⟨Or.inl h,hy⟩
    · exact Or.inr ⟨Or.inr h,hy⟩
    · exact Or.inl ⟨hx,Or.inl h⟩
    · exact Or.inl ⟨hx,Or.inr h⟩
private theorem rx7 {r δ x : ℝ} (hδr : δ ≤ r) (b : Bool)
    (hx : sign b * x ∈ Icc (r - δ) r) : x ∈ Icc (-r) r := by
  cases b <;> simp only [sign,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul] at hx
  all_goals exact ⟨by linarith [hx.1,hx.2],by linarith [hx.1,hx.2]⟩
private theorem rx8 {r x : ℝ} (b : Bool)
    (hx : sign b * x = r) : x = -r ∨ x = r := by
  cases b <;> simp only [sign,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul] at hx
  · exact Or.inr hx
  · exact Or.inl (by linarith)
theorem rx2 {r δ : ℝ} (hδ : 0 ≤ δ) (hδr : δ ≤ r)
    (i : Bool × Bool) : footprint r δ i ⊆ frontier (bbB r) := by
  intro z hz
  apply (ndV (hδ.trans hδr) z).mpr
  refine ⟨rx7 hδr i.1 hz.1,rx7 hδr i.2 hz.2.1,?_⟩
  rcases hz.2.2 with h | h
  · rcases rx8 i.1 h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (rx8 i.2 h))
theorem ejY {r δ : ℝ} (hδ : 0 ≤ δ) (hδr : δ ≤ r)
    (i : Bool × Bool) : rE r δ i ⊆ arn r :=
  prod_mono (rx2 hδ hδr i) Subset.rfl
theorem rxX {r δ : ℝ} (hδ : 0 ≤ δ) (hδr : δ ≤ r)
    (i : Bool × Bool) : MapsTo (bEl r i) (parameter δ) (arn r) := by
  intro p hp
  exact ejY hδ hδr i
    ((i15 hδ i).subset (mem_image_of_mem _ hp))
private theorem rx9 (b c : Bool) {x : ℝ}
    (hb : 0 < sign b * x) (hc : 0 < sign c * x) : b = c := by
  cases b <;> cases c <;> simp only [sign,Bool.false_eq_true,if_false,if_true,
    one_mul,neg_one_mul] at hb hc <;> first | rfl | linarith
theorem aclW {r δ : ℝ} (hδr : δ < r) :
    Pairwise (fun i j : Bool × Bool => Disjoint (footprint r δ i) (footprint r δ j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro z hi hj
  apply hij
  exact Prod.ext
    (rx9 i.1 j.1 (x := z.1) (by linarith [hi.1.1]) (by linarith [hj.1.1]))
    (rx9 i.2 j.2 (x := z.2) (by linarith [hi.2.1.1]) (by linarith [hj.2.1.1]))
theorem aclX {r δ : ℝ} (hδr : δ < r) :
    Pairwise (fun i j : Bool × Bool => Disjoint (rE r δ i) (rE r δ j)) := by
  intro i j hij
  exact disjoint_left.mpr (fun z hi hj =>
    disjoint_left.mp (aclW hδr hij) hi.1 hj.1)
theorem aclF {r δ : ℝ} (hδ : 0 ≤ δ) (hδr : δ < r)
    (i : Bool × Bool) {s : ℝ} (hs : s ∈ Icc (-δ) δ) :
    (bpI r i s).2 = (bpI r i s).1 ↔ i.1 = i.2 ∧ s = 0 := by
  have h := gY0 (r := r) hδ (false,false) hs
  have hx : 0 < r - max 0 s := by
    have hh := h.1.1
    simp only [bpI,sign,if_false,one_mul,Bool.false_eq_true] at hh
    linarith
  have hy : 0 < r + s - max 0 s := by
    have hh := h.2.1.1
    simp only [bpI,sign,if_false,one_mul,Bool.false_eq_true] at hh
    linarith
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> simp only [bpI,sign,Bool.false_eq_true,if_false,if_true,
    one_mul,neg_one_mul,true_and,false_and,Bool.true_eq_false]
  all_goals constructor <;> intro heq <;> first | contradiction | linarith
theorem aclG {r δ : ℝ} (hδ : 0 ≤ δ) (hδr : δ < r)
    (i : Bool × Bool) {s : ℝ} (hs : s ∈ Icc (-δ) δ) :
    (bpI r i s).2 = -(bpI r i s).1 ↔ i.1 ≠ i.2 ∧ s = 0 := by
  have h := gY0 (r := r) hδ (false,false) hs
  have hx : 0 < r - max 0 s := by
    have hh := h.1.1
    simp only [bpI,sign,if_false,one_mul,Bool.false_eq_true] at hh
    linarith
  have hy : 0 < r + s - max 0 s := by
    have hh := h.2.1.1
    simp only [bpI,sign,if_false,one_mul,Bool.false_eq_true] at hh
    linarith
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> simp only [bpI,sign,Bool.false_eq_true,if_false,if_true,
    one_mul,neg_one_mul,true_and,false_and,Bool.true_eq_false,
    ne_eq,not_false_eq_true,not_true_eq_false,neg_neg]
  all_goals constructor <;> intro heq <;> first | contradiction | linarith
end PoincareMT.aY.dO.Annuli.aht.aAr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aht
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
theorem af0.rxS
    (U : af0 e R W S T C D f₀ f₁)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Nonempty (adW e (U.map '' aS6 r)
      (U.map '' arn r ∪ U.map '' ends r)) := by
  obtain ⟨hpl, hi, _⟩ := af0.ej0 U hr hr1
  have h := bUI (rxR hr)
    (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]) : C3 ≃L[ℝ] V3)
    hpl Subset.rfl hi
  simpa only [image_union] using h
theorem af0.aclp
    (U : af0 e R W S T C D f₀ f₁)
    {r : ℝ} (hr1 : r ≤ 1) :
    (U.map '' aS6 r) ∩ frontier R = U.map '' ends r := by
  ext x
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,hf⟩
    exact ⟨z,⟨hz.1,(U.brS z (bHl hr1 hz)).mp hf⟩,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,rxT hz,rfl⟩,
      (U.brS z (bHl hr1 (rxT hz))).mpr hz.2⟩
theorem af0.krn
    (U : af0 e R W S T C D f₀ f₁)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (U.map '' aS6 r) \ (U.map '' arn r) = U.map '' akT r := by
  have hi := (af0.ej0 U hr hr1).2.1
  rw [← aht.krn r]
  simpa only [inter_eq_right.mpr (b3Q r)] using
    (hi.image_sdiff (t := arn r)).symm
theorem af0.rxU
    (U : af0 e R W S T C D f₀ f₁)
    (he : j3 e R) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    IsOpen ((Subtype.val : R → X) ⁻¹' (U.map '' akT r)) := by
  obtain ⟨b⟩ := af0.rxS U hr hr1
  have hc := (af0.ej0 U hr hr1).1.continuousOn
  have ayS : Qc (U.map '' arn r) :=
    (aclq r).image_of_continuousOn (hc.mono (b3Q r))
  have hBR : U.map '' aS6 r ⊆ R := by
    rintro _ ⟨z,hz,rfl⟩
    exact U.cwC (bHl hr1 hz)
  have cW : frontier (U.map '' aS6 r) ⊆
      frontier R ∪ U.map '' arn r := by
    rw [b.frontier_eq]
    rintro x (hx | hx)
    · exact Or.inr hx
    · exact Or.inl ((af0.aclp U hr1).symm.subset hx).2
  have h := he.gQI b.aJn
    hBR ayS.isClosed cW
  rwa [af0.krn U hr hr1] at h
theorem af0.dKq
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qc R) (he : j3 e R)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Qc (R \ U.map '' akT r) := by
  obtain ⟨V,hV,hVe⟩ := isOpen_induced_iff.mp
    (af0.rxU U he hr hr1)
  have hset : R \ U.map '' akT r = R \ V := by
    ext x
    constructor
    · rintro ⟨hx,hn⟩
      exact ⟨hx,fun hv => hn ((Set.ext_iff.mp hVe ⟨x,hx⟩).mp hv)⟩
    · rintro ⟨hx,hn⟩
      exact ⟨hx,fun hv => hn ((Set.ext_iff.mp hVe ⟨x,hx⟩).mpr hv)⟩
  rw [hset]
  exact hR.diff hV
theorem af0.ejZ
    (U : af0 e R W S T C D f₀ f₁)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (U.map '' aS6 r) \ (U.map '' akT r) = U.map '' arn r := by
  have hi := (af0.ej0 U hr hr1).2.1
  rw [← aht.ejZ r]
  simpa only [inter_eq_right.mpr (d0B r)] using
    (hi.image_sdiff (t := akT r)).symm
theorem af0.rxL
    (U : af0 e R W S T C D f₀ f₁)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    closure (U.map '' akT r) = U.map '' aS6 r := by
  obtain ⟨b⟩ := af0.rxS U hr hr1
  have hc : IsClosed (U.map '' aS6 r) :=
    ((i19 r).image_of_continuousOn
      (af0.ej0 U hr hr1).1.continuousOn).isClosed
  have hsub : interior (U.map '' aS6 r) ⊆ U.map '' akT r := by
    rw [← af0.krn U hr hr1]
    intro x hx
    refine ⟨interior_subset hx, ?_⟩
    intro hz
    exact (b.frontier_eq.symm.subset (Or.inl hz)).2 hx
  apply Subset.antisymm
  · exact closure_minimal (image_mono (d0B r)) hc
  · rw [← b.aJn]
    exact closure_mono hsub
theorem af0.ndS
    (U : af0 e R W S T C D f₀ f₁)
    (he : j3 e R) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    frontier ((Subtype.val : R → X) ⁻¹' (R \ U.map '' akT r)) =
      (Subtype.val : R → X) ⁻¹' (U.map '' arn r) := by
  have hUR : U.map '' akT r ⊆ R := by
    rintro _ ⟨z,hz,rfl⟩
    exact U.cwC (bHl hr1 (d0B r hz))
  rw [rxV hUR
    (af0.rxU U he hr hr1)
    (af0.rxL U hr hr1),
    af0.ejZ U hr hr1]
end PoincareMT.aY.dO.Annuli.aht
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aht
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
theorem af0.aclg
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁) (he : j3 e R)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {z : C3} (hz : z ∈ arn r) :
    ∃ H : Qa X C3,
      U.map z ∈ H.source ∧ H.target = interior (alF.box 1) ∧
      H (U.map z) = 0 ∧
      (∀ i,
        k7 ((e i).symm.trans H) ((e i).symm.trans H).source ∧
        k7 (H.symm.trans (e i)) (H.symm.trans (e i)).source) ∧
      ((H.source ⊆ interior R ∧
        ∀ x ∈ H.source, x ∈ U.map '' arn r ↔ (H x).2 = 0) ∨
       ((∀ x ∈ H.source, x ∈ R ↔ 0 ≤ (H x).1.1) ∧
        ∀ x ∈ H.source, x ∈ U.map '' arn r ↔
          0 ≤ (H x).1.1 ∧ (H x).2 = 0)) := by
  obtain ⟨P, Q, V, hP, rxM, hV, hzV, hlocal, fq⟩ :=
    aclh hr hz
  have i18 : P ⊆ iG := rxM.trans ((b3Q r).trans (bHl hr1))
  have iS6 : z ∈ iG := bHl hr1 (b3Q r hz)
  have hzP : z ∈ P := (hlocal z hzV).mp hz
  obtain ⟨O, hO, bnl⟩ := U.embedding.isInducing.isOpen_iff.mp
    (hV.preimage (continuous_subtype_val : Continuous (Subtype.val : iG → C3)))
  have gvf (w : C3) (hw : w ∈ iG) : U.map w ∈ O ↔ w ∈ V :=
    Set.ext_iff.mp bnl ⟨w, hw⟩
  have rxN (x : X) (hx : x ∈ O) :
      x ∈ U.map '' arn r ↔ x ∈ U.map '' P := by
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, (hlocal w ((gvf w (bHl hr1 (b3Q r hw))).mp hx)).mp hw, rfl⟩
    · exact fun hxP => image_mono rxM hxP
  obtain ⟨H, hH, eVv⟩ := hP.aXz
    (ContinuousLinearEquiv.ofFinrankEq (by simp) : P2 ≃L[ℝ] V2)
  obtain ⟨g, hg, ag6⟩ := hH.symm
  have hgP : MapsTo g Disk P := by
    intro x hx
    rw [← ag6 ⟨x, hx⟩]
    exact (H.symm ⟨x, hx⟩).property
  have hgi : InjOn g Disk := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.symm.injective (Subtype.ext
      ((ag6 ⟨x, hx⟩).trans (hxy.trans (ag6 ⟨y, hy⟩).symm))))
  have ax9 : g '' Disk = P := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hgP hx
    · intro w hw
      refine ⟨H ⟨w, hw⟩, (H ⟨w, hw⟩).property, ?_⟩
      rw [← ag6, H.symm_apply_apply]
  have hgr (x : Disk) : g x ∈ Q ↔ (x : V2) ∈ sphere 0 1 := by
    rw [← ag6 x, eVv, H.apply_symm_apply, frontier_closedBall _ one_ne_zero]
  have hj : e5 e (U.map ∘ g) Disk := by
    obtain ⟨K, hK, hKs, hKf⟩ := hg
    rw [← hKs]
    exact U.pl.afH K hK ⟨K, hK, rfl, hKf⟩
      (fun _ hx => i18 (hgP (hKs.subset hx)))
  have acli : InjOn U.map iG := fun x hx y hy hxy =>
    congrArg Subtype.val (U.embedding.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  have hji : InjOn (U.map ∘ g) Disk := acli.comp hgi (fun _ hx => i18 (hgP hx))
  have bQV : IsEmbedding (fun x : Disk => (U.map ∘ g) x) :=
    (hj.continuousOn.domRestrict.isClosedEmbedding
      (fun x y hxy => Subtype.ext (hji x.property y.property hxy))).isEmbedding
  have hjR : MapsTo (U.map ∘ g) Disk R := fun _ hx => U.cwC (i18 (hgP hx))
  have brJ (x : Disk) (hx : (U.map ∘ g) x ∈ O) :
      (U.map ∘ g) x ∈ frontier R ↔ (x : V2) ∈ sphere 0 1 := by
    exact (U.brS (g x) (i18 (hgP x.property))).trans
      ((fq (g x) (hgP x.property) ((gvf _ (i18 (hgP x.property))).mp hx)).symm.trans
        (hgr x))
  let w : Disk := H ⟨z, hzP⟩
  have hw : (U.map ∘ g) w = U.map z := by
    change U.map (g (H ⟨z, hzP⟩)) = _
    rw [← ag6, H.symm_apply_apply]
  obtain ⟨B, hwB, hBO, hBt, hBw, dtD, hpair⟩ :=
    aclj he hj bQV hjR hO brJ
      w (hw.symm ▸ (gvf z iS6).mpr hzV)
  have himage : (U.map ∘ g) '' Disk = U.map '' P := by rw [image_comp, ax9]
  refine ⟨B, hw ▸ hwB, hBt, hw ▸ hBw, dtD, ?_⟩
  rcases hpair with ⟨lU, adH⟩ | ⟨wD, adH⟩
  · exact Or.inl ⟨lU, fun x hx => (rxN x (hBO hx)).trans
      (himage ▸ adH x hx)⟩
  · exact Or.inr ⟨wD, fun x hx => (rxN x (hBO hx)).trans
      (himage ▸ adH x hx)⟩
end PoincareMT.aY.dO.Annuli.aht
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aht
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
noncomputable def dvA (r : ℝ) : P2 →ᴬ[ℝ] P2 :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (r • ContinuousLinearMap.snd ℝ ℝ ℝ)).toContinuousAffineMap
private theorem ndQ {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    MapsTo (dvA r) source source := by
  intro p hp
  exact ⟨hp.1, ⟨by change -1 ≤ r * p.2; nlinarith [hp.2.1],
    by change r * p.2 ≤ 1; nlinarith [hp.2.2]⟩⟩
private theorem rxO (r : ℝ) :
    fF (dvA r) source := by
  have h := (aa2 (by norm_num : (0 : ℝ) < 1)).prod
    (aa2 (by norm_num : (-1 : ℝ) < 1))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := h
  exact ⟨K, hK, hKs, K.wY (dvA r)⟩
private theorem aclk {r : ℝ} (hr : 0 < r) :
    Function.Injective (dvA r) := by
  intro p q h
  have h₁ := congrArg (fun z : P2 => z.1) h
  have h₂ := congrArg (fun z : P2 => z.2) h
  change p.1 = q.1 at h₁
  change r * p.2 = r * q.2 at h₂
  exact Prod.ext h₁ (mul_left_cancel₀ hr.ne' h₂)
private theorem ndR (r : ℝ) (b : Bool) (p : P2) :
    aIu b (dvA r p) =
      bus r (aIu b p) := by
  cases b <;> simp [aIu, dvA, fwz]
theorem acll {r : ℝ} (hr : 0 < r) :
    bus r '' iG = aS6 r := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨⟨by change -r ≤ r * z.1.1; nlinarith [hz.1.1.1],
      by change r * z.1.1 ≤ r; nlinarith [hz.1.1.2]⟩,
      ⟨by change -r ≤ r * z.1.2; nlinarith [hz.1.2.1],
      by change r * z.1.2 ≤ r; nlinarith [hz.1.2.2]⟩⟩, hz.2⟩
  · intro z hz
    refine ⟨((z.1.1 / r, z.1.2 / r), z.2), ?_, ?_⟩
    · refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hz.2⟩
      · exact (le_div_iff₀ hr).mpr (by simpa using hz.1.1.1)
      · exact (div_le_iff₀ hr).mpr (by simpa using hz.1.1.2)
      · exact (le_div_iff₀ hr).mpr (by simpa using hz.1.2.1)
      · exact (div_le_iff₀ hr).mpr (by simpa using hz.1.2.2)
    · simp only [fwz, mul_div_cancel₀ _ hr.ne']
theorem aclm {r : ℝ} (hr : 0 < r) :
    bus r '' akT 1 = akT r := by
  have hopen (s : ℝ) (z : C3) : z ∈ akT s ↔
      ((-s < z.1.1 ∧ z.1.1 < s) ∧ (-s < z.1.2 ∧ z.1.2 < s)) ∧
        z.2 ∈ Icc 0 1 := by
    simp only [akT, bbB, interior_prod_eq, interior_Icc, mem_prod, mem_Ioo]
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    rw [hopen] at hz ⊢
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hz.2⟩
    · change -r < r * z.1.1
      nlinarith [hz.1.1.1]
    · change r * z.1.1 < r
      nlinarith [hz.1.1.2]
    · change -r < r * z.1.2
      nlinarith [hz.1.2.1]
    · change r * z.1.2 < r
      nlinarith [hz.1.2.2]
  · intro z hz
    rw [hopen] at hz
    refine ⟨((z.1.1 / r, z.1.2 / r), z.2), ?_, ?_⟩
    · rw [hopen]
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hz.2⟩
      · exact (lt_div_iff₀ hr).mpr (by simpa using hz.1.1.1)
      · exact (div_lt_iff₀ hr).mpr (by simpa using hz.1.1.2)
      · exact (lt_div_iff₀ hr).mpr (by simpa using hz.1.2.1)
      · exact (div_lt_iff₀ hr).mpr (by simpa using hz.1.2.2)
    · simp only [fwz, mul_div_cancel₀ _ hr.ne']
private theorem rxP (r : ℝ) :
    dvA r '' arm 0 = arm 0 := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq.1, by change r * q.2 = 0; rw [show q.2 = 0 from hq.2, mul_zero]⟩
  · intro hp
    refine ⟨p, hp, Prod.ext rfl ?_⟩
    change r * p.2 = p.2
    rw [show p.2 = 0 from hp.2, mul_zero]
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
private theorem rxQ
    (U : af0 e R W S T C D f₀ f₁)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (b : Bool) (V : Set P2) (f : P2 → X) (c : P2 → P2)
    (hc : MapsTo c source V)
    (aer : ∀ p ∈ source, f (c p) = U.map (aIu b p))
    (hpre : V ∩ f ⁻¹' (U.map '' iG) = c '' source) :
    V ∩ f ⁻¹' ((U.map ∘ bus r) '' iG) =
      (c ∘ dvA r) '' source := by
  have hm := f83 hr.le hr1
  ext x
  constructor
  · rintro ⟨hx, z, hz, hzv⟩
    obtain ⟨p, hp, rfl⟩ := hpre.subset ⟨hx, bus r z, hm hz, hzv⟩
    have heq : aIu b p = bus r z :=
      congrArg Subtype.val (U.embedding.injective
        (a₁ := ⟨_, brU b hp⟩) (a₂ := ⟨_, hm hz⟩)
        ((aer p hp).symm.trans hzv.symm))
    have hp2 : p.2 = r * z.1.1 := by
      simpa only [aIu, fwz] using congrArg (fun w : C3 => w.1.1) heq
    refine ⟨(p.1, z.1.1), ⟨hp.1, hz.1.1⟩, ?_⟩
    exact congrArg c (Prod.ext rfl hp2.symm)
  · rintro ⟨p, hp, rfl⟩
    refine ⟨hc (ndQ hr hr1 hp), aIu b p,
      brU b hp, ?_⟩
    change U.map (bus r (aIu b p)) =
      f (c (dvA r p))
    rw [aer _ (ndQ hr hr1 hp), ndR]
theorem af0.acln
    (U : af0 e R W S T C D f₀ f₁)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ V : af0 e R W S T C D f₀ f₁,
      V.map = U.map ∘ bus r ∧
      V.first = U.first ∘ dvA r ∧
      V.second = U.second ∘ dvA r ∧
      V.map '' iG = U.map '' aS6 r := by
  let sc := dvA r
  let tc := bus r
  have c02 := ndQ hr hr1
  have cHH := f83 hr.le hr1
  let : CompactSpace source := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let : CompactSpace iG := isCompact_iff_compactSpace.mp
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
  have hse : IsEmbedding (fun p : source => (⟨sc p, c02 p.property⟩ : source)) :=
    (((sc.continuous.comp continuous_subtype_val).subtype_mk _).isClosedEmbedding
      (fun p q h => Subtype.ext (aclk hr (congrArg Subtype.val h)))).isEmbedding
  have hte : IsEmbedding (fun p : iG => (⟨tc p, cHH p.property⟩ : iG)) :=
    (((tc.continuous.comp continuous_subtype_val).subtype_mk _).isClosedEmbedding
      (fun p q h => Subtype.ext (mSk hr.ne'
        (congrArg Subtype.val h)))).isEmbedding
  let V : af0 e R W S T C D f₀ f₁ := {
    first := U.first ∘ sc
    second := U.second ∘ sc
    map := U.map ∘ tc
    cVp := U.cVp.comp (rxO r) c02
    cVq := U.cVq.comp (rxO r) c02
    dgz := U.dgz.comp hse
    dgA := U.dgA.comp hse
    ciU := U.ciU.comp c02
    cEi := U.cEi.comp c02
    pl := abpN U.pl hr.le hr1
    embedding := U.embedding.comp hte
    cwC := U.cwC.comp cHH
    dX4 := U.dX4.comp cHH
    cwD := fun p hp => (U.cwD _ (c02 hp)).trans
      (congrArg U.map (ndR r false p))
    cEj := fun p hp => (U.cEj _ (c02 hp)).trans
      (congrArg U.map (ndR r true p))
    d0w := rxQ U hr hr1 false S f₀ U.first
      U.ciU U.cwD U.d0w
    d0x := rxQ U hr hr1 true T f₁ U.second
      U.cEi U.cEj U.d0x
    b3j := by rw [image_comp, rxP]; exact U.b3j
    ciV := by rw [image_comp, rxP]; exact U.ciV
    cVr := fun z hz => (U.cVr _ (cHH hz)).trans
      ⟨mul_left_cancel₀ hr.ne', fun h => congrArg (fun a => r * a) h⟩
    cVs := fun z hz => (U.cVs _ (cHH hz)).trans (by
      change r * z.1.2 = -(r * z.1.1) ↔ z.1.2 = -z.1.1
      rw [← mul_neg]
      exact ⟨mul_left_cancel₀ hr.ne', fun h => congrArg (fun a => r * a) h⟩)
    brS := fun z hz => U.brS _ (cHH hz) }
  refine ⟨V, rfl, rfl, rfl, ?_⟩
  change (U.map ∘ bus r) '' iG = _
  rw [image_comp, acll hr]
theorem af0.aclo
    (U V : af0 e R W S T C D f₀ f₁)
    {r : ℝ} (hr : 0 < r)
    (hmap : V.map = U.map ∘ bus r) :
    V.map '' akT 1 = U.map '' akT r := by
  rw [hmap, image_comp, aclm hr]
theorem af0.ackp
    (U : af0 e R W S T C D f₀ f₁)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ V : af0 e R W S T C D f₀ f₁,
      V.map = U.map ∘ bus r ∧
      V.first = U.first ∘ dvA r ∧
      V.second = U.second ∘ dvA r ∧
      V.map '' iG = U.map '' aS6 r ∧
      V.map '' akT 1 = U.map '' akT r := by
  obtain ⟨V, hmap, fO, kJ, hclosed⟩ :=
    aht.af0.acln U hr hr1
  exact ⟨V, hmap, fO, kJ, hclosed,
    aht.af0.aclo U V hr hmap⟩
end PoincareMT.aY.dO.Annuli.aht
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ
namespace PoincareMT.aY.aqa
open PoincareMT.aY.dO PoincareMT.aY.dO.afx
local notation "P2" => (ℝ × ℝ)
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem aGT.accA
    {E X ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X]
    {p : ℝ} [Fact (0 < p)] {K : SimplicialComplex ℝ E}
    (M : aGT p K)
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X}
    (he : j3 e R) (cff : IsCompact R) (hR : IsConnected R)
    {S₀ S₁ : Set X} (hS₀ : S₀ ⊆ frontier R) (hS₁ : S₁ ⊆ frontier R)
    (hdis : Disjoint S₀ S₁)
    (x₀ : S₀) (x₁ : S₁)
    (b8b : connectedComponentIn (frontier R) (x₀ : X) = S₀)
    (bY8 : connectedComponentIn (frontier R) (x₁ : X) = S₁)
    (hinj : ∀ x : S₀, Function.Injective (FundamentalGroup.map
      (ContinuousMap.inclusion (hS₀.trans he.closed.frontier_subset)) x))
    (k₀ : Path
      ((ContinuousMap.inclusion (hS₀.trans he.closed.frontier_subset)) x₀)
      ((ContinuousMap.inclusion (hS₁.trans he.closed.frontier_subset)) x₁))
    (hcomm : (FundamentalGroup.map
      (ContinuousMap.inclusion (hS₀.trans he.closed.frontier_subset)) x₀).range.Commensurable
      (((FundamentalGroup.fundamentalGroupMulEquivOfPath k₀.symm).toMonoidHom.comp
        (FundamentalGroup.map
          (ContinuousMap.inclusion (hS₁.trans he.closed.frontier_subset)) x₁)).range))
    (H : K.space ≃ₜ S₀) (F : E → X)
    (hF : e5 e F K.space) (aos : ∀ x : K.space, F x = (H x : X)) :
    ∃ h : (AddCircle p × AddCircle p) ≃ₜ S₀,
      (∀ z : Square p, h (projection p z) = H (M.map z)) ∧
      ∀ side : Bool,
      ∃ (B : Set X) (hBS : B ⊆ S₀) (A : Ann ≃ₜ B) (j : P2 → X),
        IsCompact B ∧ IsClosed B ∧
        e5 e j Ann ∧ (∀ z : Ann, j z = (A z : X)) ∧
        IsOpen ((Subtype.val : frontier R → X) ⁻¹' a6b A) ∧
        (∀ z : Circle, (A (aU1 z) : X) =
          (h (if side then (((p / 2 : ℝ) : AddCircle p),
            AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p (by norm_num)
              (Fact.out : (0 : ℝ) < p).ne' z)
          else (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p (by norm_num)
            (Fact.out : (0 : ℝ) < p).ne' z, ((p / 2 : ℝ) : AddCircle p))) : X)) ∧
        ∃ retract : C(S₀, Circle), (∀ z, retract (eEB A hBS z) = z) ∧
        let marks : Bool → Set X := fun b => if b then S₁ else a6b A
        let core := eEB A hBS
        let alpha := (AddCircle.bGW (4 * (8 : ℝ))).map core.continuous
        ∃ (g : (V1 × V2) → X) (f : C(source, R)),
          e5 e g source ∧ (∀ x : source, g x = (f x : X)) ∧
          (∀ (b : Bool) (u : Q2), g (endpoint b, u) ∈ marks b) ∧
          (∀ b, ¬ (a8s f b).Nullhomotopic) ∧
          ∃ n : ℕ, 0 < n ∧ ∃ (beta : Path x₁ x₁)
            (gamma bzi : ∀ b, C(Q2, marks b)),
            (∀ (b : Bool) (u : Q2), g (endpoint b, u) = (bzi b u : X)) ∧
            (∀ b, Nonempty ((gamma b).Homotopy (bzi b))) ∧
            (∀ s : unitInterval, (gamma false (acZ s) : X) =
              (cW0 alpha n s : X)) ∧
            (∀ s : unitInterval, (gamma true (acZ s) : X) = (beta s : X)) := by
  obtain ⟨h₀, accB⟩ := ncd p M
  let h := h₀.trans H
  have hvalue (z : Square p) : h (projection p z) = H (M.map z) :=
    congrArg H (accB z)
  refine ⟨h, hvalue, ?_⟩
  intro side
  cases side
  · obtain ⟨hf, gMN, B, hBS, A, j, hc, hclosed, hj, hjv, hopen, lP, hrest⟩ :=
      M.ruF he cff hR
        hS₀ hS₁ hdis x₀ x₁ b8b bY8 hinj k₀ hcomm H F hF aos
    have heq : hf = h := by
      apply Homeomorph.ext
      intro x
      obtain ⟨z, rfl⟩ := e5f p x
      exact (gMN z).trans (hvalue z).symm
    rw [heq] at lP
    exact ⟨B, hBS, A, j, hc, hclosed, hj, hjv, hopen, lP, hrest⟩
  · obtain ⟨hs, c9u, B, hBS, A, j, hc, hclosed, hj, hjv, hopen, lP, hrest⟩ :=
      M.swap.ruF he cff hR
        hS₀ hS₁ hdis x₀ x₁ b8b bY8 hinj k₀ hcomm H F hF aos
    have heq : hs = (Homeomorph.prodComm _ _).trans h := by
      apply Homeomorph.ext
      intro x
      obtain ⟨z, rfl⟩ := e5f p x
      rw [c9u]
      exact (hvalue (eEC p z)).symm
    rw [heq] at lP
    exact ⟨B, hBS, A, j, hc, hclosed, hj, hjv, hopen, lP, hrest⟩
end PoincareMT.aY.aqa
end
