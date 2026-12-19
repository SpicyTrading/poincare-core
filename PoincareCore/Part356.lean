/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part350
import PoincareCore.Part349
import PoincareCore.Part353
import PoincareCore.Part351
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => IsCompact
local notation:max "Qe" => NormedAddCommGroup
local notation:max "Qf" => ContDiffOn
local notation:max "Qg" => ContinuousOn
local notation:max "Qh" => NormedSpace
local notation:max "Qi" => PartialDiffeomorph
local notation:max "Qj" => Continuous
local notation:max "Qk" => DifferentiableAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {M : Type*} [Qc M] [ChartedSpace V M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
  {K : oz 3 M}
theorem xas (N : bfV K)
    (coordinate : e8 → M) (Q : ℝ) (hQ : 0 < Q)
    (u : ℝ) (hu : u ≤ 0) (z : e8) (v w : aiK z) :
    Q * oP (K.flow.metric (u / Q)) coordinate z v w =
      (1 + 2 * u) * (Q * oP (K.flow.metric (0 / Q)) coordinate z v w) -
        2 * u * (Q * oP (K.flow.metric ((-1 / 2) / Q))
          coordinate z v w) := by
  have lB : (u / Q) / (1 / (2 * Q)) = 2 * u := by
    field_simp [hQ.ne']
  have kF : -(1 / (2 * Q)) = (-1 / 2) / Q := by ring
  have h := xat N (u / Q)
    (div_nonpos_of_nonpos_of_nonneg hu hQ.le) (1 / (2 * Q)) (by positivity)
    (coordinate z)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z v)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z w)
  rw [lB, kF] at h
  unfold oP
  rw [h, zero_div]
  ring
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.d9
variable {M : Type} [Qc M]
  [ChartedSpace (Qa ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
private theorem lSs {Q : ℝ} (hQ : 0 < Q) :
    (Q ^ (-1 / 2 : ℝ))⁻¹ ^ 2 = Q := by
  rw [← Real.rpow_neg hQ.le, ← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
  norm_num
noncomputable def fmy (N : d9 g)
    (h : RiemannianMetric 3 cZ) (D : aO h)
    (phi : Qi (𝓡 3) (𝓡 3) M cZ ∞)
    (hU : N.carrier ⊆ phi.source)
    (hscalar : 0 < D.aF (phi N.center))
    (lZ : acF N.epsilon 0 (fun z v w =>
      D.aF (phi N.center) * oP h
        (phi ∘ N.cO) z v w)) : d9 h := by
  let patch := N.fWn phi hU
  refine {
    epsilon := N.epsilon
    epsilon_pos := N.epsilon_pos
    aiJ := N.aiJ
    scale := (D.aF (phi N.center)) ^ (-1 / 2 : ℝ)
    iO := Real.rpow_pos_of_pos hscalar _
    center := phi N.center
    connection := D
    aiy := hscalar
    aye := rfl
    carrier := patch.carrier
    rO := patch.rO
    coordinate := patch.pzG
    cO := patch.coordinate
    cO_eq := fun _ => rfl
    acz := patch.av5
    dD := patch.inverse
    aa3 := fun y hy => ⟨mem_univ _, patch.inverse_domain y hy⟩
    dD_left := ?_
    dD_right := ?_
    afX := patch.yF
    lK := patch.coordinate '' (univ ×ˢ ({0} : Set ℝ))
    amF := rfl
    aay := ?_
    abQ := ?_
    aj0 := ?_
  }
  · intro z
    exact patch.aZ1 ⟨mem_univ _, z.2.property⟩
  · intro y hy
    apply Subtype.ext
    exact patch.aZ2 hy
  · obtain ⟨q, hq⟩ := patch.brd
    exact ⟨(q, 0), ⟨mem_univ _, rfl⟩, hq⟩
  · rintro y ⟨z, hz, rfl⟩
    rw [← patch.baW]
    have hz0 : z.2 = 0 := hz.2
    refine ⟨z, ⟨mem_univ _, ?_⟩, rfl⟩
    rw [hz0]
    exact ⟨neg_neg_of_pos patch.length_pos, patch.length_pos⟩
  · refine ⟨?_⟩
    change acF N.epsilon 0 (fun z v w =>
      ((D.aF (phi N.center)) ^ (-1 / 2 : ℝ))⁻¹ ^ 2 *
        oP h (phi ∘ N.cO) z v w)
    rw [lSs hscalar]
    exact lZ
theorem lS6 (N : d9 g)
    (h : RiemannianMetric 3 cZ) (D : aO h)
    (phi : Qi (𝓡 3) (𝓡 3) M cZ ∞)
    (hU : N.carrier ⊆ phi.source)
    (hscalar : 0 < D.aF (phi N.center))
    (lZ : acF N.epsilon 0 (fun z v w =>
      D.aF (phi N.center) * oP h
        (phi ∘ N.cO) z v w)) :
    (N.fmy h D phi hU hscalar lZ).carrier = phi '' N.carrier := by
  change (N.fWn phi hU).carrier = _
  rw [← (N.fWn phi hU).baW]
  change (phi ∘ N.cO) '' (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) = _
  have apV : N.cO '' (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) =
      N.carrier := N.cCb.toOpenPartialHomeomorph.image_source_eq_target
  rw [image_comp, apV]
theorem xaY (N : d9 g)
    (h : RiemannianMetric 3 cZ) (D : aO h)
    (phi : Qi (𝓡 3) (𝓡 3) M cZ ∞)
    (hU : N.carrier ⊆ phi.source)
    (hscalar : 0 < D.aF (phi N.center))
    (lZ : acF N.epsilon 0 (fun z v w =>
      D.aF (phi N.center) * oP h
        (phi ∘ N.cO) z v w)) :
    (N.fmy h D phi hU hscalar lZ).lK = phi '' N.lK := by
  change (phi ∘ N.cO) '' (univ ×ˢ ({0} : Set ℝ)) = _
  rw [image_comp, N.amF]
theorem xaZ (N : d9 g)
    (h : RiemannianMetric 3 cZ) (D : aO h)
    (phi : Qi (𝓡 3) (𝓡 3) M cZ ∞)
    (hU : N.carrier ⊆ phi.source)
    (hscalar : 0 < D.aF (phi N.center))
    (lZ : acF N.epsilon 0 (fun z v w =>
      D.aF (phi N.center) * oP h
        (phi ∘ N.cO) z v w)) (a b : ℝ) :
    (N.fmy h D phi hU hscalar lZ).region a b = phi '' N.region a b := by
  ext y
  change (y ∈ (N.fmy h D phi hU hscalar lZ).carrier ∧
    a < (N.dD (phi.invFun y)).2 ∧
      (N.dD (phi.invFun y)).2 < b) ↔ y ∈ phi '' N.region a b
  rw [N.lS6 h D phi hU hscalar lZ]
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, ha, hb⟩
    have hleft : phi.invFun (phi z) = z := phi.left_inv (hU hz)
    rw [hleft] at ha hb
    exact ⟨z, ⟨hz, ha, hb⟩, rfl⟩
  · rintro ⟨z, ⟨hz, ha, hb⟩, rfl⟩
    have hleft : phi.invFun (phi z) = z := phi.left_inv (hU hz)
    exact ⟨⟨z, hz, rfl⟩, hleft.symm ▸ ha, hleft.symm ▸ hb⟩
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
variable {g : RiemannianMetric 3 cZ} (C : ahQ g)
theorem lRs (q : aZ) {p : cZ}
    (hp : 0 < (wP p).2) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (C.coordinate ∘ ak1 q) p := by
  have hc : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ C.coordinate
      (ak1 q p) := C.av5.contMDiffAt
        ((isOpen_univ.prod isOpen_Ioi).mem_nhds
          ⟨mem_univ _, (neg_lt_zero.mpr C.bm3).trans hp⟩)
  exact hc.comp p (chE q p)
theorem lRr (q : aZ) {p : cZ}
    (hp : 0 < (wP p).2) (v w : cZ) :
    (ayN 0 (by norm_num)).inner p v w =
      g.inner (C.coordinate (ak1 q p))
        (mfderiv (𝓡 3) (𝓡 3) (C.coordinate ∘ ak1 q) p v)
        (mfderiv (𝓡 3) (𝓡 3) (C.coordinate ∘ ak1 q) p w) := by
  have hc : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ C.coordinate
      (ak1 q p) := C.av5.contMDiffAt
        ((isOpen_univ.prod isOpen_Ioi).mem_nhds
          ⟨mem_univ _, (neg_lt_zero.mpr C.bm3).trans hp⟩)
  rw [mfderiv_comp p (hc.mdifferentiableAt (by simp))
    ((chE q p).mdifferentiableAt (by simp))]
  change bJw 0 p v w =
    g.inner (C.coordinate (ak1 q p))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) C.coordinate (ak1 q p)
        (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (ak1 q) p v))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) C.coordinate (ak1 q p)
        (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (ak1 q) p w))
  rw [C.amg (ak1 q p) hp.le,
    dEI q p v, dEI q p w]
  dsimp only [cST, ak1]
  rw [lRw, dEJ]
  ring
theorem pye (q : aZ) {p : cZ}
    (hp : 0 < (wP p).2) :
    (mfderiv (𝓡 3) (𝓡 3) (C.coordinate ∘ ak1 q) p).IsInvertible := by
  let L : cZ →L[ℝ] cZ :=
    mfderiv (𝓡 3) (𝓡 3) (C.coordinate ∘ ak1 q) p
  have hzero (v : cZ) (hv : L v = 0) : v = 0 := by
    by_contra hn
    have hpos := (ayN 0 (by norm_num)).pos p v hn
    rw [lRr C q hp v v] at hpos
    change 0 < g.inner (C.coordinate (ak1 q p)) (L v) (L v) at hpos
    simp only [hv, map_zero, lt_self_iff_false] at hpos
  have hi : Function.Injective L := by
    intro v w hvw
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub, hvw, sub_self]
  exact ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hi).toContinuousLinearEquiv, rfl⟩
theorem w4l (D : aO g) (q : aZ)
    {s : ℝ} (hs : 0 < s) :
    D.aF (C.coordinate (q, s)) = 1 ∧
      D.iQ (C.coordinate (q, s)) = 1 := by
  let p : cZ := wP.symm (0, s)
  let f := C.coordinate ∘ ak1 q
  let D0 := eUl 0 (by norm_num)
  have hp : 0 < (wP p).2 := by
    simpa only [p, ContinuousLinearEquiv.apply_symm_apply] using hs
  have heq : f p = C.coordinate (q, s) := by
    dsimp only [f, Function.comp_def, ak1, p]
    rw [ContinuousLinearEquiv.apply_symm_apply]
    congr 1
    refine Prod.ext ?_ rfl
    change (chartAt (EuclideanSpace ℝ (Fin 2)) q).symm 0 = q
    rw [← aLa q]
    exact (chartAt (Qa ℝ (Fin 2)) q).left_inv (mem_chart_source _ q)
  have iJ : ∀ᶠ z : cZ in 𝓝 p, 0 < (wP z).2 :=
    (continuous_snd.comp wP.continuous).continuousAt.eventually
      (eventually_gt_nhds hp)
  have hinv := iJ.mono (fun z hz => pye C q hz)
  have d7 := iJ.mono (fun z hz => lRr C q hz)
  have hscalar := jQ7 D0 D
    (lRs C q hp) hinv d7
  have hnorm := aO.em8 D0 D
    (lRs C q hp) hinv d7
  have hs0 := jQ8 0 (by norm_num) D0 q s
  have hn0 := lRi 0 (by norm_num) D0 q s
  change D0.aF p = D.aF (f p) at hscalar
  change D0.iQ p = D.iQ (f p) at hnorm
  rw [heq] at hscalar hnorm
  constructor
  · exact hscalar.symm.trans (by simpa only [sub_zero, div_one] using hs0)
  · exact hnorm.symm.trans (by simpa only [sub_zero, div_one] using hn0)
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
open M04
theorem w4J
    (P : kD.{0}) {g₀ : k5}
    (G : ao0 g₀) {T : ℝ} (hT : 0 < T) (aFN : T < G.lifetime) :
    ∀ t ∈ Icc 0 T, (G.flow.connection t).ahW := by
  let X := cZ × dda
  let : CompactSpace dda :=
    isCompact_iff_compactSpace.mp (d7C 3)
  obtain ⟨K, hK, hRm⟩ := G.bf1 T hT.le aFN
  have hnorm (t : ℝ) (ht : t ∈ Icc 0 T) (x : cZ) :
      (G.flow.connection t).iQ x ≤ K := (le_abs_self _).trans (hRm t ht x)
  obtain ⟨C, hC, hsupp⟩ := pyw P G hT.le aFN
  let L := 11 * K
  have hL : 0 ≤ L := by positivity
  let A := C + L
  have hA : 0 ≤ A := add_nonneg hC hL
  let q := dEH G
  let μ : ℝ → X → ℝ := fun s z => bAZ G (0 : cZ) s z.1
  have hμ (s : ℝ) (z : X) : 0 < μ s z := by dsimp [μ, bAZ]; positivity
  have aVd : Qg (Function.uncurry q) (Icc 0 T ×ˢ univ) :=
    (w3B G).mono
      (prod_mono (fun _ ht => ⟨ht.1, ht.2.trans_lt aFN⟩) Subset.rfl)
  have lRJ : Qg (Function.uncurry μ) (Icc 0 T ×ˢ univ) := by
    have hc : Qj (fun z : ℝ × X => (z.1, z.2.1)) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have hm : MapsTo (fun z : ℝ × X => (z.1, z.2.1))
        (Icc 0 T ×ˢ univ) (Icc 0 T ×ˢ univ) := fun z hz => ⟨hz.1, mem_univ _⟩
    have hh := (pyx G hT aFN (0 : cZ)).comp
      hc.continuousOn hm
    exact hh
  have hbound (s : ℝ) (hs : s ∈ Icc 0 T) (z : X) : -K ≤ q s z :=
    (abs_le.mp ((pxZ G s z).trans (hnorm s hs z.1))).1
  have bZ3 : Continuous (fun z : ℝ × X => Real.exp (A * z.1)) := by fun_prop
  have hε (ε : ℝ) (hε : 0 < ε) (t : ℝ) (ht : t ∈ Icc 0 T) (z : X) :
      0 ≤ q t z + ε * Real.exp (A * t) * μ t z := by
    obtain ⟨S, hS, hzS, aJ2⟩ := pyy
      P G hT.le aFN (0 : cZ) z.1 (A := K / ε) (by positivity)
    let W : Set X := S ×ˢ univ
    have hW : Qd W := hS.prod isCompact_univ
    have cPv : interior W = interior S ×ˢ (univ : Set dda) := by
      change interior (S ×ˢ (univ : Set dda)) = _
      rw [interior_prod_eq, interior_univ]
    let w : ℝ → X → ℝ := fun s y => q s y + ε * Real.exp (A * s) * μ s y
    have fVr (y : X) (_hy : y ∈ W) : 0 ≤ w 0 y :=
      add_nonneg (w3C G y)
        (mul_nonneg (by positivity) (hμ 0 y).le)
    have lRK (s : ℝ) (hs : s ∈ Icc 0 T) (y : X)
        (hy : y ∈ W \ interior W) : 0 ≤ w s y := by
      have hyS : y.1 ∉ interior S := by
        intro hi
        apply hy.2
        rw [cPv]
        exact ⟨hi, mem_univ _⟩
      have hm := aJ2 s hs y.1 hyS
      have he : 1 ≤ Real.exp (A * s) := Real.one_le_exp_iff.mpr (mul_nonneg hA hs.1)
      have hmul := mul_le_mul_of_nonneg_left hm hε.le
      rw [mul_div_cancel₀ K hε.ne'] at hmul
      have w4K : ε * μ s y ≤ ε * Real.exp (A * s) * μ s y :=
        mul_le_mul_of_nonneg_right (by nlinarith : ε ≤ ε * Real.exp (A * s)) (hμ s y).le
      have nW := hbound s hs y
      change 0 ≤ q s y + ε * Real.exp (A * s) * μ s y
      change K ≤ ε * μ s y at hmul
      linarith
    have b4L : Qg (Function.uncurry w) (Icc 0 T ×ˢ W) :=
      (aVd.add ((continuous_const.mul bZ3).continuousOn.mul lRJ)).mono
        (prod_mono Subset.rfl (subset_univ W))
    have gGr (s : ℝ) (hs : s ∈ Ioc 0 T) (y : X) (hy : y ∈ interior W)
        (hmin : ∀ z ∈ W, w s y ≤ w s z) (hneg : w s y < 0) (δ : ℝ) (hδ : 0 < δ) :
        ∃ χ : ℝ → ℝ, ∃ v : ℝ, χ s = w s y ∧
          (∀ᶠ r in 𝓝[Icc 0 s] s, w r y ≤ χ r) ∧
          HasDerivWithinAt χ v (Icc 0 s) s ∧ -(-L) * w s y - δ ≤ v := by
      have hyS : y.1 ∈ interior S := by
        rw [cPv] at hy
        exact hy.1
      exact w4i G
        (show s ∈ Ico 0 G.lifetime from ⟨hs.1.le, hs.2.trans_lt aFN⟩) hε
        (hnorm s ⟨hs.1.le, hs.2⟩) y hyS (hsupp s ⟨hs.1.le, hs.2⟩ 0 y.1)
        (fun z hz => hmin z ⟨hz, mem_univ _⟩) hneg δ hδ
    exact fMI hW hT w fVr lRK
      b4L gGr t ht z ⟨hzS, mem_univ _⟩
  have ckg (t : ℝ) (ht : t ∈ Icc 0 T) (z : X) : 0 ≤ q t z := by
    by_contra hbad
    have hneg : q t z < 0 := lt_of_not_ge hbad
    let b := Real.exp (A * t) * μ t z
    have hb : 0 < b := mul_pos (Real.exp_pos _) (hμ t z)
    have hh := hε (-q t z / (2 * b))
      (div_pos (neg_pos.mpr hneg) (mul_pos zero_lt_two hb)) t ht z
    have heq : (-q t z / (2 * b)) * Real.exp (A * t) * μ t z = -q t z / 2 := by
      rw [mul_assoc]
      change (-q t z / (2 * b)) * b = -q t z / 2
      field_simp [hb.ne']
    rw [heq] at hh
    linarith
  intro t ht x u v
  simpa only [zero_mul] using pxY (G.flow.connection t) x 0
    (fun p hp => ckg t ht (x, ⟨p, hp⟩)) u v
theorem jQX
    (P : kD.{0}) {g₀ : k5}
    (G : ao0 g₀) {t : ℝ} (ht : t ∈ Ico 0 G.lifetime) :
    (G.flow.connection t).ahW := by
  let T := (t + G.lifetime) / 2
  have hT : 0 < T := by dsimp only [T]; linarith [G.ayl, ht.1]
  have aFN : T < G.lifetime := by dsimp only [T]; linarith [ht.2]
  exact w4J P G hT aFN t
    ⟨ht.1, by dsimp only [T]; linarith [ht.2]⟩
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
namespace PoincareMT.lN.Uniqueness
noncomputable def arC (g : RiemannianMetric 3 cZ) (r : ℝ) : ℝ :=
  r * Real.sqrt (aEZ g r)
noncomputable def aUO (g : RiemannianMetric 3 cZ) (r : ℝ) : ℝ :=
  Real.sqrt (ai8 g r)
noncomputable def aCS (g : RiemannianMetric 3 cZ) (r : ℝ) : ℝ :=
  Real.sqrt (aEZ g r) * (1 + r ^ 2 * bP5 g r) /
    aUO g r
noncomputable def bGi (g : RiemannianMetric 3 cZ) (r : ℝ) : ℝ :=
  -arC g r * a0W g r / ai8 g r
theorem jQU
    (g : RiemannianMetric 3 cZ) {r : ℝ} (hr : 0 < r) :
    deriv (aEZ g) r =
      2 * aEZ g r * r * bP5 g r := by
  unfold bP5
  field_simp [(a1W g r).ne', hr.ne']
private theorem w3f
    (g : RiemannianMetric 3 cZ) {r : ℝ} (hr : 0 < r) :
    deriv (chB g) r =
      ((deriv (ai8 g) r - deriv (aEZ g) r) * r ^ 2 -
        2 * r * (ai8 g r - aEZ g r)) / (r ^ 2) ^ 2 := by
  have ha := ((dEG g).differentiable (by simp) r).hasDerivAt
  have hb := ((b2l g).differentiable (by simp) r).hasDerivAt
  have hd := (hb.sub ha).div ((hasDerivAt_id r).pow 2) (pow_ne_zero 2 hr.ne')
  convert! hd.deriv using 1
  simp only [Pi.pow_apply, Pi.sub_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub,
    pow_one, mul_one]
  ring
theorem jQV
    (g : RiemannianMetric 3 cZ) {r : ℝ} (hr : 0 < r) :
    deriv (ai8 g) r =
      2 * ai8 g r * r *
        (2 * bP5 g r + cB6 g r +
          cTe g r * r ^ 2) := by
  rw [cTe, w3f g hr]
  unfold cB6 bP5 chB
  field_simp [(a1W g r).ne',
    (az8 g r).ne', hr.ne']
  ring
theorem cnw (g : RiemannianMetric 3 cZ)
    {r : ℝ} (hr : 0 < r) : 0 < arC g r :=
  mul_pos hr (Real.sqrt_pos.mpr (a1W g r))
theorem cTf (g : RiemannianMetric 3 cZ) (r : ℝ) :
    0 < aUO g r :=
  Real.sqrt_pos.mpr (az8 g r)
theorem ewC
    (g : RiemannianMetric 3 cZ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (arC g)
      (aUO g r * aCS g r) r := by
  have ha := ((dEG g).differentiable (by simp) r).hasDerivAt
  have hs := ha.sqrt (a1W g r).ne'
  convert! (hasDerivAt_id r).mul hs using 1
  simp only [aCS, aUO, id_eq, one_mul]
  rw [jQU g hr]
  have ha0 : Real.sqrt (aEZ g r) ≠ 0 :=
    (Real.sqrt_pos.mpr (a1W g r)).ne'
  have hb0 : Real.sqrt (ai8 g r) ≠ 0 :=
    (Real.sqrt_pos.mpr (az8 g r)).ne'
  field_simp [ha0, hb0]
  rw [Real.sq_sqrt (a1W g r).le]
  ring
theorem fme
    (g : RiemannianMetric 3 cZ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (aCS g)
      (aUO g r * bGi g r) r := by
  have ha := ((dEG g).differentiable (by simp) r).hasDerivAt
  have hb := ((b2l g).differentiable (by simp) r).hasDerivAt
  have hsa := ha.sqrt (a1W g r).ne'
  have hsb := hb.sqrt (az8 g r).ne'
  have hA := (((lRd g hr).1).differentiableAt (by simp)).hasDerivAt
  have hk := (((hasDerivAt_id r).pow 2).mul hA).const_add 1
  have hd := (hsa.mul hk).div hsb
    (Real.sqrt_pos.mpr (az8 g r)).ne'
  convert! hd using 1
  simp only [aUO, bGi, arC, id_eq,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, Pi.pow_apply, Pi.mul_apply]
  rw [jQU g hr,
    jQV g hr]
  have ha0 := (Real.sqrt_pos.mpr (a1W g r)).ne'
  have hb0 := (Real.sqrt_pos.mpr (az8 g r)).ne'
  unfold a0W
  field_simp [ha0, hb0, (az8 g r).ne']
  ring_nf
  simp only [Real.sq_sqrt (a1W g r).le,
    Real.sq_sqrt (az8 g r).le,
    show Real.sqrt (ai8 g r) ^ 4 = ai8 g r ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul,
        Real.sq_sqrt (az8 g r).le]]
  ring
theorem fWd
    (g : RiemannianMetric 3 cZ) {r : ℝ} (hr : 0 < r) :
    cB5 g r / aEZ g r =
      (1 - aCS g r ^ 2) / arC g r ^ 2 := by
  unfold cB5 aCS arC aUO
    cB6 bP5 chB
  have ha0 := (Real.sqrt_pos.mpr (a1W g r)).ne'
  have hb0 := (Real.sqrt_pos.mpr (az8 g r)).ne'
  field_simp [ha0, hb0, (a1W g r).ne',
    (az8 g r).ne', hr.ne']
  simp only [Real.sq_sqrt (a1W g r).le,
    Real.sq_sqrt (az8 g r).le]
  ring
theorem gGl
    (g : RiemannianMetric 3 cZ) {r : ℝ} (hr : 0 < r) :
    a0W g r / ai8 g r =
      -bGi g r / arC g r := by
  unfold bGi
  field_simp [(cnw g hr).ne']
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology Manifold ContDiff
noncomputable section
namespace PoincareMT.q6
local instance aeYz {E : Type*} [Qe E] [Qh ℝ E] :
    Qe (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance aeYA {E : Type*} [Qe E] [Qh ℝ E] :
    Qh ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
set_option maxHeartbeats 1000000 in
theorem sTs
    {n : ℕ} {M : Type*} [Qc M]
    [ChartedSpace (Qa ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) :
    ∃ a6m : ℝ, 0 < a6m ∧ a6m ≤ 1 / 32 ∧
      ∀ (b : M) (alpha : ℝ)
        (u : aW → Qa ℝ (Fin n))
        (V : Fin 2 → aW → Qa ℝ (Fin n))
        (center : aW) (radius : ℝ),
        1 ≤ alpha → alpha ≤ 1 + a6m →
        aRJ g b alpha u V center radius →
        ∀ G : bB4 u V center radius,
          Nonempty (dM6 u V center G.radius) := by
  obtain ⟨delta, hd, l7⟩ := nWu
  let a6m := min (1 / 32 : ℝ) (delta / 16)
  have oQ : 0 < a6m := lt_min (by norm_num) (div_pos hd (by norm_num))
  refine ⟨a6m, oQ, min_le_left _ _, ?_⟩
  intro b alpha u V center radius ha ha' S G
  have hc : 0 ≤ alpha - 1 := sub_nonneg.mpr ha
  have hac : alpha ≤ 3 / 2 := by
    have := min_le_left (1 / 32 : ℝ) (delta / 16)
    dsimp only [a6m] at ha'
    linarith
  have hcd : (alpha - 1) * 16 ≤ delta := by
    have := min_le_right (1 / 32 : ℝ) (delta / 16)
    dsimp only [a6m] at ha'
    linarith
  let E := Qa ℝ (Fin n)
  let B := g.c7 (chartAt E b).symm
  have hy := S.b9b (Metric.mem_closedBall_self S.radius_pos.le)
  have g9P : ContinuousAt B (u center) :=
    (g.apf b).continuousOn.continuousAt
      ((isOpen_extChartAt_target b).mem_nhds hy)
  obtain ⟨kappa, _, hk, _, hcoef⟩ := S.jiz
  have am1 (v : E) (hv : v ≠ 0) : 0 < B (u center) v v :=
    (mul_pos hk (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le
      ((hcoef center (Metric.mem_closedBall_self S.radius_pos.le)).2.2 v)
  obtain ⟨L, _, hL⟩ := nWv B (u center) g9P
    (fun _ _ => g.symm _ _ _) am1
  have huc : ContinuousAt u center := G.a8N.continuousAt
    (Metric.closedBall_mem_nhds center G.radius_pos)
  obtain ⟨t, ht, htL⟩ := Metric.mem_nhds_iff.mp (huc.eventually hL)
  let r := min (t / 2) (G.radius / 2)
  have hr : 0 < r := lt_min (half_pos ht) (half_pos G.radius_pos)
  have hrG : r < G.radius := (min_le_right _ _).trans_lt (half_lt_self G.radius_pos)
  have hrt : r < t := (min_le_left _ _).trans_lt (half_lt_self ht)
  have hsub := Metric.ball_subset_ball (x := center) hrG.le
  let A : bB4 u V center radius := {
    radius := r
    radius_pos := hr
    bgR := hrG.trans G.bgR
    a8N := G.a8N.mono
      (Metric.closedBall_subset_closedBall hrG.le)
    bHT := G.bHT.mono_measure (Measure.restrict_mono hsub le_rfl)
    bgN := fun q hq i => (G.bgN q hq i).mono_measure
      (Measure.restrict_mono hsub le_rfl)
    aUg := fun i a => (G.aUg i a).restrict Metric.isOpen_ball hsub
    k8 := G.k8
    k8_memLp := fun i j => (G.k8_memLp i j).mono_measure
      (Measure.restrict_mono hsub le_rfl)
    dxU := fun i j a =>
      (G.dxU i j a).restrict Metric.isOpen_ball hsub }
  let F := kM4 g b alpha u V
  have hF : MemLp (fun x => L (F x)) 4
      (volume.restrict (Metric.ball center (A.radius / 2))) :=
    (L.toContinuousLinearMap.comp_memLp' (A.sS6 S)).mono_measure
      (Measure.restrict_mono (Metric.ball_subset_ball (half_le_self A.radius_pos.le)) le_rfl)
  have hres : ∀ᵐ x ∂volume.restrict (Metric.ball center (A.radius / 2)),
      ‖(∑ i : Fin 2, L (A.k8 i i x)) - L (F x)‖ ≤
        delta * Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖L (A.k8 i j x)‖ ^ 2) := by
    filter_upwards [A.sTt S ha hac,
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hxb
    let v := fun i => V i x
    let H := fun i j => A.k8 i j x
    let Q := ∑ i : Fin 2, B (u x) (v i) (v i)
    let d := alG x + Q
    have hxr : x ∈ Metric.closedBall center r := Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (half_le_self hr.le) hxb)
    have hLx := htL (Metric.closedBall_subset_ball hrt hxr)
    have hQ : 0 ≤ Q := by
      apply Finset.sum_nonneg
      intro i _
      have h := hLx.2 (L (v i))
      simp only [bilinearComp_apply, ContinuousLinearEquiv.coe_apply, L.symm_apply_apply] at h
      exact (mul_nonneg (by norm_num) (sq_nonneg _)).trans h
    have akF : 0 < d := add_pos_of_pos_of_nonneg (buW.2 x) hQ
    have hden : Q ≤ d := le_add_of_nonneg_left (buW.2 x).le
    have hbound := nWw (B (u x)) L v H akF
      hLx.1 hLx.2 hden
    have he : (∑ i : Fin 2, H i i) + (alpha - 1) • crf (B (u x)) v H d = F x := hx
    have heL := congrArg L he
    simp only [map_add, map_sum, map_smul] at heL
    have zL : (∑ i : Fin 2, L (H i i)) - L (F x) =
        -((alpha - 1) • L (crf (B (u x)) v H d)) := by
      rw [← heL]
      abel
    change ‖(∑ i : Fin 2, L (H i i)) - L (F x)‖ ≤ _
    rw [zL, norm_neg, norm_smul, Real.norm_of_nonneg hc]
    calc
      _ ≤ (alpha - 1) * (16 * Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖L (H i j)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hbound hc
      _ ≤ delta * Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖L (H i j)‖ ^ 2) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcd (Real.sqrt_nonneg _)
  obtain ⟨K⟩ := l7 n A L hF hres
  exact ⟨{ K with bgR := K.bgR.trans hrG }⟩
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter Metric
open scoped ContDiff Topology ENNReal Manifold
open Poincare.Analysis.Sobolev.Weak
noncomputable section
namespace PoincareMT.q6
attribute [local instance] kNh kNi
  kNj kNk
theorem nWy {m : ℕ}
    {u : aW → Qa ℝ (Fin m)}
    {V : Fin 2 → aW → Qa ℝ (Fin m)} {center : aW} {R : ℝ}
    (G : bB4 u V center R) (H : dM6 u V center G.radius)
    {r : ℝ} (hr : 0 < r) (hrH : r < H.radius / 2)
    {O : Set (aW × Qa ℝ (Fin (3 * m)))} (hO : IsOpen O)
    (hmap : MapsTo (fun x => (x, a3Z u x)) (closedBall center (H.radius / 2)) O)
    {F : (aW × Qa ℝ (Fin (3 * m))) → ℝ}
    (hF : Qf ℝ 1 F O) :
    MemLp (fun x => F (x, a3Z u x)) 2
        (volume.restrict (ball center (H.radius / 2))) ∧
      ∀ k : Fin 2,
        MemLp (fun x => fderiv ℝ F (x, a3Z u x)
          (EuclideanSpace.single k 1, bp6 V G.k8 k x)) 2
          (volume.restrict (ball center (H.radius / 2))) ∧
        aaK k
          (fun x => fderiv ℝ F (x, a3Z u x)
            (EuclideanSpace.single k 1, bp6 V G.k8 k x))
          (fun x => F (x, a3Z u x)) (ball center r) := by
  let rho := H.radius / 2
  let : IsFiniteMeasure (volume.restrict (ball center rho)) := ⟨by
    simpa only [Measure.restrict_apply_univ] using
      (measure_ball_lt_top : volume (ball center rho) < ⊤)⟩
  let U (x : aW) := (x, a3Z u x)
  let K := U '' closedBall center rho
  obtain ⟨hJ, _, hW, hw⟩ := jiJ G H
  have hU : Qg U (closedBall center rho) := continuousOn_id.prodMk hJ
  have hK : Qd K := (isCompact_closedBall center rho).image_of_continuousOn hU
  have hKO : K ⊆ O := by rintro _ ⟨x, hx, rfl⟩; exact hmap hx
  have hfc : Qg (fun x => F (U x)) (closedBall center rho) :=
    hF.continuousOn.comp hU hmap
  have fEG : Qg (fun x => fderiv ℝ F (U x)) (closedBall center rho) :=
    (hF.continuousOn_fderiv_of_isOpen hO (by norm_num)).comp hU hmap
  refine ⟨bxA hfc, fun k => ⟨?_, ?_⟩⟩
  · exact (ContinuousLinearMap.apply ℝ ℝ
      (E := aW × Qa ℝ (Fin (3 * m)))).memLp_of_bilin
        (p := 2) (q := ⊤) 2 (memLp_prod_iff.mpr ⟨memLp_const _, hW k⟩)
          (bxA fEG)
  · exact nTt hr hrH (bxA hJ) hW hw
      hO hK hKO (fun x hx => mem_image_of_mem U hx) hF k
namespace a8P
theorem sTQ {m : ℕ} (C : a8P m)
    (z : aW × Qa ℝ (Fin (3 * m)))
    (q : Qa ℝ (Fin (3 * m)) × Qa ℝ (Fin (3 * m)))
    (a : Fin m) (i : Fin 2) :
    C.bdv.asX z q (aVq (finProdFinEquiv ((0 : Fin 3), a)) i) =
      C.asX (z.1, ajH (0 : Fin 3) z.2)
        (((ajH (0 : Fin 3)).prodMap (ajH (0 : Fin 3))) q)
        (aVq a i) := by
  classical
  simp [bdv, asX, dkr, gny,
    ContinuousLinearMap.bilinearComp_apply, Fin.sum_univ_succ]
theorem sTR {m : ℕ} (C : a8P m)
    (z : aW × Qa ℝ (Fin (3 * m)))
    (q : Qa ℝ (Fin (3 * m)) × Qa ℝ (Fin (3 * m))) (a : Fin m) :
    C.bdv.source z q (EuclideanSpace.single (finProdFinEquiv ((0 : Fin 3), a)) 1) =
      C.source (z.1, ajH (0 : Fin 3) z.2)
        (((ajH (0 : Fin 3)).prodMap (ajH (0 : Fin 3))) q)
        (EuclideanSpace.single a 1) := by
  classical
  simp [bdv, source, g9Q, ContinuousLinearMap.compL_apply,
    Fin.sum_univ_succ]
theorem sTS {m : ℕ} (C : a8P m)
    (z : aW × Qa ℝ (Fin (3 * m)))
    (q : Qa ℝ (Fin (3 * m)) × Qa ℝ (Fin (3 * m)))
    (hA : Qk ℝ C.principal (aVr z).1)
    (hc : Qk ℝ C.be5 (aVr z).1)
    (k : Fin 2) (a : Fin m) (i : Fin 2) :
    C.bdv.asX z q (aVq (finProdFinEquiv (k.succ, a)) i) =
      fderiv ℝ (fun p => C.asX p.1 p.2) (aVr z)
        ((EuclideanSpace.single k 1, ajH k.succ z.2),
          ((ajH k.succ).prodMap (ajH k.succ)) q) (aVq a i) := by
  classical
  rw [C.nWz _ _ hA hc]
  fin_cases k <;> simp [bdv, asX, dkr, gny,
    ContinuousLinearMap.bilinearComp_apply, Fin.sum_univ_succ, aVr, add_assoc]
theorem sTT {m : ℕ} (C : a8P m)
    (z : aW × Qa ℝ (Fin (3 * m)))
    (q : Qa ℝ (Fin (3 * m)) × Qa ℝ (Fin (3 * m)))
    (hB : Qk ℝ C.boe (aVr z).1)
    (hd : Qk ℝ C.bB6 (aVr z).1)
    (k : Fin 2) (a : Fin m) :
    C.bdv.source z q (EuclideanSpace.single (finProdFinEquiv (k.succ, a)) 1) =
      fderiv ℝ (fun p => C.source p.1 p.2) (aVr z)
        ((EuclideanSpace.single k 1, ajH k.succ z.2),
          ((ajH k.succ).prodMap (ajH k.succ)) q) (EuclideanSpace.single a 1) := by
  classical
  rw [C.sTU _ _ hB hd]
  fin_cases k <;> simp [bdv, source, g9Q,
    ContinuousLinearMap.compL_apply, Fin.sum_univ_succ, aVr, add_assoc]
end a8P
theorem sTV {m : ℕ}
    {u : aW → Qa ℝ (Fin m)}
    {V : Fin 2 → aW → Qa ℝ (Fin m)} {center : aW} {R : ℝ}
    (S : bsC u V center R) (C : a8P m)
    (aqc : S.asX = C.asX) (hsource : S.source = C.source)
    (G : bB4 u V center R) (H : dM6 u V center G.radius)
    {O : Set (aW × Qa ℝ (Fin m))} (hO : IsOpen O)
    (hmap : MapsTo (fun x => (x, u x)) (closedBall center G.radius) O)
    (hA : Qf ℝ 1 C.principal O) (hc : Qf ℝ 1 C.be5 O)
    (hB : Qf ℝ 1 C.boe O) (hd : Qf ℝ 1 C.bB6 O)
    {r : ℝ} (hr : 0 < r) (hrH : r < H.radius / 2)
    (a : Fin (3 * m)) {phi : aW → ℝ} (hp : ContDiff ℝ ∞ phi)
    (hpc : HasCompactSupport phi) (hps : tsupport phi ⊆ ball center r) :
    (∫ x in ball center r, ∑ i : Fin 2,
      C.bdv.asX (x, a3Z u x)
        (bp6 V G.k8 0 x, bp6 V G.k8 1 x)
        (aVq a i) * fderiv ℝ phi x (EuclideanSpace.single i 1)) =
      ∫ x in ball center r, C.bdv.source (x, a3Z u x)
        (bp6 V G.k8 0 x, bp6 V G.k8 1 x)
        (EuclideanSpace.single a 1) * phi x := by
  classical
  let J := a3Z u
  let W := bp6 V G.k8
  let U (x : aW) := (x, J x)
  let F (a : Fin m) (i : Fin 2) (z : aW × Qa ℝ (Fin (3 * m))) :=
    C.asX (aVr z).1 (aVr z).2 (aVq a i)
  let B (a : Fin m) (z : aW × Qa ℝ (Fin (3 * m))) :=
    C.source (aVr z).1 (aVr z).2
      (EuclideanSpace.single a 1)
  let DF (a : Fin m) (k i : Fin 2) (x : aW) :=
    fderiv ℝ (F a i) (U x) (EuclideanSpace.single k 1, W k x)
  let DB (a : Fin m) (k : Fin 2) (x : aW) :=
    fderiv ℝ (B a) (U x) (EuclideanSpace.single k 1, W k x)
  let OJ := {z : aW × Qa ℝ (Fin (3 * m)) |
    (aVr z).1 ∈ O}
  have hOJ : IsOpen OJ := hO.preimage en5.continuous.fst
  have hJG : H.radius / 2 < G.radius :=
    (half_lt_self H.radius_pos).trans H.bgR
  have en6 : MapsTo U (closedBall center (H.radius / 2)) OJ := by
    intro x hx
    change (x, ajH (0 : Fin 3) (a3Z u x)) ∈ O
    rw [dxV]
    exact hmap (closedBall_subset_closedBall hJG.le hx)
  have hFs (a : Fin m) (i : Fin 2) : Qf ℝ 1 (F a i) OJ := by
    intro z hz
    have hP : ContDiffAt ℝ 1 aVr z :=
      (@en5 m).contDiffAt.of_le (by simp)
    have hAc := (hA.contDiffAt (hO.mem_nhds hz)).comp z hP.fst
    have hcc := (hc.contDiffAt (hO.mem_nhds hz)).comp z hP.fst
    exact (((hAc.clm_apply hP.snd).add hcc).clm_apply contDiffAt_const).contDiffWithinAt
  have hBs (a : Fin m) : Qf ℝ 1 (B a) OJ := by
    intro z hz
    have hP : ContDiffAt ℝ 1 aVr z :=
      (@en5 m).contDiffAt.of_le (by simp)
    have hBc := (hB.contDiffAt (hO.mem_nhds hz)).comp z hP.fst
    have hdc := (hd.contDiffAt (hO.mem_nhds hz)).comp z hP.fst
    exact (((hBc.clm_apply hP.snd).add hdc).clm_apply contDiffAt_const).contDiffWithinAt
  have hFd (a : Fin m) (i : Fin 2) :=
    nWy G H hr hrH hOJ en6 (hFs a i)
  have hBd (a : Fin m) :=
    nWy G H hr hrH hOJ en6 (hBs a)
  have g9R : r < H.radius := hrH.trans (half_lt_self H.radius_pos)
  have hrG : r < G.radius := g9R.trans H.bgR
  have hrR : r < R := hrG.trans G.bgR
  have hsub : ball center r ⊆ ball center R := ball_subset_ball hrR.le
  let mu := volume.restrict (ball center r)
  let : IsFiniteMeasure mu := ⟨by
    simpa only [mu, Measure.restrict_apply_univ] using
      (measure_ball_lt_top : volume (ball center r) < ⊤)⟩
  have hmu : mu ≤ volume.restrict (ball center (H.radius / 2)) :=
    Measure.restrict_mono (ball_subset_ball hrH.le) le_rfl
  have hcol (i : Fin 2) : ∀ᵐ x ∂mu, fderiv ℝ u x (EuclideanSpace.single i 1) = V i x :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball g9R.le) (H.jiL i)
  have hsym (i j : Fin 2) : ∀ᵐ x ∂mu, G.k8 i j x = G.k8 j i x :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrG.le) (G.nWA i j)
  have hpoint : ∀ᵐ x ∂mu,
      aVr (U x) = ((x, u x), (V 0 x, V 1 x)) := by
    filter_upwards [hcol 0, hcol 1] with x h0 h1
    dsimp only [U, J, aVr]
    have hd0 : ajH (1 : Fin 3) (a3Z u x) =
        fderiv ℝ u x (EuclideanSpace.single 0 1) := by
      simpa using fEH u (0 : Fin 2) x
    have hd1 : ajH (2 : Fin 3) (a3Z u x) =
        fderiv ℝ u x (EuclideanSpace.single 1 1) := by
      simpa using fEH u (1 : Fin 2) x
    rw [dxV, hd0, hd1, h0, h1]
  have bBY (a : Fin m) (i : Fin 2) : ∀ᵐ x ∂mu,
      F a i (U x) = C.asX (x, u x) (V 0 x, V 1 x) (aVq a i) := by
    filter_upwards [hpoint] with x hx
    dsimp only [F]
    rw [hx]
  have gnz (a : Fin m) : ∀ᵐ x ∂mu, B a (U x) =
      C.source (x, u x) (V 0 x, V 1 x) (EuclideanSpace.single a 1) := by
    filter_upwards [hpoint] with x hx
    dsimp only [B]
    rw [hx]
  have heq (a : Fin m) (psi : aW → ℝ) (aad : ContDiff ℝ ∞ psi)
      (hpc : HasCompactSupport psi) (hps : tsupport psi ⊆ ball center r) :
      (∫ x in ball center r, ∑ i : Fin 2,
        F a i (U x) * fderiv ℝ psi x (EuclideanSpace.single i 1)) =
        ∫ x in ball center r, B a (U x) * psi x := by
    have he := S.gnp a aad hpc (hps.trans hsub)
    simp only [bsC.cOV, bsC.cYu,
      aqc, hsource] at he
    have hD (x : aW) (hx : x ∉ ball center r) (i : Fin 2) :
        fderiv ℝ psi x (EuclideanSpace.single i 1) = 0 :=
      image_eq_zero_of_notMem_tsupport
        (f := fun y => fderiv ℝ psi y (EuclideanSpace.single i 1))
        (fun ht => hx (hps (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1) ht)))
    have hp0 (x : aW) (hx : x ∉ ball center r) : psi x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hx (hps ht))
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hsub
        (fun x hx => by simp only [hD x hx.2, mul_zero, Finset.sum_const_zero]),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hsub
        (fun x hx => by rw [hp0 x hx.2, mul_zero])] at he
    calc
      _ = ∫ x in ball center r, ∑ i : Fin 2,
          C.asX (x, u x) (V 0 x, V 1 x) (aVq a i) *
            fderiv ℝ psi x (EuclideanSpace.single i 1) := by
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr (bBY a)] with x hx
        simp only [hx]
      _ = _ := he
      _ = _ := integral_congr_ae ((gnz a).mono fun x hx => by rw [hx])
  have bzV (a : Fin m) (i : Fin 2) : IntegrableOn (fun x => F a i (U x)) (ball center r) :=
    ((hFd a i).1.mono_measure hmu).integrable (by norm_num)
  have kNl (a : Fin m) (k i : Fin 2) : IntegrableOn (DF a k i) (ball center r) :=
    (((hFd a i).2 k).1.mono_measure hmu).integrable (by norm_num)
  obtain ⟨⟨j, a⟩, rfl⟩ := (finProdFinEquiv : Fin 3 × Fin m ≃ Fin (3 * m)).surjective a
  cases j using Fin.cases with
  | zero =>
    have hleft : ∀ᵐ x ∂mu, ∀ i : Fin 2,
        C.bdv.asX (U x) (W 0 x, W 1 x)
          (aVq (finProdFinEquiv ((0 : Fin 3), a)) i) = F a i (U x) := by
      filter_upwards [ae_all_iff.mpr (bBY a)] with x hx i
      rw [hx i, C.sTQ]
      change C.asX (x, ajH (0 : Fin 3) (a3Z u x))
        (ajH (0 : Fin 3) (W 0 x), ajH (0 : Fin 3) (W 1 x)) _ = _
      rw [dxV, faJ,
        faJ]
    have hright : ∀ᵐ x ∂mu,
        C.bdv.source (U x) (W 0 x, W 1 x)
          (EuclideanSpace.single (finProdFinEquiv ((0 : Fin 3), a)) 1) = B a (U x) := by
      filter_upwards [gnz a] with x hx
      rw [hx, C.sTR]
      change C.source (x, ajH (0 : Fin 3) (a3Z u x))
        (ajH (0 : Fin 3) (W 0 x), ajH (0 : Fin 3) (W 1 x)) _ = _
      rw [dxV, faJ,
        faJ]
    calc
      _ = ∫ x in ball center r, ∑ i : Fin 2,
          F a i (U x) * fderiv ℝ phi x (EuclideanSpace.single i 1) := by
        apply integral_congr_ae
        filter_upwards [hleft] with x hx
        simp only [U, J, W] at hx
        simp only [U, J, hx]
      _ = _ := heq a phi hp hpc hps
      _ = _ := integral_congr_ae (hright.mono fun x hx => by rw [hx])
  | succ k =>
    have hdir : ∀ᵐ x ∂mu,
        aVr (EuclideanSpace.single k 1, W k x) =
          ((EuclideanSpace.single k 1, ajH k.succ (J x)),
            ((ajH k.succ).prodMap (ajH k.succ)) (W 0 x, W 1 x)) := by
      filter_upwards [hcol k, hsym 0 k, hsym 1 k] with x hk h0 h1
      dsimp only [aVr, W, J]
      have hd0 : ajH (1 : Fin 3) (bp6 V G.k8 k x) =
          G.k8 0 k x := by
        simpa using faK V G.k8 k (0 : Fin 2) x
      have hd1 : ajH (2 : Fin 3) (bp6 V G.k8 k x) =
          G.k8 1 k x := by
        simpa using faK V G.k8 k (1 : Fin 2) x
      rw [faJ, hd0, hd1, fEH]
      change ((EuclideanSpace.single k (1 : ℝ), V k x), (G.k8 0 k x, G.k8 1 k x)) =
        ((EuclideanSpace.single k 1, fderiv ℝ u x (EuclideanSpace.single k 1)),
          (ajH k.succ (bp6 V G.k8 0 x),
            ajH k.succ (bp6 V G.k8 1 x)))
      rw [faK, faK, hk, h0, h1]
    have hbase (x : aW) (hx : x ∈ ball center r) :
        (aVr (U x)).1 ∈ O := by
      change (x, ajH (0 : Fin 3) (a3Z u x)) ∈ O
      rw [dxV]
      exact hmap (ball_subset_closedBall (ball_subset_ball hrG.le hx))
    have hleft (i : Fin 2) : ∀ᵐ x ∂mu,
        C.bdv.asX (U x) (W 0 x, W 1 x)
          (aVq (finProdFinEquiv (k.succ, a)) i) = DF a k i x := by
      filter_upwards [hdir, ae_restrict_mem measurableSet_ball] with x hx hxr
      have hAc := (hA.contDiffAt (hO.mem_nhds (hbase x hxr))).differentiableAt (by simp)
      have hcc := (hc.contDiffAt (hO.mem_nhds (hbase x hxr))).differentiableAt (by simp)
      rw [C.sTS _ _ hAc hcc]
      dsimp only [DF, F]
      have hf : Qk ℝ (fun p => C.asX p.1 p.2) (aVr (U x)) :=
        ((hAc.comp _ differentiableAt_fst).clm_apply differentiableAt_snd).add
          (hcc.comp _ differentiableAt_fst)
      rw [jiM hf, hx]
    have hright : ∀ᵐ x ∂mu,
        C.bdv.source (U x) (W 0 x, W 1 x)
          (EuclideanSpace.single (finProdFinEquiv (k.succ, a)) 1) = DB a k x := by
      filter_upwards [hdir, ae_restrict_mem measurableSet_ball] with x hx hxr
      have hBc := (hB.contDiffAt (hO.mem_nhds (hbase x hxr))).differentiableAt (by simp)
      have hdc := (hd.contDiffAt (hO.mem_nhds (hbase x hxr))).differentiableAt (by simp)
      rw [C.sTT _ _ hBc hdc]
      dsimp only [DB, B]
      have hf : Qk ℝ (fun p => C.source p.1 p.2) (aVr (U x)) :=
        ((hBc.comp _ differentiableAt_fst).clm_apply differentiableAt_snd).add
          (hdc.comp _ differentiableAt_fst)
      rw [jiM hf, hx]
    calc
      _ = ∫ x in ball center r, ∑ i : Fin 2,
          DF a k i x * fderiv ℝ phi x (EuclideanSpace.single i 1) := by
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr hleft] with x hx
        dsimp only [U, J, W] at hx
        simp only [hx]
      _ = _ := nWB k (bzV a) (kNl a k)
          (fun i => ((hFd a i).2 k).2) ((hBd a).2 k).2 (heq a) hp hpc hps
      _ = _ := integral_congr_ae (hright.mono fun x hx => by rw [hx])
theorem sTW {m : ℕ}
    {u : aW → Qa ℝ (Fin m)}
    {V : Fin 2 → aW → Qa ℝ (Fin m)} {center : aW} {R : ℝ}
    (S : bsC u V center R) (C : a8P m)
    (aqc : S.asX = C.asX) (hsource : S.source = C.source)
    (G : bB4 u V center R) (H : dM6 u V center G.radius)
    {O : Set (aW × Qa ℝ (Fin m))} (hO : IsOpen O)
    (hmap : MapsTo (fun x => (x, u x)) (closedBall center G.radius) O)
    (hA : Qf ℝ ∞ C.principal O) (hc : Qf ℝ ∞ C.be5 O)
    (hB : Qf ℝ ∞ C.boe O) (hd : Qf ℝ ∞ C.bB6 O)
    {nu : ℝ} (hnu : 0 < nu)
    (atg : ∀ z ∈ O, ∀ q, nu * ‖q‖ ^ 2 ≤ C.principal z q q) :
    ∃ r, 0 < r ∧ r < H.radius / 2 ∧
      MapsTo (fun x => (x, a3Z u x)) (closedBall center r)
        {z | (z.1, ajH (0 : Fin 3) z.2) ∈ O} ∧
      ∃ T : bsC
          (a3Z u) (bp6 V G.k8) center r,
        T.asX = C.bdv.asX ∧ T.source = C.bdv.source := by
  let J := a3Z u
  let W := bp6 V G.k8
  let rho := H.radius / 2
  have jD : 0 < rho := half_pos H.radius_pos
  obtain ⟨hJ, _, hW, hw⟩ := jiJ G H
  let P := {z : aW × Qa ℝ (Fin (3 * m)) |
    (z.1, ajH (0 : Fin 3) z.2) ∈ O}
  have hP : IsOpen P := hO.preimage
    (continuous_fst.prodMk ((ajH (0 : Fin 3)).continuous.comp continuous_snd))
  have hcenter : (center, J center) ∈ P := by
    change (center, ajH (0 : Fin 3) (a3Z u center)) ∈ O
    rw [dxV]
    exact hmap (mem_closedBall_self G.radius_pos.le)
  obtain ⟨d, akF, hball⟩ := Metric.isOpen_iff.mp hP (center, J center) hcenter
  let delta := d / 2
  have hdelta : 0 < delta := half_pos akF
  have gnA : ContinuousAt J center := hJ.continuousAt (closedBall_mem_nhds center jD)
  obtain ⟨s, hs, hJs⟩ := Metric.continuousAt_iff.mp gnA (delta / 2) (half_pos hdelta)
  let r := min (rho / 2) (min (d / 2) (s / 2))
  have hr : 0 < r := lt_min (half_pos jD) (lt_min (half_pos akF) (half_pos hs))
  have a2A : r < rho := (min_le_left _ _).trans_lt (half_lt_self jD)
  have hrd : r < d := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt
    (half_lt_self akF)
  have hrs : r < s := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
    (half_lt_self hs)
  have hsubset : closedBall center r ×ˢ closedBall (J center) delta ⊆ P := by
    intro z hz
    apply hball
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(mem_closedBall.mp hz.1).trans_lt hrd,
      (mem_closedBall.mp hz.2).trans_lt (half_lt_self akF)⟩
  have hrange : MapsTo J (closedBall center r) (ball (J center) (delta / 2)) := by
    intro x hx
    exact mem_ball.mpr (hJs ((mem_closedBall.mp hx).trans_lt hrs))
  have en6 : MapsTo (fun x => (x, J x)) (closedBall center r) P := by
    intro x hx
    exact hsubset ⟨hx, mem_closedBall.mpr ((mem_ball.mp (hrange hx)).le.trans
      (half_le_self hdelta.le))⟩
  have hcols (i : Fin 2) : MemLp (W i) 2 (volume.restrict (ball center r)) :=
    (hW i).mono_measure (Measure.restrict_mono (ball_subset_ball a2A.le) le_rfl)
  have aaj (i : Fin 2) (a : Fin (3 * m)) :
      aaK i (fun x => W i x a) (fun x => J x a) (ball center r) :=
    (hw i a).restrict isOpen_ball (ball_subset_ball a2A.le)
  have hsm := C.nWC hO hA hc hB hd
  obtain ⟨T, htF, htB⟩ := nWD C.bdv hr hdelta hnu
    (hJ.mono (closedBall_subset_closedBall a2A.le)) hcols aaj hrange
    (fun z hz => (hsm.1.contDiffAt (hP.mem_nhds (hsubset hz))).of_le (by simp))
    (fun z hz => (hsm.2.1.contDiffAt (hP.mem_nhds (hsubset hz))).of_le (by simp))
    (fun z hz => (hsm.2.2.1.contDiffAt (hP.mem_nhds (hsubset hz))).of_le (by simp))
    (fun z hz => (hsm.2.2.2.contDiffAt (hP.mem_nhds (hsubset hz))).of_le (by simp))
    (fun z hz q => C.nWE z hnu.le (atg _ (hsubset hz)) q)
    (fun a phi hp hpc hps => sTV S C aqc hsource G H
      hO hmap (hA.of_le (by simp)) (hc.of_le (by simp)) (hB.of_le (by simp))
      (hd.of_le (by simp)) hr a2A a hp hpc hps)
  exact ⟨r, hr, a2A, en6, T, htF, htB⟩
theorem sTX {m k : ℕ}
    {u : aW → Qa ℝ (Fin m)} {center : aW} {r : ℝ}
    (hr : 0 < r) (hu : Qf ℝ 1 u (ball center r))
    (hJ : ContDiffAt ℝ k (a3Z u) center) : ContDiffAt ℝ (k + 1) u center := by
  let A (z : Qa ℝ (Fin (3 * m))) : aW →L[ℝ] Qa ℝ (Fin m) :=
    ∑ i : Fin 2, (EuclideanSpace.proj i).smulRight (ajH i.succ z)
  have hA : ContDiff ℝ ∞ A := by
    apply contDiff_clm_apply_iff.mpr
    intro v
    change ContDiff ℝ ∞ (fun z => ∑ i : Fin 2, v i • ajH i.succ z)
    apply ContDiff.sum
    intro i _
    exact (ajH (m := m) i.succ).contDiff.const_smul (v i)
  have he : fderiv ℝ u = A ∘ a3Z u := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ u x v = ∑ i : Fin 2, v i • ajH i.succ (a3Z u x)
    simp_rw [fEH, ← map_smul]
    rw [← map_sum]
    congr 1
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v).symm
  apply contDiffAt_succ_iff_hasFDerivAt.mpr
  refine ⟨fderiv ℝ u, ⟨ball center r, ball_mem_nhds center hr, ?_⟩, ?_⟩
  · intro x hx
    exact ((hu.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  · rw [he]
    exact (hA.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.comp center hJ
theorem sTY :
    ∃ delta : ℝ, 0 < delta ∧ ∀ (k m : ℕ)
      {u : aW → Qa ℝ (Fin m)}
      {V : Fin 2 → aW → Qa ℝ (Fin m)} {center : aW} {R : ℝ}
      (S : bsC u V center R) (C : a8P m),
      S.asX = C.asX → S.source = C.source →
      ∀ {O : Set (aW × Qa ℝ (Fin m))}, IsOpen O →
      MapsTo (fun x => (x, u x)) (closedBall center R) O →
      Qf ℝ ∞ C.principal O → Qf ℝ ∞ C.be5 O →
      Qf ℝ ∞ C.boe O → Qf ℝ ∞ C.bB6 O →
      ∀ {nu : ℝ}, 0 < nu →
      (∀ z ∈ O, ∀ q, nu * ‖q‖ ^ 2 ≤ C.principal z q q) →
      eIT C O delta → ContDiffAt ℝ k u center := by
  obtain ⟨delta, hdelta, aru⟩ := sTZ
  refine ⟨delta, hdelta, ?_⟩
  intro k
  induction k with
  | zero =>
    intro m u V center R S C _ _ O _ _ _ _ _ _ nu _ _ _
    exact contDiffAt_zero.mpr ⟨closedBall center R,
      closedBall_mem_nhds center S.radius_pos, S.a8N⟩
  | succ k ih =>
    intro m u V center R S C aqc hsource O hO hmap hA hc hB hd nu hnu atg N
    obtain ⟨G⟩ := sTr S
    have nWF : MapsTo (fun x => (x, u x)) (closedBall center G.radius) O :=
      hmap.mono_left (closedBall_subset_closedBall G.bgR.le)
    obtain ⟨H⟩ := aru m S C aqc hsource G hO nWF (hA.of_le (by simp))
      (hc.of_le (by simp)) hB.continuousOn hd.continuousOn N
    obtain ⟨r, _, _, sT0, T, htF, htB⟩ := sTW
      S C aqc hsource G H hO nWF hA hc hB hd hnu atg
    let P := {z : aW × Qa ℝ (Fin (3 * m)) |
      (z.1, ajH (0 : Fin 3) z.2) ∈ O}
    have hP : IsOpen P := hO.preimage
      (continuous_fst.prodMk ((ajH (0 : Fin 3)).continuous.comp continuous_snd))
    have hsm := C.nWC hO hA hc hB hd
    have hJ := ih (3 * m) T C.bdv htF htB hP sT0
      hsm.1 hsm.2.1 hsm.2.2.1 hsm.2.2.2 hnu
      (fun z hz q => C.nWE z hnu.le (atg _ hz) q) (N.bdv hdelta.le)
    exact sTX H.radius_pos H.jiN hJ
end PoincareMT.q6
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zQm
    (D : Qi 𝓘(Real, E2 × Real) (𝓡 3) (E2 × Real) E3 ∞)
    (height : E3 → Real) (zQn : E2 → Real)
    (hDh : ∀ z ∈ D.source, height (D z) = zQn z.1)
    (a : E2 → Real) {V : Set E2} (hV : IsOpen V) (ha : Qf Real ∞ a V)
    {K : Set E2} (hK : Qd K) (hKV : K ⊆ V)
    {W : Set E3} (aRb : ∀ z ∈ D.source, D z ∈ W → z.2 = 0)
    (hazero : ∀ y ∈ V, D (y, 0) ∈ W → a y = 0)
    {U : Set E3} (hU : IsOpen U)
    (iJf : ∀ t ∈ Icc (0 : Real) 1, ∀ y ∈ K,
      (y, (1 - t) * a y) ∈ D.source ∧ D (y, (1 - t) * a y) ∈ U) :
    ∃ S : Set E3, Qd S ∧ S ⊆ U ∧ S ⊆ D.target ∧
      ∃ G : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ z ∉ S, G z = z) ∧ (∀ z, height (G z) = height z) ∧
        EqOn G id W ∧ ∀ y ∈ K, G (D (y, a y)) = D (y, 0) := by
  let Q := D.source ∩ (V ×ˢ (univ : Set Real))
  have hQ : IsOpen Q := D.open_source.inter (hV.prod isOpen_univ)
  have hopen : IsOpen (Q ∩ D ⁻¹' U) :=
    (D.toOpenPartialHomeomorph.continuousOn.mono inter_subset_left).isOpen_inter_preimage hQ hU
  obtain ⟨S₀, hS₀, mvS, F, arE, fgH, avB, cfj⟩ :=
    zGw a hV ha hK hKV hopen
      (fun t ht y hy => ⟨⟨(iJf t ht y hy).1, hKV hy, mem_univ _⟩,
        (iJf t ht y hy).2⟩)
  have frz : S₀ ⊆ D.source := fun z hz => (mvS hz).1.1
  have bLS : MapsTo F D.source D.source := by
    intro z hz
    by_contra hn
    have hnot : F z ∉ S₀ := fun hh => hn (frz hh)
    have heq : F z = z := F.injective (arE (F z) hnot)
    exact hn (heq.symm ▸ hz)
  obtain ⟨G, hGS, atp, _, czX, _⟩ :=
    zEr D F hS₀ frz arE
  refine ⟨D '' S₀, hGS, ?_, ?_, G, atp, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (mvS hz).2
  · rintro _ ⟨z, hz, rfl⟩
    exact D.map_source (frz hz)
  · intro z
    by_cases hz : z ∈ D '' S₀
    · obtain ⟨u, hu, rfl⟩ := hz
      rw [czX u (frz hu), hDh _ (bLS (frz hu)), fgH, hDh _ (frz hu)]
    · rw [atp z hz]
  · intro z hzW
    by_cases hz : z ∈ D '' S₀
    · obtain ⟨u, hu, rfl⟩ := hz
      have hu0 := aRb u (frz hu) hzW
      have heq : u = (u.1, 0) := Prod.ext rfl hu0
      have ha0 : a u.1 = 0 := hazero u.1 (mvS hu).1.2.1 (heq ▸ hzW)
      change G (D u) = D u
      rw [czX u (frz hu)]
      have hf : F u = u := avB u.1 u.2 ha0
      rw [hf]
    · exact atp z hz
  · intro y hy
    have hsource : (y, a y) ∈ D.source := by
      simpa only [sub_zero, one_mul] using (iJf 0 (by simp) y hy).1
    rw [czX (y, a y) hsource, cfj y hy]
open ahp
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qb E2 S2}
theorem zQl
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves)
    (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh)
    (i : Fin 3) {N : Set E3} (hN : IsOpen N)
    (eY9 : (fun y => data.toalJ.aa7
      (data.am9 i y)) '' sphere (0 : E2) 1 ⊆ N) :
    ∃ (c : Real)
      (D : Qi 𝓘(Real, E2 × Real) (𝓡 3) (E2 × Real) E3 ∞)
      (T : Qi (𝓡 2) (𝓡 2) E2 E2 ∞) (O : Set E2) (S : Set E3),
      (c = data.ends.adT ∨ c = data.ends.adM) ∧
      sphere (0 : E2) 1 ×ˢ ({0} : Set Real) ⊆ D.source ∧
      (∀ q ∈ sphere (0 : E2) 1,
        D (q, 0) = data.toalJ.aa7 (data.am9 i q)) ∧
      (∀ z ∈ D.source, inner Real (M.v : E3) (D z) = c + ‖z.1‖ - 1 ∧
        ‖data.toalJ.aa7.symm (D z)‖ = 1 + z.2) ∧
      sphere (0 : E2) 1 ⊆ T.source ∧
      T '' sphere (0 : E2) 1 = sphere (0 : E2) 1 ∧
      T.source ⊆ (data.aUY i).source ∧
      IsOpen O ∧ sphere (0 : E2) 1 ⊆ O ∧
      Qd (closure O) ∧ closure O ⊆ T.target ∧
      (∀ y ∈ closure O, (y, 0) ∈ D.source) ∧
      Qd S ∧ S ⊆ N ∧ S ⊆ D.target ∧
      ∃ G : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ z ∉ S, G z = z) ∧
        (∀ z, inner Real (M.v : E3) (G z) = inner Real (M.v : E3) z) ∧
        EqOn G id (data.toalJ.flatten ⁻¹'
          data.toalJ.aqh) ∧
        ∀ y ∈ closure O,
          G (eAA data H i (T.symm y)) = D (y, 0) := by
  obtain ⟨c, hc, D, hDs, hDq, hDh, T, a, hTc, hTi, hTs, ha, hac, r7, _,
      V, hV, hcV, hVT, hVD, hazero⟩ :=
    zQo data hg Φ χ H hH hχ apm ae0 i
  let Q := D.source ∩ D ⁻¹' N
  have hQ : IsOpen Q := D.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
    D.open_source hN
  let q : E2 × Real → E2 × Real := fun z => (z.1, (1 - z.2) * a z.1)
  have hq : Qg q (V ×ˢ (univ : Set Real)) := continuousOn_fst.prodMk
    ((continuousOn_const.sub continuousOn_snd).mul
      (ha.continuousOn.comp continuousOn_fst (fun z hz => hVT hz.1)))
  have etR : IsOpen ((V ×ˢ (univ : Set Real)) ∩ q ⁻¹' Q) :=
    hq.isOpen_inter_preimage (hV.prod isOpen_univ) hQ
  have iJg : sphere (0 : E2) 1 ×ˢ Icc (0 : Real) 1 ⊆
      (V ×ˢ (univ : Set Real)) ∩ q ⁻¹' Q := by
    rintro ⟨y, t⟩ ⟨hy, _⟩
    refine ⟨⟨hcV hy, mem_univ _⟩, ?_⟩
    change (y, (1 - t) * a y) ∈ Q
    rw [hac hy, mul_zero]
    refine ⟨hDs ⟨hy, rfl⟩, ?_⟩
    change D (y, 0) ∈ N
    rw [hDq y hy]
    exact eY9 (mem_image_of_mem _ hy)
  obtain ⟨U, J, hU, _, hcU, hIJ, hUJ⟩ := generalized_tube_lemma
    (isCompact_sphere (0 : E2) 1) isCompact_Icc etR iJg
  obtain ⟨O, hO, hcO, hOV⟩ := (isCompact_sphere (0 : E2) 1).exists_isOpen_closure_subset
    (((hV.inter hU).inter isOpen_ball).mem_nhdsSet.mpr
      (subset_inter (subset_inter hcV hcU) (sphere_subset_closedBall.trans
        (closedBall_subset_ball (by norm_num : (1 : Real) < 2)))))
  have j8g : closure O ⊆ V := fun y hy => (hOV hy).1.1
  have hOc : Qd (closure O) := (isCompact_closedBall (0 : E2) 2).of_isClosed_subset
    isClosed_closure (fun x hx => ball_subset_closedBall (hOV hx).2)
  let W := data.toalJ.flatten ⁻¹' data.toalJ.aqh
  have aRb (z : E2 × Real) (hz : z ∈ D.source) (hw : D z ∈ W) : z.2 = 0 := by
    have oL : data.toalJ.aqh ⊆
        data.toalJ.flatten ''
          (data.toalJ.aa7 '' sphere (0 : E3) 1) := by
      rw [data.dGU]
      exact subset_union_left
    obtain ⟨u, ⟨v, hv, rfl⟩, heq⟩ := oL hw
    have a5u : data.toalJ.aa7 v = D z :=
      data.toalJ.flatten.injective heq
    have hnorm : ‖data.toalJ.aa7.symm (D z)‖ = 1 := by
      rw [← a5u, Diffeomorph.symm_apply_apply]
      exact mem_sphere_zero_iff_norm.mp hv
    have hh := (hDh z hz).2
    linarith
  have iJf : ∀ t ∈ Icc (0 : Real) 1, ∀ y ∈ closure O,
      (y, (1 - t) * a y) ∈ D.source ∧ D (y, (1 - t) * a y) ∈ N := by
    intro t ht y hy
    exact (hUJ (show (y, t) ∈ U ×ˢ J from ⟨(hOV hy).1.2, hIJ ht⟩)).2
  obtain ⟨S, hS, hSN, hSD, G, atp, bgb, hGW, a6r⟩ :=
    zQm D
      (inner Real (M.v : E3)) (fun y => c + ‖y‖ - 1)
      (fun z hz => (hDh z hz).1) a hV (ha.mono hVT) hOc j8g
      aRb hazero hN iJf
  refine ⟨c, D, T, O, S, hc, hDs, hDq, hDh, hTc, hTi, hTs, hO, hcO, hOc,
    j8g.trans hVT, fun y hy => hVD y (j8g hy), hS, hSN, hSD,
    G, atp, bgb, hGW, ?_⟩
  intro y hy
  rw [(r7 y (hVT (j8g hy))).2]
  exact a6r y hy
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp Plane.deX.deY
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qb E2 S2}
theorem zAv
    (hg : g ∈ M.tree.leaves) (ds : Fin 3 → alJ M P p e)
    (hzero : (ds 0).model = Saddle.shear)
    (hone : (ds 1).model = Saddle.Nested.shear (3 / 10))
    (htwo : (ds 2).model = Saddle.Nested.shear (3 / 10))
    (jg : (ds 2).scale = (ds 1).scale)
    (lC : (ds 2).ap8 = bYh (ds 1).ap8)
    (hD : ∀ i, (ds i).D = (ds 0).D)
    (hframe : ∀ i, (ds i).frame = (ds 0).frame)
    (hP : P.aIS ((fun q => inner Real (M.v : E3) (M.D (f q))) ''
      {q | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun y => inner Real (M.v : E3) (M.D (f y))) q = 0}))
    (adJ : P.a4M) (hp : p ∈ P.core)
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real (M.v : E3) (g q)) p = 0)
    (hunique : ∀ q ∈ P.core,
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real (M.v : E3) (g q)) q = 0 → q = p)
    (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2)
    (hcount : Nat.card (ds 0).ends.aE1 = 2) :
    ∃ ε : Real, 0 < ε ∧ ∀ t ∈ Ioc (0 : Real) ε,
      ∃ k : Fin 3, ∃ C D : Fin 2 → S1 → E2,
        (∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (C i)) ∧
        (∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (D i)) ∧
        Injective (fun x : Fin 2 × S1 => C x.1 x.2) ∧
        Injective (fun x : Fin 2 × S1 => D x.1 x.2) ∧
        (⋃ i, range (C i)) = (ds k).A (inner Real (M.v : E3) (g p) - t) ∧
        (⋃ i, range (D i)) = (ds k).B (inner Real (M.v : E3) (g p) - t) ∧
        (∀ i, Saddle.toE2 ((ds k).flatten (g (e (aUW t i 0)))) ∈ range (C i)) ∧
        (∀ i, Saddle.toE2 ((ds k).flatten (g (e (aUW t i 0)))) ∈ range (D i)) ∧
        ∀ i j : Fin 2, i ≠ j → (aOI (C i) (C j) ↔ aOI (D i) (D j)) := by
  classical
  obtain ⟨rA, δA, _, _, hδA, _, qqZ, adD⟩ :=
    zBB hg (ds 0) hP adJ hp hc hunique
      he0 hep he hei zF hcount
  obtain ⟨r0, δ0, _, _, hδ0, _, qq0, aPF⟩ :=
    zzN (ds 0) hzero zF
  obtain ⟨δN, hδN, aF5⟩ := zzT
    (ds 1) (ds 2) hone htwo jg lC zF
  refine ⟨min δA (min δ0 δN), lt_min hδA (lt_min hδ0 hδN), ?_⟩
  intro t ht
  have htA : t ∈ Ioc (0 : Real) δA := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have ht0 : t ∈ Ioc (0 : Real) δ0 :=
    ⟨ht.1, ht.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have htN : t ∈ Ioc (0 : Real) δN :=
    ⟨ht.1, ht.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨C, hC, hiC, aJM, mqM⟩ := adD t htA
  obtain ⟨D0, h0, hi0, cQL, zBC, hn0, zBD⟩ := aPF t ht0
  obtain ⟨D1, D2, h1, h2, hi1, hi2, dQn, zBE, zBF, zBG,
    _, _, ake⟩ := aF5 t htN
  let D : Fin 3 → Fin 2 → S1 → E2 := ![D0, D1, D2]
  have hsm (k : Fin 3) (i) :
      _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (D k i) := by
    fin_cases k
    · exact h0 i
    · exact h1 i
    · exact h2 i
  have zBH : aOI (D 1 0) (D 1 1) ∨ aOI (D 1 1) (D 1 0) := by
    rcases ake with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have aCw : (aOI (D 2 0) (D 2 1) ↔ aOI (D 1 1) (D 1 0)) ∧
      (aOI (D 2 1) (D 2 0) ↔ aOI (D 1 0) (D 1 1)) := by
    have ha := fq4 (D1 0) (D1 1) (h1 0) (h1 1)
    have hb := fq4 (D1 1) (D1 0) (h1 1) (h1 0)
    have hc' := fq4 (D2 0) (D2 1) (h2 0) (h2 1)
    have hd := fq4 (D2 1) (D2 0) (h2 1) (h2 0)
    change (aOI (D2 0) (D2 1) ↔ aOI (D1 1) (D1 0)) ∧
      (aOI (D2 1) (D2 0) ↔ aOI (D1 0) (D1 1))
    rcases ake with h | h
    · exact ⟨⟨fun h' => (hd h.2 h').elim, fun h' => (ha h.1 h').elim⟩,
        ⟨fun _ => h.1, fun _ => h.2⟩⟩
    · exact ⟨⟨fun _ => h.1, fun _ => h.2⟩,
        ⟨fun h' => (hc' h.2 h').elim, fun h' => (hb h.1 h').elim⟩⟩
  obtain ⟨k, hk⟩ := zBI C D hC hsm
    hn0 zBD zBH aCw
  have hflat (k) : (ds k).flatten = (ds 0).flatten := by
    simp only [alJ.flatten, hD k, hframe k]
  have hA (k) : (ds k).A = (ds 0).A := by
    funext z
    change {x | Saddle.toE3 x z ∈ (ds k).flatten '' range g} =
      {x | Saddle.toE3 x z ∈ (ds 0).flatten '' range g}
    rw [hflat k]
  refine ⟨k, C, D k, hC, hsm k, hiC, ?_, ?_, ?_, ?_, ?_, hk⟩
  · fin_cases k
    · exact hi0
    · exact hi1
    · exact hi2
  · rw [hA]
    exact aJM
  · fin_cases k
    · exact cQL
    · exact dQn
    · exact zBE
  · intro i
    rw [hflat]
    exact mqM i 0 ⟨by linarith [bUy (htA.2.trans_lt qqZ)],
      (bUy (htA.2.trans_lt qqZ)).le⟩
  · fin_cases k
    · intro i
      exact zBC i 0 ⟨by linarith [bUy (ht0.2.trans_lt qq0)],
        (bUy (ht0.2.trans_lt qq0)).le⟩
    · exact zBF
    · exact zBG
end Poincare.Manifold.kG.akl.Terminal
end
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem j3.aby4
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qb X V3} {R K C F : Set X} {j : V2 → X}
    (he : j3 e K) (hK : Qd K) (hR : IsClosed R) (hKR : K ⊆ R)
    (beF : IsConnected R) (j6 : bKn R)
    (hC : IsClosed C) (bgj : IsConnected C) (hCR : C ⊆ R)
    (hBC : frontier R ⊆ C) (hF : Qd F) (hFR : F ⊆ R)
    (aHb : (Subtype.val : R → X) ⁻¹' C ⊆
      interior ((Subtype.val : R → X) ⁻¹' K))
    (hrel : frontier ((Subtype.val : R → X) ⁻¹' K) = (Subtype.val : R → X) ⁻¹' F)
    (cW : frontier K = frontier R ∪ F)
    (hloops : ∀ (x : R) (p : Path x x),
      (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' F) →
      ∃ H : p.Homotopy (Path.refl x),
        ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C)
    (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hjK : MapsTo j D K) (hjC : Disjoint (j '' D) C)
    (kZ : ∀ z : D, j z ∈ F ↔ (z : V2) ∈ Q) :
    ∃ (P : uY e K j) (anW : Set X) (x : X) (M : Set X),
      MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) (R \ C) ∧
      j3 e P.vY ∧ Qd P.vY ∧ P.vY ⊆ K ∧
      anW = (F \ P.acw) ∪ P.agy ∧ Qd anW ∧
      frontier P.vY = frontier R ∪ anW ∧
      x ∈ C ∧ M = _root_.connectedComponentIn P.vY x ∧
      Qd M ∧ IsConnected M ∧ j3 e M ∧
      C ⊆ M ∧ M ⊆ P.vY ∧ M ⊆ R ∧
      (anW ∩ M).Nonempty ∧ Qd (anW ∩ M) ∧ anW ∩ M ⊆ interior R ∧
      Disjoint (frontier R) (anW ∩ M) ∧
      frontier M = frontier R ∪ (anW ∩ M) ∧
      frontier ((Subtype.val : R → X) ⁻¹' M) =
        (Subtype.val : R → X) ⁻¹' (anW ∩ M) ∧
      ((Subtype.val : R → X) ⁻¹' C ⊆ interior ((Subtype.val : R → X) ⁻¹' M)) ∧
      ((Subtype.val : R → X) ⁻¹' frontier R ⊆
        interior ((Subtype.val : R → X) ⁻¹' M)) ∧
      (∀ (y : R) (p : Path y y),
        (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' (anW ∩ M)) →
        ∃ H : p.Homotopy (Path.refl y),
          ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        IsOpen ((Subtype.val : K → X) ⁻¹' (P.map '' (D ×ˢ Ioo (-ε) ε))) ∧
        IsOpen ((Subtype.val : frontier K → X) ⁻¹'
          (P.map '' (Q ×ˢ Ioo (-ε) ε))) := by
  obtain ⟨P, anW, cQ, _, hPL, hcompact, hsub, heq, bRb,
    cWC, _, bjJ, e35, e36, _, _, _, _, _, _, _, aMH⟩ :=
    he.aby5
      hK hR hKR hC hBC hFR aHb hrel cW hj hemb hjK hjC kZ
  obtain ⟨_, _, j8⟩ :=
    Set.eiM hC hBC hFR aHb hrel cW
  have m2b := P.m2c hF j8 subset_rfl cQ
    (aMH (3 / 4) (by norm_num) (by norm_num)).2 hloops
  have eip : anW ⊆ interior R := by
    intro y hy
    exact (mem_interior_iff_notMem_frontier (cWC hy).1).mpr
      (fun h => (cWC hy).2 (hBC h))
  obtain ⟨x, M, hx, hM, hMc, bNd, cEZ, hCM, coV, hMR,
    hne, gbA, gbB, hdisj, a3u, e3P, dZN, iXA⟩ :=
    hPL.rfJ hcompact (hsub.trans hKR)
      beF j6 bgj hCR hBC bRb eip bjJ e35 e36
  refine ⟨P, anW, x, M, cQ, hPL, hcompact, hsub, heq, bRb,
    bjJ, hx, hM, hMc, bNd, cEZ, hCM, coV, hMR,
    hne, gbA, gbB, hdisj, a3u, e3P, dZN, iXA, ?_, aMH⟩
  intro y p hp
  apply m2b y p
  intro t
  exact heq.subset (hp t).1
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem uY.abzL
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qb X V3} {K H L : Set X} {j : V2 → X}
    (P : uY e L j)
    (he : j3 e K) (hK : Qd K)
    (hKH : K ⊆ interior H) (hL : L = H ∩ (interior K)ᶜ)
    (brD : frontier L = frontier K ∪ (frontier H ∩ (interior K)ᶜ))
    (m2l : P.wR ⊆ interior H)
    (b25 : j3 e P.vY)
    (hint : interior P.vY = interior L \ P.wR)
    (bUH : frontier P.vY = (frontier L \ P.acw) ∪ P.agy)
    (adq : P.wR ∩ P.vY = P.agy) :
    j3 e (K ∪ P.wR) ∧ Qd (K ∪ P.wR) ∧
      K ∪ P.wR ⊆ interior H ∧
      K ∪ P.wR = (interior P.vY)ᶜ ∩ interior H ∧
      frontier (K ∪ P.wR) = (frontier K \ P.acw) ∪ P.agy := by
  have abzM : Qd P.wR :=
    P.brI (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have dsD := hK.union abzM
  have hJH : K ∪ P.wR ⊆ interior H := union_subset hKH m2l
  have iRd : interior L = interior H ∩ Kᶜ := by
    rw [hL, interior_inter, interior_compl, he.aJn]
  have bi1 : K ∪ P.wR = (interior P.vY)ᶜ ∩ interior H := by
    rw [hint, iRd]
    ext x
    constructor
    · intro hx
      refine ⟨?_, hJH hx⟩
      rintro ⟨⟨_, hxK⟩, biw⟩
      exact hx.elim hxK biw
    · rintro ⟨hxnot, hxH⟩
      by_cases hxK : x ∈ K
      · exact Or.inl hxK
      · exact Or.inr (by
          by_contra biw
          exact hxnot ⟨⟨hxH, hxK⟩, biw⟩)
  obtain ⟨a7r, abzN⟩ := b25.compl_interior
  have hJsub : K ∪ P.wR ⊆ (interior P.vY)ᶜ := by
    rw [bi1]
    exact inter_subset_left
  have cRD : IsOpen ((Subtype.val : {x // x ∉ interior P.vY} → X) ⁻¹'
      (K ∪ P.wR)) := by
    have heq : (Subtype.val : {x // x ∉ interior P.vY} → X) ⁻¹'
        (K ∪ P.wR) = (Subtype.val : {x // x ∉ interior P.vY} → X) ⁻¹' interior H := by
      ext x
      rw [bi1]
      exact and_iff_right x.property
    rw [heq]
    exact isOpen_interior.preimage continuous_subtype_val
  have hJPL := a7r.gQF hJsub dsD.isClosed cRD
  refine ⟨hJPL, dsD, hJH, bi1, ?_⟩
  rw [Set.b20 a7r.closed dsD.isClosed
    isOpen_interior bi1, abzN, bUH, brD]
  ext x
  constructor
  · rintro ⟨hxJ, (⟨hxK | hxH, hxnot⟩ | arW)⟩
    · exact Or.inl ⟨hxK, hxnot⟩
    · exact False.elim (hxH.1.2 (hJH hxJ))
    · exact Or.inr arW
  · rintro (⟨hxK, hxnot⟩ | arW)
    · exact ⟨Or.inl (he.closed.frontier_subset hxK), Or.inl ⟨Or.inl hxK, hxnot⟩⟩
    · exact ⟨Or.inr (adq.symm ▸ arW).1, Or.inr arW⟩
theorem uY.mDn
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qb X V3} {K H L : Set X} {j : V2 → X}
    (P : uY e L j)
    (he : j3 e K) (hK : Qd K)
    (hKH : K ⊆ interior H) (hL : L = H ∩ (interior K)ᶜ)
    (brD : frontier L = frontier K ∪ (frontier H ∩ (interior K)ᶜ))
    (m2l : P.wR ⊆ interior H)
    (b25 : j3 e P.vY)
    (hint : interior P.vY = interior L \ P.wR)
    (bUH : frontier P.vY = (frontier L \ P.acw) ∪ P.agy)
    (adq : P.wR ∩ P.vY = P.agy)
    (aMH : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      IsOpen ((Subtype.val : L → X) ⁻¹'
        (P.map '' (closedBall (0 : V2) 1 ×ˢ Ioo (-ε) ε))) ∧
      IsOpen ((Subtype.val : frontier L → X) ⁻¹'
        (P.map '' (sphere (0 : V2) 1 ×ˢ Ioo (-ε) ε)))) :
    j3 e (K ∪ P.wR) ∧ Qd (K ∪ P.wR) ∧
      K ∪ P.wR ⊆ interior H ∧
      K ∪ P.wR = (interior P.vY)ᶜ ∩ interior H ∧
      frontier (K ∪ P.wR) = (frontier K \ P.acw) ∪ P.agy ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        IsOpen ((Subtype.val : L → X) ⁻¹'
          (P.map '' (closedBall (0 : V2) 1 ×ˢ Ioo (-ε) ε))) ∧
        IsOpen ((Subtype.val : frontier L → X) ⁻¹'
          (P.map '' (sphere (0 : V2) 1 ×ˢ Ioo (-ε) ε))) ∧
        IsOpen ((Subtype.val : frontier K → X) ⁻¹'
          (P.map '' (sphere (0 : V2) 1 ×ˢ Ioo (-ε) ε))) := by
  obtain ⟨hPL, hcompact, hsub, heq, cW⟩ :=
    P.abzL he hK hKH hL brD m2l
      b25 hint bUH adq
  refine ⟨hPL, hcompact, hsub, heq, cW, ?_⟩
  intro ε hε hε1
  obtain ⟨hopen, ahi⟩ := aMH ε hε hε1
  refine ⟨hopen, ahi, ?_⟩
  let inclusion : frontier K → frontier L :=
    fun x => ⟨x, brD.symm.subset (Or.inl x.property)⟩
  have afe : Qj inclusion :=
    continuous_subtype_val.subtype_mk _
  exact ahi.preimage afe
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ
open PoincareMT.aY.dO PoincareMT.aY.dO.afx
open PoincareMT.aY.dO.Annuli
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "A" => (V1 × V2)
local notation "P2" => (ℝ × ℝ)
local notation "Rim" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
variable {M ι : Type*} [Qc M]
  {e : ι → Qb M V3} {S : SimplicialComplex ℝ A}
  {f : A → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C}
theorem Step.abfV (step : Step s t)
    {R : Set M} (he : PoincareMT.aY.j3 e R)
    (hS : S.space = afx.source) (hSf : S.faces.Finite)
    {j : A → t.Carrier} (hj : e5 t.charts j S.space)
    (hji : IsEmbedding (fun x : S.space ↦ j x))
    (hjR : MapsTo j S.space (t.projection ⁻¹' R))
    (kZ : ∀ x ∈ S.space, j x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ Rim)
    (ae5 : ∀ (b : Bool) (u : sphere (0 : V2) 1),
      j (endpoint b, u) = t.aRB hS b u)
    (hinj : ∀ b : Bool, Function.Injective
      (fun u : sphere (0 : V2) 1 ↦ f (endpoint b, u)))
    (hdis : Disjoint (range (fun u : sphere (0 : V2) 1 ↦ f (endpoint false, u)))
      (range (fun u : sphere (0 : V2) 1 ↦ f (endpoint true, u)))) :
    ∃ (period : Circle ≃ₜ sphere (0 : V2) 1) (H : Ann ≃ₜ S.space)
      (g : A → t.Carrier) (p : P2 → s.Carrier),
      fF
        (fun a : ℝ ↦ (period ((32 * a : ℝ) : Circle) : V2)) (Icc 0 1) ∧
      H.f8 ∧ H.symm.f8 ∧
      (∀ b z, (H (ab3 b z) : A) = (endpoint b, (period z : V2))) ∧
      (∀ x : Ann, (H x : A) ∈ Rim ↔ depth 8 x = -1 ∨ depth 8 x = 1) ∧
      e5 t.charts g S.space ∧
      IsEmbedding (fun x : S.space ↦ g x) ∧
      (∀ (b : Bool) (u : sphere (0 : V2) 1),
        g (endpoint b, u) = t.aRB hS b u) ∧
      (∀ x : Ann, p x = step.projection (step.inclusion (g (H x)))) ∧
      e5 s.charts p Ann ∧ MapsTo p Ann (s.projection ⁻¹' R) ∧
      (∀ x ∈ Ann, p x ∈ frontier (s.projection ⁻¹' R) ↔
        depth 8 x = -1 ∨ depth 8 x = 1) ∧
      (∀ b z, p (ab3 b z) = s.aRB hS b (period z)) ∧
      IsLocallyInjective (fun x : Ann ↦ p x) ∧
      Qd (aac p Ann) ∧
      (∀ x ∈ aac p Ann, -1 < depth 8 x ∧ depth 8 x < 1) ∧
      MapsTo p (aac p Ann) (interior (s.projection ⁻¹' R)) ∧
      (∀ x ∈ Ann, ∀ y ∈ Ann, x ≠ y → p x = p y →
        Nonempty (arZ s.charts p Ann (s.projection ⁻¹' R) x y)) ∧
      (∀ x ∈ Ann, ∀ y ∈ Ann, ∀ z ∈ Ann,
        x ≠ y → x ≠ z → p x = p y → p x = p z → y = z) ∧
      Nonempty (asJ p Ann) ∧
      Nat.card (ConnectedComponents (aac p Ann)) =
        Nat.card (ConnectedComponents
          (aac ((step.projection ∘ step.inclusion) ∘ g) S.space)) := by
  classical
  obtain ⟨g, hg, hgi, _, _, _, c5A, hp, _, hpR, hpf, dYs,
    mD, hunique, ⟨D⟩, K, G, _, _, _, _, hGs, _, _, kjN, _⟩ :=
    step.abdj he hS hSf hj hji hjR kZ
      ae5 hinj hdis
  let q := (step.projection ∘ step.inclusion) ∘ g
  have z8 : ∀ x ∈ S.space, ∀ y ∈ S.space, x ≠ y → q x = q y →
      Nonempty (arZ s.charts q S.space (s.projection ⁻¹' R) x y) := by
    intro x hx y hy hne hxy
    obtain ⟨D⟩ := mD ⟨x, hx⟩ ⟨y, hy⟩
      (fun hh ↦ hne (congrArg Subtype.val hh)) hxy
    exact mTU hgi hx hy hxy D
  have hinterior : MapsTo q (aac q S.space) (interior (s.projection ⁻¹' R)) :=
    eDk hpR hpf (hGs ▸ kjN)
  obtain ⟨period, H, p8, hH, hHi, hHv, hHb⟩ := gVf hS
  obtain ⟨p, hpv, bG1, fJu, mWU, hpc, aMk, gRV, hpu, hpD, abfW⟩ :=
    abfX s.compatible H hH hp hpR D hinterior z8 hunique
  have ah0 : ∀ x ∈ Ann, p x ∈ frontier (s.projection ⁻¹' R) ↔
      depth 8 x = -1 ∨ depth 8 x = 1 := by
    intro x hx
    rw [hpv ⟨x, hx⟩, hpf _ (H ⟨x, hx⟩).property, hHb]
  have dHP : ∀ x ∈ aac p Ann, -1 < depth 8 x ∧ depth 8 x < 1 := by
    intro x hx
    have hbound := arO.mp hx.1
    have hne : ¬ (depth 8 x = -1 ∨ depth 8 x = 1) := by
      intro hh
      exact disjoint_left.mp disjoint_interior_frontier (aMk hx)
        ((ah0 x hx.1).mpr hh)
    exact ⟨lt_of_le_of_ne hbound.1 (Ne.symm (fun hh ↦ hne (Or.inl hh))),
      lt_of_le_of_ne hbound.2 (fun hh ↦ hne (Or.inr hh))⟩
  refine ⟨period, H, g, p, p8, hH, hHi, hHv, hHb, hg, hgi, c5A, hpv,
    bG1, fJu, ah0, ?_, mWU, hpc, dHP, aMk, gRV, hpu, hpD, abfW⟩
  intro b z
  rw [hpv (ab3 b z), hHv]
  exact dYs b (period z)
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem anD.mUJ
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {S : Set E}
    {e : ι → OpenPartialHomeomorph X V3} {f : E → X} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) [Fintype D.complex.faces]
    (lP : D.core ⊆ interior R)
    (v : D.sample → ℝ × V3) (hv : v ∈ D.axis.vertices)
    {x y : E} (C : arZ e f S R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ v).space C.chart.source)
    (n8 : (D.complex.jZ v).n9 (fun z ↦ C.chart (D.inverse z)))
    (mJ : ∀ z ∈ (D.complex.jZ v).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0)
    (s : Bool → Finset (D.sample → ℝ × V3)) (hs : ∀ j, s j ∈ D.axis.faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, v ∈ s j)
    (hdisj : Disjoint (D.complex.m6 (s false)).space
      (D.complex.m6 (s true)).space)
    (G : ∀ b, oN ≃ₜ (D.complex.m6 (s b)).space)
    (hG : ∀ b, (G b).f8)
    (hQ : ∀ b eps delta (z : oN),
      (z : P2) ∈ ahI eps delta ↔
        (G b z : D.sample → ℝ × V3) ∈ a8p
          (D.complex.m6 (s b)).space
          (fun j w => C.chart (D.inverse w) j.castSucc) (fun _ => true) eps delta)
    (hcenter : ∀ b, (G b ⟨(0, 0),
      axu 0 false (left_mem_segment ℝ _ _)⟩ : D.sample → ℝ × V3) =
        (s b).centroid ℝ id) :
    let V := D.complex.m6 {v}
    let Z := V.space ∩ D.axis.space
    let face := fun (j : Fin 2) (sign : Bool) =>
      {z | z ∈ V.space ∧ C.chart (D.inverse z) j.castSucc = 0 ∧
        ax3.side sign (C.chart (D.inverse z) j.rev.castSucc)}
    let outer := fun j sign => face j sign ∩ (V.link v).space
    ∃ axis : Icc (0 : ℝ) 1 ≃ₜ Z, axis.f8 ∧
      (axis ⟨0, le_rfl, zero_le_one⟩ : D.sample → ℝ × V3) = (s false).centroid ℝ id ∧
      (axis ⟨1, zero_le_one, le_rfl⟩ : D.sample → ℝ × V3) = (s true).centroid ℝ id ∧
      ∀ j sign, ∃ map : ↥(afy j sign ×ˢ Icc (0 : ℝ) 1) ≃ₜ face j sign,
        map.f8 ∧
        (∀ t : Icc (0 : ℝ) 1,
          (map ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : D.sample → ℝ × V3) = axis t) ∧
        (∀ b (z : afy j sign),
          (map ⟨(z, if b then 1 else 0), z.property, by cases b <;> simp⟩ : D.sample → ℝ × V3) =
            G b ⟨z, axu j sign z.property⟩) ∧
        (∀ z : ↥(afy j sign ×ˢ Icc (0 : ℝ) 1),
          (z : P2 × ℝ) ∈ cpF 0 1 ↔ (map z : D.sample → ℝ × V3) ∈ Z) ∧
        (∀ z : ↥(afy j sign ×ˢ Icc (0 : ℝ) 1),
          (z : P2 × ℝ) ∈ dJe j sign 0 1 ↔
            (map z : D.sample → ℝ × V3) ∈ outer j sign) ∧
        ∀ b (z : ↥(afy j sign ×ˢ Icc (0 : ℝ) 1)),
          (z : P2 × ℝ) ∈ afy j sign ×ˢ {if b then 1 else 0} ↔
            (map z : D.sample → ℝ × V3) ∈ cw3
              (D.complex.m6 (s b)).space
              (fun j w => C.chart (D.inverse w) j.castSucc) (fun _ => true) j sign := by
  classical
  let V := D.complex.m6 {v}
  let Z := V.space ∩ D.axis.space
  let J := fun b => (D.complex.m6 (s b)).space
  let center := fun b => (s b).centroid ℝ id
  let c := fun (j : Fin 2) z => C.chart (D.inverse z) j.castSucc
  let face := fun (j : Fin 2) (sign : Bool) =>
    {z | z ∈ V.space ∧ c j z = 0 ∧ ax3.side sign (c j.rev z)}
  let outer := fun j sign => face j sign ∩ (V.link v).space
  let rad := fun b j sign => cw3 (J b) c (fun _ => true) j sign
  let corner := fun b j sign => (G b ⟨aoj j sign,
    axu j sign (right_mem_segment ℝ _ _)⟩ : D.sample → ℝ × V3)
  obtain ⟨_, q7⟩ := D.f9n lP v hv C hC n8 mJ
  obtain ⟨fq, hne, hZ, axis, aIK, f6V, iTh⟩ :=
    D.mUH lP v hv s hs hcard hvs hdisj
  have hJV (b : Bool) : J b ⊆ V.space :=
    zV (D.complex.a04
      (Finset.singleton_subset_iff.mpr (hvs b)))
  have a2e (b : Bool) : J b ⊆ (V.link v).space :=
    D.f9o (s b) (hs b) (hcard b) v (hvs b)
  have e20 (b : Bool) (j : Fin 2) (sign : Bool) (z : oN) :
      (z : P2) ∈ afy j sign ↔ (G b z : D.sample → ℝ × V3) ∈ rad b j sign :=
    gUU (J b) c (G b) (hQ b) j sign z
  have cMy (b : Bool) (j : Fin 2) (sign : Bool) : rad b j sign ⊆ J b :=
    fun _ hz => hz.1
  have hrad (b : Bool) (j : Fin 2) (sign : Bool) :
      c8 ℝ (rad b j sign) {center b, corner b j sign} := by
    have h := mUL (G b) (hG b) j sign
      (cMy b j sign) (e20 b j sign)
    simpa only [hcenter] using h
  have e21 (b : Bool) (j : Fin 2) (sign : Bool) : rad b j sign ⊆ outer j sign := by
    intro z hz
    exact ⟨⟨hJV b hz.1, hz.2.1, hz.2.2⟩, a2e b hz.1⟩
  have aij (b : Bool) (j : Fin 2) (sign : Bool) : center b ≠ corner b j sign := by
    intro he
    have hx := (G b).injective (Subtype.ext ((hcenter b).trans he))
    exact dY1 j sign (congrArg Subtype.val hx).symm
  have o9 (j : Fin 2) (sign : Bool) :
      c8 ℝ (outer j sign) {center false, center true} := by
    have h := (q7 j sign).2
    rw [fq] at h
    exact h
  have kS (j : Fin 2) (sign : Bool) : Z ∩ outer j sign = {center false, center true} := by
    rw [← fq]
    ext z
    exact ⟨fun h => ⟨h.1, h.2.2⟩,
      fun h => ⟨h.1, (q7 j sign).1.1 (Or.inl h.1), h.2⟩⟩
  refine ⟨axis, aIK, f6V, iTh, ?_⟩
  intro j sign
  have iOl (b : Bool) := mUM (G b) (hG b)
    j sign (cMy b j sign) (e20 b j sign)
  choose radius czB br1 using iOl
  have hRa (b : Bool) : (radius b ⟨(0, 0), left_mem_segment ℝ _ _⟩ : D.sample → ℝ × V3) =
      center b := (br1 b _).trans (hcenter b)
  have hRc (b : Bool) :
      (radius b ⟨aoj j sign, right_mem_segment ℝ _ _⟩ : D.sample → ℝ × V3) =
        corner b j sign := br1 b _
  obtain ⟨H, hH, hHA, hHE, hHZ, hHO, hHD⟩ := iSl
    j sign 0 1 zero_lt_one (fun b => rad b j sign) center (fun b => corner b j sign)
    (q7 j sign).1 hZ (o9 j sign) (kS j sign) (fun b => hrad b j sign)
    (fun b => e21 b j sign) hne (fun b => aij b j sign)
    (hdisj.mono (cMy false j sign) (cMy true j sign))
    axis aIK f6V iTh radius czB hRa hRc
  exact ⟨H, hH, hHA, fun b z => (hHE b z).trans (br1 b z), hHZ, hHO, hHD⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem anD.mUK
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {S : Set E}
    {e : ι → OpenPartialHomeomorph X V3} {f : E → X} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) [Fintype D.complex.faces]
    (lP : D.core ⊆ interior R)
    (v : D.sample → ℝ × V3) (hv : v ∈ D.axis.vertices)
    {x y : E} (C : arZ e f S R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ v).space C.chart.source)
    (n8 : (D.complex.jZ v).n9 (fun z ↦ C.chart (D.inverse z)))
    (mJ : ∀ z ∈ (D.complex.jZ v).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0)
    (aer : ∀ j : Fin 2,
      ((D.complex.jZ v).ayT
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
      (D.complex.jZ v).space ∩
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0})
    (s : Bool → Finset (D.sample → ℝ × V3)) (hs : ∀ j, s j ∈ D.axis.faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, v ∈ s j)
    (hdisj : Disjoint (D.complex.m6 (s false)).space
      (D.complex.m6 (s true)).space) (signs : Fin 2 → Bool) :
    let V := D.complex.m6 {v}
    let cuts := {z | ∀ j : Fin 2, ax3.side (signs j) (C.chart (D.inverse z) j.castSucc)}
    let face := fun j : Fin 2 => {z | z ∈ V.space ∧ C.chart (D.inverse z) j.castSucc = 0 ∧
      ax3.side (signs j.rev) (C.chart (D.inverse z) j.rev.castSucc)}
    let Q := fun b => (D.complex.m6 (s b)).space ∩ cuts
    let prescribed := (face 0 ∪ face 1) ∪ (Q false ∪ Q true)
    let boundary := {z | z ∈ V.space ∧ z ∈ cuts ∧
      (z ∈ (V.link v).space ∨ ∃ j : Fin 2, C.chart (D.inverse z) j.castSucc = 0)}
    ∃ rim, c8 P2 prescribed rim ∧ prescribed ⊆ boundary ∧
      (boundary \ prescribed).Nonempty ∧ c8 V3 (V.space ∩ cuts) boundary ∧
      c8 P2 (boundary \ (prescribed \ rim)) rim ∧
      face 0 ∩ face 1 = V.space ∩ D.axis.space ∧
      (∀ b j, Q b ∩ face j = Q b ∩ {z | C.chart (D.inverse z) j.castSucc = 0}) ∧
      Disjoint (Q false) (Q true) := by
  classical
  let V := D.complex.m6 {v}
  let Z := V.space ∩ D.axis.space
  let bZ := Z ∩ (V.link v).space
  let cuts := {z | ∀ j : Fin 2, ax3.side (signs j) (C.chart (D.inverse z) j.castSucc)}
  let face := fun j : Fin 2 => {z | z ∈ V.space ∧ C.chart (D.inverse z) j.castSucc = 0 ∧
    ax3.side (signs j.rev) (C.chart (D.inverse z) j.rev.castSucc)}
  let outer := fun j => face j ∩ (V.link v).space
  let Q := fun b => (D.complex.m6 (s b)).space ∩ cuts
  let U := fun b => (Q b ∩ {z | C.chart (D.inverse z) 0 = 0}) ∪
    (Q b ∩ {z | C.chart (D.inverse z) 1 = 0})
  let O := fun b => Q b ∩
    ((D.complex.m6 (s b)).link ((s b).centroid ℝ id)).space
  let prescribed := (face 0 ∪ face 1) ∪ (Q false ∪ Q true)
  let boundary := {z | z ∈ V.space ∧ z ∈ cuts ∧
    (z ∈ (V.link v).space ∨ ∃ j : Fin 2, C.chart (D.inverse z) j.castSucc = 0)}
  obtain ⟨hZ, q7⟩ := D.f9n lP v hv C hC n8 mJ
  have apj (b : Bool) := D.iTi lP (s b) (hs b) (hcard b)
    v (hvs b) C hC n8 mJ aer signs
  choose a b hab bt4 bCl fTy hUO hQV cw4 using apj
  have hZF (j : Fin 2) : Z ⊆ face j := by
    rintro z ⟨hz, ha⟩
    have hzero := ((mJ z (D.cV5 v hv hz)).mp ha).2
    fin_cases j <;> cases he : signs (0 : Fin 2) <;> cases he' : signs (1 : Fin 2) <;>
      simp [face, ax3.side, hz, hzero.1, hzero.2]
  have hZO (j : Fin 2) : outer j ∩ Z = bZ := by
    ext z
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hZF j h.1, h.2⟩, h.1⟩⟩
  have hFF : face 0 ∩ face 1 = Z := by
    ext z
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h0.1, (mJ z (D.cV5 v hv h0.1)).mpr
        ⟨interior_subset (lP (D.inverse z).property), h0.2.1, h1.2.1⟩⟩
    · exact fun hz => ⟨hZF 0 hz, hZF 1 hz⟩
  have f9s : c8 P2 (face 0 ∪ face 1) (outer 0 ∪ outer 1) := by
    apply c8.iRt (d := Z) (q := bZ)
    · simpa [face, outer, Z, V, ax3.side, union_comm] using (q7 0 (signs 1)).1
    · simpa [face, outer, Z, V, ax3.side, union_comm] using (q7 1 (signs 0)).1
    · exact (q7 0 (signs 1)).2
    · exact (q7 1 (signs 0)).2
    · exact hZ
    · exact hZO 0
    · exact hZO 1
    · exact hFF
  have kS (b : Bool) (j : Fin 2) :
      Q b ∩ face j = Q b ∩ {z | C.chart (D.inverse z) j.castSucc = 0} := by
    ext z
    exact ⟨fun hz => ⟨hz.1, hz.2.2.1⟩,
      fun hz => ⟨hz.1, hQV b hz.1, hz.2, hz.1.2 j.rev⟩⟩
  have nZ (b : Bool) : (face 0 ∪ face 1) ∩ Q b = U b := by
    rw [inter_comm, inter_union_distrib_left, kS b 0, kS b 1]
    rfl
  have dX6 (b : Bool) : U b ⊆ outer 0 ∪ outer 1 := by
    rintro z (hz | hz)
    · exact Or.inl ⟨((kS b 0).superset hz).2, cw4 b hz.1⟩
    · exact Or.inr ⟨((kS b 1).superset hz).2, cw4 b hz.1⟩
  have fvH : Disjoint (Q false) (Q true) := hdisj.mono inter_subset_left inter_subset_left
  have c21 := mUQ Q O U a b f9s
    bt4 bCl hab dX6 nZ fvH
  obtain ⟨rim, aj9⟩ : ∃ rim, c8 P2 prescribed rim :=
    ⟨_, by simpa only [prescribed, union_assoc] using c21⟩
  have fvI (j : Fin 2) {z : D.sample → ℝ × V3} (hz : z ∈ face j) : z ∈ cuts := by
    intro k
    have hj := hz.2.1
    fin_cases j <;> fin_cases k
    · change ax3.side (signs 0) (C.chart (D.inverse z) 0)
      change C.chart (D.inverse z) 0 = 0 at hj
      rw [hj]
      cases signs 0 <;> exact le_rfl
    · exact hz.2.2
    · exact hz.2.2
    · change ax3.side (signs 1) (C.chart (D.inverse z) 1)
      change C.chart (D.inverse z) 1 = 0 at hj
      rw [hj]
      cases signs 1 <;> exact le_rfl
  have hsub : prescribed ⊆ boundary := by
    rintro z ((hz | hz) | hz | hz)
    · exact ⟨hz.1, fvI 0 hz, Or.inr ⟨0, hz.2.1⟩⟩
    · exact ⟨hz.1, fvI 1 hz, Or.inr ⟨1, hz.2.1⟩⟩
    · exact ⟨hQV false hz, hz.2, Or.inl (cw4 false hz)⟩
    · exact ⟨hQV true hz, hz.2, Or.inl (cw4 true hz)⟩
  have hout : (boundary \ prescribed).Nonempty := by
    obtain ⟨z, hzV, bps, hzJ, cV9⟩ := D.mUN
      lP v hv C hC n8 mJ aer s hs hcard hvs hdisj signs
    have aaj (j : Fin 2) : ax3.side (signs j)
        (C.chart (D.inverse z) j.castSucc) := by
      have hj := cV9 j
      cases he : signs j <;> simp only [ax3.side, he, Bool.false_eq_true,
        if_false, if_true] at hj ⊢ <;> exact hj.le
    have hn (j : Fin 2) : C.chart (D.inverse z) j.castSucc ≠ 0 := by
      intro he
      have hj := cV9 j
      cases signs j <;> simp [he] at hj
    refine ⟨z, ⟨hzV, aaj, Or.inl bps⟩, ?_⟩
    rintro ((hz | hz) | hz | hz)
    · exact hn 0 hz.2.1
    · exact hn 1 hz.2.1
    · exact hzJ false hz.1
    · exact hzJ true hz.1
  have c5v : v ∈ (D.complex.jZ v).space := by
    apply (D.complex.jZ v).vertices_subset_space
    exact ⟨D.aKw hv, by simpa using (show {v} ∈ D.complex.faces from D.aKw hv)⟩
  have aom := ((mJ v c5v).mp (D.axis.vertices_subset_space hv)).2
  have hball := mUR D.complex D.homeomorph
    D.inverse D.aU4 v (D.aKw hv) (D.f9r v hv) C.chart
    (by convert hC using 1; congr 3; exact Subsingleton.elim _ _)
    (by convert n8 using 1; congr 2; exact Subsingleton.elim _ _)
    (by intro j; fin_cases j; exact aom.1; exact aom.2) signs
  have bkM : c8 V3 (V.space ∩ cuts) boundary := by
    dsimp only [V, cuts, boundary, ax3.side]
    convert hball using 1
    congr 8
    funext z
    congr 6
    exact Subsingleton.elim _ _
  exact ⟨rim, aj9, hsub, hout, bkM,
    bkM.cc1 (by simp) aj9 hsub hout, hFF, kS, fvH⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem anD.mUI
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i) [Fintype D.complex.faces]
    (lP : D.core ⊆ interior R)
    (v : D.sample → ℝ × V3) (hv : v ∈ D.axis.vertices)
    {x y : V2} (C : aU6 e f R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ v).space C.chart.source)
    (n8 : (D.complex.jZ v).n9 (fun z ↦ C.chart (D.inverse z)))
    (mJ : ∀ z ∈ (D.complex.jZ v).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0)
    (aer : ∀ j : Fin 2,
      ((D.complex.jZ v).ayT
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
      (D.complex.jZ v).space ∩
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0})
    (s : Bool → Finset (D.sample → ℝ × V3)) (hs : ∀ j, s j ∈ D.axis.faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, v ∈ s j)
    (hdisj : Disjoint (D.complex.m6 (s false)).space
      (D.complex.m6 (s true)).space)
    (G : ∀ b, oN ≃ₜ (D.complex.m6 (s b)).space)
    (hG : ∀ b, (G b).f8)
    (hQ : ∀ b eps delta (z : oN),
      (z : P2) ∈ ahI eps delta ↔
        (G b z : D.sample → ℝ × V3) ∈ a8p
          (D.complex.m6 (s b)).space
          (fun j w => C.chart (D.inverse w) j.castSucc) (fun _ => true) eps delta)
    (hcenter : ∀ b, (G b ⟨(0, 0),
      axu 0 false (left_mem_segment ℝ _ _)⟩ : D.sample → ℝ × V3) =
        (s b).centroid ℝ id) :
    let V := D.complex.m6 {v}
    let Z := V.space ∩ D.axis.space
    let face := fun (j : Fin 2) (sign : Bool) =>
      {z | z ∈ V.space ∧ C.chart (D.inverse z) j.castSucc = 0 ∧
        ax3.side sign (C.chart (D.inverse z) j.rev.castSucc)}
    ∃ (axis : Icc (0 : ℝ) 1 ≃ₜ Z)
      (aQT : ∀ j sign, ↥(afy j sign ×ˢ Icc (0 : ℝ) 1) ≃ₜ face j sign),
      axis.f8 ∧ (∀ j sign, (aQT j sign).f8) ∧
      (∀ j sign (t : Icc (0 : ℝ) 1),
        (aQT j sign ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : D.sample → ℝ × V3) = axis t) ∧
      ∀ signs : Fin 2 → Bool,
        let cuts := {z | ∀ j : Fin 2, ax3.side (signs j) (C.chart (D.inverse z) j.castSucc)}
        let boundary := {z | z ∈ V.space ∧ z ∈ cuts ∧
          (z ∈ (V.link v).space ∨ ∃ j : Fin 2, C.chart (D.inverse z) j.castSucc = 0)}
        ∃ map : ↥(ahI (signs 0) (signs 1) ×ˢ Icc (0 : ℝ) 1) ≃ₜ ↥(V.space ∩ cuts),
          map.f8 ∧
          (∀ j (z : ↥(afy j (signs j.rev) ×ˢ Icc (0 : ℝ) 1)),
            (map ⟨z, c5u signs j z.property.1, z.property.2⟩ : D.sample → ℝ × V3) =
              aQT j (signs j.rev) z) ∧
          (∀ b (z : ahI (signs 0) (signs 1)),
            (map ⟨(z, if b then 1 else 0), z.property, by cases b <;> simp⟩ : D.sample → ℝ × V3) =
              G b ⟨z, mem_iUnion.mpr ⟨signs 0, mem_iUnion.mpr ⟨signs 1, z.property⟩⟩⟩) ∧
          (∀ t : Icc (0 : ℝ) 1,
            (map ⟨((0, 0), t), c5u signs 0 (left_mem_segment ℝ _ _),
              t.property⟩ : D.sample → ℝ × V3) = axis t) ∧
          ∀ z : ↥(ahI (signs 0) (signs 1) ×ˢ Icc (0 : ℝ) 1),
            (z : P2 × ℝ) ∈ (bU5 (signs 0) (signs 1) ×ˢ Icc (0 : ℝ) 1) ∪
              cMx (signs 0) (signs 1) 0 1 ↔
                (map z : D.sample → ℝ × V3) ∈ boundary := by
  classical
  let V := D.complex.m6 {v}
  let Z := V.space ∩ D.axis.space
  let J := fun b => (D.complex.m6 (s b)).space
  let c := fun (j : Fin 2) z => C.chart (D.inverse z) j.castSucc
  let face := fun (j : Fin 2) (sign : Bool) =>
    {z | z ∈ V.space ∧ c j z = 0 ∧ ax3.side sign (c j.rev z)}
  obtain ⟨axis, aIK, _, _, dBV⟩ := D.mUJ lP v hv C hC n8
    mJ s hs hcard hvs hdisj G hG hQ hcenter
  choose aQT dhc eDo aFL cV8 dJd f9p using dBV
  have hJV (b : Bool) : J b ⊆ V.space :=
    zV (D.complex.a04
      (Finset.singleton_subset_iff.mpr (hvs b)))
  refine ⟨axis, aQT, aIK, dhc, eDo, ?_⟩
  intro signs
  let cuts := {z | ∀ j : Fin 2, ax3.side (signs j) (c j z)}
  let faces := fun j => face j (signs j.rev)
  let quarters := fun b => J b ∩ cuts
  let boundary := {z | z ∈ V.space ∧ z ∈ cuts ∧
    (z ∈ (V.link v).space ∨ ∃ j : Fin 2, c j z = 0)}
  have bpD (b : Bool) : ∃ bU6 : ahI (signs 0) (signs 1) ≃ₜ quarters b,
      bU6.f8 ∧ ∀ z : ahI (signs 0) (signs 1),
        (bU6 z : D.sample → ℝ × V3) =
          G b ⟨z, mem_iUnion.mpr ⟨signs 0, mem_iUnion.mpr ⟨signs 1, z.property⟩⟩⟩ := by
    apply iTg (G b) (hG b)
      (signs 0) (signs 1) inter_subset_left
    intro z
    simpa [a8p, bU7, aCH, quarters,
      cuts, c, ax3.side, Fin.forall_fin_two] using hQ b (signs 0) (signs 1) z
  choose bU6 aMB abR using bpD
  obtain ⟨rim, aSZ, hSub, hOut, dqb, _, aDG, _, eh0⟩ :=
    D.mUK lP v hv C hC n8 mJ aer s hs hcard hvs hdisj signs
  have hA (z : ↥(afy 0 (signs 1) ×ˢ Icc (0 : ℝ) 1)) :
      (z : P2 × ℝ).1 = (0, 0) ↔ (aQT 0 (signs 1) z : D.sample → ℝ × V3) ∈ Z := by
    simpa only [cpF, mem_prod, mem_singleton_iff, z.property.2, and_true]
      using cV8 0 (signs 1) z
  have cJ4 (b : Bool) (j : Fin 2) (z : ahI (signs 0) (signs 1)) :
      (bU6 b z : D.sample → ℝ × V3) ∈ faces j ↔ (z : P2) ∈ afy j (signs j.rev) := by
    rw [abR]
    let zd : oN := ⟨z, mem_iUnion.mpr ⟨signs 0, mem_iUnion.mpr ⟨signs 1, z.property⟩⟩⟩
    have hzJ := (G b zd).property
    have hzV := hJV b hzJ
    have hi : (G b zd : D.sample → ℝ × V3) ∈ faces j ↔
        (G b zd : D.sample → ℝ × V3) ∈ cw3 (J b) c (fun _ => true) j (signs j.rev) :=
      ⟨fun h => ⟨hzJ, h.2⟩, fun h => ⟨hzV, h.2⟩⟩
    exact hi.trans (gUU (J b) c (G b) (hQ b) j (signs j.rev) zd).symm
  have br1 (j : Fin 2) (b : Bool) (z : afy j (signs j.rev)) :
      (aQT j (signs j.rev) ⟨(z, if b then 1 else 0), z.property,
        by cases b <;> simp⟩ : D.sample → ℝ × V3) =
          bU6 b ⟨z, c5u signs j z.property⟩ := by
    rw [abR]
    exact aFL j (signs j.rev) b z
  obtain ⟨map, hmap, bzd, f9q, ecY⟩ := kjy
    signs 0 1 zero_lt_one faces quarters Z _ _ rim dqb aSZ hSub hOut
      (fun j => aQT j (signs j.rev)) bU6
      (fun j => dhc j (signs j.rev)) aMB aDG eh0
      (fun t => (axis t : D.sample → ℝ × V3)) hA
      (fun j => eDo j (signs j.rev)) cJ4 br1
  refine ⟨map, hmap, bzd, ?_, ?_, ecY⟩
  · intro b z
    exact (f9q b z).trans (abR b z)
  · intro t
    exact (bzd 0 ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩).trans
      (eDo 0 (signs 1) t)
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
variable {X ι : Type*} [Qc X] [T2Space X]
  {e : ι → Qb X V3} {R : Set X} {j : V2 → X}
theorem aaYX
    (P : uY e R j) (hR : Qd R) (hRc : IsConnected R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw))
    (hPL : j3 e P.vY) (hdisc : ¬ IsConnected P.vY) :
    ∃ (a : Bool → X) (ha : ∀ b, a b ∈ P.vY)
      (E : Bool ≃ ConnectedComponents P.vY),
      (∀ b, a b ∈ P.adB b) ∧
      (∀ b, E b = ConnectedComponents.mk (⟨a b, ha b⟩ : P.vY)) ∧
      (∀ b, IsConnected (connectedComponentIn P.vY (a b))) ∧
      P.vY = connectedComponentIn P.vY (a false) ∪
        connectedComponentIn P.vY (a true) ∧
      Disjoint (connectedComponentIn P.vY (a false))
        (connectedComponentIn P.vY (a true)) ∧
      (∀ b, P.adB b ⊆ connectedComponentIn P.vY (a b)) ∧
      (∀ b, Disjoint (connectedComponentIn P.vY (a b)) (P.adB (!b))) ∧
      (∀ b, connectedComponentIn P.vY (a b) ∩ P.wR = P.adB b) ∧
      P.wR ∪ P.vY = R := by
  classical
  obtain ⟨hc, _, _, ho, hu, _⟩ := P.a9y hR hopen
  let : LocallyPathConnectedSpace P.vY := hPL.locallyPathConnectedSpace
  have q0b (b : Bool) : P.adB b ⊆ P.vY := by
    intro x hx
    apply (ho.symm.subset ?_).2
    rw [P.aZb]
    cases b with
    | false => exact Or.inl hx
    | true => exact Or.inr hx
  choose a ha using fun b => (P.bYy b).nonempty
  have hac (b : Bool) : a b ∈ P.vY := q0b b (ha b)
  have hcap (b : Bool) : P.adB b ⊆ connectedComponentIn P.vY (a b) :=
    (P.bYy b).isPreconnected.subset_connectedComponentIn (ha b) (q0b b)
  have aa9 : IsConnected P.wR := by
    apply ((isConnected_closedBall (x := (0 : V2)) zero_le_one).prod
      (isConnected_Icc (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2))).image P.map
    apply P.polyhedral.continuousOn.mono
    intro z hz
    exact ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have bwI : P.vY ∩ P.wR = P.adB false ∪ P.adB true := by
    rw [inter_comm, ho, P.aZb]
  obtain ⟨dXy, _⟩ := Topology.gQC
    hc.isClosed (P.brI (by norm_num : (1 / 2 : ℝ) ≤ 1)).isClosed
    aa9 (P.bYy false) (P.bYy true) bwI
    (ha false) (ha true)
  change connectedComponentIn (P.vY ∪ P.wR) (a false) =
    (connectedComponentIn P.vY (a false) ∪
      connectedComponentIn P.vY (a true)) ∪ P.wR at dXy
  have oL : connectedComponentIn (P.vY ∪ P.wR) (a false) = R := by
    rw [union_comm, hu]
    exact hRc.isPreconnected.connectedComponentIn (sdiff_subset (hac false))
  have mOh : P.vY = connectedComponentIn P.vY (a false) ∪
      connectedComponentIn P.vY (a true) := by
    apply Subset.antisymm
    · intro x hx
      have hxR : x ∈ R := sdiff_subset hx
      rw [← oL, dXy] at hxR
      rcases hxR with hxC | hxS
      · exact hxC
      · rcases bwI.subset ⟨hx, hxS⟩ with h0 | h1
        · exact Or.inl (hcap false h0)
        · exact Or.inr (hcap true h1)
    · exact union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)
  have hne : connectedComponentIn P.vY (a false) ≠
      connectedComponentIn P.vY (a true) := by
    intro heq
    apply hdisc
    rw [mOh, heq, union_self]
    exact isConnected_connectedComponentIn_iff.mpr (hac true)
  have hdis : Disjoint (connectedComponentIn P.vY (a false))
      (connectedComponentIn P.vY (a true)) := by
    apply disjoint_left.mpr
    intro x hx0 hx1
    exact hne ((connectedComponentIn_eq hx0).trans (connectedComponentIn_eq hx1).symm)
  let f : Bool → ConnectedComponents P.vY := fun b =>
    ConnectedComponents.mk (⟨a b, hac b⟩ : P.vY)
  have hfmem (b : Bool) (x : P.vY) :
      f b = ConnectedComponents.mk x ↔ (x : X) ∈ connectedComponentIn P.vY (a b) := by
    rw [eq_comm, ConnectedComponents.coe_eq_coe', connectedComponentIn_eq_image (hac b)]
    constructor
    · intro h
      exact ⟨x, h, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have hxy : y = x := Subtype.ext hyx
      exact hxy ▸ hy
  have hfinj : Function.Injective f := by
    intro b c hbc
    by_contra q0c
    have mD := (hfmem b ⟨a c, hac c⟩).mp hbc
    cases b <;> cases c
    · exact q0c rfl
    · exact disjoint_left.mp hdis mD (mem_connectedComponentIn (hac true))
    · exact disjoint_left.mp hdis (mem_connectedComponentIn (hac false)) mD
    · exact q0c rfl
  have hfsurj : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    rcases mOh.subset x.property with hx0 | hx1
    · exact ⟨false, (hfmem false x).mpr hx0⟩
    · exact ⟨true, (hfmem true x).mpr hx1⟩
  have aso (b : Bool) :
      Disjoint (connectedComponentIn P.vY (a b)) (P.adB (!b)) := by
    cases b with
    | false => exact hdis.mono_right (hcap true)
    | true => exact hdis.symm.mono_right (hcap false)
  refine ⟨a, hac, Equiv.ofBijective f ⟨hfinj, hfsurj⟩, ha, fun _ => rfl,
    fun b => isConnected_connectedComponentIn_iff.mpr (hac b), mOh, hdis, hcap,
    aso, ?_, hu⟩
  intro b
  apply Subset.antisymm
  · intro x hx
    have iQj := bwI.subset ⟨connectedComponentIn_subset _ _ hx.1, hx.2⟩
    cases b with
    | false =>
      exact iQj.resolve_right (fun mOi => disjoint_left.mp (aso false) hx.1 mOi)
    | true =>
      exact iQj.resolve_left (fun mOi => disjoint_left.mp (aso true) hx.1 mOi)
  · intro x hx
    refine ⟨hcap b hx, P.b7y ?_⟩
    rw [P.aZb]
    cases b with
    | false => exact Or.inl hx
    | true => exact Or.inr hx
end PoincareMT.aY.uY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
theorem qXn
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qb X V3} {R S : Set X} {j : V2 → X}
    (P : uY e R j) (s : oG e S)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {d q : Set V3} (hd : c8 P2 d q) (hdS : d ⊆ Sphere)
    (hb : c8 P2 (Sphere \ (d \ q)) q)
    (kS : P.wR ∩ S = P.map '' (Rim ×ˢ J))
    (a : Bool)
    (lW : s.map '' q = P.map '' (Rim ×ˢ {if a then (1/2 : ℝ) else -(1/2)})) :
    ∃ t : oG e
      ((s.map '' d) ∪ (P.map '' (Disk ×ˢ {if a then (1/2 : ℝ) else -(1/2)}))),
      EqOn t.map s.map d ∧
      t.map '' (Sphere \ (d \ q)) =
        P.map '' (Disk ×ˢ {if a then (1/2 : ℝ) else -(1/2)}) := by
  let τ : ℝ := if a then 1/2 else -(1/2)
  have hτ : τ ∈ J := by cases a <;> norm_num [τ]
  let A : V2 →ᴬ[ℝ] (V2 × ℝ) :=
    (ContinuousAffineMap.id ℝ V2).prod (ContinuousAffineMap.const ℝ V2 τ)
  have a53 (x : V2) : A x = (x,τ) := rfl
  let p : V2 → X := P.map ∘ A
  have kL (x : V2) (hx : x ∈ Disk) : A x ∈ Disk ×ˢ Icc (-1 : ℝ) 1 := by
    rw [a53]
    exact ⟨hx,by linarith [hτ.1],by linarith [hτ.2]⟩
  have bav := arl (ι := Fin 2)
  obtain ⟨_,_,_,_,_,_,⟨_,⟨L,hL,hLs,_⟩,_⟩,_⟩ := bav
  have hp : e5 e p Disk := by
    rw [←hLs]
    exact P.polyhedral.afH L hL
      ⟨L,hL,rfl,L.wY A⟩
      (fun x hx => kL x (hLs.subset hx))
  have hpi : InjOn p Disk := by
    intro x hx y hy hxy
    exact congrArg Prod.fst (P.injective (kL x hx) (kL y hy) hxy)
  have himage (Z : Set V2) : p '' Z = P.map '' (Z ×ˢ {τ}) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(z,τ),⟨hz,rfl⟩,rfl⟩
    · rintro ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
      change t = τ at ht
      subst t
      exact ⟨z,hz,rfl⟩
  have hcap : (p '' Disk) ∩ S = p '' Rim := by
    apply Subset.antisymm
    · rintro _ ⟨⟨x,hx,rfl⟩,hxS⟩
      have aa9 : p x ∈ P.wR := ⟨(x,τ),⟨hx,hτ⟩,rfl⟩
      obtain ⟨z,hz,hzx⟩ := kS.subset ⟨aa9,hxS⟩
      have hzi : z ∈ Disk ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨sphere_subset_closedBall hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
      have heq := P.injective hzi (kL x hx) hzx
      have hxz : z.1 = x := congrArg Prod.fst heq
      exact ⟨x,hxz ▸ hz.1,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨⟨x,sphere_subset_closedBall hx,rfl⟩,
        (kS.symm.subset ⟨(x,τ),⟨hx,hτ⟩,rfl⟩).2⟩
  have hunion : d ∪ (Sphere \ (d \ q)) = Sphere := by
    ext x
    have h := @hdS x
    simp only [mem_union,mem_sdiff]
    tauto
  have hinter : d ∩ (Sphere \ (d \ q)) = q := by
    ext x
    have h := @hdS x
    have hq := @hd.1 x
    simp only [mem_inter_iff,mem_sdiff]
    tauto
  have aNN : s.map '' q = p '' Rim := lW.trans (himage Rim).symm
  obtain ⟨t,ht,htb⟩ := s.qXB lV hd hb
    (arl (ι := Fin 2)) hp hpi hunion hinter hcap aNN
  change ∃ t : oG e ((s.map '' d) ∪ (P.map '' (Disk ×ˢ {τ}))),
    EqOn t.map s.map d ∧ t.map '' (Sphere \ (d \ q)) = P.map '' (Disk ×ˢ {τ})
  rw [←himage Disk]
  exact ⟨t,ht,htb⟩
theorem mDe
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qb X V3} {R K : Set X} {j : V2 → X}
    (P : uY e R j) (B : Bool → Set X)
    (sB : ∀ a, oG e (B a))
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hK : IsClosed K) (cW : frontier K = B false ∪ B true)
    (aa9 : P.wR ∩ K = P.map '' (Rim ×ˢ J))
    (owner : Bool) (sW : P.map '' (Rim ×ˢ J) ⊆ B owner)
    (k q : Bool → Set V3)
    (hk : ∀ a, c8 P2 (k a) (q a) ∧ k a ⊆ Sphere ∧
      c8 P2 (Sphere \ (k a \ q a)) (q a) ∧
      (sB owner).map '' q a =
        P.map '' (Rim ×ˢ {if a then (1/2 : ℝ) else -(1/2)})) :
    ∃ t : ∀ a : Bool, oG e
      (((sB owner).map '' k a) ∪
        (P.map '' (Disk ×ˢ {if a then (1/2 : ℝ) else -(1/2)}))),
      ∀ a, EqOn (t a).map (sB owner).map (k a) ∧
        (t a).map '' (Sphere \ (k a \ q a)) =
          P.map '' (Disk ×ˢ {if a then (1/2 : ℝ) else -(1/2)}) := by
  have hBK : B owner ⊆ K := by
    apply (show B owner ⊆ frontier K from ?_).trans hK.frontier_subset
    rw [cW]
    cases owner <;> simp
  have kS : P.wR ∩ B owner = P.map '' (Rim ×ˢ J) := by
    apply Subset.antisymm
    · exact fun x hx => aa9.subset ⟨hx.1,hBK hx.2⟩
    · exact fun x hx => ⟨(aa9.symm.subset hx).1,sW hx⟩
  choose t ht using fun a => P.qXn (sB owner) lV
    (hk a).1 (hk a).2.1 (hk a).2.2.1 kS a (hk a).2.2.2
  exact ⟨t,ht⟩
end PoincareMT.aY.uY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry aoI wZ
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-(1/2 : ℝ)) (1/2)
theorem aaYa
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qb X V3} {R N K : Set X} {j : V2 → X}
    (P : uY e R j) (hN : Qd N) (he : j3 e N)
    (hPN : MapsTo P.map (Disk ×ˢ Icc (-1 : ℝ) 1) N) (hKN : K ⊆ N)
    (F : V3 × ℝ → X) (hF : e5 e F (Sphere ×ˢ I))
    (hFi : InjOn F (Sphere ×ˢ I)) (hFK : F '' (Sphere ×ˢ I) = K)
    {A rE : Set V3} (hAS : A ⊆ Sphere) (kgQ : rE ⊆ A)
    (sW : F '' (rE ×ˢ {(1 : ℝ)}) = P.map '' (Rim ×ˢ J))
    (aa9 : P.wR ∩ K = P.map '' (Rim ×ˢ J))
    (C : Bool → Set (V3 × ℝ)) (q : Bool → Set V3)
    (hball : c8 P3 (A ×ˢ I)
      ((rE ×ˢ {(1 : ℝ)}) ∪ (C false ∪ C true)))
    (hC : ∀ s, c8 P2 (C s) (q s ×ˢ {(1 : ℝ)}))
    (nZ : ∀ s, C s ∩ (rE ×ˢ {(1 : ℝ)}) = q s ×ˢ {(1 : ℝ)})
    (hdis : Disjoint (C true) (C false))
    (lW : ∀ s, F '' (q s ×ˢ {(1 : ℝ)}) =
      P.map '' (Rim ×ˢ {if s then (1/2 : ℝ) else -(1/2)})) :
    ∃ (H : ((F '' (A ×ˢ I)) ∪ P.wR : Set X) ≃ₜ
        (frontier (aqr 1) ×ˢ I : Set (P3 × ℝ)))
      (σ : P3 × ℝ → X),
      e5 e σ (frontier (aqr 1) ×ˢ I) ∧
      (∀ z : (frontier (aqr 1) ×ˢ I : Set (P3 × ℝ)), σ z = (H.symm z : X)) ∧
      (∀ s (x : ((F '' (A ×ˢ I)) ∪ P.wR : Set X)),
        (x : X) ∈ (F '' C s) ∪
          (P.map '' (Disk ×ˢ {if s then (1/2 : ℝ) else -(1/2)})) ↔
          (H x : P3 × ℝ).2 = if s then (1 : ℝ) else 0) ∧
      frontier ((F '' (A ×ˢ I)) ∪ P.wR) =
        ((F '' C false) ∪ (P.map '' (Disk ×ˢ {-(1/2 : ℝ)}))) ∪
        ((F '' C true) ∪ (P.map '' (Disk ×ˢ {(1/2 : ℝ)}))) := by
  have hAI : A ×ˢ I ⊆ Sphere ×ˢ I := prod_mono hAS subset_rfl
  have hCI (s : Bool) : C s ⊆ A ×ˢ I := by
    apply subset_trans _ hball.1
    cases s
    · exact subset_union_left.trans subset_union_right
    · exact subset_union_right.trans subset_union_right
  have qZI : rE ×ˢ {(1 : ℝ)} ⊆ A ×ˢ I :=
    prod_mono kgQ (by intro t ht; rw [show t=1 from ht]; norm_num)
  obtain ⟨b⟩ := bUI hball
    (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]) : P3 ≃L[ℝ] V3)
    hF hAI hFi
  have ciq : F '' ((rE ×ˢ {(1 : ℝ)}) ∪ (C false ∪ C true)) =
      (P.map '' (Rim ×ˢ J)) ∪ ((F '' C false) ∪ (F '' C true)) := by
    rw [image_union,image_union,sW]
  let b' : adW e (F '' (A ×ˢ I))
      ((P.map '' (Rim ×ˢ J)) ∪ ((F '' C false) ∪ (F '' C true))) := ciq ▸ b
  have hBK : F '' (A ×ˢ I) ⊆ K := (image_mono hAI).trans hFK.subset
  have kS : (F '' (A ×ˢ I)) ∩ P.wR = P.map '' (Rim ×ˢ J) := by
    apply Subset.antisymm
    · exact fun x hx => aa9.subset ⟨hx.2,hBK hx.1⟩
    · intro x hx
      exact ⟨image_mono qZI (sW.symm.subset hx),(aa9.symm.subset hx).1⟩
  have mNO (s : Bool) : (F '' C s) ∩ (P.map '' (Rim ×ˢ J)) =
      P.map '' (Rim ×ˢ {if s then (1/2 : ℝ) else -(1/2)}) := by
    rw [←sW,←image_inter_on
      (fun _ hx _ hy hxy => hFi (hAI (qZI hx)) (hAI (hCI s hy)) hxy),
      nZ s,lW s]
  have mNP : Disjoint (F '' C true) (F '' C false) := by
    apply disjoint_left.mpr
    rintro x ⟨u,hu,hux⟩ ⟨v,hv,hvx⟩
    have huv := hFi (hAI (hCI true hu)) (hAI (hCI false hv)) (hux.trans hvx.symm)
    exact disjoint_left.mp hdis hu (huv.symm ▸ hv)
  obtain ⟨H,σ,hσ,aBp,hmark⟩ := P.aaYl hN he hPN (hBK.trans hKN)
    F hF hFi C (fun s => q s ×ˢ {(1 : ℝ)}) hC
    (fun s => (hCI s).trans hAI) b' lW mNO mNP kS
  refine ⟨H,σ,hσ,aBp,hmark,?_⟩
  let ends : Bool → Set X := fun s => (F '' C s) ∪
    (P.map '' (Disk ×ˢ {if s then (1/2 : ℝ) else -(1/2)}))
  have rP (s : Bool) : ends s ⊆ (F '' (A ×ˢ I)) ∪ P.wR := by
    apply union_subset
    · exact (image_mono (hCI s)).trans subset_union_left
    · apply subset_trans _ subset_union_right
      apply image_mono
      intro z hz
      refine ⟨hz.1,?_⟩
      rw [show z.2 = if s then (1/2 : ℝ) else -(1/2) from hz.2]
      cases s <;> norm_num
  exact (aaYm H σ hσ aBp ends rP hmark).2
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
open scoped unitInterval
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Sphere" => Geometry.aSp.sphere
theorem fsF
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qb X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j) (hR : Qd R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw))
    (hPL : j3 e P.vY) {a b : X}
    (ha : a ∈ P.adB false) (hb : b ∈ P.adB true) :
    connectedComponentIn R a =
      (connectedComponentIn P.vY a ∪ connectedComponentIn P.vY b) ∪
        P.wR ∧
      ∀ x ∈ P.vY,
        x ∉ connectedComponentIn P.vY a ∪ connectedComponentIn P.vY b →
          connectedComponentIn R x = connectedComponentIn P.vY x := by
  obtain ⟨hc, _, _, aph, hcover, _⟩ := P.a9y hR hopen
  let : LocallyPathConnectedSpace P.vY := hPL.locallyPathConnectedSpace
  have aa9 : IsConnected P.wR := by
    apply ((isConnected_closedBall (x := (0 : V2)) zero_le_one).prod
      (isConnected_Icc (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2))).image
    apply P.polyhedral.continuousOn.mono
    rintro z ⟨hz, ht⟩
    exact ⟨hz, by constructor <;> linarith [ht.1, ht.2]⟩
  have bwI : P.vY ∩ P.wR = P.adB false ∪ P.adB true := by
    rw [inter_comm, aph, P.aZb]
  have h := Topology.gQC
    (P := P.vY) (D := P.wR)
    hc.isClosed (P.brI (by norm_num : (1 / 2 : ℝ) ≤ 1)).isClosed
    aa9 (P.bYy false) (P.bYy true) bwI ha hb
  simpa only [union_comm P.vY P.wR, hcover] using h
theorem aalk
    {X ι κ : Type*} [Qc X] [T2Space X] [Finite κ]
    {e : ι → Qb X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j) (hR : Qd R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw))
    (hPL : j3 e P.vY) {a b : X}
    (ha : a ∈ P.adB false) (hb : b ∈ P.adB true)
    (aap : b ∈ connectedComponentIn P.vY a)
    (D B : κ → Set V4) (hD : ∀ i, c8 V3 (D i) (B i))
    (hDS : ∀ i, D i ⊆ Sphere)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (bYw : ∀ i, IsOpen ((Subtype.val : Sphere → V4) ⁻¹' (D i \ B i))) :
    ¬ Nonempty ((connectedComponentIn R a : Set X) ≃ₜ
      (Sphere \ ⋃ i, D i \ B i : Set V4)) := by
  obtain ⟨hc, _, _, aph, _, _⟩ := P.a9y hR hopen
  have byT (i : Bool) : P.adB i ⊆ P.vY := by
    intro x hx
    apply (aph.symm.subset ?_).2
    rw [P.aZb]
    cases i
    · exact Or.inl hx
    · exact Or.inr hx
  have haQ := byT false ha
  have hbQ := byT true hb
  let : LocallyPathConnectedSpace P.vY := hPL.locallyPathConnectedSpace
  have abf : IsPathConnected (connectedComponentIn P.vY a) := by
    rw [connectedComponentIn_eq_image haQ, ← pathComponent_eq_connectedComponent]
    exact isPathConnected_pathComponent.image continuous_subtype_val
  have bSD : IsClosed (connectedComponentIn P.vY a) :=
    (bnk hc haQ).isClosed
  have aall : P.agy ⊆ connectedComponentIn P.vY a := by
    rw [P.aZb]
    apply union_subset
    · exact (P.bYy false).isPreconnected.subset_connectedComponentIn
        ha (byT false)
    · rw [connectedComponentIn_eq aap]
      exact (P.bYy true).isPreconnected.subset_connectedComponentIn
        hb (byT true)
  obtain ⟨W, _, eZ6⟩ := P.qLo
  let : Nonempty Disk := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  have aalm (z : Disk × unitInterval) :
      (W z : X) ∈ connectedComponentIn P.vY a ↔ z.2 = 0 ∨ z.2 = 1 := by
    rw [← eZ6]
    exact ⟨fun hx => aph.subset ⟨(W z).property, connectedComponentIn_subset _ _ hx⟩,
      fun hx => aall hx⟩
  have hno := Poincare.Topology.qLp
    bSD (P.brI (by norm_num : (1 / 2 : ℝ) ≤ 1)).isClosed
    abf W aalm D B hD hDS hdis bYw
  have xO := (P.fsF hR hopen hPL ha hb).1
  rw [← connectedComponentIn_eq aap, union_self] at xO
  rintro ⟨F⟩
  exact hno ⟨(Homeomorph.setCongr xO.symm).trans F⟩
end PoincareMT.aY.uY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Sphere" => sphere (0 : V3) 1
local notation "Ann" => m9 8 1
theorem aaOi
    {E : Type*} [Qe E] [Qh ℝ E] [FiniteDimensional ℝ E]
    {B S A : Set E} (hB : c8 V3 B S)
    (H : Ann ≃ₜ A) (hH : H.f8) (hAS : A ⊆ S) :
    ∃ d r : Bool → Set E,
      (∀ i, c8 P2 (d i) (r i) ∧ d i ⊆ S ∧
        d i ∩ A = r i ∧ r i = (fun z : Ann => (H z : E)) ''
          {z | depth 8 z = if i then 1 else -1}) ∧
      Disjoint (d true) (d false) ∧ (d true ∪ d false) ∪ A = S := by
  classical
  obtain ⟨u,hu,hub⟩ := hB.aXz (ContinuousLinearEquiv.refl ℝ V3)
  obtain ⟨_,L,_,_,hL,hLs⟩ := hB.aN8
  let uS := u.aqz hB.1 isClosed_closedBall.frontier_subset hub
  have huS : uS.f8 :=
    hu.aqz hB.1 isClosed_closedBall.frontier_subset hub L hL hLs
  let Z : S ≃ₜ Sphere := uS.trans (Homeomorph.setCongr (frontier_closedBall _ one_ne_zero))
  have hZ : Z.f8 := huS.setCongr rfl (frontier_closedBall _ one_ne_zero)
  have mIY := hZ
  obtain ⟨f,hf,aeh⟩ := mIY
  obtain ⟨g,hg,ag6⟩ := hZ.symm
  have hgf : LeftInvOn g f S := by
    intro x hx
    rw [← aeh ⟨x,hx⟩,← ag6,Z.symm_apply_apply]
  have hfg : LeftInvOn f g Sphere := by
    intro x hx
    rw [← ag6 ⟨x,hx⟩,← aeh,Z.apply_symm_apply]
  have hfS : f '' S = Sphere := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [← aeh ⟨x,hx⟩]
      exact (Z ⟨x,hx⟩).property
    · intro y hy
      exact ⟨Z.symm ⟨y,hy⟩,(Z.symm ⟨y,hy⟩).property,
        (aeh _).symm.trans (congrArg Subtype.val (Z.apply_symm_apply _))⟩
  have hgS : g '' Sphere = S := by
    rw [← hfS]
    exact hgf.image_image
  have hcopy := hH
  obtain ⟨a,ha,axv⟩ := hcopy
  have haA : a '' Ann = A := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [← axv ⟨x,hx⟩]
      exact (H ⟨x,hx⟩).property
    · intro x hx
      exact ⟨H.symm ⟨x,hx⟩,(H.symm ⟨x,hx⟩).property,
        (axv _).symm.trans (congrArg Subtype.val (H.apply_symm_apply _))⟩
  have hai : InjOn a Ann := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((axv ⟨x,hx⟩).trans (hxy.trans (axv ⟨y,hy⟩).symm))))
  have haS : MapsTo a Ann S := fun _ hx => hAS (haA.subset (mem_image_of_mem _ hx))
  have hfa : fF (f ∘ a) Ann := hf.comp ha haS
  obtain ⟨c,hc,azf⟩ := hfa.akI (hgf.injOn.comp hai haS)
  have sW : (f ∘ a) '' Ann ⊆ Sphere := by
    rw [image_comp,haA]
    exact (image_mono hAS).trans hfS.subset
  have hout : (Sphere \ (f ∘ a) '' Ann).Nonempty := by
    by_contra hn
    have heq : (f ∘ a) '' Ann = Sphere :=
      Subset.antisymm sW (by intro x hx; by_contra h; exact hn ⟨x,hx,h⟩)
    let v : V3 ≃L[ℝ] Qa ℝ (Fin 3) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    let N := PoincareMT.Proofs.M02.Topology.b8J v
    let : SimplyConnectedSpace (sphere (0 : Qa ℝ (Fin 3)) 1) :=
      PoincareMT.Proofs.M02.c2N (by simp)
    exact aaOt (by norm_num) (by norm_num)
      ((c.trans (Homeomorph.setCongr heq)).trans N).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨p,hp,aKQ⟩ := hout
  obtain ⟨k,q,_,hq,hk,hdis,hcover,_⟩ :=
    qVW c hc sW ⟨p,hp⟩ aKQ
  have wL : g '' ((f ∘ a) '' Ann) = A := by
    rw [image_comp,haA]
    exact (hgf.mono hAS).image_image
  refine ⟨fun i => g '' k i,fun i => g '' q i,?_,?_,?_⟩
  · intro i
    refine ⟨(hk i).1.aqT hg (hk i).2.1 hfg.injOn,
      (image_mono (hk i).2.1).trans hgS.subset,?_,?_⟩
    · rw [← wL,← hfg.injOn.image_inter (hk i).2.1 sW,(hk i).2.2]
    · dsimp only
      rw [hq i,image_image]
      apply image_congr
      intro z _
      rw [azf z]
      exact (hgf (haS z.property)).trans (axv z).symm
  · apply disjoint_left.mpr
    rintro x ⟨a,ha,rfl⟩ ⟨b,hb,hba⟩
    exact disjoint_left.mp hdis ha
      (hfg.injOn ((hk false).2.1 hb) ((hk true).2.1 ha) hba ▸ hb)
  · rw [← wL,← image_union,← image_union,hcover,hgS]
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem aaJ8
    {E Y : Type*} [Qe E] [Qh ℝ E]
    [FiniteDimensional ℝ E] [Qc Y]
    {D q : Set E} (hD : c8 P2 D q)
    (f g : C(q,Y)) (h : f.Homotopic g)
    (G : C(D,Y)) (hG : ∀ x : q, G ⟨x,hD.1 x.property⟩ = g x) :
    ∃ F : C(D,Y), ∀ x : q, F ⟨x,hD.1 x.property⟩ = f x := by
  have hstd : c8 P2 D2 Q2 :=
    (arl (ι := Fin 2)).blH
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  obtain ⟨H,_,hH⟩ := hstd.buh hD
  let b : C(Q2,q) := ⟨fun x => ⟨H ⟨x,sphere_subset_closedBall x.property⟩,
    (hH _).mp x.property⟩,by fun_prop⟩
  let inc : C(Q2,D2) := ⟨fun x => ⟨x,sphere_subset_closedBall x.property⟩,by fun_prop⟩
  let disk : C(D2,Y) := G.comp ⟨H,H.continuous⟩
  have aj9 : disk.Nullhomotopic := by
    let : ContractibleSpace D2 := (convex_closedBall (0 : V2) 1).contractibleSpace
      ⟨0,mem_closedBall_self (by norm_num)⟩
    simpa only [ContinuousMap.comp_id] using (id_nullhomotopic D2).comp_right disk
  have hb : disk.comp inc = g.comp b := by
    ext x
    exact hG (b x)
  obtain ⟨y,hy⟩ := aj9.comp_left inc
  rw [hb] at hy
  have hn : (f.comp b).Nullhomotopic := ⟨y,(h.comp (ContinuousMap.Homotopic.refl b)).trans hy⟩
  obtain ⟨F,hF⟩ := hn.egF (f.comp b)
  refine ⟨F.comp ⟨H.symm,H.symm.continuous⟩,?_⟩
  intro x
  let z : Q2 := ⟨H.symm ⟨x,hD.1 x.property⟩,(hH _).mpr (by simp only [H.apply_symm_apply]; exact x.property)⟩
  have hz : (⟨z,sphere_subset_closedBall z.property⟩ : D2) =
      H.symm ⟨x,hD.1 x.property⟩ := rfl
  change F (H.symm ⟨x,hD.1 x.property⟩) = f x
  rw [←hz,hF]
  change f ⟨H (H.symm ⟨x,hD.1 x.property⟩), _⟩ = f x
  congr 1
  apply Subtype.ext
  change (H (H.symm ⟨x,hD.1 x.property⟩) : E) = (x : E)
  exact congrArg Subtype.val (H.apply_symm_apply ⟨x,hD.1 x.property⟩)
theorem aaJ9
    {E Y : Type*} [Qe E] [Qh ℝ E]
    [FiniteDimensional ℝ E] [Qc Y]
    {D q : Set E} (hD : c8 P2 D q)
    (f g : C(q,Y)) (h : f.Homotopic g)
    (hf : ¬ ∃ F : C(D,Y), ∀ x : q, F ⟨x,hD.1 x.property⟩ = f x) :
    ¬ ∃ G : C(D,Y), ∀ x : q, G ⟨x,hD.1 x.property⟩ = g x := by
  rintro ⟨G,hG⟩
  exact hf (aaJ8 hD f g h G hG)
theorem qUn
    {E X : Type*} [Qe E] [Qh ℝ E]
    [FiniteDimensional ℝ E] [Qc X]
    {D q : Set E} (hD : c8 (ℝ × ℝ) D q)
    {R : Set X} {f k : E → X}
    (hf : Qg f D) (hk : Qg k D)
    (kZ : ∀ x ∈ q, f x ∈ frontier R)
    (H : C(↥(Icc (0 : ℝ) 1) × ↥D,X))
    (hzero : ∀ x : D, H (⟨0,by norm_num⟩,x) = f x)
    (hone : ∀ x : D, H (⟨1,by norm_num⟩,x) = k x)
    (cW : ∀ z, H z ∈ frontier R ↔ f z.2 ∈ frontier R)
    (hne : ¬ ∃ F : C(D,frontier R),
      ∀ x : q, (F ⟨x,hD.1 x.property⟩ : X) = f x) :
    ¬ ∃ G : C(D,frontier R),
      ∀ x : q, (G ⟨x,hD.1 x.property⟩ : X) = k x := by
  have bbt (x : q) : k x ∈ frontier R := by
    rw [←hone ⟨x,hD.1 x.property⟩]
    exact (cW _).mpr (kZ x x.property)
  let fR : C(q,frontier R) := ⟨fun x => ⟨f x,kZ x x.property⟩,
    (hf.mono hD.1).domRestrict.subtype_mk _⟩
  let kR : C(q,frontier R) := ⟨fun x => ⟨k x,bbt x⟩,
    (hk.mono hD.1).domRestrict.subtype_mk _⟩
  let h : fR.Homotopy kR := {
    toFun := fun z => ⟨H (z.1,⟨z.2,hD.1 z.2.property⟩),
      (cW _).mpr (kZ z.2 z.2.property)⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact H.continuous.comp (continuous_fst.prodMk
        ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
    map_zero_left := fun x => Subtype.ext (hzero ⟨x,hD.1 x.property⟩)
    map_one_left := fun x => Subtype.ext (hone ⟨x,hD.1 x.property⟩) }
  have hn : ¬ ∃ F : C(D,frontier R), ∀ x : q,F ⟨x,hD.1 x.property⟩ = fR x := by
    rintro ⟨F,hF⟩
    exact hne ⟨F,fun x => congrArg Subtype.val (hF x)⟩
  rintro ⟨G,hG⟩
  exact aaJ9 hD fR kR ⟨h⟩ hn
    ⟨G,fun x => Subtype.ext (hG x)⟩
theorem aaJN
    {E X : Type*} [Qc E] [Qc X]
    {D N C W : Set E} (hN : IsClosed N) (hC : IsClosed C)
    (hcover : D ⊆ N ∪ C) (ajN : N ∩ C = W)
    {f g k : E → X} (hf : Qg f D)
    (hkN : EqOn k g N) (hkC : EqOn k f (D ∩ C))
    (H : C(↥(Icc (0 : ℝ) 1) × ↥N,X))
    (hzero : ∀ x : N,H (⟨0,by norm_num⟩,x) = f x)
    (hone : ∀ x : N,H (⟨1,by norm_num⟩,x) = g x)
    (hfix : ∀ z,(z.2 : E) ∈ W → H z = f z.2)
    {R : Set X} (hfR : MapsTo f D R) (hHR : ∀ z,H z ∈ R)
    (cW : ∀ z,H z ∈ frontier R ↔ f z.2 ∈ frontier R) :
    ∃ G : C(↥(Icc (0 : ℝ) 1) × ↥D,X),
      (∀ x : D,G (⟨0,by norm_num⟩,x) = f x) ∧
      (∀ x : D,G (⟨1,by norm_num⟩,x) = k x) ∧
      (∀ z,G z ∈ R) ∧
      (∀ z,G z ∈ frontier R ↔ f z.2 ∈ frontier R) ∧
      ∀ z,(z.2 : E) ∈ C → G z = f z.2 := by
  classical
  let I := Icc (0 : ℝ) 1
  let A : Set (I × D) := {z | (z.2 : E) ∈ N}
  let B : Set (I × D) := {z | (z.2 : E) ∈ C}
  let v : I × D → X := fun z => if hz : (z.2 : E) ∈ N then H (z.1,⟨z.2,hz⟩) else f z.2
  have hvA (z : I × D) (hz : z ∈ A) : v z = H (z.1,⟨z.2,hz⟩) := by
    change (z.2 : E) ∈ N at hz
    simp only [v,dif_pos hz]
  have hvB (z : I × D) (hz : z ∈ B) : v z = f z.2 := by
    dsimp only [v]
    split_ifs with hn
    · exact hfix _ (ajN.subset ⟨hn,hz⟩)
    · rfl
  have hcA : Qg v A := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Qj (fun z : A => H (z.val.1,⟨z.val.2,z.property⟩)) := by
      apply H.continuous.comp
      fun_prop
    exact hc.congr (fun z => (hvA z z.property).symm)
  have hcB : Qg v B := by
    have hc : Qj (fun z : I × D => f z.2) :=
      hf.domRestrict.comp continuous_snd
    exact hc.continuousOn.congr (fun z hz => hvB z hz)
  have hAB : A ∪ B = univ := by
    ext z
    simp only [mem_union,mem_univ,iff_true]
    exact hcover z.2.property
  have hvc : Qj v := by
    have hc := hcA.union_of_isClosed hcB
      (hN.preimage (continuous_subtype_val.comp continuous_snd))
      (hC.preimage (continuous_subtype_val.comp continuous_snd))
    rw [hAB] at hc
    exact continuousOn_univ.mp hc
  refine ⟨⟨v,hvc⟩,?_,?_,?_,?_,?_⟩
  · intro x
    change v (⟨0,by norm_num [I]⟩,x) = f x
    by_cases hx : (x : E) ∈ N
    · rw [hvA _ hx]; exact hzero ⟨x,hx⟩
    · simp only [v,dif_neg hx]
  · intro x
    change v (⟨1,by norm_num [I]⟩,x) = k x
    by_cases hx : (x : E) ∈ N
    · rw [hvA _ hx]; exact (hone ⟨x,hx⟩).trans (hkN hx).symm
    · rw [hvB _ ((hcover x.property).resolve_left hx)]
      exact (hkC ⟨x.property,(hcover x.property).resolve_left hx⟩).symm
  · intro z
    change v z ∈ R
    by_cases hz : (z.2 : E) ∈ N
    · rw [hvA _ hz]; exact hHR _
    · rw [hvB _ ((hcover z.2.property).resolve_left hz)]
      exact hfR z.2.property
  · intro z
    change v z ∈ frontier R ↔ f z.2 ∈ frontier R
    by_cases hz : (z.2 : E) ∈ N
    · rw [hvA _ hz]; exact cW _
    · rw [hvB _ ((hcover z.2.property).resolve_left hz)]
  · exact hvB
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
theorem aaFj
    {X ι E B : Type*} [Qc X] [T2Space X]
    [Qe E] [Qh ℝ E] [FiniteDimensional ℝ E]
    [Qc B] [CompactSpace B] [PreconnectedSpace B]
    {e : ι → Qb X V3} {R A T Z O : Set X}
    (hR : Qd R) (he : j3 e R)
    {j : V2 → X} (hj : e5 e j Disk) (hji : InjOn j Disk)
    (hjR : MapsTo j Disk R) (brJ : ∀ x ∈ Disk, j x ∈ frontier R ↔ x ∈ Rim)
    (hO : IsOpen O) (hjO : j '' Disk ⊆ O)
    {d q W : Set E} {a b : E}
    (hd : c8 P2 d q) (hW : c8 ℝ W {a, b})
    (hWq : W ⊆ q) (hab : a ≠ b)
    {f : E → X} (hf : e5 e f d) (hfi : InjOn f d)
    (hsubset : f '' d ⊆ j '' Disk)
    (hA : IsClosed A) (hT : IsClosed T) (hZ : IsClosed Z)
    (hWA : Disjoint (f '' W) A) (hfZ : Disjoint (f '' d) Z)
    (hfT : ∀ x ∈ d, f x ∈ T ↔ x ∈ W)
    (p : B × J → X) (hp : Qj p) (hpR : ∀ z, p z ∈ R)
    (hp0 : ∀ b, p (b, ⟨0, by norm_num⟩) ∈ j '' Disk)
    (hpzero : ∀ z, p z ∈ j '' Disk ↔ (z.2 : ℝ) = 0)
    (hcover : A ⊆ (j '' Disk) ∪ range p ∪ Z) :
    ∃ k : E → X, e5 e k d ∧ InjOn k d ∧
      MapsTo k d R ∧ MapsTo k d O ∧ EqOn k f W ∧
      Disjoint (k '' d) A ∧ (∀ x ∈ d, k x ∈ T ↔ x ∈ W) ∧
      (∀ x ∈ d, k x ∈ frontier R ↔ f x ∈ frontier R) ∧
      ∃ H : C(↥J × ↥d, X),
        (∀ x : d, H (⟨0, by norm_num⟩, x) = f x) ∧
        (∀ x : d, H (⟨1, by norm_num⟩, x) = k x) ∧
        (∀ z, H z ∈ R) ∧
        (∀ z, H z ∈ frontier R ↔ f z.2 ∈ frontier R) ∧
        ∀ z, (z.2 : E) ∈ W → H z = f z.2 := by
  obtain ⟨u, hu, hui, azI, hvalue⟩ :=
    qSD he.compatible hd hf hfi hj hji hsubset
  let qu : d → Disk := fun x ↦ ⟨u x, azI x.property⟩
  have hqu : Qj qu := hu.continuousOn.domRestrict.subtype_mk _
  let Q : Set Disk := range qu
  let : CompactSpace d := isCompact_iff_compactSpace.mp hd.isCompact
  have hQ : Qd Q := isCompact_range hqu
  have hQZ (z : Disk) (hz : z ∈ Q) : j z ∉ Z := by
    obtain ⟨x, rfl⟩ := hz
    change j (u x) ∉ Z
    rw [hvalue x x.property]
    exact fun hxZ ↦ Set.disjoint_left.mp hfZ ⟨x, x.property, rfl⟩ hxZ
  obtain ⟨P, δ, positive, hPO, hδ, aqE, kO⟩ :=
    mJa hR he hj hji hjR brJ hO hjO
      p hp hpR hp0 hpzero hQ hZ hQZ hcover
  let contact := d ∩ f ⁻¹' A
  have kS : Qd contact := hd.isCompact.of_isClosed_subset
    (hf.continuousOn.preimage_isClosed_of_isClosed hd.isCompact.isClosed hA) inter_subset_left
  have iae : contact ⊆ d \ W := by
    intro x hx
    exact ⟨hx.1, fun hxW ↦ Set.disjoint_left.mp hWA ⟨x, hxW, rfl⟩ hx.2⟩
  obtain ⟨w, K, hw, hK, hKd, hCK, a8M, ar3, ara⟩ :=
    qSE hd hW hWq hab kS iae
      (by norm_num : (0 : ℝ) < 1)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g : K × I → X := fun z ↦ P.map (u z.1, (z.2 : ℝ))
  have hg : Qj g := P.polyhedral.continuousOn.comp_continuous
    ((hu.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_fst)
      (fun z ↦ (hKd z.1.property).1)).prodMk
        (continuous_subtype_val.comp continuous_snd))
    (fun z ↦ ⟨azI (hKd z.1.property).1, z.2.property⟩)
  obtain ⟨r, hr, _, aG1⟩ := hg.ciJ hT.isOpen_compl (by
    intro x
    change P.map (u x, 0) ∉ T
    rw [P.central _ (azI (hKd x.property).1), hvalue _ (hKd x.property).1]
    exact fun h ↦ (hKd x.property).2 ((hfT x (hKd x.property).1).mp h))
  let ε := min δ r
  have hε : 0 < ε := lt_min hδ hr
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεr : ε ≤ r := min_le_right _ _
  let v : E → ℝ := fun x ↦ if positive then -(ε * w x) else ε * w x
  have hv : fF v d := by
    cases positive
    · exact (hw.postcomp (ε • ContinuousAffineMap.id ℝ ℝ)).congr (fun _ _ ↦ rfl)
    · exact (hw.postcomp ((-ε) • ContinuousAffineMap.id ℝ ℝ)).congr
        (fun x _ ↦ by simp [v])
  have dAY (x : E) (hx : x ∈ d) : |v x| ≤ ε := by
    have hwx := a8M x hx
    have hmul : 0 ≤ ε * w x := mul_nonneg hε.le hwx.1
    have hle : ε * w x ≤ ε := by nlinarith [hwx.2]
    cases positive <;> simp only [v, Bool.false_eq_true, reduceIte, abs_neg,
      abs_of_nonneg hmul] <;> exact hle
  have hvI (x : E) (hx : x ∈ d) : v x ∈ I := by
    have hh := abs_le.mp (dAY x hx)
    constructor <;> linarith
  have aom (x : E) (hx : x ∈ d \ K) : v x = 0 := by
    simp only [v, ara x hx, mul_zero, neg_zero, ite_self]
  have huc := hu.continuousOn
  obtain ⟨L, hL, hLd, hLf⟩ := hu
  have r7 : fF (fun x ↦ (u x, v x)) d :=
    (show fF u d from ⟨L, hL, hLd, hLf⟩).prod_mk hv
  let k : E → X := fun x ↦ P.map (u x, v x)
  have hk : e5 e k d := by
    rw [← hLd]
    exact P.polyhedral.afH L hL (hLd.symm ▸ r7)
      (fun x hx ↦ ⟨azI (hLd.subset hx), hvI x (hLd.subset hx)⟩)
  have hki : InjOn k d := by
    intro x hx y hy hxy
    exact hui hx hy (congrArg Prod.fst (P.injective
      ⟨azI hx, hvI x hx⟩ ⟨azI hy, hvI y hy⟩ hxy))
  have aas (x : E) (hx : x ∈ W) : k x = f x := by
    have hxd := hd.1 (hWq hx)
    change P.map (u x, v x) = f x
    rw [aom x ⟨hxd, fun hxK ↦ (hKd hxK).2 hx⟩,
      P.central _ (azI hxd), hvalue x hxd]
  refine ⟨k, hk, hki, fun x hx ↦ P.inside ⟨azI hx, hvI x hx⟩,
    fun x hx ↦ hPO ⟨azI hx, hvI x hx⟩, aas, ?_, ?_, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ hy
    by_cases aiL : w x = 0
    · have hvx : v x = 0 := by simp only [v, aiL, mul_zero, neg_zero, ite_self]
      have hfx : f x ∈ A := by
        simpa only [k, hvx, P.central _ (azI hx), hvalue x hx] using hy
      exact (ne_of_gt (ar3 x ⟨hx, hfx⟩)) aiL
    · apply kO ⟨u x, azI hx⟩ ⟨⟨x, hx⟩, rfl⟩ ⟨v x, hvI x hx⟩ _ hy
      have hwp : 0 < w x := lt_of_le_of_ne (a8M x hx).1 (Ne.symm aiL)
      have hm : 0 < ε * w x := mul_pos hε hwp
      have eCe : ε * w x ≤ δ := by nlinarith [(a8M x hx).2]
      cases positive <;> simp only [v, Bool.false_eq_true, reduceIte]
      · exact ⟨hm, eCe⟩
      · exact ⟨by linarith, by linarith⟩
  · intro x hx
    constructor
    · intro hkt
      by_cases hxK : x ∈ K
      · exact (aG1 ⟨x, hxK⟩ ⟨v x, hvI x hx⟩ ((dAY x hx).trans hεr) hkt).elim
      · have hfx : f x ∈ T := by
          simpa only [k, aom x ⟨hx, hxK⟩, P.central _ (azI hx), hvalue x hx] using hkt
        exact (hfT x hx).mp hfx
    · intro hxW
      rw [aas x hxW]
      exact (hfT x hx).mpr hxW
  · intro x hx
    exact (P.proper _ ⟨azI hx, hvI x hx⟩).trans
      ((brJ _ (azI hx)).symm.trans (by rw [hvalue x hx]))
  · let height : J × d → ℝ := fun z => (z.1 : ℝ) * v z.2
    have ju (z : J × d) : height z ∈ I := by
      have hvb := hvI z.2 z.2.property
      dsimp only [height]
      constructor <;> nlinarith [z.1.property.1,z.1.property.2,hvb.1,hvb.2]
    let H : C(↥J × ↥d,X) := ⟨fun z => P.map (u z.2,height z),by
      apply P.polyhedral.continuousOn.comp_continuous
      · apply Continuous.prodMk
        · exact huc.comp_continuous
            (continuous_subtype_val.comp continuous_snd) (fun z => z.2.property)
        · exact (continuous_subtype_val.comp continuous_fst).mul
            (hv.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_snd)
              (fun z => z.2.property))
      · exact fun z => ⟨azI z.2.property,ju z⟩⟩
    have aaFk (x : d) : H (⟨0,by norm_num⟩,x) = f x := by
      change P.map (u x,0 * v x) = f x
      rw [zero_mul,P.central _ (azI x.property),hvalue x x.property]
    refine ⟨H,aaFk,?_,?_,?_,?_⟩
    · intro x
      change P.map (u x,1 * v x) = P.map (u x,v x)
      rw [one_mul]
    · exact fun z => P.inside ⟨azI z.2.property,ju z⟩
    · intro z
      exact (P.proper _ ⟨azI z.2.property,ju z⟩).trans
        ((brJ _ (azI z.2.property)).symm.trans (by rw [hvalue z.2 z.2.property]))
    · intro z hz
      have hzd : (z.2 : E) ∈ d \ K :=
        ⟨z.2.property,fun hx => (hKd hx).2 hz⟩
      change P.map (u z.2,(z.1 : ℝ) * v z.2) = f z.2
      rw [aom z.2 hzd,mul_zero,P.central _ (azI z.2.property),hvalue z.2 z.2.property]
theorem aaFl
    {X ι E F B : Type*} [Qc X] [T2Space X]
    [Qe E] [Qh ℝ E] [FiniteDimensional ℝ E]
    [Qe F] [Qh ℝ F] [FiniteDimensional ℝ F]
    [Qc B] [CompactSpace B] [PreconnectedSpace B]
    {e : ι → Qb X V3} {R A T Z O : Set X}
    (hR : Qd R) (he : j3 e R)
    {D Q : Set F} (hD : c8 P2 D Q)
    {g : F → X} (hg : e5 e g D) (hgi : InjOn g D)
    (hgR : MapsTo g D R) (aQQ : ∀ x ∈ D, g x ∈ frontier R ↔ x ∈ Q)
    (hO : IsOpen O) (hgO : g '' D ⊆ O)
    {d q W : Set E} {a b : E}
    (hd : c8 P2 d q) (hW : c8 ℝ W {a, b})
    (hWq : W ⊆ q) (hab : a ≠ b)
    {f : E → X} (hf : e5 e f d) (hfi : InjOn f d)
    (hsubset : f '' d ⊆ g '' D)
    (hA : IsClosed A) (hT : IsClosed T) (hZ : IsClosed Z)
    (hWA : Disjoint (f '' W) A) (hfZ : Disjoint (f '' d) Z)
    (hfT : ∀ x ∈ d, f x ∈ T ↔ x ∈ W)
    (p : B × J → X) (hp : Qj p) (hpR : ∀ z, p z ∈ R)
    (hp0 : ∀ b, p (b, ⟨0, by norm_num⟩) ∈ g '' D)
    (hpzero : ∀ z, p z ∈ g '' D ↔ (z.2 : ℝ) = 0)
    (hcover : A ⊆ (g '' D) ∪ range p ∪ Z) :
    ∃ k : E → X, e5 e k d ∧ InjOn k d ∧
      MapsTo k d R ∧ MapsTo k d O ∧ EqOn k f W ∧
      Disjoint (k '' d) A ∧ (∀ x ∈ d, k x ∈ T ↔ x ∈ W) ∧
      (∀ x ∈ d, k x ∈ frontier R ↔ f x ∈ frontier R) ∧
      ∃ H : C(↥J × ↥d, X),
        (∀ x : d, H (⟨0, by norm_num⟩, x) = f x) ∧
        (∀ x : d, H (⟨1, by norm_num⟩, x) = k x) ∧
        (∀ z, H z ∈ R) ∧
        (∀ z, H z ∈ frontier R ↔ f z.2 ∈ frontier R) ∧
        ∀ z, (z.2 : E) ∈ W → H z = f z.2 := by
  obtain ⟨j, hj, hji, hjR, brJ, himage⟩ :=
    qSF hD hg hgi hgR aQQ
  apply aaFj hR he hj hji hjR brJ hO
    (himage.subset.trans hgO) hd hW hWq hab hf hfi (hsubset.trans himage.superset)
    hA hT hZ hWA hfZ hfT p hp hpR
  · exact fun b ↦ himage.superset (hp0 b)
  · exact fun z ↦ by rw [himage]; exact hpzero z
  · simpa only [himage] using hcover
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Sphere" => sphere (0 : V3) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem oG.aatI
    {X E ι : Type*} [Qc X] [T2Space X]
    [Qe E] [Qh ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X V3} {S : Set X}
    (s : oG e S)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (N : SimplicialComplex ℝ E) (hN : N.faces.Finite) (c : E × ℝ → X)
    (hc : e5 e c (N.space ×ˢ I)) (hci : InjOn c (N.space ×ˢ I))
    (hzero : c '' (N.space ×ˢ {(0 : ℝ)}) = S) (positive : Bool) :
    ∃ F : V3 × ℝ → X,
      e5 e F (Sphere ×ˢ I) ∧ InjOn F (Sphere ×ˢ I) ∧
      (∀ x ∈ Sphere, F (x,0) = s.map x) ∧
      ∀ A : Set ℝ, F '' (Sphere ×ˢ A) =
        c '' (N.space ×ˢ ((fun t : ℝ => if positive then t else -t) '' A)) := by
  obtain ⟨F,hF,hFi,avB,bhU⟩ :=
    s.aavI lV N hN c hc hci hzero
  cases positive
  case true =>
    refine ⟨F,hF,hFi,avB,?_⟩
    intro A
    simpa using bhU A
  case false =>
    obtain ⟨K,hK,hKs⟩ := a2d (ι := Fin 3)
    obtain ⟨_,_,_,_,_,_,⟨_,⟨L,hL,hLs,_⟩,_⟩,_⟩ :=
      aa2 (show (-1 : ℝ) < 1 by norm_num)
    obtain ⟨M,hM,hMs,_⟩ := K.bwJ L hK hL
    have hMs' : M.space = Sphere ×ˢ I := by simpa only [hKs,hLs] using hMs
    let a : V3 × ℝ →ᴬ[ℝ] V3 × ℝ :=
      (ContinuousLinearMap.fst ℝ V3 ℝ).toContinuousAffineMap.prod
        (-(ContinuousLinearMap.snd ℝ V3 ℝ).toContinuousAffineMap)
    have ha : fF a M.space :=
      ⟨M,hM,rfl,M.wY a⟩
    have hmap : MapsTo a M.space (Sphere ×ˢ I) := by
      intro z hz
      have hz' := hMs'.subset hz
      exact ⟨hz'.1,by dsimp [a]; linarith [hz'.2.2],by dsimp [a]; linarith [hz'.2.1]⟩
    let G := F ∘ a
    have hG : e5 e G (Sphere ×ˢ I) :=
      hMs' ▸ hF.afH M hM ha hmap
    have hGi : InjOn G (Sphere ×ˢ I) := by
      intro z hz w hw hzw
      have h := hFi (hmap (hMs'.symm.subset hz)) (hmap (hMs'.symm.subset hw)) hzw
      apply Prod.ext
      · have hx := congrArg (fun p : V3 × ℝ => p.1) h
        exact hx
      · have ht := congrArg (fun p : V3 × ℝ => p.2) h
        change -z.2 = -w.2 at ht
        exact neg_injective ht
    refine ⟨G,hG,hGi,?_,?_⟩
    · intro x hx
      change F (x,-0) = s.map x
      simpa only [neg_zero] using avB x hx
    · intro A
      rw [←bhU]
      apply Subset.antisymm
      · rintro _ ⟨z,hz,rfl⟩
        exact ⟨(z.1,-z.2),⟨hz.1,⟨z.2,hz.2,rfl⟩⟩,rfl⟩
      · rintro _ ⟨z,⟨hz,⟨t,ht,hteq⟩⟩,rfl⟩
        exact ⟨(z.1,t),⟨hz,ht⟩,by change F (z.1,-t) = F z; rw [show -t = z.2 from hteq]⟩
end PoincareMT.aY
end
section
open Set Geometry aoI
namespace PoincareMT.aY.aeQ
open bc0
theorem aaTz
    {E ι : Type*} [Qe E] [Qh ℝ E] [FiniteDimensional ℝ E] [Finite ι]
    (K : SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (d r : ι → Set E) (hd : ∀ i, c8 ℝ (d i) (r i))
    (hsub : ∀ i, d i ⊆ convexHull ℝ (s : Set E))
    (lW : ∀ i, r i = d i ∩ intrinsicFrontier ℝ (convexHull ℝ (s : Set E)))
    (hdis : Pairwise fun i j => Disjoint (d i) (d j))
    (agu : ∀ i, Disjoint (d i) (s : Set E))
    (hnr : ∀ i, ∀ t : Finset E, t ⊆ s → t.card = 2 → ¬ r i ⊆ convexHull ℝ (t : Set E)) :
    ∃ (F : (ℝ × ℝ) →ᴬ[ℝ] E) (R : E →ᴬ[ℝ] (ℝ × ℝ))
      (c : ι → Fin 3) (a b : ι → ℝ),
      Function.LeftInverse R F ∧
      EqOn (F ∘ R) id (convexHull ℝ (s : Set E)) ∧
      F '' base = convexHull ℝ (s : Set E) ∧
      F '' vertices = (s : Set E) ∧
      F '' frontier base = intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) ∧
      (∀ i, a i ∈ Ioo (0 : ℝ) 1) ∧ (∀ i, b i ∈ Ioo (0 : ℝ) 1) ∧
      (∀ i, r i = F '' (asg (c i) '' ({(0,b i),(a i,0)} : Set (ℝ × ℝ)))) ∧
      Nat.card {i : ι // ∃ j, c j = c i ∧ a i < a j} + Nat.card (range c) = Nat.card ι ∧
      Nat.card (range c) ≤ 3 ∧
      ∃ (n : {i : ι // ∃ j, c j = c i ∧ a i < a j} → ι)
        (M : {i : ι // ∃ j, c j = c i ∧ a i < a j} → Set E),
        Function.Injective M ∧
        ∀ i, c (n i) = c i ∧ a i < a (n i) ∧
          c8 (ℝ × ℝ) (M i)
            (d i ∪ (d (n i) ∪ F '' (asg (c i) '' bKf (a i) (b i) (a (n i)) (b (n i))))) ∧
          M i ∩ intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) =
            F '' (asg (c i) '' bKf (a i) (b i) (a (n i)) (b (n i))) ∧
          (∀ k : ι, k ≠ (i : ι) → k ≠ n i → Disjoint (d k) (M i)) ∧
          M i ∩ (⋃ k, d k) = d i ∪ d (n i) ∧
          (∀ x ∈ M i \ (d i ∪ d (n i)),
            connectedComponentIn (convexHull ℝ (s : Set E) \ ⋃ k, d k) x = M i \ (d i ∪ d (n i)) ∧
            closure (connectedComponentIn (convexHull ℝ (s : Set E) \ ⋃ k, d k) x) = M i) ∧
          ∃ G : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) ≃ₜ M i,
            G.f8 ∧
            (∀ x, (G x : E) ∈ d i ↔ (x : ℝ × ℝ).2 = 0) ∧
            (∀ x, (G x : E) ∈ d (n i) ↔ (x : ℝ × ℝ).2 = 1) ∧
            (∀ x, (G x : E) ∈ F '' (asg (c i) '' ({0} ×ˢ Icc (b i) (b (n i)))) ↔
              (x : ℝ × ℝ).1 = 0) ∧
            (∀ x, (G x : E) ∈ F '' (asg (c i) '' (Icc (a i) (a (n i)) ×ˢ {0})) ↔
              (x : ℝ × ℝ).1 = 1) := by
  classical
  obtain ⟨F,R,p,q,hRF,hFR,n8,am4,cW,b0v,hD,hpq,aBz,dtB,bbj,
    hpv,hqv,hleft,acR,hdiag⟩ :=
    aaQe K hs hs3 d r hd hsub lW hdis agu hnr
  obtain ⟨c,a,b,ha,hb,htype,hcard,hbound,n,N,iPW,z4⟩ :=
    aaQl (fun i => R '' d i) p q hD aBz dtB bbj
      hpv hqv hleft acR hdiag
  let Good := {i : ι // ∃ j, c j = c i ∧ a i < a j}
  let M : Good → Set E := fun i => F '' N i
  have mMJ : Function.Injective M := by
    intro i j he
    exact iPW ((Set.image_injective.mpr hRF.injective) he)
  let T := base \ ⋃ i, R '' d i
  let U := convexHull ℝ (s : Set E) \ ⋃ i, d i
  have hFT : F '' T = U := by
    rw [image_sdiff hRF.injective,n8,image_iUnion]
    simp_rw [b0v]
    rfl
  have kgf (i : ι) :
      r i = F '' (asg (c i) '' ({(0,b i),(a i,0)} : Set (ℝ × ℝ))) := by
    have he : asg (c i) '' ({(0,b i),(a i,0)} : Set (ℝ × ℝ)) = {p i,q i} := by
      rw [←htype i,image_image]
      have hf : (asg (c i) ∘ asg (c i)) = id :=
        funext (cwH (c i))
      change (asg (c i) ∘ asg (c i)) '' ({p i,q i} : Set (ℝ × ℝ)) = _
      rw [hf,image_id]
    rw [he,dtB i,image_inter hRF.injective,b0v i,cW,←lW i]
  refine ⟨F,R,c,a,b,hRF,hFR,n8,am4,cW,ha,hb,kgf,hcard,hbound,n,M,mMJ,?_⟩
  intro i
  obtain ⟨hnc,hlt,hN,hNB,abZ,hcomp,G,hG,hGW,hGZ,hGL,hGR⟩ := z4 i
  have oq : c8 (ℝ × ℝ) (M i)
      (d i ∪ (d (n i) ∪ F '' (asg (c i) '' bKf (a i) (b i) (a (n i)) (b (n i))))) := by
    have h := hN.affine_image F hRF.injective.injOn
    simpa only [image_union,b0v] using h
  have kO (k : ι) (hki : k ≠ (i : ι)) (hkn : k ≠ n i) : Disjoint (d k) (M i) := by
    rw [←b0v k]
    exact (abZ k hki hkn).image hRF.injective.injOn (subset_univ _) (subset_univ _)
  have oL : M i ∩ (⋃ k, d k) = d i ∪ d (n i) := by
    apply Subset.antisymm
    · rintro x ⟨hxM,hxd⟩
      obtain ⟨k,hxk⟩ := mem_iUnion.mp hxd
      by_cases hki : k = i
      · exact Or.inl (hki ▸ hxk)
      by_cases hkn : k = n i
      · exact Or.inr (hkn ▸ hxk)
      exact (disjoint_left.mp (kO k hki hkn) hxk hxM).elim
    · intro x hx
      refine ⟨oq.1 ?_,?_⟩
      · rcases hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr (Or.inl hx)
      · rcases hx with hx | hx
        · exact mem_iUnion.mpr ⟨i,hx⟩
        · exact mem_iUnion.mpr ⟨n i,hx⟩
  refine ⟨hnc,hlt,oq,?_,kO,oL,?_,?_⟩
  · change (F '' N i) ∩ _ = _
    rw [←cW,←image_inter hRF.injective,hNB]
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := hx.1
    have hy' : y ∈ N i \ ((R '' d i) ∪ (R '' d (n i))) := by
      refine ⟨hy,?_⟩
      rintro (hyD | hyD)
      · exact hx.2 (Or.inl ((b0v i).subset (mem_image_of_mem F hyD)))
      · exact hx.2 (Or.inr ((b0v (n i)).subset (mem_image_of_mem F hyD)))
    obtain ⟨dWH,a3k⟩ := hcomp y hy'
    have hyT : y ∈ T := connectedComponentIn_subset _ _
      (dWH.symm.subset hy')
    have hc := qWt F.continuous R.continuous hRF hyT
    have hcl := aaQb F.continuous R.continuous hRF hyT
      (a3k.symm ▸ hN.isCompact)
    rw [hFT,dWH,image_sdiff hRF.injective,image_union,b0v,b0v] at hc
    rw [hFT,a3k] at hcl
    exact ⟨hc.symm,hcl⟩
  · obtain ⟨J,hJ,aPL⟩ := aaQc F hRF.injective G hG
    refine ⟨J,hJ,?_,?_,?_,?_⟩
    · intro x
      rw [aPL,←b0v i,hRF.injective.mem_set_image]
      exact hGW x
    · intro x
      rw [aPL,←b0v (n i),hRF.injective.mem_set_image]
      exact hGZ x
    · intro x
      rw [aPL,hRF.injective.mem_set_image]
      exact hGL x
    · intro x
      rw [aPL,hRF.injective.mem_set_image]
      exact hGR x
end PoincareMT.aY.aeQ
end
section
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem aaRo
    {E X ι κ ρ : Type*} [Qe E] [Qh ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qc X] [T2Space X]
    [Finite κ] [Finite ρ]
    {e : ι → Qb X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (Q : K.acf 3 → Qb X V3)
    (hQ : ∀ s j, (e j).symm.trans (Q s) ∈ jz V3)
    (A : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (hA : ∀ s, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set E)))
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hSV : Disjoint (⋃ i, S i) (g '' K.vertices))
    (u6 : ∀ i a, a ∈ K.faces → a.card = 2 → apP e (S i) K g a)
    (alO : ∀ a ∈ K.faces, a.card = 2 →
      ((⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (arx : ∀ s,
      a4S (Q s) (⋃ i, S i) g s.1 (A s))
    {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (n : ρ → ℕ) (P : ∀ j, Polygon E (n j + 3))
    (hP : ∀ j, (P j).vH) (hPi : ∀ j, Function.Injective (P j))
    (hPT : ∀ j, (P j).boundary ℝ ⊆ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)))
    (aLv : Pairwise fun j k => Disjoint (g '' (P j).boundary ℝ) (g '' (P k).boundary ℝ))
    (cW : (⋃ j, g '' (P j).boundary ℝ) =
      (⋃ i, S i) ∩ frontier (g '' convexHull ℝ (t : Set E)))
    (j : ρ) (i : κ) (hPS : g '' (P j).boundary ℝ ⊆ S i)
    {d r : Set E} (hd : c8 P2 d r)
    (hdT : d ⊆ convexHull ℝ (t : Set E))
    (egm : d ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) = r)
    (hdS : d ∩ g ⁻¹' (⋃ i, S i) = r) (hrP : r = (P j).boundary ℝ)
    {V : Set X} (hV : IsOpen V) (hrV : g '' r ⊆ V) :
    ∃ (H : X ≃ₜ X) (a : P2 → X),
      (∀ i j, (e i).symm.trans (H.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (H.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      EqOn H id Vᶜ ∧ (∀ i x, H x ∈ S i ↔ x ∈ S i) ∧
      e5 e (H ∘ g) d ∧ InjOn (H ∘ g) d ∧
      (H ∘ g) '' d ⊆ interior (g '' convexHull ℝ (t : Set E)) ∧
      ((H ∘ g) '' d) ∩ (⋃ i, S i) = (H ∘ g) '' r ∧
      Disjoint ((H ∘ g) '' r) (g '' r) ∧
      e5 e a Ann ∧ InjOn a Ann ∧
      a '' Ann ⊆ S i ∩ V ∧
      a '' Ann ⊆ g '' convexHull ℝ (t : Set E) ∧
      (a '' Ann) \ (g '' r) ⊆ interior (g '' convexHull ℝ (t : Set E)) ∧
      (∀ x ∈ Ann, a x ∈ g '' r ↔ depth 8 x = -1) ∧
      (∀ x ∈ Ann, a x ∈ (H ∘ g) '' r ↔ depth 8 x = 1) ∧
      g '' r ⊆ a '' Ann ∧ (H ∘ g) '' r ⊆ a '' Ann ∧
      ((H ∘ g) '' d) ∩ (a '' Ann) = (H ∘ g) '' r ∧
      (∃ (f : P2 → X) (F : Set X),
        e5 e f (closedBall (0 : P2) 1) ∧
        InjOn f (closedBall (0 : P2) 1) ∧
        MapsTo f (closedBall (0 : P2) 1) (S i) ∧
        f '' sphere (0 : P2) 1 = g '' r ∧ IsClosed F ∧
        (f '' closedBall (0 : P2) 1) ∪ F = S i ∧
        (f '' closedBall (0 : P2) 1) ∩ F = g '' r ∧
        H '' (f '' closedBall (0 : P2) 1) ⊆
          (f '' closedBall (0 : P2) 1) \ (g '' r) ∧
        a '' Ann = (f '' closedBall (0 : P2) 1) \
          (H '' (f '' (closedBall (0 : P2) 1 \ sphere (0 : P2) 1))) ∧
        ∀ C : Set X, IsPreconnected C → C ⊆ S i →
          C ⊆ g '' convexHull ℝ (t : Set E) → (C ∩ g '' r).Nonempty →
          C ⊆ f '' closedBall (0 : P2) 1) ∧
      ∃ U : Set X, IsOpen U ∧ S i ∩ U = a '' interior Ann ∧
        Disjoint U ((H ∘ g) '' d) ∧
        U ⊆ V ∩ interior (g '' convexHull ℝ (t : Set E)) := by
  classical
  let T := g '' convexHull ℝ (t : Set E)
  have hTK := K.convexHull_subset_space ht
  have hTc : IsClosed T :=
    ((t.finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn
      (hg.continuousOn.mono hTK)).isClosed
  have hPK (k) : (P k).boundary ℝ ⊆ K.space :=
    (hPT k).trans ((intrinsicFrontier_subset
      (t.finite_toSet.isCompact_convexHull ℝ).isClosed).trans hTK)
  obtain ⟨x,hx,atQ⟩ := qWA K hK g hg hgi Q A hmap hA
    S sS hdis alO arx ht ht4 (P j) (hPi j) (hPT j) i hPS
  have as2 : ((g '' (P j).boundary ℝ) ∩ closure (S i ∩ interior T)).Nonempty := ⟨x,hx⟩
  have iPP : ((g '' (P j).boundary ℝ) ∩ closure (S i ∩ Tᶜ)).Nonempty := ⟨x,hx.1,atQ⟩
  obtain ⟨b,f,F,hb,hb1,hf,hfi,hfS,hfr,hF,oL,hinter,hfV,hfT,hfin,bSo⟩ :=
    (sS i).aaSR he K hg hgi
      n P hP hPi hPK aLv hTc cW (subset_iUnion S i) j hPS hV
      (by simpa only [hrP] using hrV) as2
  have hfr' : f '' sphere (0 : P2) 1 = g '' r := by rwa [hrP]
  have bx9 : f '' sphere (0 : P2) 1 ⊆ frontier T := by
    rw [hfr]
    exact fun _ hx => (cW.subset (mem_iUnion.mpr ⟨j,hx⟩)).2
  obtain ⟨O,hO,hrO,hOV,lP,ake⟩ := aaSw
    hf.continuousOn hfi hF oL hinter bx9 hb hb1 hfT hV (hfr'.subset.trans hrV)
  obtain ⟨H,hH,hHi,hfix,hHS,hHg,hHgi,hcap,kS,_,f7K,hin⟩ :=
    aaSF he hcover K hK g hg hgi Q hQ A hmap hA
      S sS hdis hSV u6 arx ht ht4 hd hdT egm hdS hO
      (hfr'.symm.subset.trans hrO)
  have hrH : H '' (f '' sphere (0 : P2) 1) = (H ∘ g) '' r := by
    rw [hfr',image_image]
    rfl
  have eCr : H '' (f '' sphere (0 : P2) 1) ⊆ interior T := by
    rw [hrH]
    exact (image_mono hd.1).trans hcap
  have aF5 := ake H hfix (hHS i) hin eCr
  have hunit : c8 P2 (closedBall (0 : P2) 1) (sphere (0 : P2) 1) := by
    have h := alF.b22 (by norm_num : (0 : ℝ) < 1)
    have hbase : alF.base 1 = closedBall (0 : P2) 1 := by
      ext x
      simp only [alF.base,mem_prod,mem_Icc,mem_closedBall,
        dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]
    have cW := h.aGR rfl
    rw [hbase,frontier_closedBall _ one_ne_zero] at cW
    rwa [hbase,←cW] at h
  obtain ⟨a,ha,hai,aM5,gSY,iPQ⟩ :=
    aaST he hcover hunit hf hfi H hH aF5
  have iPR : a '' Ann ⊆ f '' {x : P2 | ‖x‖ ∈ Icc b 1} := by
    rw [aM5]
    exact aaSx hb1 lP H hfix
  have haS : a '' Ann ⊆ S i := by
    rw [aM5]
    exact sdiff_subset.trans (image_subset_iff.mpr hfS)
  have hold : f '' sphere (0 : P2) 1 ⊆ a '' Ann := by
    rw [aM5]
    intro x hx
    refine ⟨image_mono sphere_subset_closedBall hx,?_⟩
    intro hm
    exact (aF5 ((image_mono (image_mono sdiff_subset)) hm)).2 hx
  have hnew : H '' (f '' sphere (0 : P2) 1) ⊆ a '' Ann := by
    rw [aM5]
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨(aF5 (mem_image_of_mem H (image_mono sphere_subset_closedBall hx))).1,?_⟩
    rintro ⟨y,⟨z,hz,rfl⟩,hy⟩
    obtain ⟨w,hw,hwx⟩ := hx
    have hzw := hfi hz.1 (sphere_subset_closedBall hw)
      ((H.injective hy).trans hwx.symm)
    exact hz.2 (hzw.symm ▸ hw)
  obtain ⟨U0,hU0,mMt,_,aaSU⟩ := aaSV
    (isCompact_closedBall (0 : P2) 1) sphere_subset_closedBall hf.continuousOn
    hF oL hinter H aM5 gSY iPQ
  let U := ((U0 ∩ V) ∩ interior T) ∩ ((H ∘ g) '' d)ᶜ
  have hU : IsOpen U := ((hU0.inter hV).inter isOpen_interior).inter
    (hd.isCompact.image_of_continuousOn hHg.continuousOn).isClosed.isOpen_compl
  have aaSW : a '' interior Ann ⊆ U := by
    intro x hx
    have hx0 := mMt.symm.subset hx
    have hxA := image_mono interior_subset hx
    have aaSX : x ∉ g '' r := by
      obtain ⟨z,hz,rfl⟩ := hx
      have hzA := interior_subset hz
      have ahb : -1 < depth 8 z := by
        rw [dYt (by norm_num : (2 : ℝ) * 1 < 8)] at hz
        exact hz.1
      intro hr
      have h := (gSY z hzA).mp (hfr'.symm.subset hr)
      linarith
    refine ⟨⟨⟨hx0.2,hfV (iPR hxA)⟩,
      hfin ⟨iPR hxA,fun h => aaSX (hfr'.subset h)⟩⟩,?_⟩
    intro mMu
    exact disjoint_left.mp aaSU hx0.2
      (hrH.symm.subset (kS.subset ⟨mMu,(subset_iUnion S i) (haS hxA)⟩))
  have hUS : S i ∩ U = a '' interior Ann := by
    apply Subset.antisymm
    · exact fun x hx => mMt.subset ⟨hx.1,hx.2.1.1.1⟩
    · exact fun x hx => ⟨(mMt.symm.subset hx).1,aaSW hx⟩
  refine ⟨H,a,hH,hHi,(fun x hx => hfix (fun h => hx (hOV h))),hHS,
    hHg,hHgi,hcap,kS,f7K,ha,hai,
    (fun x hx => ⟨haS hx,hfV (iPR hx)⟩),iPR.trans hfT,?_,?_,?_,?_,?_,?_,?_,
    U,hU,hUS,disjoint_left.mpr (fun _ hx hc => hx.2 hc),
    (fun _ hx => ⟨hx.1.1.2,hx.1.2⟩)⟩
  · intro x hx
    exact hfin ⟨iPR hx.1,fun hr => hx.2 (hfr'.subset hr)⟩
  · simpa only [hfr'] using gSY
  · simpa only [hrH] using iPQ
  · exact hfr'.symm.subset.trans hold
  · exact hrH.symm.subset.trans hnew
  · apply Subset.antisymm
    · intro x hx
      exact kS.subset ⟨hx.1,(subset_iUnion S i) (haS hx.2)⟩
    · intro x hx
      exact ⟨image_mono hd.1 hx,hnew (hrH.symm.subset hx)⟩
  · refine ⟨f,F,hf,hfi,hfS,hfr',hF,oL,?_,?_,aM5,?_⟩
    · exact hinter.trans hfr'
    · simpa only [hfr'] using aF5
    · simpa only [←hrP] using bSo iPP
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
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Q0" => afz.trans ahg
private instance cp3 : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
theorem aa8.ab2h {ι κ : Type*}
    {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + 64)
    (he : j3 e (rG phi ⁻¹' AddCircle.nV (4 * 16) a b))
    (cW : frontier (rG phi ⁻¹' AddCircle.nV (4 * 16) a b) =
      rG phi ⁻¹' {(a : C0), (b : C0)})
    {j : V2 → X0} (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D (rG phi ⁻¹' AddCircle.nV (4 * 16) a b))
    (kZ : ∀ z : D, j z ∈ frontier
      (rG phi ⁻¹' AddCircle.nV (4 * 16) a b) ↔ (z : V2) ∈ Q)
    (lW : ∀ z ∈ Q, rG phi (j z) = (a : C0)) :
    let R := rG phi ⁻¹' AddCircle.nV (4 * 16) a b
    ∃ (P : uY e R j) (G : C(unitInterval × X0, X0)) (N : Set X0),
      j3 e P.vY ∧ IsCompact P.vY ∧
      frontier P.vY = (frontier R \ P.acw) ∪ P.agy ∧
      IsCompact N ∧ j3 e N ∧ P.wR ⊆ interior N ∧
      (∀ x, G (0, x) = q5 phi x) ∧
      (∀ (t : unitInterval) (x : X0), x ∉ interior N → G (t, x) = q5 phi x) ∧
      (fun x => (Q0 (G (1, x))).2) ⁻¹' {(a : C0)} =
        (rG phi ⁻¹' {(a : C0)} \ P.acw) ∪ P.agy ∧
      (∀ t : unitInterval, (fun x => (Q0 (G (t, x))).2) ⁻¹' {(b : C0)} =
        rG phi ⁻¹' {(b : C0)}) ∧
      IsOpen ((Subtype.val : frontier R → X0) ⁻¹'
        (P.map '' (Q ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))) ∧
      MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1)
        (rG phi ⁻¹' {(b : C0)})ᶜ ∧
      (fun x => (Q0 (G (1, x))).2) ⁻¹' AddCircle.nV (4 * 16) a b = P.vY ∧
      Disjoint N (rG phi ⁻¹' {(b : C0)}) ∧
      frontier P.vY = (fun x => (Q0 (G (1, x))).2) ⁻¹' {(a : C0), (b : C0)} ∧
      let g : C(X0, X0) := ⟨fun x => G (1, x),
        G.continuous.comp (continuous_const.prodMk continuous_id)⟩
      aa8 e d
        (acD (Fin 0) (Fin 3) L0 (bda g)) ∧
        Nonempty (phi.HomotopyRel (bda g) B0) ∧
        Nonempty ((ContinuousMap.id H0).HomotopyRel (bda g) B0) := by
  intro R
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let : CompactSpace X0 := isCompact_univ_iff.mp a09
  have habq : (a : C0) ≠ (b : C0) := by
    intro h
    have haI : a ∈ Ico c (c + 4 * 16) := ⟨ha.le, by linarith⟩
    have hbI : b ∈ Ico c (c + 4 * 16) := ⟨by linarith, by linarith⟩
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico haI hbI).mp h)
  have kO (z : V2) (hz : z ∈ D) : rG phi (j z) ≠ (b : C0) := by
    intro h
    have avH : j z ∈ frontier R := by rw [cW]; exact Or.inr h
    have brL := (kZ ⟨z, hz⟩).mp avH
    exact habq ((lW z brL).symm.trans h)
  obtain ⟨f, U, hU, hf, asx, zW, hpos, hzero, hbound, an4⟩ :=
    jw.ab2i hd ha hab (by linarith) cW
  have hDU : j '' D ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact an4 (j z) (hDR hz) (kO z hz)
  have hD : IsCompact (j '' D) :=
    (isCompact_closedBall (0 : V2) 1).image_of_continuousOn hj.continuousOn
  have a90 : (j '' D).Nonempty :=
    ⟨j 0, 0, mem_closedBall_self zero_le_one, rfl⟩
  obtain ⟨y, hy, hmax⟩ := hD.exists_isMaxOn a90 (hf.abs.mono hDU)
  let rho := (|f y| + (b - a)) / 2
  have jD : 0 < rho := by dsimp only [rho]; linarith [abs_nonneg (f y)]
  have dhZ : rho < b - a := by dsimp only [rho]; linarith [hbound y (hDU hy)]
  have dh0 : |f y| < rho := by dsimp only [rho]; linarith [hbound y (hDU hy)]
  let eta := (4 * (16 : ℝ) - (b - a)) / 2
  have jh : 0 < eta := by dsimp only [eta]; linarith
  have dh1 : eta < 64 - (b - a) := by dsimp only [eta]; linarith
  have hsum : eta + rho < 64 := by linarith
  have hnonneg (x : X0) (hx : x ∈ j '' D) : 0 ≤ f x := by
    have hxU := hDU hx
    by_cases hi : x ∈ interior R
    · exact ((hpos x hxU).mp hi).le
    · have hxR : x ∈ R := by obtain ⟨z, hz, rfl⟩ := hx; exact hDR hz
      have ag8 : x ∈ frontier R := by
        rw [frontier, he.closed.closure_eq]
        exact ⟨hxR, hi⟩
      exact le_of_eq ((hzero x hxU).mp ag8).symm
  let V := U ∩ f ⁻¹' Ioo (-eta) rho
  have hV : IsOpen V := hf.isOpen_inter_preimage hU isOpen_Ioo
  have hDV : j '' D ⊆ V := by
    intro x hx
    refine ⟨hDU hx, ?_, ?_⟩
    · linarith [hnonneg x hx]
    · exact (le_abs_self (f x)).trans_lt ((hmax hx).trans_lt dh0)
  obtain ⟨P, hPV, hopen, j8, hcompact, _, bUH, _, _, _⟩ :=
    fyf he.closed.isCompact he hj hemb hDR kZ hV hDV
  have hSV : P.wR ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact hPV ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hfV (i : ι) : k7 (f ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' V) :=
    (asx i).mono ((e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hV)
      (fun _ hx => ⟨hx.1, hx.2.1⟩)
  obtain ⟨G, N, hN, heN, hSN, hNV, aoQ, a7m, hGa, eff, gdf, dh4⟩ :=
    P.ab2c hd jw F he.closed.isCompact he hopen hV hSV a
      (hf.mono inter_subset_left) hfV (fun x hx => zW x hx.1)
      (fun x hx => hpos x hx.1) (fun x hx => hzero x hx.1)
      jh jD hsum (fun x hx => ⟨hx.2.1.le, hx.2.2.le⟩)
  have eNl : (b : C0) ∉ AddCircle.nV (4 * 16) (a - eta) (a + rho) := by
    rintro ⟨t, ht, htb⟩
    have htI : t ∈ Ico (a - eta) (a - eta + 4 * (16 : ℝ)) := by
      constructor <;> linarith [ht.1, ht.2]
    have hbI : b ∈ Ico (a - eta) (a - eta + 4 * (16 : ℝ)) := by
      constructor <;> linarith
    have hteq := (AddCircle.coe_eq_coe_iff_of_mem_Ico htI hbI).mp htb
    linarith [ht.2]
  have i0r : Disjoint N (rG phi ⁻¹' {(b : C0)}) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hxb
    have hxV := hNV hx
    apply eNl
    refine ⟨a + f x, ?_, ?_⟩
    · constructor <;> linarith [hxV.2.1, hxV.2.2]
    · exact (AddCircle.coe_add (4 * (16 : ℝ)) a (f x)).trans
        ((zW x hxV.1).symm.trans hxb)
  have fyl : Disjoint V (rG phi ⁻¹' {(b : C0)}) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hxb
    apply eNl
    refine ⟨a + f x, ?_, ?_⟩
    · constructor <;> linarith [hx.2.1, hx.2.2]
    · exact (AddCircle.coe_add (4 * (16 : ℝ)) a (f x)).trans
        ((zW x hx.1).symm.trans hxb)
  have m9P : Disjoint P.acw (rG phi ⁻¹' {(b : C0)}) := by
    apply i0r.mono_left
    intro x hx
    apply interior_subset (hSN ?_)
    rcases hx with ⟨z, hz, rfl⟩
    exact ⟨z, ⟨hz.1, hz.2.1.le, hz.2.2.le⟩, rfl⟩
  have hGb := eff (b : C0) eNl
  have bjJ : frontier P.vY =
      (fun x => (Q0 (G (1, x))).2) ⁻¹' {(a : C0), (b : C0)} := by
    rw [bUH, cW]
    have hsplit (f : X0 → C0) : f ⁻¹' {(a : C0), (b : C0)} =
        (f ⁻¹' {(a : C0)}) ∪ (f ⁻¹' {(b : C0)}) := by ext x; simp
    rw [hsplit, hsplit, hGa, hGb]
    ext x
    have hdis : x ∈ P.acw → x ∉ rG phi ⁻¹' {(b : C0)} :=
      fun hx => Set.disjoint_left.mp m9P hx
    simp only [mem_union, mem_sdiff]
    tauto
  have bWL : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1)
      (rG phi ⁻¹' {(b : C0)})ᶜ := by
    intro z hz m9Q
    exact Set.disjoint_left.mp fyl (hPV hz) m9Q
  have ahi := P.f5G he.closed (by norm_num : (1 / 2 : ℝ) ≤ 1) hopen
  exact ⟨P, G, N, j8, hcompact, bUH, hN, heN, hSN, aoQ,
    a7m, hGa, hGb, ahi, bWL, gdf b dhZ dh1 rfl, i0r,
    bjJ, dh4⟩
end PoincareMT.aY
end
section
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
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem ab8D
    {ι κ : Type*} {e : ι → Qb X0 V3}
    {d : κ → Qb X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F0 : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} {a b : ℝ}
    {j : (Fin 2 → ℝ) → X0}
    (P : uY e
      (R ∩ wM phi ⁻¹' AddCircle.nV p a b) j)
    (hN : Qd (R ∩ wM phi ⁻¹' AddCircle.nV p a b))
    (he : j3 e (R ∩ wM phi ⁻¹' AddCircle.nV p a b))
    (hopen : IsOpen ((Subtype.val :
      ↥(R ∩ wM phi ⁻¹' AddCircle.nV p a b) → X0) ⁻¹' P.acw))
    {U : Set X0} (hU : IsOpen U) (hUR : U ⊆ interior R) (hSU : P.wR ⊆ U)
    {f : X0 → ℝ} (hf : Qg f U)
    (asx : ∀ i, k7 (f ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' U))
    (zW : ∀ x ∈ U, wM phi x = (a : C0) + (f x : C0))
    (hpos : ∀ x ∈ U,
      x ∈ interior (R ∩ wM phi ⁻¹' AddCircle.nV p a b) ↔ 0 < f x)
    (hzero : ∀ x ∈ U,
      x ∈ frontier (R ∩ wM phi ⁻¹' AddCircle.nV p a b) ↔ f x = 0)
    {rm rp : ℝ} (hm : 0 < rm) (hp : 0 < rp)
    (dJ8 : rp < b - a) (dJ9 : rm < p - (b - a))
    (hbound : ∀ x ∈ U, -rm ≤ f x ∧ f x ≤ rp) :
    ∃ (psi : C(H0, H0)) (A : Set X0) (G : C(unitInterval × X0, X0)),
      Qd A ∧ j3 e A ∧ P.wR ⊆ interior A ∧ A ⊆ U ∧
      (∀ x, G (0, x) = q5 phi x) ∧
      (∀ x, G (1, x) = q5 psi x) ∧
      (∀ (t : unitInterval) (x : X0), x ∉ interior A →
        G (t, x) = q5 phi x) ∧
      (∀ (t : unitInterval) (x : X0),
        (Q0 (G (t, x))).2 = rG phi x) ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      rG psi = rG phi ∧
      (R ∩ wM psi ⁻¹' {(a : C0)}) =
        ((R ∩ wM phi ⁻¹' {(a : C0)}) \ P.acw) ∪ P.agy ∧
      (R ∩ wM psi ⁻¹' {(b : C0)}) =
        (R ∩ wM phi ⁻¹' {(b : C0)}) ∧
      (R ∩ wM psi ⁻¹' AddCircle.nV p a b) =
        P.vY := by
  classical
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let : LocallyCompactSpace X0 := he.locallyCompactSpace
  let N := R ∩ wM phi ⁻¹' AddCircle.nV p a b
  obtain ⟨A0, hA0, ejz, aSt, kF⟩ :=
    OpenPartialHomeomorph.dfX e he.compatible he.cover
      (P.brI (by norm_num : (1 / 2 : ℝ) ≤ 1)) hU hSU
  have ejA : j3 e A0 := ⟨he.cover, he.compatible, hA0.isClosed, kF⟩
  let r := max rm rp
  have hr : 0 < r := lt_of_lt_of_le hm (le_max_left _ _)
  have aDS (x : X0) (hx : x ∈ U) : |f x| ≤ r :=
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans (hbound x hx).1,
      (hbound x hx).2.trans (le_max_right _ _)⟩
  obtain ⟨cxm, cWV, ho0, ejB, ejC, cWW⟩ :=
    acr.gXW he hN ejA hA0
      hU aSt hf asx (fun x hx => hpos x (aSt hx))
      (fun x hx => hzero x (aSt hx)) hr (fun x hx => aDS x (aSt hx))
  obtain ⟨g0, A, hA, heA, hSA, bna, dJL, hg0, ejD, _, _, ejE, ejF⟩ :=
    acr.gXX P hN he hopen isOpen_interior
      ejz cWV ho0 (fun x => (cWW x).2.1) (fun x => (cWW x).1) hr ejC
  let clip : ℝ → ℝ := fun u => min rp (max (-rm) u)
  have cdp (u : ℝ) (hu : -rm ≤ u ∧ u ≤ rp) : clip u = u := by
    simp only [clip, max_eq_right hu.1, min_eq_right hu.2]
  have cWX (u : ℝ) : -rm ≤ clip u ∧ clip u ≤ rp :=
    ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
  have dhX (u : ℝ) : 0 < clip u ↔ 0 < u := by
    simp only [clip, lt_min_iff, lt_max_iff, hp, true_and,
      not_lt.mpr (neg_nonpos.mpr hm.le), false_or]
  have cdq (u : ℝ) : clip u < 0 ↔ u < 0 := by
    simp only [clip, min_lt_iff, max_lt_iff, not_lt.mpr hp.le, false_or,
      neg_lt_zero.mpr hm, true_and]
  have dhY (u : ℝ) : clip u = 0 ↔ u = 0 := by
    constructor
    · intro h
      have hnp : ¬ 0 < u := fun hu => ((dhX u).mpr hu).ne' h
      have hnn : ¬ u < 0 := fun hu => ((cdq u).mpr hu).ne h
      linarith
    · rintro rfl
      exact cdp 0 ⟨by linarith, hp.le⟩
  let old := clip ∘ cxm
  let g := clip ∘ g0
  have hoc : Qj old := continuous_const.min (continuous_const.max cWV)
  have hgc : Qj g := continuous_const.min (continuous_const.max dJL)
  have aKo {v : X0 → ℝ}
      (hv : ∀ i, k7 (v ∘ (e i).symm) (e i).target) (i : ι) :
      k7 ((clip ∘ v) ∘ (e i).symm) (e i).target :=
    (adV (ContinuousAffineMap.const ℝ V3 rp) (e i).open_target).min
      ((adV (ContinuousAffineMap.const ℝ V3 (-rm))
        (e i).open_target).max (hv i))
  have ho := aKo ho0
  have hg := aKo hg0
  have hof : EqOn old f A0 := by
    intro x hx
    change clip (cxm x) = f x
    rw [ejB hx]
    exact cdp _ (hbound x (aSt hx))
  have aUM (x : X0) : -rm ≤ g x ∧ g x ≤ rp := cWX (g0 x)
  have hgo : EqOn g old (interior A)ᶜ := fun _ hx => congrArg clip (ejD hx)
  have cE3 (x : X0) : x ∉ P.vY ↔ g x < 0 :=
    (ejE x).trans (cdq (g0 x)).symm
  have aLD : g ⁻¹' {0} = (frontier N \ P.acw) ∪ P.agy := by
    ext x
    exact (dhY (g0 x)).trans (Set.ext_iff.mp ejF x)
  let w : C(X0, ℝ) := ⟨fun x => g x - old x, hgc.sub hoc⟩
  have hw (i : ι) : k7 (w ∘ (e i).symm) (e i).target :=
    ((hg i).add (ho i).neg).congr (fun _ _ => (sub_eq_add_neg _ _).symm)
  have hAU : A ⊆ U := bna.trans (interior_subset.trans aSt)
  have ara (x : X0) (hx : x ∉ interior A) : w x = 0 := sub_eq_zero.mpr (hgo hx)
  obtain ⟨psi, G, hstart, j6, nT, hnormal, _, hPL, hF, hF0, fO, kJ⟩ :=
    jw.rtk hd F0 w hw ara
  have bvl (x : X0) (hx : x ∉ interior A) :
      wM psi x = wM phi x := by
    rw [kJ, ara x hx, AddCircle.coe_zero, add_zero]
  have cEW (x : X0) (hx : x ∈ interior A) :
      wM psi x = (a : C0) + (g x : C0) := by
    have bjT : x ∈ A0 := interior_subset (bna (interior_subset hx))
    rw [kJ, zW x (aSt bjT)]
    change (a : C0) + (f x : C0) + ((g x - old x : ℝ) : C0) = _
    rw [← hof bjT, AddCircle.coe_sub]
    abel
  have hUC : P.acw ⊆ P.wR := image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)
  have hEC : P.agy ⊆ P.wR := P.b7A.symm.subset.trans sdiff_subset
  have hsum : rm + rp < p := by linarith
  have cMX (u : ℝ) (hu : -rm ≤ u ∧ u ≤ rp) : (a : C0) + (u : C0) ≠ (b : C0) := by
    intro h
    have huI : a + u ∈ Ico (a - rm) (a - rm + p) := by
      constructor <;> linarith [hu.1, hu.2]
    have hbI : b ∈ Ico (a - rm) (a - rm + p) := by constructor <;> linarith
    rw [← AddCircle.coe_add] at h
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico huI hbI).mp h
    linarith [hu.2]
  refine ⟨psi, A, G, hA, heA, hSA, hAU, hstart, j6, nT, hnormal,
    hPL, hF, hF0, fO, ?_, ?_, ?_⟩
  · ext x
    by_cases hx : x ∈ interior A
    · have hxU := hAU (interior_subset hx)
      have hxR := interior_subset (hUR hxU)
      have aCe : x ∈ frontier N ↔ x ∈ R ∩ wM phi ⁻¹' {(a : C0)} := by
        change _ ↔ x ∈ R ∧ wM phi x = (a : C0)
        rw [and_iff_right hxR, zW x hxU,
          (AddCircle.gc6 p) hm hp hsum (hbound x hxU)]
        exact hzero x hxU
      change (x ∈ R ∧ wM psi x = (a : C0)) ↔ _
      rw [and_iff_right hxR, cEW x hx, (AddCircle.gc6 p) hm hp hsum (aUM x)]
      exact (Set.ext_iff.mp aLD x).trans (or_congr (and_congr aCe Iff.rfl) Iff.rfl)
    · have bcT : x ∉ P.acw := fun h => hx (hSA (hUC h))
      have arW : x ∉ P.agy := fun h => hx (hSA (hEC h))
      change (x ∈ R ∧ wM psi x = (a : C0)) ↔
        ((x ∈ R ∧ wM phi x = (a : C0)) ∧ x ∉ P.acw) ∨ x ∈ P.agy
      rw [bvl x hx]
      simp only [bcT, arW, not_false_eq_true, and_true, or_false]
  · ext x
    change (x ∈ R ∧ wM psi x = (b : C0)) ↔
      (x ∈ R ∧ wM phi x = (b : C0))
    by_cases hx : x ∈ interior A
    · have bjT : x ∈ A0 := interior_subset (bna (interior_subset hx))
      rw [cEW x hx, zW x (aSt bjT)]
      simp only [cMX _ (aUM x), cMX _ (hbound x (aSt bjT)), and_false]
    · rw [bvl x hx]
  · ext x
    by_cases hx : x ∈ interior A
    · have hxR := interior_subset (hUR (hAU (interior_subset hx)))
      change (x ∈ R ∧ wM psi x ∈ AddCircle.nV p a b) ↔ _
      rw [and_iff_right hxR, cEW x hx,
        (AddCircle.m86 p) hm (aUM x) dJ8 dJ9]
      exact ⟨fun h => by by_contra hn; exact (not_lt_of_ge h) ((cE3 x).mp hn),
        fun h => le_of_not_gt (fun hn => (cE3 x).mpr hn h)⟩
    · have bcT : x ∉ P.acw := fun h => hx (hSA (hUC h))
      change (x ∈ R ∧ wM psi x ∈ AddCircle.nV p a b) ↔
        (x ∈ R ∧ wM phi x ∈ AddCircle.nV p a b) ∧ x ∉ P.acw
      rw [and_iff_left bcT, bvl x hx]
end PoincareMT.aY
end
