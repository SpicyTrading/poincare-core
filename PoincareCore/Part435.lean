/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Normed.Module.Connected
import PoincareCore.Part433
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => AddCircle
local notation:max "Qd" => EuclideanSpace
local notation:max "Qe" => IsCompact
local notation:max "Qf" => IsCoveringMap
local notation:max "Qg" => NormedAddCommGroup
local notation:max "Qh" => MeasurableSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem aaz.noH :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon) {a b : ℤ},
      C.shape = ae6.finite a b → epsilon ≤ oB →
      let L := epsilon⁻¹
      let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
      let N := C.b9 a
      let B := C.b9 b
      ∀ (h : aZ → ℝ), Continuous h →
        (∀ q, -(9 * L / 10) < h q ∧ h q < -(4 * L / 5)) →
        let kxy : Set M := Set.range (fun q => N.cO (q, h q))
        let i6N : Set M := Set.range (fun q => B.cO (q, 3 * L / 4))
        let bzy : Set M := N.cO ''
          {z : e8 | -L < z.2 ∧ z.2 < h z.1}
        let a27 : Set M := connectedComponentIn (U \ i6N)
          (B.cO ((B.dD B.center).1, 7 * L / 8))
        let K : Set M := U \ (bzy ∪ a27)
        IsOpen U ∧ IsOpen bzy ∧ IsOpen a27 ∧
        U ∩ closure bzy = bzy ∪ kxy ∧
        U ∩ closure a27 = a27 ∪ i6N ∧
        Disjoint (U ∩ closure bzy) (U ∩ closure a27) ∧
        IsCompact K ∧ K ⊆ U ∧
        closure (interior K) = K ∧
        interior K = K \ (kxy ∪ i6N) ∧
        frontier K = kxy ∪ i6N ∧ Disjoint kxy i6N ∧
        K ∩ N.region (-L) (-L / 2) = N.cO ''
          {z : e8 | -L < z.2 ∧ h z.1 ≤ z.2 ∧ z.2 < -L / 2} ∧
        interior K ∩ N.region (-L) (-L / 2) = N.cO ''
          {z : e8 | -L < z.2 ∧ h z.1 < z.2 ∧ z.2 < -L / 2} ∧
        K ∩ B.region (5 * L / 8) L = B.cO ''
          (Set.univ ×ˢ Set.Ioc (5 * L / 8) (3 * L / 4)) ∧
        interior K ∩ B.region (5 * L / 8) L =
          B.region (5 * L / 8) (3 * L / 4) := by
  obtain ⟨dB1, a8C, dAW, ix8⟩ :=
    aaz.kxv.{u}
  obtain ⟨d8t, hKpos, _, lP⟩ :=
    aaz.kwo.{u}
  refine ⟨min dB1 d8t, lt_min a8C hKpos,
    (min_le_left _ _).trans dAW, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C a b hshape oQ
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let L := epsilon⁻¹
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  let N := C.b9 a
  let B := C.b9 b
  change ∀ (h : aZ → ℝ), Continuous h →
    (∀ q, -(9 * L / 10) < h q ∧ h q < -(4 * L / 5)) → _
  intro h hh hbound
  let T := 3 * L / 4
  let tau := 3 * L / 5
  let nu := 5 * L / 8
  let Sm : Set M := range (fun q => N.cO (q, h q))
  let Sp : Set M := range (fun q : aZ => B.cO (q, T))
  let Dm : Set e8 := {z | -L < z.2 ∧ z.2 < h z.1}
  let G : Set M := N.cO '' Dm
  let P : Set M := connectedComponentIn (U \ Sp)
    (B.cO ((B.dD B.center).1, 7 * L / 8))
  let K : Set M := U \ (G ∪ P)
  change IsOpen U ∧ IsOpen G ∧ IsOpen P ∧ _
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ i ∈ Icc a b := by
    rw [hshape]
    rfl
  have hab : a ≤ b := by
    obtain ⟨i, hi⟩ := C.aBj
    exact ((aaD i).mp hi).1.trans ((aaD i).mp hi).2
  have ha : a ∈ C.shape.active := (aaD a).mpr ⟨le_rfl, hab⟩
  have hb : b ∈ C.shape.active := (aaD b).mpr ⟨hab, le_rfl⟩
  have hNe : N.epsilon = epsilon := C.aaX a ha
  have hBe : B.epsilon = epsilon := C.aaX b hb
  have aqp : 0 < epsilon := hNe ▸ N.epsilon_pos
  have hL : 0 < L := inv_pos.mpr aqp
  have hNU (i : ℤ) (hi : i ∈ C.shape.active) : (C.b9 i).carrier ⊆ U :=
    fun _ hx => mem_iUnion₂.mpr ⟨i, hi, hx⟩
  have ie2 (x : M) (hx : x ∈ N.carrier) :
      (N.dD x).2 ∈ Ioo (-L) L := by
    simpa only [hNe] using (N.aa3 x hx).2
  have hdom (D : d9 g) (he : D.epsilon = epsilon)
      {z : e8} (hz : z.2 ∈ Ioo (-L) L) :
      z ∈ D.acG := by
    rw [d9.acG, he]
    exact ⟨mem_univ _, hz⟩
  have w8 (D : d9 g) (he : D.epsilon = epsilon)
      (q : aZ) {t : ℝ} (ht : t ∈ Ioo (-L) L) :
      ContinuousAt (fun s : ℝ => D.cO (q, s)) t := by
    have hc : ContinuousAt D.cO (q, t) :=
      D.acz.continuousOn.continuousAt
        (D.aJf.mem_nhds (hdom D he (z := (q, t)) ht))
    exact hc.comp (continuous_const.prodMk continuous_id).continuousAt
  have cXs (q : aZ) : h q ∈ Ioo (-L) L := by
    constructor <;> linarith only [hL, (hbound q).1, (hbound q).2]
  have kB : tau ∈ Ioo (L / 2) L := by
    dsimp only [tau]
    constructor <;> linarith only [hL]
  have hnu : nu ∈ Ioo (L / 2) L := by
    dsimp only [nu]
    constructor <;> linarith only [hL]
  have hT : T ∈ Ioo (L / 2) L := by
    dsimp only [T]
    constructor <;> linarith only [hL]
  have hret {t : ℝ} (ht : t ∈ Ioo (L / 2) L) : t ∈ Ioo (-L) L :=
    ⟨by linarith only [hL, ht.1], ht.2⟩
  obtain ⟨F, hF⟩ := ix8 C hshape (oQ.trans (min_le_left _ _))
  obtain ⟨hUopen, _, _, ahw, horder⟩ :=
    C.i6M hshape F hF
  let q : ℤ → aZ := fun i =>
    ((C.b9 i).dD (C.b9 i).center).1
  let S : ℤ → ℝ → Set M := fun i t =>
    range (fun v : aZ => (C.b9 i).cO (v, t))
  let Am : ℤ → ℝ → Set M := fun i t =>
    connectedComponentIn (U \ S i t) ((C.b9 i).cO (q i, (t - L) / 2))
  let Bp : ℤ → ℝ → Set M := fun i t =>
    connectedComponentIn (U \ S i t) ((C.b9 i).cO (q i, (t + L) / 2))
  have f1m : P = Bp b T := by
    change connectedComponentIn (U \ Sp)
        (B.cO ((B.dD B.center).1, 7 * L / 8)) =
      connectedComponentIn (U \ Sp)
        (B.cO ((B.dD B.center).1, (T + L) / 2))
    rw [show (T + L) / 2 = 7 * L / 8 by dsimp only [T]; ring]
  obtain ⟨adhB, _, nq5, _, adhC, _, _, _, _, e1n, _, _, _, htail, _⟩ :=
    ahw b hb T (hret hT)
  have b0D : IsOpen P := f1m.symm ▸ adhC
  have baD (x : M) : x ∈ P ↔ x ∈ U ∧ T < F b x := by
    have hpos : Bp b T = U ∩ (F b) ⁻¹' Ioi T := nq5
    rw [f1m, hpos]
    rfl
  have nq6 (x : M) : x ∈ U ∩ closure P ↔ x ∈ U ∧ T ≤ F b x := by
    rw [f1m, e1n]
    rfl
  have ggD (x : M) : x ∈ Sp ↔ x ∈ U ∧ F b x = T := by
    change x ∈ S b T ↔ _
    have oW : U ∩ (F b) ⁻¹' {T} = S b T := adhB
    rw [← oW]
    rfl
  have eFg : Sp ⊆ closure P := by
    intro x hx
    have hs := (ggD x).mp hx
    exact ((nq6 x).mpr ⟨hs.1, hs.2.ge⟩).2
  have rSY : U ∩ closure P = P ∪ Sp := by
    ext x
    rw [nq6, mem_union, baD, ggD]
    constructor
    · rintro ⟨hx, hs⟩
      rcases lt_or_eq_of_le hs with hs | hs
      · exact Or.inl ⟨hx, hs⟩
      · exact Or.inr ⟨hx, hs.symm⟩
    · rintro (⟨hx, hs⟩ | ⟨hx, hs⟩)
      · exact ⟨hx, hs.le⟩
      · exact ⟨hx, hs.ge⟩
  have hDm : Dm ⊆ N.acG := by
    intro z hz
    exact hdom N hNe ⟨hz.1, hz.2.trans (cXs z.1).2⟩
  have faY : IsOpen G :=
    N.aMz.isOpen_image_of_subset_source
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd (hh.comp continuous_fst))) hDm
  have a7G (x : M) :
      x ∈ G ↔ x ∈ N.carrier ∧ (N.dD x).2 <
        h (N.dD x).1 := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨N.acj (hDm hz), ?_⟩
      rw [N.aib (hDm hz)]
      exact hz.2
    · rintro ⟨hx, hs⟩
      exact ⟨N.dD x, ⟨(ie2 x hx).1, hs⟩,
        N.aif hx⟩
  have bRJ (x : M) :
      x ∈ Sm ↔ x ∈ N.carrier ∧
        (N.dD x).2 = h (N.dD x).1 := by
    constructor
    · rintro ⟨v, rfl⟩
      have hd := hdom N hNe (z := (v, h v)) (cXs v)
      refine ⟨N.acj hd, ?_⟩
      rw [N.aib hd]
    · rintro ⟨hx, hs⟩
      refine ⟨(N.dD x).1, ?_⟩
      change N.cO
        ((N.dD x).1, h (N.dD x).1) = x
      rw [← hs]
      exact N.aif hx
  have hGU : G ⊆ U := fun x hx => hNU a ha ((a7G x).mp hx).1
  have kxz : Sm ⊆ U := fun x hx => hNU a ha ((bRJ x).mp hx).1
  have ggh : Sm ⊆ closure G := by
    rintro x ⟨v, rfl⟩
    let l := (h v - L) / 2
    have hl : -L < l := by dsimp only [l]; linarith only [(cXs v).1]
    have hlh : l < h v := by dsimp only [l]; linarith only [(cXs v).1]
    have hc : ContinuousWithinAt (fun t : ℝ => N.cO (v, t))
        (Ioo l (h v)) (h v) := (w8 N hNe v (cXs v)).continuousWithinAt
    apply hc.mem_closure
    · rw [closure_Ioo (ne_of_lt hlh)]
      exact ⟨hlh.le, le_rfl⟩
    · intro t ht
      exact ⟨(v, t), ⟨hl.trans ht.1, ht.2⟩, rfl⟩
  let H0 : M → ℝ := fun x => if x ∈ N.carrier then
    (N.dD x).2 else L
  have hH0 : ContinuousOn H0 U := (C.eFl hshape).1
  have i6O (x : M) (hx : x ∈ U ∩ closure G) : x ∈ N.carrier := by
    by_contra hxN
    let O : Set M := U ∩ H0 ⁻¹' Ioi (-(4 * L / 5))
    have hO : IsOpen O := hH0.isOpen_inter_preimage hUopen isOpen_Ioi
    have xQ : x ∈ O := by
      refine ⟨hx.1, ?_⟩
      change -(4 * L / 5) < H0 x
      rw [show H0 x = L from if_neg hxN]
      linarith only [hL]
    obtain ⟨y, hyO, hyG⟩ := mem_closure_iff.mp hx.2 O hO xQ
    obtain ⟨hyN, hylt⟩ := (a7G y).mp hyG
    have hyH : -(4 * L / 5) < H0 y := hyO.2
    rw [show H0 y = (N.dD y).2 from if_pos hyN] at hyH
    linarith only [hyH, hylt, (hbound (N.dD y).1).2]
  let Dp : Set e8 := {z | h z.1 < z.2 ∧ z.2 < L}
  let Gp : Set M := N.cO '' Dp
  have hDp : Dp ⊆ N.acG := by
    intro z hz
    exact hdom N hNe ⟨(cXs z.1).1.trans hz.1, hz.2⟩
  have adhD : IsOpen Gp :=
    N.aMz.isOpen_image_of_subset_source
      ((isOpen_lt (hh.comp continuous_fst) continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)) hDp
  have rSZ (x : M) :
      x ∈ Gp ↔ x ∈ N.carrier ∧ h (N.dD x).1 <
        (N.dD x).2 := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨N.acj (hDp hz), ?_⟩
      rw [N.aib (hDp hz)]
      exact hz.1
    · rintro ⟨hx, hs⟩
      exact ⟨N.dD x, ⟨hs, (ie2 x hx).2⟩,
        N.aif hx⟩
  have nq7 (x : M) (hx : x ∈ U ∩ closure G) :
      (N.dD x).2 ≤ h (N.dD x).1 := by
    by_contra hn
    have hxGp := (rSZ x).mpr ⟨i6O x hx, lt_of_not_ge hn⟩
    obtain ⟨y, hyGp, hyG⟩ := mem_closure_iff.mp hx.2 Gp adhD hxGp
    exact (not_lt_of_ge ((a7G y).mp hyG).2.le) ((rSZ y).mp hyGp).2
  have kdu : U ∩ closure G = G ∪ Sm := by
    apply Subset.antisymm
    · intro x hx
      rcases lt_or_eq_of_le (nq7 x hx) with hs | hs
      · exact Or.inl ((a7G x).mpr ⟨i6O x hx, hs⟩)
      · exact Or.inr ((bRJ x).mpr ⟨i6O x hx, hs⟩)
    · rintro x (hx | hx)
      · exact ⟨hGU hx, subset_closure hx⟩
      · exact ⟨kxz hx, ggh hx⟩
  have bW3 : Am a tau = U ∩ (F a) ⁻¹' Iio tau :=
    (ahw a ha tau (hret kB)).2.1
  have fZi : Bp a tau = U ∩ (F a) ⁻¹' Ioi tau :=
    (ahw a ha tau (hret kB)).2.2.1
  have gbq : Am b nu = U ∩ (F b) ⁻¹' Iio nu :=
    (ahw b hb nu (hret hnu)).2.1
  have nq8 (x : M) (hx : x ∈ N.carrier)
      (hs : (N.dD x).2 < -L / 2) : x ∉ closure P := by
    intro hc
    have hxU := hNU a ha hx
    rcases hab.eq_or_lt with heq | hlt
    · have hFb : F b x = (N.dD x).2 := by
        rw [← heq]
        exact (hF a ha).2.1 x hx
      have hle := ((nq6 x).mp ⟨hxU, hc⟩).2
      rw [hFb] at hle
      dsimp only [T] at hle
      linarith only [hL, hs, hle]
    · have ho := (horder a ha b hb hlt tau kB T hT).2
      have bty : x ∈ U ∩ closure (Bp b T) := by
        rw [← f1m]
        exact ⟨hxU, hc⟩
      have hxA : x ∈ Bp a tau := ho bty
      rw [fZi] at hxA
      have ht : tau < F a x := hxA.2
      rw [(hF a ha).2.1 x hx] at ht
      dsimp only [tau] at ht
      linarith only [hL, hs, ht]
  have rS0 (x : M) (hx : x ∈ B.region nu L) : x ∉ closure G := by
    intro hc
    have hxU := hNU b hb hx.1
    have hxN := i6O x ⟨hxU, hc⟩
    have hs := (nq7 x ⟨hxU, hc⟩).trans_lt (hbound (N.dD x).1).2
    rcases hab.eq_or_lt with heq | hlt
    · have hNB : N = B := congrArg C.b9 heq
      rw [hNB] at hs
      have hn := hx.2.1
      dsimp only [nu] at hn
      linarith only [hL, hs, hn]
    · have hxAm : x ∈ Am a tau := by
        rw [bW3]
        refine ⟨hxU, ?_⟩
        change F a x < tau
        rw [(hF a ha).2.1 x hxN]
        dsimp only [tau]
        linarith only [hL, hs]
      have ho := (horder a ha b hb hlt tau kB nu hnu).1
      have rS1 : x ∈ Am b nu := ho ⟨hxU, subset_closure hxAm⟩
      rw [gbq] at rS1
      have hn : F b x < nu := rS1.2
      rw [(hF b hb).2.1 x hx.1] at hn
      exact (not_lt_of_ge hn.le) hx.2.1
  have coP : Disjoint (U ∩ closure G) (U ∩ closure P) := by
    apply disjoint_left.mpr
    intro x hxG hxP
    have hs := (nq7 x hxG).trans_lt (hbound (N.dD x).1).2
    exact nq8 x (i6O x hxG) (by linarith only [hL, hs]) hxP.2
  have gf6 : Sm ⊆ K := by
    intro x hx
    refine ⟨kxz hx, ?_⟩
    rintro (hxG | hxP)
    · have hg := ((a7G x).mp hxG).2
      rw [((bRJ x).mp hx).2] at hg
      exact (lt_irrefl _ hg)
    · exact disjoint_left.mp coP ⟨kxz hx, ggh hx⟩
        ⟨((baD x).mp hxP).1, subset_closure hxP⟩
  have dKN : Sp ⊆ K := by
    intro x hx
    have hxU := ((ggD x).mp hx).1
    refine ⟨hxU, ?_⟩
    rintro (hxG | hxP)
    · exact disjoint_left.mp coP ⟨hGU hxG, subset_closure hxG⟩
        ⟨hxU, eFg hx⟩
    · have hp := ((baD x).mp hxP).2
      rw [((ggD x).mp hx).2] at hp
      exact (lt_irrefl _ hp)
  have dZS : Disjoint Sm Sp := by
    apply disjoint_left.mpr
    intro x hm hp
    exact disjoint_left.mp coP ⟨kxz hm, ggh hm⟩
      ⟨((ggD x).mp hp).1, eFg hp⟩
  obtain ⟨lo, _, c6n, rS2, hcover⟩ :=
    lP C (oQ.trans (min_le_right _ _)) a b hshape
  let K0 : Set M := ⋃ i ∈ C.shape.active,
    (C.b9 i).cO '' (univ ×ˢ Icc (lo i) T)
  change IsCompact K0 at rS2
  change U = (K0 ∪ N.region (-L) (lo a)) ∪ B.region T L at hcover
  rw [c6n] at hcover
  let J : Set M := N.cO '' (univ ×ˢ Icc (-(9 * L / 10)) (-L / 2))
  have dsD : IsCompact J := by
    apply N.aOz
    · rw [hNe]
      change -L < -(9 * L / 10)
      linarith only [hL]
    · rw [hNe]
      change -L / 2 < L
      linarith only [hL]
  have hJU : J ⊆ U := by
    rintro x ⟨z, hz, rfl⟩
    apply hNU a ha
    apply N.acj
    apply hdom N hNe
    constructor <;> linarith only [hL, hz.2.1, hz.2.2]
  have cHg : K0 ⊆ U := by
    intro x hx
    rw [hcover]
    exact Or.inl (Or.inl hx)
  have bKL : K ⊆ K0 ∪ J := by
    intro x hx
    have bci : x ∈ (K0 ∪ N.region (-L) (-L / 2)) ∪ B.region T L := by
      rw [← hcover]
      exact hx.1
    rcases bci with (hx0 | hxm) | hxp
    · exact Or.inl hx0
    · apply Or.inr
      have hs : h (N.dD x).1 ≤ (N.dD x).2 := by
        apply le_of_not_gt
        intro ht
        exact hx.2 (Or.inl ((a7G x).mpr ⟨hxm.1, ht⟩))
      refine ⟨N.dD x, ⟨mem_univ _, ?_, hxm.2.2.le⟩,
        N.aif hxm.1⟩
      exact (hbound (N.dD x).1).1.le.trans hs
    · have hxP : x ∈ P := by
        rw [f1m]
        exact htail hxp
      exact (hx.2 (Or.inr hxP)).elim
  have adhH : K = (K0 ∪ J) ∩ (G ∪ P)ᶜ := by
    apply Subset.antisymm
    · intro x hx
      exact ⟨bKL hx, hx.2⟩
    · rintro x ⟨hx0 | hxJ, atQ⟩
      · exact ⟨cHg hx0, atQ⟩
      · exact ⟨hJU hxJ, atQ⟩
  have hKcompact : IsCompact K := by
    rw [adhH]
    exact (rS2.union dsD).inter_right (faY.union b0D).isClosed_compl
  have aB9 : IsClosed K := hKcompact.isClosed
  have hKU : K ⊆ U := fun _ hx => hx.1
  have hID : Disjoint (interior K) (closure (G ∪ P)) := by
    apply Disjoint.closure_right _ isOpen_interior
    apply disjoint_left.mpr
    intro x hx hxd
    exact (interior_subset hx).2 hxd
  have adhI : Sm ⊆ closure (G ∪ P) :=
    fun _ hx => closure_mono (fun _ hy => Or.inl hy) (ggh hx)
  have adhJ : Sp ⊆ closure (G ∪ P) :=
    fun _ hx => closure_mono (fun _ hy => Or.inr hy) (eFg hx)
  have e0T : interior K = K \ (Sm ∪ Sp) := by
    apply Subset.antisymm
    · intro x hx
      refine ⟨interior_subset hx, ?_⟩
      rintro (hm | hp)
      · exact disjoint_left.mp hID hx (adhI hm)
      · exact disjoint_left.mp hID hx (adhJ hp)
    · rintro x ⟨hxK, hxS⟩
      have hxG : x ∉ closure G := by
        intro hc
        have hm : x ∈ G ∪ Sm := kdu ▸ ⟨hxK.1, hc⟩
        rcases hm with hg | hs
        · exact hxK.2 (Or.inl hg)
        · exact hxS (Or.inl hs)
      have hxP : x ∉ closure P := by
        intro hc
        have hm : x ∈ P ∪ Sp := rSY ▸ ⟨hxK.1, hc⟩
        rcases hm with hp | hs
        · exact hxK.2 (Or.inr hp)
        · exact hxS (Or.inr hs)
      let O := (U ∩ (closure G)ᶜ) ∩ (closure P)ᶜ
      have bvf : IsOpen O :=
        (hUopen.inter isClosed_closure.isOpen_compl).inter isClosed_closure.isOpen_compl
      have hOK : O ⊆ K := by
        rintro y ⟨⟨hyU, hyG⟩, hyP⟩
        refine ⟨hyU, ?_⟩
        rintro (hg | hp)
        · exact hyG (subset_closure hg)
        · exact hyP (subset_closure hp)
      exact interior_maximal hOK bvf ⟨⟨hxK.1, hxG⟩, hxP⟩
  have cW : frontier K = Sm ∪ Sp := by
    rw [aB9.frontier_eq, e0T]
    apply Subset.antisymm
    · rintro x ⟨hxK, hx⟩
      by_contra hn
      exact hx ⟨hxK, hn⟩
    · intro x hx
      refine ⟨hx.elim (fun hm => gf6 hm) (fun hp => dKN hp), ?_⟩
      exact fun hi => hi.2 hx
  have hKN (x : M) (hx : x ∈ N.region (-L) (-L / 2)) :
      x ∈ K ↔ h (N.dD x).1 ≤ (N.dD x).2 := by
    constructor
    · intro hxK
      apply le_of_not_gt
      intro hs
      exact hxK.2 (Or.inl ((a7G x).mpr ⟨hx.1, hs⟩))
    · intro hs
      refine ⟨hNU a ha hx.1, ?_⟩
      rintro (hg | hp)
      · exact not_lt_of_ge hs ((a7G x).mp hg).2
      · exact nq8 x hx.1 hx.2.2 (subset_closure hp)
  have hIN (x : M) (hx : x ∈ N.region (-L) (-L / 2)) :
      x ∈ interior K ↔ h (N.dD x).1 < (N.dD x).2 := by
    rw [e0T]
    constructor
    · rintro ⟨hxK, hxS⟩
      have hs := (hKN x hx).mp hxK
      by_contra hn
      have heq := le_antisymm (le_of_not_gt hn) hs
      exact hxS (Or.inl ((bRJ x).mpr ⟨hx.1, heq⟩))
    · intro hs
      refine ⟨(hKN x hx).mpr hs.le, ?_⟩
      rintro (hm | hp)
      · have heq := ((bRJ x).mp hm).2
        exact (ne_of_lt hs) heq.symm
      · exact nq8 x hx.1 hx.2.2 (eFg hp)
  have hKB (x : M) (hx : x ∈ B.region nu L) :
      x ∈ K ↔ (B.dD x).2 ≤ T := by
    constructor
    · intro hxK
      apply le_of_not_gt
      intro hs
      apply hxK.2
      apply Or.inr
      apply (baD x).mpr
      exact ⟨hNU b hb hx.1, by rwa [(hF b hb).2.1 x hx.1]⟩
    · intro hs
      refine ⟨hNU b hb hx.1, ?_⟩
      rintro (hg | hp)
      · exact rS0 x hx (subset_closure hg)
      · have ht := ((baD x).mp hp).2
        rw [(hF b hb).2.1 x hx.1] at ht
        exact not_lt_of_ge hs ht
  have hIB (x : M) (hx : x ∈ B.region nu L) :
      x ∈ interior K ↔ (B.dD x).2 < T := by
    rw [e0T]
    constructor
    · rintro ⟨hxK, hxS⟩
      have hs := (hKB x hx).mp hxK
      by_contra hn
      have heq := le_antisymm hs (le_of_not_gt hn)
      apply hxS
      apply Or.inr
      apply (ggD x).mpr
      exact ⟨hNU b hb hx.1, ((hF b hb).2.1 x hx.1).trans heq⟩
    · intro hs
      refine ⟨(hKB x hx).mpr hs.le, ?_⟩
      rintro (hm | hp)
      · exact rS0 x hx (ggh hm)
      · have ht := ((ggD x).mp hp).2
        rw [(hF b hb).2.1 x hx.1] at ht
        exact (ne_of_lt hs) ht
  have czr : K ∩ N.region (-L) (-L / 2) = N.cO ''
      {z : e8 | -L < z.2 ∧ h z.1 ≤ z.2 ∧ z.2 < -L / 2} := by
    apply Subset.antisymm
    · rintro x ⟨hxK, hxN⟩
      exact ⟨N.dD x, ⟨hxN.2.1, (hKN x hxN).mp hxK, hxN.2.2⟩,
        N.aif hxN.1⟩
    · rintro x ⟨z, hz, rfl⟩
      have hd := hdom N hNe (z := z)
        (show z.2 ∈ Ioo (-L) L from ⟨hz.1, by linarith only [hL, hz.2.2]⟩)
      have hxN : N.cO z ∈ N.region (-L) (-L / 2) := by
        refine ⟨N.acj hd, ?_⟩
        rw [N.aib hd]
        exact ⟨hz.1, hz.2.2⟩
      refine ⟨(hKN _ hxN).mpr ?_, hxN⟩
      rw [N.aib hd]
      exact hz.2.1
  have m4y : interior K ∩ N.region (-L) (-L / 2) = N.cO ''
      {z : e8 | -L < z.2 ∧ h z.1 < z.2 ∧ z.2 < -L / 2} := by
    apply Subset.antisymm
    · rintro x ⟨hxK, hxN⟩
      exact ⟨N.dD x, ⟨hxN.2.1, (hIN x hxN).mp hxK, hxN.2.2⟩,
        N.aif hxN.1⟩
    · rintro x ⟨z, hz, rfl⟩
      have hd := hdom N hNe (z := z)
        (show z.2 ∈ Ioo (-L) L from ⟨hz.1, by linarith only [hL, hz.2.2]⟩)
      have hxN : N.cO z ∈ N.region (-L) (-L / 2) := by
        refine ⟨N.acj hd, ?_⟩
        rw [N.aib hd]
        exact ⟨hz.1, hz.2.2⟩
      refine ⟨(hIN _ hxN).mpr ?_, hxN⟩
      rw [N.aib hd]
      exact hz.2.1
  have bGO : K ∩ B.region nu L =
      B.cO '' (univ ×ˢ Ioc nu T) := by
    apply Subset.antisymm
    · rintro x ⟨hxK, hxB⟩
      exact ⟨B.dD x, ⟨mem_univ _, hxB.2.1, (hKB x hxB).mp hxK⟩,
        B.aif hxB.1⟩
    · rintro x ⟨z, hz, rfl⟩
      have hd := hdom B hBe (z := z)
        (show z.2 ∈ Ioo (-L) L from
          ⟨(hret hnu).1.trans hz.2.1, hz.2.2.trans_lt hT.2⟩)
      have hxB : B.cO z ∈ B.region nu L := by
        refine ⟨B.acj hd, ?_⟩
        rw [B.aib hd]
        exact ⟨hz.2.1, hz.2.2.trans_lt hT.2⟩
      refine ⟨(hKB _ hxB).mpr ?_, hxB⟩
      rw [B.aib hd]
      exact hz.2.2
  have koo : interior K ∩ B.region nu L = B.region nu T := by
    apply Subset.antisymm
    · rintro x ⟨hxI, hxB⟩
      exact ⟨hxB.1, hxB.2.1, (hIB x hxB).mp hxI⟩
    · intro x hx
      have hxB : x ∈ B.region nu L := ⟨hx.1, hx.2.1, hx.2.2.trans hT.2⟩
      exact ⟨(hIB x hxB).mpr hx.2.2, hxB⟩
  have adhK : Sm ⊆ closure (interior K) := by
    rintro x ⟨v, rfl⟩
    let r := (h v - L / 2) / 2
    have hhr : h v < r := by
      dsimp only [r]
      linarith only [hL, (hbound v).2]
    have hr : r < -L / 2 := by
      dsimp only [r]
      linarith only [hL, (hbound v).2]
    have hc : ContinuousWithinAt (fun s : ℝ => N.cO (v, s))
        (Ioo (h v) r) (h v) := (w8 N hNe v (cXs v)).continuousWithinAt
    apply hc.mem_closure
    · rw [closure_Ioo (ne_of_lt hhr)]
      exact ⟨le_rfl, hhr.le⟩
    · intro s hs
      have hd := hdom N hNe (z := (v, s))
        (show s ∈ Ioo (-L) L from
          ⟨(cXs v).1.trans hs.1, by linarith only [hL, hs.2, hr]⟩)
      have hxN : N.cO (v, s) ∈ N.region (-L) (-L / 2) := by
        refine ⟨N.acj hd, ?_⟩
        rw [N.aib hd]
        exact ⟨(cXs v).1.trans hs.1, hs.2.trans hr⟩
      apply (hIN _ hxN).mpr
      rw [N.aib hd]
      exact hs.1
  have adhL : Sp ⊆ closure (interior K) := by
    rintro x ⟨v, rfl⟩
    let l := (nu + T) / 2
    have hnT : nu < T := by dsimp only [nu, T]; linarith only [hL]
    have hnl : nu < l := by dsimp only [l]; linarith only [hnT]
    have hlT : l < T := by dsimp only [l]; linarith only [hnT]
    have hc : ContinuousWithinAt (fun s : ℝ => B.cO (v, s))
        (Ioo l T) T := (w8 B hBe v (hret hT)).continuousWithinAt
    apply hc.mem_closure
    · rw [closure_Ioo (ne_of_lt hlT)]
      exact ⟨hlT.le, le_rfl⟩
    · intro s hs
      have hd := hdom B hBe (z := (v, s))
        (show s ∈ Ioo (-L) L from
          ⟨(hret hnu).1.trans (hnl.trans hs.1), hs.2.trans hT.2⟩)
      have hxB : B.cO (v, s) ∈ B.region nu L := by
        refine ⟨B.acj hd, ?_⟩
        rw [B.aib hd]
        exact ⟨hnl.trans hs.1, hs.2.trans hT.2⟩
      apply (hIB _ hxB).mpr
      rw [B.aib hd]
      exact hs.2
  have l7 : closure (interior K) = K := by
    apply Subset.antisymm aB9.closure_interior_subset
    intro x hx
    by_cases hs : x ∈ Sm ∪ Sp
    · exact hs.elim (fun hm => adhK hm) (fun hp => adhL hp)
    · apply subset_closure
      rw [e0T]
      exact ⟨hx, hs⟩
  exact ⟨hUopen, faY, b0D, kdu, rSY, coP,
    hKcompact, hKU, l7, e0T, cW, dZS,
    czr, m4y, bGO, koo⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT
open Classical in
theorem aaz.adhz
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (C : aaz g epsilon) {a0 b0 : ℤ}
    (hshape : C.shape = ae6.finite a0 b0) :
    let L := epsilon⁻¹
    let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
    ∀ (F : ℤ → M → ℝ),
      (∀ i ∈ C.shape.active,
        ContinuousOn (F i) U ∧
        (∀ x ∈ (C.b9 i).carrier,
          F i x = ((C.b9 i).dD x).2) ∧
        (∀ x ∈ U, x ∉ (C.b9 i).carrier →
          F i x = -L ∨ F i x = L)) →
      ∀ a b : ℝ, L / 2 < a → a < b → b < L →
        let q : ℤ → aZ := fun i =>
          ((C.b9 i).dD (C.b9 i).center).1
        let S : ℤ → ℝ → Set M := fun i t =>
          range (fun v : aZ => (C.b9 i).cO (v, t))
        let A : ℤ → ℝ → Set M := fun i t =>
          connectedComponentIn (U \ S i t)
            ((C.b9 i).cO (q i, (t - L) / 2))
        let B : ℤ → ℝ → Set M := fun i t =>
          connectedComponentIn (U \ S i t)
            ((C.b9 i).cO (q i, (t + L) / 2))
        ∃ W : ℤ → Set M,
          (∀ i, i ∉ C.shape.active → W i = ∅) ∧
          (∀ i ∈ C.shape.active,
            W i = ((C.b9 i).carrier ∩
              (if i - 1 ∈ C.shape.active then B (i - 1) a else univ)) ∩
              (if i + 1 ∈ C.shape.active then A i b else univ)) ∧
          (∀ i : ℤ, IsOpen (W i)) ∧
          (∀ i ∈ C.shape.active, (W i).Nonempty) ∧
          (⋃ i : ℤ, W i) = U ∧
          (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
            W i ∩ W (i + 1) = (C.b9 i).region a b) ∧
          (∀ i ∈ C.shape.active, ∀ j ∈ C.shape.active, i + 1 < j →
            Disjoint (W i) (W j)) ∧
          LocallyFinite (fun i : {i : ℤ // i ∈ C.shape.active} =>
            {x : U | x.1 ∈ W i.1}) := by
  classical
  let L := epsilon⁻¹
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  dsimp only
  intro F hF a b ha hab hb
  let q : ℤ → aZ := fun i =>
    ((C.b9 i).dD (C.b9 i).center).1
  let S : ℤ → ℝ → Set M := fun i t =>
    range (fun v : aZ => (C.b9 i).cO (v, t))
  let A : ℤ → ℝ → Set M := fun i t => connectedComponentIn (U \ S i t)
    ((C.b9 i).cO (q i, (t - L) / 2))
  let B : ℤ → ℝ → Set M := fun i t => connectedComponentIn (U \ S i t)
    ((C.b9 i).cO (q i, (t + L) / 2))
  obtain ⟨i₀, hi₀⟩ := C.aBj
  have aqp : 0 < epsilon := C.aaX i₀ hi₀ ▸ (C.b9 i₀).epsilon_pos
  have hL : 0 < L := inv_pos.mpr aqp
  have haL : a ∈ Ioo (L / 2) L := ⟨ha, hab.trans hb⟩
  have hbL : b ∈ Ioo (L / 2) L := ⟨ha.trans hab, hb⟩
  have hret {t : ℝ} (ht : t ∈ Ioo (L / 2) L) : t ∈ Ioo (-L) L :=
    ⟨by linarith [ht.1], ht.2⟩
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ i ∈ Icc a0 b0 := by
    rw [hshape]
    rfl
  have aAb {i j k : ℤ} (hi : i ∈ C.shape.active) (hj : j ∈ C.shape.active)
      (hik : i ≤ k) (hkj : k ≤ j) : k ∈ C.shape.active :=
    (aaD k).mpr ⟨((aaD i).mp hi).1.trans hik,
      hkj.trans ((aaD j).mp hj).2⟩
  have hNU (i : ℤ) (hi : i ∈ C.shape.active) : (C.b9 i).carrier ⊆ U :=
    fun _ hx => mem_iUnion₂.mpr ⟨i, hi, hx⟩
  obtain ⟨_, _, hnext, ahw, horder⟩ :=
    C.i6M hshape F hF
  have j8 (i : ℤ) (hi : i ∈ C.shape.active) (t : ℝ) (ht : t ∈ Ioo (-L) L) :
      A i t = U ∩ (F i) ⁻¹' Iio t ∧ B i t = U ∩ (F i) ⁻¹' Ioi t ∧
      IsOpen (A i t) ∧ IsOpen (B i t) ∧
      U ∩ closure (A i t) = U ∩ (F i) ⁻¹' Iic t ∧
      U ∩ closure (B i t) = U ∩ (F i) ⁻¹' Ici t := by
    obtain ⟨_, hAi, hBi, hAo, hBo, _, _, _, hAc, hBc, _⟩ := ahw i hi t ht
    exact ⟨hAi, hBi, hAo, hBo, hAc, hBc⟩
  change ∀ i ∈ C.shape.active, ∀ j ∈ C.shape.active, i < j →
    ∀ s ∈ Ioo (L / 2) L, ∀ t ∈ Ioo (L / 2) L,
      U ∩ closure (A i s) ⊆ A j t ∧ U ∩ closure (B j t) ⊆ B i s at horder
  have hdom (i : ℤ) (hi : i ∈ C.shape.active) {t : ℝ} (ht : t ∈ Ioo (-L) L) :
      t ∈ Ioo (-(C.b9 i).epsilon⁻¹) (C.b9 i).epsilon⁻¹ := by
    simpa only [C.aaX i hi] using ht
  have hpoint (i : ℤ) (hi : i ∈ C.shape.active) (v : aZ)
      {t : ℝ} (ht : t ∈ Ioo (-L) L) :
      F i ((C.b9 i).cO (v, t)) = t := by
    rw [(hF i hi).2.1 _ ((C.b9 i).acj ⟨mem_univ _, hdom i hi ht⟩),
      (C.b9 i).aon (v, t) (hdom i hi ht)]
  have hleft {i j : ℤ} (hi : i ∈ C.shape.active) (hj : j ∈ C.shape.active)
      (hij : i < j) {s t : ℝ} (hs : s ∈ Ioo (L / 2) L) (ht : t ∈ Ioo (L / 2) L)
      {x : M} (hxU : x ∈ U) (hx : F i x ≤ s) : F j x < t := by
    have hc : x ∈ U ∩ closure (A i s) :=
      (j8 i hi s (hret hs)).2.2.2.2.1.symm ▸ ⟨hxU, hx⟩
    exact (show x ∈ U ∩ (F j) ⁻¹' Iio t from
      (j8 j hj t (hret ht)).1 ▸ (horder i hi j hj hij s hs t ht).1 hc).2
  have hright {i j : ℤ} (hi : i ∈ C.shape.active) (hj : j ∈ C.shape.active)
      (hij : i < j) {s t : ℝ} (hs : s ∈ Ioo (L / 2) L) (ht : t ∈ Ioo (L / 2) L)
      {x : M} (hxU : x ∈ U) (hx : t ≤ F j x) : s < F i x := by
    have hc : x ∈ U ∩ closure (B j t) :=
      (j8 j hj t (hret ht)).2.2.2.2.2.symm ▸ ⟨hxU, hx⟩
    exact (show x ∈ U ∩ (F i) ⁻¹' Ioi s from
      (j8 i hi s (hret hs)).2.1 ▸ (horder i hi j hj hij s hs t ht).2 hc).2
  let W : ℤ → Set M := fun i => if i ∈ C.shape.active then
    ((C.b9 i).carrier ∩ (if i - 1 ∈ C.shape.active then B (i - 1) a else univ)) ∩
      (if i + 1 ∈ C.shape.active then A i b else univ) else ∅
  have bzG {i : ℤ} (hi : i ∈ C.shape.active) {x : M} :
      x ∈ W i ↔ x ∈ (C.b9 i).carrier ∧
        (i - 1 ∈ C.shape.active → a < F (i - 1) x) ∧
        (i + 1 ∈ C.shape.active → F i x < b) := by
    rw [show W i = _ from if_pos hi]
    constructor
    · intro hx
      refine ⟨hx.1.1, ?_, ?_⟩
      · intro hp
        have hxB : x ∈ B (i - 1) a := by simpa only [if_pos hp] using hx.1.2
        exact (show x ∈ U ∩ (F (i - 1)) ⁻¹' Ioi a from
          (j8 (i - 1) hp a (hret haL)).2.1 ▸ hxB).2
      · intro hn
        have hxA : x ∈ A i b := by simpa only [if_pos hn] using hx.2
        exact (show x ∈ U ∩ (F i) ⁻¹' Iio b from
          (j8 i hi b (hret hbL)).1 ▸ hxA).2
    · rintro ⟨hxc, hp, hn⟩
      refine ⟨⟨hxc, ?_⟩, ?_⟩
      · split_ifs with hi₁
        · rw [(j8 (i - 1) hi₁ a (hret haL)).2.1]
          exact ⟨hNU i hi hxc, hp hi₁⟩
        · exact mem_univ _
      · split_ifs with hi₁
        · rw [(j8 i hi b (hret hbL)).1]
          exact ⟨hNU i hi hxc, hn hi₁⟩
        · exact mem_univ _
  have fOe {i : ℤ} {x : M} (hx : x ∈ W i) : i ∈ C.shape.active := by
    by_contra hi
    simp only [W, if_neg hi, mem_empty_iff_false] at hx
  have hWsub {i : ℤ} {x : M} (hx : x ∈ W i) : x ∈ (C.b9 i).carrier :=
    ((bzG (fOe hx)).mp hx).1
  have amu (i : ℤ) : IsOpen (W i) := by
    by_cases hi : i ∈ C.shape.active
    · dsimp only [W]
      rw [if_pos hi]
      apply IsOpen.inter
      · apply (C.b9 i).rO.inter
        split_ifs with hp
        · exact (j8 (i - 1) hp a (hret haL)).2.2.2.1
        · exact isOpen_univ
      · split_ifs with hn
        · exact (j8 i hi b (hret hbL)).2.2.1
        · exact isOpen_univ
    · simpa only [W, if_neg hi] using isOpen_empty
  have ieJ (i : ℤ) (hi : i ∈ C.shape.active) : (W i).Nonempty := by
    let c := (a + b) / 2
    have hc : c ∈ Ioo (-L) L := by constructor <;> dsimp only [c] <;> linarith
    let x := (C.b9 i).cO (q i, c)
    have hxc : x ∈ (C.b9 i).carrier :=
      (C.b9 i).acj ⟨mem_univ _, hdom i hi hc⟩
    have hFx : F i x = c := hpoint i hi _ hc
    refine ⟨x, (bzG hi).mpr ⟨hxc, ?_, ?_⟩⟩
    · intro hp
      apply hright hp hi (by omega) haL haL (hNU i hi hxc)
      rw [hFx]
      dsimp only [c]
      linarith
    · intro _
      rw [hFx]
      dsimp only [c]
      linarith
  have d70 (i : ℤ) (hi : i ∈ C.shape.active) (hn : i + 1 ∈ C.shape.active) :
      W i ∩ W (i + 1) = (C.b9 i).region a b := by
    ext x
    constructor
    · rintro ⟨hxi, hxn⟩
      obtain ⟨hxc, _, bn4⟩ := (bzG hi).mp hxi
      have a1i := ((bzG hn).mp hxn).2.1 (by simpa only [add_sub_cancel_right] using hi)
      simp only [add_sub_cancel_right] at a1i
      refine ⟨hxc, ?_⟩
      rw [← (hF i hi).2.1 _ hxc]
      exact ⟨a1i, bn4 hn⟩
    · intro hx
      have hxF : a < F i x ∧ F i x < b := by
        rw [(hF i hi).2.1 _ hx.1]
        exact hx.2
      have aUm := (C.aBY i hi hn).1
        (show x ∈ (C.b9 i).region (L / 2) L from
          ⟨hx.1, ha.trans hx.2.1, hx.2.2.trans hb⟩)
      refine ⟨(bzG hi).mpr ⟨hx.1, ?_, fun _ => hxF.2⟩,
        (bzG hn).mpr ⟨aUm, ?_, ?_⟩⟩
      · intro hp
        exact hright hp hi (by omega) haL haL (hNU i hi hx.1) hxF.1.le
      · intro _
        simpa only [add_sub_cancel_right] using hxF.1
      · intro _
        rw [(hF (i + 1) hn).2.1 _ aUm]
        exact (C.aGi i hi hn ⟨hx.1, aUm⟩).2.2.2.trans hbL.1
  have fOf (i : ℤ) (hi : i ∈ C.shape.active) (j : ℤ) (hj : j ∈ C.shape.active)
      (hij : i + 1 < j) : Disjoint (W i) (W j) := by
    apply disjoint_left.mpr
    intro x hxi hxj
    have hn : i + 1 ∈ C.shape.active := aAb hi hj (by omega) (by omega)
    have hp : j - 1 ∈ C.shape.active := aAb hi hj (by omega) (by omega)
    obtain ⟨lnb, lnc, _⟩ := (bzG hj).mp hxj
    have ePs := hright hi hp (by omega) hbL haL (hNU j hj lnb) (lnc hp).le
    exact lt_asymm (((bzG hi).mp hxi).2.2 hn) ePs
  have hcover : (⋃ i : ℤ, W i) = U := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨i, fOe hxi, hWsub hxi⟩
    · intro x hx
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
      have hxU : x ∈ U := hNU k hk hxk
      by_cases yI : k + 1 ∈ C.shape.active ∧ b ≤ F k x
      · have hn := yI.1
        have aJB := (C.b9 k).aa3 x hxk
        have aPb := (C.aBY k hk hn).1
          (show x ∈ (C.b9 k).region (L / 2) L from ⟨hxk,
            by rw [← (hF k hk).2.1 _ hxk]; exact hbL.1.trans_le yI.2,
            by simpa only [C.aaX k hk] using aJB.2.2⟩)
        refine mem_iUnion.mpr ⟨k + 1, (bzG hn).mpr ⟨aPb, ?_, ?_⟩⟩
        · intro _
          simpa only [add_sub_cancel_right] using hab.trans_le yI.2
        · intro _
          rw [(hF (k + 1) hn).2.1 _ aPb]
          exact (C.aGi k hk hn ⟨hxk, aPb⟩).2.2.2.trans hbL.1
      · have lnd : k + 1 ∈ C.shape.active → F k x < b := by
          intro hn
          exact lt_of_not_ge (fun h => yI ⟨hn, h⟩)
        let E : Set ℤ := {i | i ∈ C.shape.active ∧ i < k ∧ F i x ≤ a}
        have rSW : E.Finite := by
          apply (Set.finite_Icc a0 b0).subset
          intro i hi
          exact (aaD i).mp hi.1
        let Ek : Finset ℤ := rSW.toFinset ∪ {k}
        have rSX : k ∈ Ek := Finset.mem_union_right _ (Finset.mem_singleton_self _)
        let j := Ek.min' ⟨k, rSX⟩
        have hjEk : j ∈ Ek := Finset.min'_mem _ _
        have ieK : j ≤ k := Finset.min'_le _ _ rSX
        have hmin : ∀ r ∈ Ek, j ≤ r := fun r hr => Finset.min'_le _ _ hr
        have ieL : j ∈ E ∨ j = k := by
          simpa only [Ek, Finset.mem_union, Set.Finite.mem_toFinset,
            Finset.mem_singleton] using hjEk
        have hj : j ∈ C.shape.active := ieL.elim (fun h => h.1) (fun h => h ▸ hk)
        have hjF : j < k → F j x ≤ a := by
          intro hjk
          rcases ieL with h | h
          · exact h.2.2
          · omega
        have hrF (r : ℤ) (hjr : j ≤ r) (hrk : r < k) : F r x ≤ a := by
          by_cases heq : j = r
          · subst r
            exact hjF hrk
          · have hr : r ∈ C.shape.active := aAb hj hk hjr hrk.le
            exact (hleft hj hr (by omega) haL haL hxU (hjF (by omega))).le
        have hxj : x ∈ (C.b9 j).carrier := by
          have hdesc : ∀ r (hrk : r ≤ k), j ≤ r → x ∈ (C.b9 r).carrier := by
            refine Int.leInductionDown (m := k)
              (motive := fun r _ => j ≤ r → x ∈ (C.b9 r).carrier)
              (fun _ => hxk) ?_
            intro r hrk ih hjr
            have hrc := ih (by omega)
            have hr : r ∈ C.shape.active := aAb hj hk (by omega) hrk
            have lng : r - 1 ∈ C.shape.active := aAb hj hk hjr (by omega)
            by_contra atQ
            have hex := (hnext (r - 1) lng (by simpa only [sub_add_cancel] using hr)).2 x
              ⟨by simpa only [sub_add_cancel] using hrc, atQ⟩
            have nW := hrF (r - 1) hjr (by omega)
            change F (r - 1) x = L at hex
            linarith [haL.2]
          exact hdesc j ieK le_rfl
        refine mem_iUnion.mpr ⟨j, (bzG hj).mpr ⟨hxj, ?_, ?_⟩⟩
        · intro hp
          by_contra hn
          have hm : j - 1 ∈ E := ⟨hp, by omega, le_of_not_gt hn⟩
          have hmem : j - 1 ∈ Ek := Finset.mem_union_left _ (rSW.mem_toFinset.mpr hm)
          have h := hmin (j - 1) hmem
          omega
        · intro hn
          by_cases heq : j = k
          · rw [heq]
            exact lnd (by simpa only [heq] using hn)
          · exact (hjF (by omega)).trans_lt hab
  have hlocal : LocallyFinite (fun i : {i : ℤ // i ∈ C.shape.active} =>
      {x : U | x.1 ∈ W i.1}) := by
    intro x
    have hxW : (x : M) ∈ ⋃ i : ℤ, W i := hcover.symm ▸ x.property
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hxW
    have hk := fOe hxk
    let V : Set U := {y | y.1 ∈ W k}
    have hV : IsOpen V := (amu k).preimage continuous_subtype_val
    refine ⟨V, hV.mem_nhds hxk, ?_⟩
    have cQ : {i : {i : ℤ // i ∈ C.shape.active} |
        ({x : U | x.1 ∈ W i.1} ∩ V).Nonempty} ⊆
        (Subtype.val : {i : ℤ // i ∈ C.shape.active} → ℤ) ⁻¹' Icc (k - 1) (k + 1) := by
      intro i hi
      obtain ⟨y, hyi, hyk⟩ := hi
      change k - 1 ≤ i.1 ∧ i.1 ≤ k + 1
      constructor
      · by_contra hn
        exact (disjoint_left.mp (fOf i.1 i.2 k hk (by omega))) hyi hyk
      · by_contra hn
        exact (disjoint_left.mp (fOf k hk i.1 i.2 (by omega))) hyk hyi
    exact ((Set.finite_Icc (k - 1) (k + 1)).preimage Subtype.val_injective.injOn).subset cQ
  exact ⟨W, fun i hi => if_neg hi, fun i hi => if_pos hi,
    amu, ieJ, hcover, d70, fOf, hlocal⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qa M]
  [ChartedSpace (Qd ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem nre (N N' : d9 g)
    {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (hsub : ∀ q : aZ, N.cO (q, s) ∈ N'.carrier) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun q : aZ => (N'.dD (N.cO (q, s))).2) := by
  intro q
  have hm := N.acz.contMDiffAt
    (N.aJf.mem_nhds (show (q, s) ∈ N.acG from ⟨mem_univ q, hs⟩))
  have hi := N'.afX.contMDiffAt
    (N'.rO.mem_nhds (hsub q))
  have hp : ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : aZ => (p, s)) q := contMDiffAt_id.prodMk contMDiffAt_const
  exact contMDiffAt_snd.comp q (hi.comp q (hm.comp q hp))
theorem adjl (N N' : d9 g)
    {q : aZ} {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (hx' : N.cO (q, s) ∈ N'.carrier) (v : TangentSpace (𝓡 2) q) :
    mvfderiv (𝓡 2)
        (fun p : aZ => (N'.dD (N.cO (p, s))).2) q v =
      (N.scale / N'.scale) * (N'.scale *
        mvfderiv (𝓡 3) (fun y => (N'.dD y).2) (N.cO (q, s))
          (N.scale⁻¹ • mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
            N.cO (q, s) (v, 0))) := by
  let D : e8 → (Qd ℝ (Fin 2) × ℝ) →L[ℝ]
      Qd ℝ (Fin 3) :=
    fun z => mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z
  let L := mvfderiv (𝓡 3) (fun y => (N'.dD y).2) (N.cO (q, s))
  have hm := (N.acz.contMDiffAt
    (N.aJf.mem_nhds
      (show (q, s) ∈ N.acG from ⟨mem_univ q, hs⟩))).mdifferentiableAt (by simp)
  have hi := (N'.afX.contMDiffAt
    (N'.rO.mem_nhds hx')).mdifferentiableAt (by simp)
  have hl : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ)
      (fun y => (N'.dD y).2) (N.cO (q, s)) :=
    mdifferentiableAt_snd.comp (N.cO (q, s)) hi
  have hp : MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun p : aZ => (p, s)) q := mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hd : mvfderiv (𝓡 2)
      (fun p : aZ => (N'.dD (N.cO (p, s))).2) q v =
      L (D (q, s) (v, 0)) := by
    have hc := mfderiv_comp_apply q hl (hm.comp q hp) v
    change mvfderiv (𝓡 2)
        (fun p : aZ => (N'.dD (N.cO (p, s))).2) q v =
      L (mfderiv (𝓡 2) (𝓡 3) (N.cO ∘ (fun p : aZ => (p, s))) q v) at hc
    rw [mfderiv_comp_apply q hm hp, mfderiv_prod_left] at hc
    exact hc
  change _ = (N.scale / N'.scale) * (N'.scale * L (N.scale⁻¹ • D (q, s) (v, 0)))
  rw [hd, map_smul, smul_eq_mul]
  field_simp [N.iO.ne', N'.iO.ne']
theorem kxr (N N' : d9 g)
    {z : e8} (hz : z ∈ N.acG)
    (hx' : N.cO z ∈ N'.carrier) {σ τ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hτ : 0 ≤ τ)
    (hratio : |N.scale / N'.scale - 1| ≤ τ) (hr : N.scale / N'.scale ≤ 2)
    (mJ : |1 - σ * (N'.scale *
      mvfderiv (𝓡 3) (fun y => (N'.dD y).2) (N.cO z)
        (N.aMA (N.cO z)))| ≤ τ) :
    |deriv (fun s => (N'.dD (N.cO (z.1, s))).2) z.2 - σ| ≤
      3 * τ := by
  let r := N.scale / N'.scale
  let b := N'.scale * mvfderiv (𝓡 3) (fun y => (N'.dD y).2)
    (N.cO z) (N.aMA (N.cO z))
  have hrpos : 0 < r := div_pos N.iO N'.iO
  have nrD : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  change |1 - σ * b| ≤ τ at mJ
  have hb : |b - σ| ≤ τ := by
    rcases hσ with rfl | rfl
    · simpa only [one_mul, abs_sub_comm] using mJ
    · simpa only [neg_one_mul, sub_neg_eq_add, add_comm] using mJ
  have hd : deriv (fun s => (N'.dD (N.cO (z.1, s))).2) z.2 =
      r * b := by
    have h := N.rT0 N' hz hx'
    change b = (N'.scale / N.scale) *
      deriv (fun s => (N'.dD (N.cO (z.1, s))).2) z.2 at h
    rw [h]
    dsimp only [r]
    field_simp [N.iO.ne', N'.iO.ne']
  rw [hd]
  calc
    |r * b - σ| = |r * (b - σ) + (r - 1) * σ| := by congr 1; ring
    _ ≤ |r * (b - σ)| + |(r - 1) * σ| := abs_add_le _ _
    _ = r * |b - σ| + |r - 1| := by
      rw [abs_mul, abs_mul, abs_of_pos hrpos, nrD, mul_one]
    _ ≤ r * τ + τ := add_le_add (mul_le_mul_of_nonneg_left hb hrpos.le) hratio
    _ ≤ 3 * τ := by nlinarith
theorem nq9 {α : ℝ} (hα : 0 < α) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [ChartedSpace (Qd ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [Qh M] [BorelSpace M] [T3Space M]
      {g : RiemannianMetric 3 M}, ∀ (N N' : d9 g),
      N.epsilon ≤ oB → N'.epsilon ≤ oB →
      ∀ z ∈ N.acG, N.cO z ∈ N'.carrier →
      ∀ v : TangentSpace (𝓡 2) z.1,
        |mvfderiv (𝓡 2)
          (fun q : aZ => (N'.dD (N.cO (q, z.2))).2)
          z.1 v| ≤ α * (norm : Qd ℝ (Fin 3) → ℝ)
            (mfderiv (𝓡 2) (𝓡 3) (fun p : aZ => p.1) z.1 v) := by
  obtain ⟨εh, bxO, k1P, aPC⟩ :=
    adjk.{u} (η := α / 4) (by positivity)
  obtain ⟨εs, agR, _, jg⟩ :=
    b1i.{u} (α := 1) (by norm_num)
  refine ⟨min εh εs, lt_min bxO agR, (min_le_left _ _).trans k1P, ?_⟩
  intro M _ _ _ _ _ _ g N N' hN hN' z hz hx' v
  let x := N.cO z
  let u : TangentSpace (𝓡 3) x := N.scale⁻¹ •
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z (v, 0)
  let w : Qd ℝ (Fin 3) :=
    mfderiv (𝓡 2) (𝓡 3) (fun p : aZ => p.1) z.1 v
  let r := N.scale / N'.scale
  let c := N'.scale * mvfderiv (𝓡 3) (fun y => (N'.dD y).2) x u
  have hx : x ∈ N.carrier := N.acj hz
  have hu : mvfderiv (𝓡 3) (fun y => (N.dD y).2) x u = 0 := by
    have hz' := N.jB0 hz (v, 0)
    dsimp only [u]
    rw [map_smul, smul_eq_mul, hz', mul_zero]
  have hc := aPC N N' (hN.trans (min_le_left _ _))
    (hN'.trans (min_le_left _ _)) x hx hx' u hu
  have hnorm := N.adiY hz.2 v
  have dzW : |c| ≤ (α / 4) * (2 * ‖w‖) :=
    hc.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
  have hratio := (jg N' N (hN'.trans (min_le_right _ _))
    (hN.trans (min_le_right _ _)) ⟨x, hx', hx⟩).2
  have hrpos : 0 < r := div_pos N.iO N'.iO
  have hr : r ≤ 2 := by linarith [(abs_lt.mp hratio).2]
  rw [N.adjl N' hz.2 hx' v]
  change |r * c| ≤ α * ‖w‖
  rw [abs_mul, abs_of_pos hrpos]
  calc
    r * |c| ≤ 2 * ((α / 4) * (2 * ‖w‖)) :=
      mul_le_mul hr dzW (abs_nonneg c) (by norm_num)
    _ = α * ‖w‖ := by ring
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem addn
    (hS : PoincareMT.M25.abJ.ca5)
    (hD : PoincareMT.M25.abJ.cgn)
    {M : Type u} [Qa M]
    [ChartedSpace (Qd ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [Qh M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (bLX : ∀ (A B : PoincareMT.M25.abJ.bnP g),
      A.aqJ = bkU.bcw →
      B.aqJ = bkU.bcw →
      Qe (A.carrier ∪ B.carrier) →
      ∃ kind : bay,
        Nonempty (aDp kind (A.carrier ∪ B.carrier)))
    (C1 C2 : PoincareMT.M25.abJ.bnP g)
    (hcompact : Qe (C1.carrier ∪ C2.carrier)) :
    ∃ kind : bay,
      Nonempty (aDp kind (C1.carrier ∪ C2.carrier)) := by
  cases h1 : C1.aqJ with
  | euclidean =>
    cases h2 : C2.aqJ with
    | euclidean =>
      exact ⟨.bFK,
        PoincareMT.M25.abJ.addo
          hS hD C1 C2 h1 h2 hcompact⟩
    | bcw =>
      refine ⟨.boG, ?_⟩
      rw [Set.union_comm]
      exact PoincareMT.M25.abJ.rRb
        hS hD C2 C1 h2 h1 (by rwa [Set.union_comm])
  | bcw =>
    cases h2 : C2.aqJ with
    | euclidean =>
      exact ⟨.boG,
        PoincareMT.M25.abJ.rRb
          hS hD C1 C2 h1 h2 hcompact⟩
    | bcw =>
      exact bLX C1 C2 h1 h2 hcompact
namespace M25.abJ
theorem rPw
    (hS : ca5) (hD : cgn)
    {M : Type u} [Qa M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] [Qh M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C1 C2 : bnP g)
    (hcompact : Qe (C1.carrier ∪ C2.carrier)) :
    ∃ kind : bay,
      Nonempty (aDp kind (C1.carrier ∪ C2.carrier)) :=
  addn hS hD
    (addp hS hD)
    C1 C2 hcompact
end M25.abJ
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem aduZ :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [ChartedSpace (Qd ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [Qh M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A B : d9 g),
        A.epsilon ≤ ε₀ → B.epsilon ≤ ε₀ →
        ∀ s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹,
        (∀ q : aZ, B.cO (q, s) ∈ A.carrier) →
        ∀ f : aZ → ℝ,
        ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f →
        (∀ q, f q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹) →
        range (fun q => A.cO (q, f q)) =
          range (fun q => B.cO (q, s)) →
        (∀ x ∈ A.carrier ∩ B.carrier,
          s < (B.dD x).2 ↔
            f (A.dD x).1 < (A.dD x).2) →
        ∀ (U : Opens M)
          (F : Diffeomorph CylModel (𝓡 3) e8 U ∞)
          (T₀ : Diffeomorph CylModel (𝓡 3) e8 A.aeb ∞)
          (b : ℝ),
        (∀ q, b < f q) →
        (∀ p : e8, 0 < p.2 → (F p : M) = T₀ p) →
        (∀ p : e8, b < (A.dD (T₀ p)).2 ↔ 0 < p.2) →
        (U : Set M) ∪ B.carrier =
          ((U : Set M) \ A.a9l f) ∪ B.region s B.epsilon⁻¹ →
        Disjoint ((U : Set M) \ A.a9l f) (B.region s B.epsilon⁻¹) →
        ∃ (D : Diffeomorph CylModel (𝓡 3) e8 ↥(U ⊔ B.aeb) ∞)
          (T : Diffeomorph CylModel (𝓡 3) e8 B.aeb ∞)
          (E : Diffeomorph CylModel CylModel e8 e8 ∞),
          (∀ p : e8, 0 < p.2 → (D p : M) = T p) ∧
          (∀ p : e8, s < (B.dD (T p)).2 ↔ 0 < p.2) ∧
          (∀ p : e8, p.2 ≤ 0 → (D (E.symm p) : M) = F p) ∧
          (∀ p : e8, (F p : M) ∉ A.a9l f →
            (D (E.symm p) : M) = F p) ∧
          (∀ p : e8, p.2 ≤ 0 → (E.symm p).2 < 0) ∧
          range (fun q : aZ => (D (q, 0) : M)) =
            range (fun q : aZ => B.cO (q, s)) := by
  obtain ⟨ε₀, hε₀, bvP, abp⟩ := rWW.{u}
  refine ⟨ε₀, hε₀, bvP, ?_⟩
  intro M _ _ _ _ _ _ _ g A B hA hB s hs hc f hf hfd hrange kH
    U F T₀ b hbf cgF cml j8 aDB
  obtain ⟨r, DA, T, hr, ct2, dRU, bXc, aX6, hagree⟩ :=
    abp A B hA hB s hs hc f hf hfd hrange kH
  let E₀ := DA.trans T₀.symm
  let D₀ := E₀.trans F
  have dn4 (p : e8) : T₀ (E₀ p) = DA p := T₀.apply_symm_apply _
  have hEpos (p : e8) (hp : 0 < p.2) : 0 < (E₀ p).2 := by
    apply (cml (E₀ p)).mp
    rw [dn4]
    have hgt : f p.1 < (A.dD (DA p)).2 :=
      lt_of_not_ge (fun h => (not_le_of_gt hp) ((bXc p).mp h))
    exact (hbf _).trans hgt
  have bqq (q : aZ) : 0 < (E₀ (q, 0)).2 := by
    apply (cml (E₀ (q, 0))).mp
    rw [dn4, dRU]
    exact hbf q
  let V : Opens e8 := ⟨{p | 0 < (E₀ p).2},
    isOpen_lt continuous_const (continuous_snd.comp E₀.continuous)⟩
  obtain ⟨δ, hδ, hδV⟩ := aOB.dn3 V bqq
  have dn5 (p : e8) (hp : 0 < (E₀ p).2) :
      (D₀ p : M) = DA p := by
    change (F (E₀ p) : M) = DA p
    exact (cgF (E₀ p) hp).trans (congrArg Subtype.val (dn4 p))
  have agh (p : e8) (hp : |p.2| < min r δ) :
      (D₀ p : M) = T p :=
    (dn5 p (hδV p (hp.trans_le (min_le_right _ _)))).trans
      (hagree p (hp.trans_le (min_le_left _ _)))
  have mo : (fun p : e8 => (D₀ p : M)) '' {p | 0 < p.2} =
      A.a9l f := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      change (D₀ p : M) ∈ A.a9l f
      rw [dn5 p (hEpos p hp)]
      refine ⟨(DA p).property, ?_⟩
      rw [ct2]
      exact lt_of_not_ge (fun h => (not_le_of_gt hp) ((bXc p).mp h))
    · intro hx
      obtain ⟨p, hp⟩ := DA.surjective ⟨x, hx.1⟩
      have hpx : (DA p : M) = x := congrArg Subtype.val hp
      have hlt := hx.2
      rw [← hpx, ct2] at hlt
      have hpos : 0 < p.2 := lt_of_not_ge fun hn => hlt.not_ge ((bXc p).mpr hn)
      exact ⟨p, hpos, (dn5 p (hEpos p hpos)).trans hpx⟩
  have hleft : (fun p : e8 => (D₀ p : M)) '' {p | p.2 ≤ 0} =
      (U : Set M) \ A.a9l f := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(D₀ p).property, ?_⟩
      rw [← mo]
      rintro ⟨q, hq, heq⟩
      have hqp : q = p := D₀.injective (Subtype.ext heq)
      change p.2 ≤ 0 at hp
      change 0 < q.2 at hq
      exact (not_lt.mpr hp) (hqp ▸ hq)
    · rintro ⟨hxU, igS⟩
      obtain ⟨p, hp⟩ := D₀.surjective ⟨x, hxU⟩
      refine ⟨p, ?_, congrArg Subtype.val hp⟩
      change p.2 ≤ 0
      apply le_of_not_gt
      intro hgt
      apply igS
      rw [← mo]
      exact ⟨p, hgt, congrArg Subtype.val hp⟩
  have hright : (fun p : e8 => (T p : M)) '' {p | 0 < p.2} =
      B.region s B.epsilon⁻¹ := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(T p).property, (aX6 p).mpr hp,
        (B.aa3 (T p) (T p).property).2.2⟩
    · intro hx
      obtain ⟨p, hp⟩ := T.surjective ⟨x, hx.1⟩
      have hpx : (T p : M) = x := congrArg Subtype.val hp
      exact ⟨p, (aX6 p).mp (hpx.symm ▸ hx.2.1), hpx⟩
  have hsep (p q : e8) (hp : p.2 ≤ 0) (hq : 0 < q.2) :
      (D₀ p : M) ≠ T q := by
    intro heq
    apply Set.disjoint_left.mp aDB
    · rw [← hleft]
      exact ⟨p, hp, rfl⟩
    · rw [← hright]
      exact ⟨q, hq, heq.symm⟩
  obtain ⟨W, D, hD, hW⟩ := Poincare.fPu U B.aeb D₀ T
    (min r δ) (lt_min hr hδ) agh hsep
  rw [hleft, hright, ← j8] at hW
  have hW' : W = U ⊔ B.aeb := SetLike.coe_injective hW
  subst W
  have alI (p : e8) (hp : (E₀.symm p).2 ≤ 0) :
      (D (E₀.symm p) : M) = F p := by
    calc
      (D (E₀.symm p) : M) = D₀ (E₀.symm p) := (hD _).trans (if_pos hp)
      _ = F p := by
        change (F (E₀ (E₀.symm p)) : M) = F p
        rw [E₀.apply_symm_apply]
  have dn6 (p : e8) (hp : p.2 ≤ 0) : (E₀.symm p).2 < 0 := by
    have nW : (A.dD (T₀ p)).2 ≤ b := by
      apply le_of_not_gt
      intro hgt
      exact (not_lt.mpr hp) ((cml p).mp hgt)
    have hle : (E₀.symm p).2 ≤ 0 := by
      apply (bXc (E₀.symm p)).mp
      rw [← dn4, E₀.apply_symm_apply]
      exact nW.trans (hbf _).le
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hpair : E₀.symm p = ((E₀.symm p).1, 0) := Prod.ext rfl heq
    have hpos := bqq (E₀.symm p).1
    rw [← hpair, E₀.apply_symm_apply] at hpos
    exact (not_lt.mpr hp) hpos
  refine ⟨D, T, E₀, fun p hp => (hD p).trans (if_neg (not_le_of_gt hp)), aX6,
    fun p hp => alI p (dn6 p hp).le, ?_, dn6, ?_⟩
  · intro p hp
    apply alI
    apply le_of_not_gt
    intro hgt
    apply hp
    rw [← mo]
    refine ⟨E₀.symm p, hgt, ?_⟩
    change (F (E₀ (E₀.symm p)) : M) = F p
    rw [E₀.apply_symm_apply]
  · have hzero (q : aZ) : (D (q, 0) : M) = A.cO (q, f q) := by
      calc
        (D (q, 0) : M) = D₀ (q, 0) := (hD _).trans (if_pos (le_refl 0))
        _ = DA (q, 0) := dn5 _ (bqq q)
        _ = A.cO (q, f q) := by
          have jU := A.aif (DA (q, 0)).property
          rw [dRU] at jU
          exact jU.symm
    rw [show (fun q : aZ => (D (q, 0) : M)) =
      (fun q => A.cO (q, f q)) from funext hzero]
    exact hrange
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
theorem aduT :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [ChartedSpace (Qd ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [Qh M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A B : d9 g),
        A.epsilon ≤ ε₀ → B.epsilon ≤ ε₀ →
        B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier →
        A.carrier ∩ B.carrier ⊆
          A.region (-A.epsilon⁻¹ / 2) A.epsilon⁻¹ ∩
            B.region (-B.epsilon⁻¹) (B.epsilon⁻¹ / 2) →
        ∃ (U : Opens M)
          (D : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e8 U ∞),
          (U : Set M) = A.carrier ∪ B.carrier ∧
          range (fun q : aZ => (D (q, 0) : M)) =
            range (fun q : aZ => B.cO (q, -3 * B.epsilon⁻¹ / 4)) := by
  obtain ⟨ε₁, hε₁, bXb, fPt⟩ := gDf.{u}
  obtain ⟨ε₂, hε₂, _, lse⟩ := rWW.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans bXb, ?_⟩
  intro M _ _ _ _ _ _ _ g A B hA hB hneg ars
  let s := -3 * B.epsilon⁻¹ / 4
  have am1 : 0 < B.epsilon⁻¹ := inv_pos.mpr B.epsilon_pos
  have hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ := by
    dsimp [s]
    constructor <;> linarith
  have hsq : s < -B.epsilon⁻¹ / 2 := by dsimp [s]; linarith
  have aRG (q : aZ) : B.cO (q, s) ∈ A.carrier := by
    apply hneg
    refine ⟨B.acj ⟨mem_univ _, hs⟩, ?_⟩
    rw [B.aib ⟨mem_univ _, hs⟩]
    exact ⟨hs.1, hsq⟩
  obtain ⟨f, hf, hdom, r7, -⟩ := fPt A B
    (hA.trans (min_le_left _ _)) (hB.trans (min_le_left _ _)) hs aRG
  obtain ⟨kH, asY, hdisjoint⟩ :=
    A.jXD B f hf.continuous hdom hs hsq r7 hneg ars
  obtain ⟨r, DA, T, hr, ct2, dRU, bXc, aX6, hagree⟩ := lse A B
    (hA.trans (min_le_right _ _)) (hB.trans (min_le_right _ _))
    s hs aRG f hf hdom r7.symm kH
  have igR : (fun p : e8 => (DA p : M)) '' {p | p.2 ≤ 0} =
      A.carrier \ A.a9l f := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(DA p).property, ?_⟩
      intro hx
      have hle := (bXc p).mpr hp
      have hlt := hx.2
      rw [ct2 p] at hlt
      exact hlt.not_ge hle
    · intro hx
      obtain ⟨p, hp⟩ := DA.surjective ⟨x, hx.1⟩
      have hpx : (DA p : M) = x := congrArg Subtype.val hp
      refine ⟨p, (bXc p).mp ?_, hpx⟩
      apply le_of_not_gt
      intro hlt
      apply hx.2
      refine ⟨hx.1, ?_⟩
      rw [← hpx, ct2 p]
      exact hlt
  have d8M : (fun p : e8 => (T p : M)) '' {p | 0 < p.2} =
      B.region s B.epsilon⁻¹ := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(T p).property, (aX6 p).mpr hp,
        (B.aa3 (T p) (T p).property).2.2⟩
    · intro hx
      obtain ⟨p, hp⟩ := T.surjective ⟨x, hx.1⟩
      have hpx : (T p : M) = x := congrArg Subtype.val hp
      exact ⟨p, (aX6 p).mp (hpx.symm ▸ hx.2.1), hpx⟩
  have hsep (p q : e8) (hp : p.2 ≤ 0) (hq : 0 < q.2) :
      (DA p : M) ≠ T q := by
    intro heq
    have hleft : (DA p : M) ∈ A.carrier \ A.a9l f := by
      rw [← igR]
      exact ⟨p, hp, rfl⟩
    have hright : (T q : M) ∈ B.region s B.epsilon⁻¹ := by
      rw [← d8M]
      exact ⟨q, hq, rfl⟩
    exact disjoint_left.mp hdisjoint hleft (heq.symm ▸ hright)
  obtain ⟨U, D, hD, hU⟩ :=
    Poincare.fPu A.aeb B.aeb DA T r hr hagree hsep
  refine ⟨U, D, ?_, ?_⟩
  · rw [igR, d8M] at hU
    exact hU.trans asY.symm
  · have hzero (q : aZ) : (D (q, 0) : M) = A.cO (q, f q) := by
      calc
        _ = (DA (q, 0) : M) := by simpa using hD (q, 0)
        _ = A.cO (A.dD (DA (q, 0))) :=
          (A.aif (DA (q, 0)).property).symm
        _ = _ := by rw [dRU q]
    have hrange : range (fun q : aZ => (D (q, 0) : M)) =
        range (fun q : aZ => A.cO (q, f q)) := by
      congr 1
      funext q
      exact hzero q
    exact hrange.trans r7.symm
end PoincareMT.d9
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aA6.qNw
    {ι κ α ν E β : Type*} [Fintype ι] [Fintype κ] [Finite ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    (c : aA6 e (p7 ι κ L) ν)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3)
    {D₀ : Set (lY ι κ L)} (bD : aiV ι κ L e D₀)
    {P : Set (lY ι κ L)} (hP : IsCompact P) (heP : j3 e P)
    (hRP : p7 ι κ L ⊆ interior P)
    (heB : j3 e (P \ ⋃ i,c.collar i))
    (aCk : frontier (P \ ⋃ i,c.collar i) = frontier P ∪ ⋃ i,c.ports i)
    (f : lY ι κ L → E) (hf : Continuous f)
    (asx : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hfi : InjOn f (P \ ⋃ i,c.collar i))
    (C : ν × Bool → Set E) (hC : ∀ i, c8 V3 (C i) (f '' c.ports i))
    (hdis : Pairwise fun i j => Disjoint (C i) (C j))
    (kS : ∀ i, (f '' (P \ ⋃ j,c.collar j)) ∩ C i = f '' c.ports i)
    {W : Set E} (hW : W = (f '' (P \ ⋃ i,c.collar i) ∪ ⋃ i,C i) \ f '' frontier P)
    (hDW : (f '' c.carrier ∪ ⋃ i,C i) ⊆ W)
    (atlas : β → OpenPartialHomeomorph W V3) (ha : j3 atlas univ)
    (hrep : ∀ j, ∃ (A : Set E) (a : E → V3), fF a A ∧
      ∀ x ∈ (atlas j).source, (x : E) ∈ A ∧ atlas j x = a x)
    (hI : alo atlas ((Subtype.val : W → E) ⁻¹' (f '' c.carrier ∪ ⋃ i,C i)))
    (hDc : IsCompact ((Subtype.val : W → E) ⁻¹' (f '' c.carrier ∪ ⋃ i,C i))) :
    let R := p7 ι κ L
    ∃ (Q : ν × Bool → Set (lY ι κ L)) (t : Finset (ν × Bool)),
      (∀ i, IsCompact (Q i) ∧ frontier (Q i) = c.ports i ∧
        aPk V3 (Q i) (c.ports i) ∧ Q i ⊆ interior R) ∧
      Pairwise (fun i j : t => Disjoint (Q i) (Q j)) ∧
      let O := (⋃ i : t,Q i)ᶜ
      IsOpen O ∧ frontier R ⊆ O ∧ (O ∩ interior R).Nonempty ∧
      ∃ a : (α ⊕ β) → OpenPartialHomeomorph (lY ι κ L) V3,
        alo a R ∧
        aIT e a (ContinuousMap.id R) ((Subtype.val : R → lY ι κ L) ⁻¹' O) ∧
        aIT a e (ContinuousMap.id R) ((Subtype.val : R → lY ι κ L) ⁻¹' O) := by
  classical
  subst W
  let R := p7 ι κ L
  let B := P \ ⋃ i,c.collar i
  let W := (f '' B ∪ ⋃ i,C i) \ f '' frontier P
  obtain ⟨Q,t,hQ,cD7,hAc,ds9,heA,hAf,_,hAC,xO,_,aeG,_⟩ :=
    c.aaqK L he hdim bD
  let A := R \ ⋃ i : t,interior (Q i)
  let T := f '' A ∪ ⋃ i : t,C i
  let AP := P \ ⋃ i : t,interior (Q i)
  let V := (f '' AP ∪ ⋃ i : t,C i) \ f '' frontier P
  have hCB : c.carrier ⊆ B := fun _ hx => ⟨interior_subset (hRP hx.1),hx.2⟩
  have mEk (i : ν × Bool) : (f '' c.carrier) ∩ C i = f '' c.ports i := by
    apply Subset.antisymm
    · exact (inter_subset_inter_left _ (image_mono hCB)).trans (kS i).subset
    · exact subset_inter (image_mono (c.f51 i))
        ((kS i).symm.subset.trans inter_subset_right)
  obtain ⟨x,hx⟩ := ds9.nonempty
  have hcc : connectedComponentIn (f '' c.carrier ∪ ⋃ i,C i) (f x) = T :=
    qNy c.dfT hAC hx (xO x hx)
      c.ports c.f51 t aeG f hf (hfi.mono hCB) C hC hdis mEk
  have hxD : f x ∈ f '' c.carrier ∪ ⋃ i,C i := Or.inl (mem_image_of_mem f (hAC hx))
  have hIT := qNz hDW atlas hI hDc hxD hcc
  have hTD : T ⊆ f '' c.carrier ∪ ⋃ i,C i :=
    hcc.symm.subset.trans (connectedComponentIn_subset _ _)
  obtain ⟨hVW,hVopen,H,hHF,hHR⟩ := c.qNA hP heP hRP heB aCk
    Q t (fun i => (hQ i).1) (fun i => (hQ i).2.1) (fun i => (hQ i).2.2.1)
    (fun i => (hQ i).2.2.2) cD7 hAC aeG f hf hfi C hC hdis kS
  let : Nonempty (interior P) := ⟨⟨x,hRP hx.1⟩⟩
  obtain ⟨M,hMs,_,c0r⟩ := qNB
    isOpen_interior hVW hVopen H
  have hTV : T ⊆ V := by
    intro y hy
    refine ⟨?_,(hDW (hTD hy)).2⟩
    have mEl : A ⊆ AP := fun _ hz => ⟨interior_subset (hRP hz.1),hz.2⟩
    exact union_subset_union (image_mono mEl) subset_rfl hy
  have hMT : M '' R = (Subtype.val : W → E) ⁻¹' T :=
    qNC H M c0r hRP hTV hHR
  let O := (⋃ i : t,Q i)ᶜ
  have hO : IsOpen O := (isClosed_iUnion_of_finite fun i : t => (hQ i).1.isClosed).isOpen_compl
  have cW : frontier R ⊆ O := by
    intro y hy hh
    obtain ⟨i,hi⟩ := mem_iUnion.mp hh
    exact hy.2 ((hQ i).2.2.2 hi)
  have dA8 : (O ∩ interior R).Nonempty := by
    obtain ⟨y,hy⟩ := (heA.cDZ ds9).nonempty
    refine ⟨y,?_,interior_mono (show A ⊆ R from sdiff_subset) hy⟩
    intro hh
    obtain ⟨i,hi⟩ := mem_iUnion.mp hh
    have auv : y ∈ frontier (Q i) := ⟨subset_closure hi,fun hint =>
      (interior_subset hy).2 (mem_iUnion.mpr ⟨i,hint⟩)⟩
    have mEm : y ∈ frontier A := hAf.symm.subset
      (Or.inr (mem_iUnion.mpr ⟨i,(hQ i).2.1.subset auv⟩))
    exact mEm.2 hy
  have hcover : M.source ∪ O = univ := by
    rw [hMs]
    apply eq_univ_of_forall
    intro y
    by_cases hy : y ∈ ⋃ i : t,Q i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      exact Or.inl (hRP (interior_subset ((hQ i).2.2.2 hi)))
    · exact Or.inr hy
  have hMF : ∀ y ∈ M.source ∩ O,(M y : E) = f y := by
    intro y hy
    have hyP : y ∈ interior P := hMs.subset hy.1
    rw [c0r ⟨y,hyP⟩]
    exact hHF ⟨y,hyP⟩ ⟨interior_subset hyP,fun hi =>
      hy.2 (iUnion_mono (fun _ => interior_subset) hi)⟩
  obtain ⟨a,_,hnew,haR,yI,ano⟩ := qND
    M e he atlas ha f asx hrep hO hcover cW hMF
  have hIR : alo a R := hIT.qNE haR M
    (hRP.trans hMs.symm.subset) hMT (by
      intro i j
      rw [←hnew j]
      exact haR.compatible i (Sum.inr j))
  exact ⟨Q,t,hQ,cD7,hO,cW,dA8,a,hIR,yI,ano⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem aaHV
    {X : Type*} {J K B : Set P2} {f g : P2 → X}
    (hJ : Convex ℝ J)
    (C : aIt J K f g B)
    (M : aIt K J g f (frontier J))
    (apy : ∀ x ∈ J,∀ y ∈ K,f x = g y → (x ∈ frontier J ↔ y ∈ B))
    (agL : ∃ i,Disjoint (M.pieces i) (frontier J)) :
    ∃ i j,∃ (n m : ℕ) (P : Polygon P2 (n+3)) (Q : Polygon P2 (m+3)),
      Function.Injective P ∧ P.vH ∧
      Function.Injective Q ∧ Q.vH ∧
      P.boundary ℝ = C.pieces i ∧ Q.boundary ℝ = M.pieces j ∧
      P.boundary ℝ ⊆ K \ B ∧
      c8 P2 (closure Q.inside) (Q.boundary ℝ) ∧
      closure Q.inside ⊆ interior J ∧
      g '' P.boundary ℝ = f '' Q.boundary ℝ ∧
      closure Q.inside ∩ (J ∩ f ⁻¹' (g '' K)) = Q.boundary ℝ ∧
      Disjoint Q.inside (J ∩ f ⁻¹' (g '' K)) := by
  classical
  let := C.dtC
  let := M.dtC
  have aBf (i) : C.pieces i ⊆ K := fun x hx =>
    (C.bcY.subset (C.cover.symm.subset (mem_iUnion.mpr ⟨i,hx⟩))).1
  have coV (i) : M.pieces i ⊆ J := fun x hx =>
    (M.bcY.subset (M.cover.symm.subset (mem_iUnion.mpr ⟨i,hx⟩))).1
  have iO1 : (⋃ i,M.pieces i) = J ∩ f ⁻¹' (g '' K) :=
    M.cover.symm.trans M.bcY
  have adX : ∃ i,∃ (n : ℕ) (P : Polygon P2 (n+3)),Function.Injective P ∧
      P.vH ∧ P.boundary ℝ = M.pieces i ∧ closure P.inside ⊆ interior J := by
    obtain ⟨i,hi⟩ := agL
    rcases M.models i with ha | ⟨n,P,hPi,hP,hPb,_⟩
    · obtain ⟨u,v,_,huv⟩ := ha.brT
      have hu := huv.symm.subset (show u∈({u,v}:Set P2) from Or.inl rfl)
      exact (disjoint_left.mp hi hu.1 hu.2).elim
    · refine ⟨i,n,P,hPi,hP,hPb,P.c4B hP hPi hJ.interior ?_⟩
      rintro _ ⟨v,rfl⟩
      have hv := hPb.subset (mem_iUnion.mpr ⟨v,left_mem_affineSegment ℝ _ _⟩)
      exact (mem_interior_iff_notMem_frontier (coV i hv)).mpr
        (fun hf => disjoint_left.mp hi hv hf)
  obtain ⟨j,m,Q,hQi,hQ,hQb,bt4,cVt,mJ6,aaHW⟩ :=
    qTD M.pieces M.disjoint
      (Rim := frontier J) (U := interior J)
      (disjoint_left.mpr fun _ hx hy => hx.2 hy) M.models adX
  have aaHX : Disjoint (M.pieces j) (frontier J) := by
    apply disjoint_left.mpr
    intro x hx hxf
    exact hxf.2 (cVt (bt4.1 (hQb.symm.subset hx)))
  obtain ⟨c,hc⟩ := M.gR5 C
  let i := c.symm j
  have aar : g '' C.pieces i = f '' Q.boundary ℝ := by
    rw [hc,hQb]
    simp only [i,c.apply_symm_apply]
  have cip : Disjoint (C.pieces i) B := by
    apply disjoint_left.mpr
    intro x hx hxB
    obtain ⟨y,hy,hyx⟩ := aar.subset ⟨x,hx,rfl⟩
    have hyM := hQb.subset hy
    exact disjoint_left.mp aaHX hyM
      ((apy y (coV j hyM) x (aBf i hx) hyx).mpr hxB)
  have mJ7 : ∃ (n : ℕ) (P : Polygon P2 (n+3)),
      Function.Injective P ∧ P.vH ∧ P.boundary ℝ = C.pieces i := by
    rcases C.models i with ha | ⟨n,P,hPi,hP,hPb,_⟩
    · obtain ⟨u,v,_,huv⟩ := ha.brT
      have hu := huv.symm.subset (show u∈({u,v}:Set P2) from Or.inl rfl)
      exact (disjoint_left.mp cip hu.1 hu.2).elim
    · exact ⟨n,P,hPi,hP,hPb⟩
  obtain ⟨n,P,hPi,hP,hPb⟩ := mJ7
  refine ⟨i,j,n,m,P,Q,hPi,hP,hQi,hQ,hPb,hQb,?_,bt4,cVt,?_,
    iO1 ▸ mJ6,iO1 ▸ aaHW⟩
  · intro x hx
    have hxi := hPb.subset hx
    exact ⟨aBf i hxi,fun hxB => disjoint_left.mp cip hxi hxB⟩
  · rw [hPb]
    exact aar
open Classical in
theorem aaHY
    {X α : Type*} [MetricSpace X]
    {e : α → Qb X V3} {R S : Set X}
    (J : SimplicialComplex ℝ P2) (bze : Convex ℝ J.space)
    {K B : Set P2} {f g : P2 → X}
    (hf : e5 e f J.space) (hfi : InjOn f J.space)
    (hfR : MapsTo f J.space R)
    (aBq : ∀ x ∈ J.space,f x∈frontier R ↔ x∈frontier J.space)
    (aQQ : ∀ x ∈ K,g x∈frontier R ↔ x∈B)
    (himage : g '' K = S ∩ R)
    (C : aIt J.space K f g B)
    (M : aIt K J.space g f (frontier J.space))
    (agL : ∃ i,Disjoint (M.pieces i) (frontier J.space)) :
    ∃ i,∃ (n m : ℕ) (P : Polygon P2 (n+3)) (Q : Polygon P2 (m+3)),
      Function.Injective P ∧ P.vH ∧ P.boundary ℝ=C.pieces i ∧
      P.boundary ℝ⊆K\B ∧ Function.Injective Q ∧ Q.vH ∧
      c8 P2 (closure Q.inside) (Q.boundary ℝ) ∧
      e5 e f (closure Q.inside) ∧ InjOn f (closure Q.inside) ∧
      closure Q.inside ⊆ interior J.space ∧
      f '' closure Q.inside ⊆ interior R ∧
      (∀ z∈closure Q.inside,f z∈S ↔ z∈Q.boundary ℝ) ∧
      g '' P.boundary ℝ=f '' Q.boundary ℝ := by
  have apy : ∀ x∈J.space,∀ y∈K,f x=g y → (x∈frontier J.space ↔ y∈B) := by
    intro x hx y hy hxy
    rw [←aBq x hx,←aQQ y hy,hxy]
  obtain ⟨i,j,n,m,P,Q,hPi,hP,hQi,hQ,hPb,hQb,hPK,hball,cVt,a5u,hinter,_⟩ :=
    aaHV bze C M apy agL
  have a1B : closure Q.inside⊆J.space := cVt.trans interior_subset
  obtain ⟨N,hN⟩ := Q.d7h hQ hQi
  have hfQ : e5 e f (closure Q.inside) := by
    rw [←hN.aaN]
    exact hf.restrict_finite N hN.e0D (hN.aaN.subset.trans a1B)
  refine ⟨i,n,m,P,Q,hPi,hP,hPb,hPK,hQi,hQ,hball,hfQ,hfi.mono a1B,cVt,?_,?_,a5u⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (mem_interior_iff_notMem_frontier (hfR (a1B hx))).mpr
      (fun hfr => ((aBq x (a1B hx)).mp hfr).2 (cVt hx))
  · intro z hz
    constructor
    · intro hzS
      exact hinter.subset ⟨hz,a1B hz,himage.symm.subset ⟨hzS,hfR (a1B hz)⟩⟩
    · intro hzQ
      have hh := hinter.symm.subset hzQ
      exact (himage.subset hh.2.2).1
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem aaFv
    {X ι κ : Type*} [MetricSpace X] [Finite κ]
    {e : ι → Qb X V3} {R : Set X}
    (hR : Qe R) (he : j3 e R)
    (J K : SimplicialComplex ℝ P2) (hJ : J.faces.Finite) (hK : K.faces.Finite)
    {q rim W D V Z E : Set P2} {a b c d : P2}
    (bmC : c8 P2 J.space q) (lW : rim ⊆ K.space)
    (hW : c8 ℝ W {a,b}) (haq : a ∈ q) (hbq : b ∈ q) (hab : a ≠ b)
    (bNl : W \ {a,b} ⊆ J.space \ q)
    (hD : c8 P2 D (V ∪ Z))
    (hV : c8 ℝ V {c,d}) (hZ : c8 ℝ Z {c,d})
    (hVZ : V ∩ Z = {c,d}) (hcd : c ≠ d)
    (hDK : D ⊆ K.space) (dtB : D ∩ rim = V)
    (hE : Qe E) (hcover : K.space ⊆ D ∪ E) (agh : D ∩ E = Z)
    {f g : P2 → X}
    (hf : e5 e f J.space) (hg : e5 e g K.space)
    (hfi : InjOn f J.space) (hgi : InjOn g K.space)
    (hfR : MapsTo f J.space R) (hgR : MapsTo g K.space R)
    (aBq : ∀ x ∈ J.space,f x ∈ frontier R ↔ x ∈ q)
    (aQQ : ∀ x ∈ K.space,g x ∈ frontier R ↔ x ∈ rim)
    (himage : f '' W = g '' Z) (ha : f a = g c) (hb : f b = g d)
    (htrace : D ∩ g ⁻¹' (f '' J.space) = Z)
    (hne : ¬∃ F : C(J.space,frontier R),
      ∀ x : q,(F ⟨x,bmC.1 x.property⟩ : X) = f x)
    (hrest : IsClosed ((J.space ∩ f ⁻¹' (g '' K.space)) \ W))
    (fq : ∀ x ∈ J.space,f x ∈ g '' K.space → f x ∈ frontier R →
      ∃ B : aes e (f '' J.space) (g '' K.space) (f x) true,
        (∀ z ∈ B.coordinates.source,B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
        ∀ z ∈ B.coordinates.source,B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0)
    (hinterior : ∀ x ∈ J.space,f x ∈ g '' K.space → f x ∈ interior R →
      Nonempty (aes e (f '' J.space) (g '' K.space) (f x) false))
    (pieces : κ → Set P2) (hclosed : ∀ i,IsClosed (pieces i))
    (hdis : Pairwise (fun i j => Disjoint (pieces i) (pieces j)))
    (aiE : ⋃ i,pieces i = J.space ∩ f ⁻¹' (g '' K.space))
    (hconn : ∀ i,IsConnected (pieces i)) :
    ∃ k : P2 → X,e5 e k J.space ∧
      IsEmbedding (fun x : J.space => k x) ∧ MapsTo k J.space R ∧
      (∀ x ∈ J.space,k x ∈ frontier R ↔ x ∈ q) ∧
      J.space ∩ k ⁻¹' (g '' K.space) ⊆ J.space ∩ f ⁻¹' (g '' K.space) ∧
      EqOn k f (J.space ∩ k ⁻¹' (g '' K.space)) ∧
      Nat.card (ConnectedComponents (J.space ∩ k ⁻¹' (g '' K.space) : Set P2)) <
        Nat.card (ConnectedComponents (J.space ∩ f ⁻¹' (g '' K.space) : Set P2)) ∧
      (¬∃ F : C(J.space,frontier R),
        ∀ x : q,(F ⟨x,bmC.1 x.property⟩ : X) = k x) ∧
      (∀ x ∈ J.space,k x ∈ g '' K.space → k x ∈ frontier R →
        ∃ B : aes e (k '' J.space) (g '' K.space) (k x) true,
          (∀ z ∈ B.coordinates.source,B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
          ∀ z ∈ B.coordinates.source,B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0) ∧
      (∀ x ∈ J.space,k x ∈ g '' K.space → k x ∈ interior R →
        Nonempty (aes e (k '' J.space) (g '' K.space) (k x) false)) ∧
      ∃ O : Set X,IsOpen O ∧ (g '' K.space) ∩ (k '' J.space) ⊆ O ∧
        ∀ z ∈ O,z ∈ k '' J.space ↔ z ∈ f '' J.space := by
  obtain ⟨KD,_,hKD,qUp,_,_⟩ := hD.aN8
  have hgD : e5 e g D :=
    qUp ▸ hg.restrict_finite KD hKD (qUp.subset.trans hDK)
  have aaJU (x : P2) (hx : x ∈ D) : g x ∈ frontier R ↔ x ∈ V :=
    (aQQ x (hDK hx)).trans
      ⟨fun h => dtB.subset ⟨hx,h⟩,fun h => (dtB.superset h).2⟩
  obtain ⟨A,B,U,T,u,hA,hB,hU,hT,hAB,hAi,hUT,hUi,hAq,hBq,
    hu,hui,hue,huR,qUq,huB,huT,dgx,aaJV,c0i⟩ :=
    aaEr he.compatible bmC hW haq hbq hab
      bNl hD hV hZ hVZ hcd hf hgD hfi (hgi.mono hDK) hfR
      (fun x hx => hgR (hDK hx)) aBq aaJU himage ha hb htrace hne
  have hAS : A ⊆ J.space := subset_union_left.trans hAB.subset
  have hBS : B ⊆ J.space := subset_union_right.trans hAB.subset
  have hWS : W ⊆ J.space := (subset_union_right.trans hA.1).trans hAS
  have hZS : Z ⊆ K.space := (subset_union_right.trans hD.1).trans hDK
  have hWq : W ∩ q = {a,b} := by
    apply Subset.antisymm
    · intro x hx
      by_contra hn
      exact (bNl ⟨hx.1,hn⟩).2 hx.2
    · intro x hx
      refine ⟨hW.1 hx,?_⟩
      rcases hx with hx | hx
      · simpa only [mem_singleton_iff.mp hx] using haq
      · simpa only [mem_singleton_iff.mp hx] using hbq
  obtain ⟨I⟩ := mKH he J K hJ hK f g hf hg hfi hgi
    hfR hgR q rim bmC.1 lW aBq aQQ fq hinterior
    W Z hWS hZS (hWq.symm ▸ hW) himage hrest isOpen_univ (subset_univ _)
  obtain ⟨c₀,c₁,τ,hc₀,hc₁,cUH,efv,cSC,cL1,_,_,aKi,b1p,
    _,bRV,bHG,_,hτ,hτe,hτR,hτO,_,cLF,dtH,ba4,a5v,a4U⟩ :=
    aaGm I hB
      (by simpa only [union_comm] using hA) hD hE.isClosed
      (by rw [union_comm B A]; exact hAB.symm.subset) hcover
      ((inter_comm B A).trans hAi) agh
  have dgD (p : P2) (hp : p ∈ source) : c₀ p ∈ q ↔ p.1 = 0 ∨ p.1 = 1 := by
    have hh := aBq (c₀ p) (cSC hp)
    rw [cLF p hp,a4U ((p.2,-p.2),p.1) (brU true hp)] at hh
    exact hh.symm
  have e1A (p : P2) (hp : p ∈ source) : c₁ p ∈ rim ↔ p.1 = 0 ∨ p.1 = 1 := by
    have hh := aQQ (c₁ p) (cL1 hp)
    rw [dtH p hp,a4U ((p.2,p.2),p.1) (brU false hp)] at hh
    exact hh.symm
  have aaJW : T ∩ W = {a,b} := by
    apply Subset.antisymm
    · intro x hx
      exact hWq.subset ⟨hx.2,(hBq.superset hx.1).2⟩
    · exact fun x hx => ⟨hT.1 hx,hW.1 hx⟩
  have rP : ({a,b} : Set P2) = {c₀ (0,0),c₀ (1,0)} := by
    rw [←aaJW,←hBq,inter_assoc,
      inter_eq_right.mpr (inter_subset_right.trans (subset_union_right.trans hB.1)),←aKi]
    exact gSC (by norm_num) dgD
  have hA' : c8 P2 A ((A ∩ q) ∪ c₀ '' arm 0) := by
    rw [hAq,aKi]
    exact hA
  have hEi : E ∩ D = c₁ '' arm 0 := by rw [inter_comm,agh,b1p]
  have hfi' (c' : P2 → P2) (hc' : IsEmbedding (fun p : source => c' p)) : InjOn c' source :=
    fun x hx y hy hxy => congrArg Subtype.val (hc'.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) hxy)
  have hτi : InjOn τ iG := fun x hx y hy hxy =>
    congrArg Subtype.val (hτe.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) hxy)
  obtain ⟨k,hk,hke,hkR,aRx,cwq,cpk,dgC,cIE,O,hO,lU,hagree⟩ :=
    aaJX hR he isOpen_univ J hJ bmC rfl rfl rfl
      (aKi.symm ▸ hB) hA' (rP ▸ hT) hBq ((union_comm B A).trans hAB)
      (((inter_comm B A).trans hAi).trans aKi.symm) (b1p.symm ▸ hD) dtB
      (hcover.trans (union_comm D E).subset) hEi hc₀ (hfi' c₀ cUH) hc₁ (hfi' c₁ efv)
      cSC cL1 dgD e1A bRV bHG (J.adC hJ)
      (K.adC hK) hE Subset.rfl hBS hDK
      (disjoint_empty _) (disjoint_empty _) (disjoint_empty _) hf hg hfi hgi hfR hgR
      (mapsTo_univ _ _) (mapsTo_univ _ _)
      (fun x hx => by simpa only [union_empty] using aBq x hx)
      (fun x hx => by simpa only [union_empty] using aQQ x hx)
      (fun x hx ht => b1p.superset (htrace.subset ⟨hx,ht⟩))
      hτ hτi hτR hτO a4U ba4 a5v cLF dtH hu.continuousOn
      (fun x hx => (aaJV x (bmC.1 hx)).mpr hx) dgx c0i
      pieces hclosed hdis aiE hconn
  obtain ⟨hb',hi'⟩ := qUr hO lU hagree cpk
    fq hinterior
  exact ⟨k,hk,hke,hkR,aRx,cwq,cpk,dgC,cIE,hb',hi',O,hO,lU,hagree⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem axw.mNg
    {E X : Type*} [Qg E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    {K : SimplicialComplex ℝ E} {g : E → X} {S : Set X} {s : Finset E}
    (D : axw K g S s) (k : D.aP7)
    (G : Square ≃ₜ D.carrier k)
    (hW : ∀ x, (G x : E) ∈ D.arc (D.cap k false) ↔ (x : ℝ × ℝ).2 = 0)
    (hZ : ∀ x, (G x : E) ∈ D.arc (D.cap k true) ↔ (x : ℝ × ℝ).2 = 1)
    (hL : ∀ b x, (G x : E) ∈ D.side k b ↔ (x : ℝ × ℝ).1 = if b then 1 else 0)
    (b : Bool) :
    c8 ℝ (D.side k b) {(G (ag3 b 0) : E),(G (ag3 b 1) : E)} := by
  obtain ⟨p,_,kH,_,aij⟩ := D.mMX k
  have h0 : (G (ag3 b 0) : E) = p b false :=
    (aij false b).subset ⟨(hW _).mpr rfl,(hL b _).mpr rfl⟩
  have h1 : (G (ag3 b 1) : E) = p b true :=
    (aij true b).subset ⟨(hZ _).mpr rfl,(hL b _).mpr rfl⟩
  rw [h0,h1]
  exact kH b
theorem iQe
    {E : Type*} [Qg E] [NormedSpace ℝ E]
    {A B M : Set E} (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (G : Square ≃ₜ M)
    (hMB : M ⊆ B) (flip b : Bool)
    (oA : ∀ (u t : I),
      (H.symm ⟨G ⟨(u,afQ flip t),u.property,(afQ flip t).property⟩,
        hMB (G _).property⟩ : E × ℝ) =
        ((G ⟨(u,afQ flip 0),u.property,(afQ flip 0).property⟩ : E),(t : ℝ)))
    (kH : ∀ t, (G (ag3 b t) : E) =
      AffineMap.lineMap (G (ag3 b 0) : E) (G (ag3 b 1) : E) (t : ℝ))
    (t : I) :
    (beA H ⟨G (ag3 b t),hMB (G _).property⟩ : E) =
      (G (ag3 b 0) : E) + G (ag3 b 1) - G (ag3 b t) := by
  have href : (beA H ⟨G (ag3 b t),hMB (G _).property⟩ : E) =
      G (ag3 b (unitInterval.symm t)) := by
    cases b
    · exact kgs H G hMB flip oA 0 t
    · exact kgs H G hMB flip oA 1 t
  rw [href,kH (unitInterval.symm t)]
  conv_rhs => rw [kH t]
  change AffineMap.lineMap _ _ (1-(t : ℝ)) = _
  simp only [AffineMap.lineMap_apply_module,sub_smul,one_smul]
  abel
theorem aaVI
    {E : Type*} [Qg E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A B M L : Bool → Set E)
    (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (G : ∀ i, Square ≃ₜ M i) (hMB : ∀ i, M i ⊆ B i) (flip side : Bool → Bool)
    (oA : ∀ i (u t : I),
      ((H i).symm ⟨G i ⟨(u,afQ (flip i) t),u.property,(afQ (flip i) t).property⟩,
        hMB i (G i _).property⟩ : E × ℝ) =
        ((G i ⟨(u,afQ (flip i) 0),u.property,(afQ (flip i) 0).property⟩ : E),(t : ℝ)))
    (kH : ∀ i t, (G i (ag3 (side i) t) : E) =
      AffineMap.lineMap (G i (ag3 (side i) 0) : E) (G i (ag3 (side i) 1) : E) (t : ℝ))
    (hball : ∀ i, c8 ℝ (L i)
      {(G i (ag3 (side i) 0) : E),(G i (ag3 (side i) 1) : E)})
    (hL : L false = L true)
    (t s : I) (hpoint : (G false (ag3 (side false) t) : E) =
      G true (ag3 (side true) s)) :
    (beA (H false)
      ⟨G false (ag3 (side false) t),hMB false (G false _).property⟩ : E) =
      beA (H true)
        ⟨G true (ag3 (side true) s),hMB true (G true _).property⟩ := by
  have bkM := hball false
  rw [hL] at bkM
  have aqI := bkM.fus (hball true)
  have hsum : (G false (ag3 (side false) 0) : E) + G false (ag3 (side false) 1) =
      (G true (ag3 (side true) 0) : E) + G true (ag3 (side true) 1) := by
    rcases pair_eq_pair_iff.mp aqI with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · rw [h0,h1]
    · rw [h0,h1,add_comm]
  rw [iQe (H false) (G false) (hMB false)
    (flip false) (side false) (oA false) (kH false),
    iQe (H true) (G true) (hMB true)
      (flip true) (side true) (oA true) (kH true),hsum,hpoint]
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
def aEG {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (x : A) (b : Bool) : B :=
  H ⟨((x : E),if b then (1 : ℝ) else 0),x.property,by cases b <;> norm_num⟩
def as0 {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) : Set E :=
  range (fun z : A × Bool => (aEG H z.1 z.2 : E))
theorem eCw {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) : as0 H ⊆ B := by
  rintro _ ⟨z,rfl⟩
  exact (aEG H z.1 z.2).property
theorem qZd {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (x : A) (b : Bool) :
    beA H (aEG H x b) = aEG H x (!b) := by
  apply H.symm.injective
  simp only [beA,aEG,Homeomorph.trans_apply,
    H.symm_apply_apply]
  apply Subtype.ext
  rw [mNd]
  cases b <;> simp
theorem qYW {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (x : A) (b : Bool) :
    aEG H x (!b) ≠ aEG H x b := by
  intro h
  have ht := congrArg (fun z : (A ×ˢ I : Set (E × ℝ)) => (z : E × ℝ).2)
    (H.injective h)
  cases b <;> norm_num [aEG] at ht
theorem aaWV
    {E ι : Type*} [Qa E] [T2Space E]
    (A B : ι → Set E) (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (J : (⋃ i, B i) ≃ₜ (⋃ i, B i)) (hJ : Function.Involutive J)
    (hvalue : ∀ i (x : B i),
      (J ⟨x,mem_iUnion.mpr ⟨i,x.property⟩⟩ : E) = beA (H i) x) :
    ∃ (τ : (⋃ i, as0 (H i)) ≃ₜ (⋃ i, as0 (H i)))
      (hτ : Function.Involutive τ),
      (∀ x, τ x ≠ x) ∧
      (∀ x, (τ x : E) = J ⟨x,by
        obtain ⟨i,hi⟩ := mem_iUnion.mp x.property
        exact mem_iUnion.mpr ⟨i,eCw (H i) hi⟩⟩) ∧
      (∀ i (x : A i) (b : Bool),
        (τ ⟨aEG (H i) x b,
          mem_iUnion.mpr ⟨i,⟨(x,b),rfl⟩⟩⟩ : E) = aEG (H i) x (!b)) ∧
      Qf (bGY.projection τ hτ) ∧
      (∀ x, bGY.projection τ hτ ⁻¹'
        {bGY.projection τ hτ x} = {x,τ x}) := by
  let C := ⋃ i, as0 (H i)
  have hCB : C ⊆ ⋃ i, B i := iUnion_mono (fun i => eCw (H i))
  have hmap (x : (⋃ i, B i : Set E)) (hx : (x : E) ∈ C) : (J x : E) ∈ C := by
    obtain ⟨i,⟨z,hzx⟩⟩ := mem_iUnion.mp hx
    have hxx : x = ⟨aEG (H i) z.1 z.2,
        mem_iUnion.mpr ⟨i,(aEG (H i) z.1 z.2).property⟩⟩ := Subtype.ext hzx.symm
    rw [hxx,hvalue,qZd]
    exact mem_iUnion.mpr ⟨i,⟨(z.1,!z.2),rfl⟩⟩
  have hiff (x : (⋃ i, B i : Set E)) : (x : E) ∈ C ↔ (J x : E) ∈ C := by
    refine ⟨hmap x,fun hx => ?_⟩
    simpa only [hJ x] using hmap (J x) hx
  let τ : C ≃ₜ C := J.aqz hCB hCB hiff
  have kgD (x : C) : (τ x : E) = J ⟨x,hCB x.property⟩ := rfl
  have hτ : Function.Involutive τ := by
    intro x
    apply Subtype.ext
    change (J (J ⟨x,hCB x.property⟩) : E) = x
    rw [hJ]
  have rP (i : ι) (x : A i) (b : Bool) :
      (τ ⟨aEG (H i) x b,mem_iUnion.mpr ⟨i,⟨(x,b),rfl⟩⟩⟩ : E) =
        aEG (H i) x (!b) := by
    rw [kgD,hvalue,qZd]
  have hfree (x : C) : τ x ≠ x := by
    obtain ⟨i,⟨z,hzx⟩⟩ := mem_iUnion.mp x.property
    intro h
    have hx : x = ⟨aEG (H i) z.1 z.2,mem_iUnion.mpr ⟨i,⟨z,rfl⟩⟩⟩ :=
      Subtype.ext hzx.symm
    have hh := congrArg (fun y : C => (y : E)) h
    rw [hx,rP] at hh
    exact qYW (H i) z.1 z.2 (Subtype.ext hh)
  refine ⟨τ,hτ,hfree,kgD,rP,
    bGY.kdS τ hτ hfree,?_⟩
  intro x
  ext y
  exact bGY.clW τ hτ y x
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
noncomputable section
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
def bKb (t : I) : I :=
  ⟨1/4+(t : ℝ)/2,by constructor <;> nlinarith [t.property.1,t.property.2]⟩
theorem iQc (t : I) : (bKb t : ℝ) ∈ Icc (1/4 : ℝ) (3/4) := by
  change 1/4+(t : ℝ)/2 ∈ _
  constructor <;> nlinarith [t.property.1,t.property.2]
theorem qY1 (b : Bool) (t : I) :
    (afQ b t : ℝ) ∈ Icc (1/4 : ℝ) (3/4) ↔ (t : ℝ) ∈ Icc (1/4 : ℝ) (3/4) := by
  cases b
  · rfl
  · change (1-(t : ℝ) ∈ Icc (1/4 : ℝ) (3/4)) ↔ _
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
def a56 {E : Type*} (A : Set E) (x : (A ×ˢ I : Set (E × ℝ))) :
    (A ×ˢ I : Set (E × ℝ)) :=
  ⟨((x : E × ℝ).1,bKb ⟨(x : E × ℝ).2,x.property.2⟩),x.property.1,(bKb _).property⟩
def akL {E F : Type*} [Qa E] [Qa F]
    {A : Set E} {B : Set F} (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) : Set F :=
  range (fun x => (H (a56 A x) : F))
theorem bul {E F : Type*} [Qa E] [Qa F]
    {A : Set E} {B : Set F} (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) : akL H ⊆ B := by
  rintro _ ⟨x,rfl⟩
  exact (H _).property
theorem kgv {E F : Type*} [Qa E] [Qa F]
    {A : Set E} {B : Set F} (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (x : B) :
    (x : F) ∈ akL H ↔ (H.symm x : E × ℝ).2 ∈ Icc (1/4 : ℝ) (3/4) := by
  constructor
  · rintro ⟨y,hy⟩
    have he : H (a56 A y) = x := Subtype.ext hy
    rw [←he,H.symm_apply_apply]
    exact iQc ⟨(y : E × ℝ).2,y.property.2⟩
  · intro hx
    let z := H.symm x
    let t : I := ⟨2*(z : E × ℝ).2-1/2,by constructor <;> dsimp [z] <;> linarith [hx.1,hx.2]⟩
    let y : (A ×ˢ I : Set (E × ℝ)) := ⟨((z : E × ℝ).1,t),z.property.1,t.property⟩
    have hy : a56 A y = z := by
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · change 1/4+(2*(z : E × ℝ).2-1/2)/2 = (z : E × ℝ).2
        ring
    exact ⟨y,congrArg Subtype.val ((congrArg H hy).trans (H.apply_symm_apply x))⟩
theorem aaWd
    {E F : Type*} [Qa E] [Qa F]
    {A : Set E} {B B₀ B₁ : Set F} (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B)
    (h₀ : ∀ x, (H x : F) ∈ B₀ ↔ (x : E × ℝ).2 = 0)
    (h₁ : ∀ x, (H x : F) ∈ B₁ ↔ (x : E × ℝ).2 = 1) :
    Disjoint (akL H) (B₀ ∪ B₁) := by
  apply disjoint_left.mpr
  rintro x ⟨y,rfl⟩ (hx | hx)
  · have hh := (h₀ _).mp hx
    have hm := iQc ⟨(y : E × ℝ).2,y.property.2⟩
    change (bKb _ : ℝ) = 0 at hh
    linarith [hm.1]
  · have hh := (h₁ _).mp hx
    have hm := iQc ⟨(y : E × ℝ).2,y.property.2⟩
    change (bKb _ : ℝ) = 1 at hh
    linarith [hm.2]
theorem qYA
    {E F : Type*} [Qg E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Qg F] [NormedSpace ℝ F]
    {A : Set E} {B : Set F} (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (hH : H.f8) :
    ∃ C : (A ×ˢ I : Set (E × ℝ)) ≃ₜ akL H, C.f8 ∧
      ∀ x, (C x : F) = H (a56 A x) := by
  obtain ⟨f,hf,aeh⟩ := hH
  obtain ⟨K,hK,hKs,hKf⟩ := hf
  let q : (E × ℝ) →ᴬ[ℝ] (E × ℝ) :=
    ((ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap).prod
      (ContinuousAffineMap.const ℝ (E × ℝ) (1/4 : ℝ) +
        (1/2 : ℝ) • (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap)
  have hq (x : (A ×ˢ I : Set (E × ℝ))) : q x = (a56 A x : E × ℝ) := by
    apply Prod.ext
    · rfl
    · change 1/4+(1/2)* (x : E × ℝ).2 = 1/4+(x : E × ℝ).2/2
      ring
  have aMB : MapsTo q (A ×ˢ I) (A ×ˢ I) := by
    intro x hx
    rw [hq ⟨x,hx⟩]
    exact (a56 A ⟨x,hx⟩).property
  have akv : fF q (A ×ˢ I) :=
    ⟨K,hK,hKs,K.wY q⟩
  have hcomp : fF (f ∘ q) (A ×ˢ I) :=
    (show fF f (A ×ˢ I) from ⟨K,hK,hKs,hKf⟩).comp akv aMB
  have hval (x : (A ×ˢ I : Set (E × ℝ))) : (f ∘ q) x = (H (a56 A x) : F) := by
    rw [Function.comp_apply,hq,←aeh]
  have hinj : InjOn (f ∘ q) (A ×ˢ I) := by
    intro x hx y hy he
    have ht := H.injective (Subtype.ext ((hval ⟨x,hx⟩).symm.trans (he.trans (hval ⟨y,hy⟩))))
    have hp := congrArg (fun x : (A ×ˢ I : Set (E × ℝ)) => (x : E × ℝ)) ht
    apply Prod.ext
    · have hh := congrArg (fun z : E × ℝ => z.1) hp
      exact hh
    · have hh := congrArg Prod.snd hp
      change 1/4+x.2/2 = 1/4+y.2/2 at hh
      linarith
  have himage : (f ∘ q) '' (A ×ˢ I) = akL H := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,(hval _).symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x,x.property,hval x⟩
  have hex := hcomp.akI hinj
  rw [himage] at hex
  obtain ⟨C,hC,hCv⟩ := hex
  exact ⟨C,hC,fun x => (hCv x).trans (hval x)⟩
end PoincareMT.aY.aeQ
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "C32" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
local notation "Q0" => afz.trans ahg
theorem ab80
    {ι : Type*} (e : ι → Qb X0 V3)
    (phi psi : C(H0, H0)) {R A : Set X0}
    (heR : j3 e R) (hA : Qe A) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 psi x = q5 phi x)
    {theta other : C0} (hne : theta ≠ other)
    (hreg : bEk e R phi theta)
    {a b : ℝ}
    (hN : j3 e (R ∩ wM psi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (R ∩ wM psi ⁻¹' AddCircle.nV p a b) =
      ((R ∩ wM psi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ wM psi ⁻¹' {theta}) ∪
          (R ∩ wM psi ⁻¹' {other})))
    (hcover : Qf (bnJ phi (frontier R) theta))
    {S : Set X0} (hS : S ⊆ R ∩ wM psi ⁻¹' {theta})
    (xO : ∀ x ∈ S, connectedComponentIn
      (R ∩ wM psi ⁻¹' {theta}) x = S)
    (H : Ann ≃ₜ S)
    (hmark : ∀ z : Ann, depth 8 (z : ℝ × ℝ) = -1 ∨ depth 8 (z : ℝ × ℝ) = 1 ↔
      (H z : X0) ∈ frontier R)
    {cut alpha beta : ℝ} (aal : cut < alpha) (e5c : alpha < beta)
    (aam : beta < cut + p)
    (hR : R ⊆ rG psi ⁻¹' AddCircle.nV p alpha beta)
    (bex : frontier R ⊆ rG psi ⁻¹' {(alpha : C0), (beta : C0)}) :
    ∃ (f : C(Ann, unitInterval × C0)) (label : Bool → Bool) (g : C(C32, C0)),
      (∀ z : Ann, (f z).2 = (Q0 (q5 psi (H z))).1.1) ∧
      (∀ z : Ann, (((beta - alpha) * ((f z).1 : ℝ) + alpha : ℝ) : C0) =
        rG psi (H z)) ∧
      (∀ side : Bool, ∀ z : C32, f (dO.ab3 side z) =
        (if label side then 1 else 0,
          (Q0 (q5 psi (H (dO.ab3 side z)))).1.1)) ∧
      (∀ z : C32, g z =
        (Q0 (q5 psi (H (dO.ab3 false z)))).1.1) ∧
      Qf g ∧
      (∀ side : Bool, Qf (fun z : C32 => (f (dO.ab3 side z)).2)) ∧
      ∃ cdu : C32 ≃ₜ C32, ∃ L : (ContinuousMap.id C32).Homotopy (cdu : C(C32, C32)),
        ∀ t z, g (L (t, z)) = (f (dO.axd (t, z))).2 := by
  obtain ⟨f, label, hf, hnormal, ae0⟩ :=
    ab7m psi aal e5c aam hR bex
      (fun _ hx => (hS hx).1) H hmark
  have apy (side : Bool) :
      Qf (fun z : C32 => (f (dO.ab3 side z)).2) := by
    simp only [hf]
    exact ab81 e phi psi heR hA hAR
      nT hne hreg hN cW hcover hS xO H hmark side
  let g : C(C32, C0) := ⟨fun z => (f (dO.ab3 false z)).2,
    (f.continuous.comp (dO.b3t false)).snd⟩
  let q : C(unitInterval × C32, C0) :=
    ⟨fun z => (f (dO.axd z)).2,
      (f.continuous.comp dO.axd.continuous).snd⟩
  have hzero (z : C32) : q (0, z) = g z := by
    change (f (dO.axd (0, z))).2 = _
    rw [dO.dtM]
    rfl
  have hone : Qf (fun z => q (1, z)) := by
    simpa only [q, ContinuousMap.coe_mk, dO.dJ6] using apy true
  obtain ⟨cdu, L, hlift⟩ := IsCoveringMap.ab8X
    (by norm_num : 0 < 4 * (8 : ℝ)) (by norm_num : 0 < p) (apy false) q hzero hone
  exact ⟨f, label, g, hf, hnormal, ae0, fun z => hf _, apy false, apy,
    cdu, L, hlift⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Ann" => m9 8 1
local notation "Q0" => afz.trans ahg
noncomputable def bw4 (alpha beta : ℝ) (theta : C0) :
    C(unitInterval × C0, X0) :=
  ⟨fun z => (Q0).symm ((z.2, theta), (((beta - alpha) * (z.1 : ℝ) + alpha : ℝ) : C0)),
    (Q0).symm.continuous.comp
      ((continuous_snd.prodMk continuous_const).prodMk
        ((AddCircle.continuous_mk' p).comp
          ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).add continuous_const)))⟩
theorem c52
    (alpha beta : ℝ) (theta : C0) (z : unitInterval × C0) :
    Q0 (bw4 alpha beta theta z) =
      ((z.2, theta), (((beta - alpha) * (z.1 : ℝ) + alpha : ℝ) : C0)) :=
  (Q0).apply_symm_apply _
noncomputable def rs6
    {f c : C(Ann, unitInterval × C0)} (H : f.HomotopyRel c dO.bpH)
    (theta : C0) (alpha beta : ℝ) :
    ((bw4 alpha beta theta).comp f).HomotopyRel
      ((bw4 alpha beta theta).comp c) dO.bpH :=
  H.compContinuousMap (bw4 alpha beta theta)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
local notation "Q0" => afz.trans ahg
theorem aa8.ab7r
    {ι κ : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {cut alpha beta theta : ℝ}
    (ha : cut < alpha) (hb : beta < cut + p) (lX : theta ∈ Icc alpha beta)
    (j : (ℝ × ℝ) → X0) (hj : e5 e j Ann)
    (abC : ∀ z : Ann, (Q0 (q5 phi (j z))).2 ∈
      AddCircle.nV p alpha beta)
    (lW : ∀ side : Bool, ∀ z : Circle,
      (Q0 (q5 phi (j (dO.ab3 side z)))).2 = (theta : C0)) :
    let u : C(Ann, X0) := ⟨fun z => q5 phi (j z),
      (q5 phi).continuous.comp hj.continuousOn.domRestrict⟩
    e5 d
      (cp6 theta ∘ q5 phi ∘ j) Ann ∧
      ∃ H : u.HomotopyRel ((cp6 theta).comp u) dO.bpH,
        (∀ t z, (Q0 (H (t, z))).1 = (Q0 (u z)).1) ∧
        (∀ t z, (Q0 (H (t, z))).2 ∈ AddCircle.nV p alpha beta) ∧
        ∀ z, (Q0 (H (1, z))).2 = (theta : C0) := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  intro u
  obtain ⟨R, D, U01, U23, W, K, _, hD, j5D, hU23, _, hK, hKs, _⟩ :=
    ab7t (by norm_num : (0 : ℝ) < 1) (by norm_num : 4 * (1 : ℝ) < 8)
  have iJL : K.faces.Finite := by
    rw [hK, j5D, hU23]
    exact ((hD 0).1.union (hD 1).1).union ((hD 2).1.union (hD 3).1)
  have cpG : e5 d
      (fun z => q5 phi (j z)) Ann := by
    simpa only [hKs] using jw.cWY K iJL
      (by simpa only [hKs] using hj)
  refine ⟨hd.kpI theta cpG, ?_⟩
  let f : C(Ann, (C0 × C0) × C0) := ⟨fun z => Q0 (u z), (Q0).continuous.comp u.continuous⟩
  obtain ⟨T, hT⟩ := AddCircle.kpR p
    ha hb lX f abC
  let H : u.HomotopyRel ((cp6 theta).comp u) dO.bpH := {
    toFun := fun z => (Q0).symm (T z)
    continuous_toFun := (Q0).symm.continuous.comp T.continuous_toFun
    map_zero_left := by
      intro z
      rw [T.apply_zero]
      exact (Q0).symm_apply_apply (u z)
    map_one_left := by intro z; rw [T.apply_one]; rfl
    prop' := by
      intro t z hz
      have zW : (f z).2 = (theta : C0) := by
        rcases hz with ⟨w, rfl⟩ | ⟨w, rfl⟩
        · exact lW false w
        · exact lW true w
      change (Q0).symm (T (t, z)) = u z
      rw [T.eq_fst t zW]
      exact (Q0).symm_apply_apply (u z) }
  have jU (t : unitInterval) (z : Ann) : Q0 (H (t, z)) = T (t, z) :=
    (Q0).apply_symm_apply _
  refine ⟨H, ?_, ?_, ?_⟩
  · intro t z
    rw [jU]
    exact (hT t z).1
  · intro t z
    rw [jU]
    exact (hT t z).2.1
  · intro z
    rw [H.apply_one]
    exact congrArg Prod.snd (gdb theta (u z))
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Ann" => m9 8 1
local notation "Q0" => afz.trans ahg
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem ab67
    (u v : C(Ann, X0)) {cut alpha beta : ℝ}
    (aal : cut < alpha) (_hab : alpha ≤ beta) (aam : beta < cut + p)
    (hu : ∀ z : Ann, (Q0 (u z)).2 ∈ AddCircle.nV p alpha beta)
    (hv : ∀ z : Ann, (Q0 (v z)).2 ∈ AddCircle.nV p alpha beta)
    (w : C(Ann, ℝ))
    (hw : ∀ z : Ann, (w z : C0) = (Q0 (v z)).2 - (Q0 (u z)).2)
    (hzero : ∀ z : Ann, z ∈ dO.bpH → w z = 0) :
    let J := AddCircle.openPartialHomeomorphCoe p cut
    ∀ z : Ann,
      w z = J.symm ((Q0 (v z)).2) - J.symm ((Q0 (u z)).2) ∧
        J.symm ((Q0 (u z)).2) + w z ∈ Icc alpha beta := by
  intro J
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  let : PreconnectedSpace Ann := dO.axd.surjective.denseRange.preconnectedSpace
    dO.axd.continuous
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
  let U : C(Ann, ℝ) := ⟨fun z => J.symm ((Q0 (u z)).2),
    J.continuousOn_symm.comp_continuous ((Q0).continuous.comp u.continuous).snd
      (fun z => htarget _ (hu z))⟩
  let V : C(Ann, ℝ) := ⟨fun z => J.symm ((Q0 (v z)).2),
    J.continuousOn_symm.comp_continuous ((Q0).continuous.comp v.continuous).snd
      (fun z => htarget _ (hv z))⟩
  let D : C(Ann, ℝ) := w - (V - U)
  have hD (z : Ann) : (D z : C0) = 0 := by
    change ((w z - (V z - U z) : ℝ) : C0) = 0
    rw [AddCircle.coe_sub, AddCircle.coe_sub, hw z]
    change (Q0 (v z)).2 - (Q0 (u z)).2 -
      (((J.symm ((Q0 (v z)).2) : ℝ) : C0) - ((J.symm ((Q0 (u z)).2) : ℝ) : C0)) = 0
    rw [(hlift _ (hv z)).2, (hlift _ (hu z)).2, sub_self]
  let z0 : Ann := dO.ab3 false 0
  have hz0 : z0 ∈ dO.bpH := Or.inl ⟨0, rfl⟩
  have dAZ : (Q0 (v z0)).2 = (Q0 (u z0)).2 := by
    have h := hw z0
    rw [hzero z0 hz0, AddCircle.coe_zero] at h
    exact sub_eq_zero.mp h.symm
  have hD0 : D z0 = 0 := by
    change w z0 - (J.symm ((Q0 (v z0)).2) - J.symm ((Q0 (u z0)).2)) = 0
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
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "E3" => ((ℝ × ℝ) × ℝ)
theorem rsC
    {u v a b alpha beta : ℝ}
    (huv : u < v) (hab : a < b) (aal : alpha < beta) :
    ∃ H : sphere (0 : V3) 1 ≃ₜ frontier ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta),
      H.f8 := by
  classical
  have hpair := ((aa2 huv).prod
    (aa2 hab)).prod (aa2 aal)
  have cW := hpair.aGR rfl
  rw [← cW] at hpair
  let c : E3 ≃L[ℝ] V3 := ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  obtain ⟨H, hH, bDZ⟩ := hpair.aXz c
  have hmem (z : closedBall (0 : V3) 1) :
      (z : V3) ∈ sphere (0 : V3) 1 ↔
      (H.symm z : E3) ∈ frontier ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta) := by
    have h := bDZ (H.symm z)
    rw [H.apply_symm_apply, frontier_closedBall _ one_ne_zero] at h
    exact h.symm
  have hb : frontier ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta) ⊆
      ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta) :=
    ((isClosed_Icc.prod isClosed_Icc).prod isClosed_Icc).frontier_subset
  obtain ⟨J, hJ, hJS⟩ := a2d (ι := Fin 3)
  exact ⟨H.symm.aqz sphere_subset_closedBall hb hmem,
    hH.symm.aqz sphere_subset_closedBall hb hmem J hJ hJS⟩
theorem ab5C
    {u v a b alpha beta : ℝ}
    (huv : u < v) (hab : a < b) (aal : alpha < beta) :
    SimplyConnectedSpace (frontier ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta)) := by
  obtain ⟨H, _⟩ := rsC huv hab aal
  let : SimplyConnectedSpace (sphere (0 : V3) 1) := ftt.1
  exact H.symm.toHomotopyEquiv.simplyConnectedSpace
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
theorem ab5W
    {ι κ : Type*} {e : ι → Qb X0 V3}
    {d : κ → Qb X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {N : Set X0} (he : j3 e N) (hN : Qe N) (hne : N.Nonempty)
    {u v a b alpha beta : ℝ} (huv : u < v) (hab : a < b) (aal : alpha < beta)
    (apq : v < u + p) (kJ : b < a + p) (fO : beta < alpha + p)
    (aCm : C(frontier N, frontier ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta)))
    (hvalue : ∀ x : frontier N, Q0 (q5 phi x) =
      (((((aCm x : (ℝ × ℝ) × ℝ).1.1) : C0),
        (((aCm x : (ℝ × ℝ) × ℝ).1.2) : C0)),
        (((aCm x : (ℝ × ℝ) × ℝ).2) : C0)))
    (hinj : IsLocallyInjective (fun x : frontier N => q5 phi x)) :
    Qf aCm := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  obtain ⟨s, A, HB, j, lift, _, hj, aOM, hlift, i05⟩ :=
    rsv hd jw he hN hne
      huv hab aal apq kJ fO aCm hvalue
  have hlocal : IsLocallyInjective aCm := by
    intro x
    obtain ⟨U, hU, hxU, hi⟩ := hinj x
    refine ⟨U, hU, hxU, ?_⟩
    intro y hy z hz hyz
    apply hi hy hz
    apply (Q0).injective
    rw [hvalue y, hvalue z, hyz]
  exact ab5X he
    (rsw huv hab aal) hN HB j hj aOM lift
    (naW hlift)
    aCm i05 hlocal
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.acr
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
local notation "Ann" => m9 8 1
noncomputable def eEs
    {phi : C(H, H)} {a b : ℝ} (hab : a < b) (tO : b < a + p)
    (E : frontier (wQ phi a b) ≃ₜ frontier (wQ (ContinuousMap.id H) a b)) :
    (Q ×ˢ I) ≃ₜ gXK E (m8w a b) :=
  eEr E (kpa a b hab tO)
    (fx6 a b hab tO)
theorem abV9
    {α β : Type*}
    {e : α → Qb X V3} {d : β → Qb X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F : (ContinuousMap.id H).HomotopyRel phi B)
    {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (cW : frontier (wQ phi a b) =
      (wQ phi a b ∩ frontier R) ∪
        (v7 phi (a : C) ∪ v7 phi (b : C)))
    (A : ∀ theta ∈ ({(a : C), (b : C)} : Set C), Ann ≃ₜ v7 phi theta)
    (qA : ∀ theta ∈ ({(a : C), (b : C)} : Set C), (ℝ × ℝ) → X)
    (hqA : ∀ theta lX, e5 e (qA theta lX) Ann)
    (hA : ∀ theta lX (z : Ann), (A theta lX z : X) = qA theta lX z)
    (E : frontier (wQ phi a b) ≃ₜ frontier (wQ (ContinuousMap.id H) a b))
    (hfix : ∀ x : frontier (wQ phi a b), (x : X) ∈ frontier R → (E x : X) = x)
    (zW : ∀ theta lX (x : frontier (wQ phi a b))
      (hx : (x : X) ∈ v7 phi theta),
      (E x : X) = (bw2 theta ((A theta lX).symm ⟨x, hx⟩) : X)) :
    ∃ q : (V2 × ℝ) → X, e5 e q (Q ×ˢ I) ∧
      ∀ z : Q ×ˢ I, (eEs hab (by linarith) E z : X) = q z := by
  obtain ⟨K, hK, hKS⟩ := dvh
    (a := (-1 : ℝ)) (b := 1) (by norm_num)
  have tO : b < a + p := by linarith
  have akv : e5 d (cdo a b) K.space :=
    hKS.symm ▸ abV0 hd a b
  have aCe : MapsTo (cdo a b) K.space
      (frontier (wQ (ContinuousMap.id H) a b)) := by
    intro z hz
    have hz' := hKS.subset hz
    exact m8l a b hab tO
      ⟨hz'.1, mem_univ _⟩
  obtain ⟨q, hq, heq⟩ := rn2
    hd phi jw F ha hab hb cW A qA hqA hA E hfix zW
    K hK (cdo a b) akv aCe
  refine ⟨q, hKS ▸ hq, ?_⟩
  intro z
  exact (heq z (hKS.symm.subset z.property)).symm
theorem abWa
    {α : Type*} (e : α → Qb X V3)
    (phi : C(H, H)) (F : (ContinuousMap.id H).HomotopyRel phi B)
    {a b : ℝ} (hab : a < b) (tO : b < a + p)
    (hN : j3 e (wQ phi a b))
    (hinj : ∀ x : wQ phi a b, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(wQ phi a b, X)) x))
    (E : frontier (wQ phi a b) ≃ₜ frontier (wQ (ContinuousMap.id H) a b))
    (G : (phi.comp (b77 phi a b)).HomotopyRel
      ((b77 (ContinuousMap.id H) a b).comp ⟨E, E.continuous⟩)
      {x | (x : X) ∈ frontier R}) :
    ∃ (j : V2 → X)
      (rim : C(Q, dvj (eEs hab tO E))),
      e5 e j D ∧ Topology.IsEmbedding (fun x : D => j x) ∧
      MapsTo j D (wQ phi a b) ∧ (∀ x : Q, j x = (rim x : X)) ∧
      (∀ x : D, j x ∈ frontier (wQ phi a b) ↔ (x : V2) ∈ Q) ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((dO.acZ.map rim.continuous).map
          (ContinuousMap.inclusion
            (gXJ (eEs hab tO E))).continuous)) ≠ 1 := by
  let : T2Space X := ((Homeomorph.refl (Fin 1 → ℝ)).prodCongr
    (aHc (Fin 2))).isEmbedding.t2Space
  refine abV8 e hN hinj E
    (rod phi F a b E G)
    (kpa a b hab tO)
    (fx6 a b hab tO) ?_
    (roe a b hab tO)
    (abWb a b hab tO)
    (rof a b hab tO)
    (abWc a b hab tO)
  rw [rog]
  exact roh a b hab tO
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.acr
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
local notation "Ann" => m9 8 1
structure eEn {α β : Type*}
    (e : α → Qb X V3)
    (d : β → Qb X V3) (phi : C(H, H)) where
  a : ℝ
  b : ℝ
  gcJ : a ∈ Ioo (p / 4) (p / 3)
  gcK : b ∈ Ioo (2 * p / 3) (3 * p / 4)
  eta : C(H, H)
  support : Set X
  gXI : (ContinuousMap.id H).HomotopyRel eta B
  f3e : Qe support
  dhT : support ⊆ interior R
  mra : ∀ x : H,
    ((aoO (Fin 1) (Fin 2) L).symm x : X) ∉ support → eta x = phi x
  ko8 : aa8 e d (acD (Fin 1) (Fin 2) L eta)
  abWr : Nonempty (phi.HomotopyRel eta B)
  abWs : eta ⁻¹' B = phi ⁻¹' B
  geometry : cxi e eta a b
  rok : ∀ uv ∈ ({(a, b), (b, a + p)} : Set (ℝ × ℝ)),
    alo e (wQ eta uv.1 uv.2)
  annuli : ∀ theta ∈ ({(a : C), (b : C)} : Set C), Ann ≃ₜ v7 eta theta
  parametrizations : ∀ theta ∈ ({(a : C), (b : C)} : Set C), ℝ × ℝ → X
  m8m : ∀ theta (lX : theta ∈ ({(a : C), (b : C)} : Set C)),
    e5 e (parametrizations theta lX) Ann
  m8n : ∀ theta (lX : theta ∈ ({(a : C), (b : C)} : Set C)) (x : Ann),
    (annuli theta lX x : X) = parametrizations theta lX x
  abWt : ∀ theta (lX : theta ∈ ({(a : C), (b : C)} : Set C)) side z,
    (annuli theta lX (dO.ab3 side z) : X) =
      (aU9 eta theta gXI (aQb side)
        (beK side)
        (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p
          (by norm_num) (by norm_num) z) : X)
  abWu : ∀ theta (lX : theta ∈ ({(a : C), (b : C)} : Set C)),
    Nonempty ((dvl eta theta (annuli theta lX)).HomotopyRel
      (dvl (ContinuousMap.id H) theta (bw2 theta))
      dO.bpH)
  roj : ∀ uv ∈ ({(a, b), (b, a + p)} : Set (ℝ × ℝ)),
    ∃ E : ↥(frontier (wQ eta uv.1 uv.2)) ≃ₜ
        ↥(frontier (wQ (ContinuousMap.id H) uv.1 uv.2)),
      (∀ x : frontier (wQ eta uv.1 uv.2),
        (x : X) ∈ frontier R → (E x : X) = x) ∧
      (∀ theta (lX : theta ∈ ({(a : C), (b : C)} : Set C))
        (x : v7 eta theta) (hx : (x : X) ∈ frontier (wQ eta uv.1 uv.2)),
        (E ⟨x, hx⟩ : X) = bw2 theta ((annuli theta lX).symm x)) ∧
      Nonempty ((eta.comp (b77 eta uv.1 uv.2)).HomotopyRel
        ((b77 (ContinuousMap.id H) uv.1 uv.2).comp ⟨E, E.continuous⟩)
        {x | (x : X) ∈ frontier R}) ∧
      ∃ (retract : C(frontier (wQ (ContinuousMap.id H) uv.1 uv.2), Q))
        (j : V2 → X) (rim : C(Q, frontier (wQ eta uv.1 uv.2))),
        e5 e j D ∧ Topology.IsEmbedding (fun x : D => j x) ∧
        MapsTo j D (wQ eta uv.1 uv.2) ∧
        (∀ x : Q, j x = (rim x : X)) ∧
        (∀ x : D, j x ∈ frontier (wQ eta uv.1 uv.2) ↔ (x : V2) ∈ Q) ∧
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((dO.acZ.map rim.continuous).map
            (retract.comp ⟨E, E.continuous⟩).continuous)) ≠ 1
theorem abWq
    {α β : Type*} (e : α → Qb X V3)
    (d : β → Qb X V3)
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (hI : alo e R)
    (F0 : (ContinuousMap.id H).HomotopyRel phi B) :
    Nonempty (eEn e d phi) := by
  classical
  obtain ⟨a, ha, b, hb, eta, K, bh8, hK, hKR, nT, jh, buz, hB,
      geometry, hirr, csG⟩ :=
    abWv e d hd phi jw hI F0
  have abWw : ∀ theta ∈ ({(a : C), (b : C)} : Set C),
      ∃ (A : Ann ≃ₜ v7 eta theta) (q : ℝ × ℝ → X),
        e5 e q Ann ∧ (∀ x : Ann, (A x : X) = q x) ∧
        (∀ side z, (A (dO.ab3 side z) : X) =
          (aU9 eta theta bh8 (aQb side)
            (beK side)
            (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p
              (by norm_num) (by norm_num) z) : X)) ∧
        Nonempty ((dvl eta theta A).HomotopyRel
          (dvl (ContinuousMap.id H) theta (bw2 theta))
          dO.bpH) := by
    intro theta lX
    rcases lX with rfl | rfl
    · exact csG a (Or.inl rfl)
    · exact csG b (Or.inr rfl)
  choose A q hq hA hmarks hhom using abWw
  have ha0 : 0 < a := by linarith [ha.1]
  have hab : a < b := by linarith [ha.2, hb.1]
  have hbp : b < p := by linarith [hb.2]
  refine ⟨{
    a := a, b := b, gcJ := ha, gcK := hb
    eta := eta, support := K, gXI := bh8
    f3e := hK, dhT := hKR, mra := nT
    ko8 := jh, abWr := buz, abWs := hB
    geometry := geometry, rok := hirr
    annuli := A, parametrizations := q, m8m := hq
    m8n := hA, abWt := hmarks, abWu := hhom
    roj := ?_ }⟩
  intro uv huv
  have aQt : ({(uv.1 : C), (uv.2 : C)} : Set C) = {(a : C), (b : C)} := by
    rcases huv with rfl | rfl
    · rfl
    · simp only [AddCircle.coe_add_period]
      exact pair_comm _ _
  let Auv : ∀ theta ∈ ({(uv.1 : C), (uv.2 : C)} : Set C),
      Ann ≃ₜ v7 eta theta := fun theta lX => A theta (aQt ▸ lX)
  have abWx : ∀ theta (lX : theta ∈ ({(uv.1 : C), (uv.2 : C)} : Set C)),
      ∀ side z, (Auv theta lX (dO.ab3 side z) : X) =
        (aU9 eta theta bh8 (aQb side)
          (beK side)
          (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p
            (by norm_num) (by norm_num) z) : X) := fun theta lX => hmarks theta _
  have abWy : ∀ theta (lX : theta ∈ ({(uv.1 : C), (uv.2 : C)} : Set C)),
      Nonempty ((dvl eta theta (Auv theta lX)).HomotopyRel
        (dvl (ContinuousMap.id H) theta (bw2 theta))
        dO.bpH) := fun theta lX => hhom theta _
  have hc : ∃ c : ℝ, c < uv.1 ∧ uv.1 < uv.2 ∧ uv.2 < c + p := by
    rcases huv with rfl | rfl
    · exact ⟨0, ha0, hab, by simpa using hbp⟩
    · refine ⟨(a + b) / 2, ?_, ?_, ?_⟩ <;> dsimp <;> linarith
  obtain ⟨c, hca, e4H, hvc⟩ := hc
  obtain ⟨E, cJT, gXM, abWz, disks⟩ :=
    abWA e eta bh8 hca e4H hvc
      (geometry.domains uv huv)
      (geometry.rnP bh8 ha0 hab hbp uv huv)
      (geometry.frontiers uv huv) Auv abWx abWy
  refine ⟨E, cJT, ?_, abWz, disks⟩
  intro theta lX x hx
  exact gXM theta (aQt.symm ▸ lX) x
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
theorem acwK
    {X ι κ : Type*} [MetricSpace X] [Finite κ]
    {e : ι → Qb X V3} {R O F : Set X}
    (hR : Qe R) (he : j3 e R) (hO : IsOpen O)
    (i1G : O ∩ frontier R ⊆ F)
    (J : SimplicialComplex ℝ P2) (hJ : J.faces.Finite)
    {T₀ Q₀ D₀ E₀ U₀ H₀ D₁ E₁ U₁ S₁ Q₁ H₁ : Set P2}
    {c₀ c₁ : P2 → P2} {f₀ f₁ : P2 → X} {τ : C3 → X}
    (hT₀ : c8 P2 T₀ Q₀)
    (hD₀ : c8 P2 D₀ (U₀ ∪ c₀ '' arm 0))
    (hE₀ : c8 P2 E₀ ((E₀ ∩ Q₀) ∪ c₀ '' arm 0))
    (hU₀ : c8 ℝ U₀ {c₀ (0, 0), c₀ (1, 0)})
    (cww : D₀ ∩ Q₀ = U₀) (a5N : D₀ ∪ E₀ = T₀)
    (cLX : D₀ ∩ E₀ = c₀ '' arm 0)
    (hD₁ : c8 P2 D₁ (U₁ ∪ c₁ '' arm 0))
    (egS : D₁ ∩ Q₁ = U₁)
    (a8F : S₁ ⊆ E₁ ∪ D₁) (c4M : E₁ ∩ D₁ = c₁ '' arm 0)
    (hc₀ : fF c₀ source) (hi₀ : InjOn c₀ source)
    (hc₁ : fF c₁ source) (hi₁ : InjOn c₁ source)
    (cSC : MapsTo c₀ source J.space) (cL1 : MapsTo c₁ source S₁)
    (dgD : ∀ p ∈ source, c₀ p ∈ Q₀ ↔ p.1 = 0 ∨ p.1 = 1)
    (e1A : ∀ p ∈ source, c₁ p ∈ Q₁ ↔ p.1 = 0 ∨ p.1 = 1)
    (bRV : c₀ '' aow false ⊆ E₀) (bHG : c₁ '' aow true ⊆ D₁)
    (hS₁ : Qe S₁) (hE₁ : Qe E₁)
    (e1B : J.space ⊆ T₀) (dIn : D₀ ⊆ J.space) (cL2 : D₁ ⊆ S₁)
    (dIo : Disjoint D₀ H₀) (ft3 : Disjoint (c₀ '' source) H₀)
    (dtI : Disjoint D₁ H₁)
    (hf₀ : e5 e f₀ J.space) (hf₁ : e5 e f₁ S₁)
    (bQT : InjOn f₀ J.space) (bK5 : InjOn f₁ S₁)
    (b3l : MapsTo f₀ J.space R) (b7M : MapsTo f₁ S₁ R)
    (e1x : MapsTo f₀ D₀ O) (e1y : MapsTo f₁ D₁ O)
    (hp₀ : ∀ x ∈ J.space, f₀ x ∈ frontier R ↔ x ∈ Q₀ ∪ H₀)
    (hp₁ : ∀ x ∈ S₁, f₁ x ∈ frontier R ↔ x ∈ Q₁ ∪ H₁)
    (aZ8 : MapsTo f₀ (J.space ∩ Q₀) F)
    (cL3 : ∀ x ∈ D₁, f₁ x ∈ f₀ '' J.space → x ∈ c₁ '' arm 0)
    (hτ : e5 e τ iG) (hτi : InjOn τ iG)
    (hτR : MapsTo τ iG R) (hτO : MapsTo τ iG O)
    (a4U : ∀ z ∈ iG, τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1)
    (ba4 : ∀ z ∈ iG, τ z ∈ f₀ '' J.space ↔ z.1.2 = -z.1.1)
    (a5v : ∀ z ∈ iG, τ z ∈ f₁ '' S₁ ↔ z.1.2 = z.1.1)
    (cLF : ∀ p ∈ source, f₀ (c₀ p) = τ ((p.2, -p.2), p.1))
    (dtH : ∀ p ∈ source, f₁ (c₁ p) = τ ((p.2, p.2), p.1))
    (pieces : κ → Set P2) (hclosed : ∀ i, IsClosed (pieces i))
    (hdis : Pairwise (fun i j ↦ Disjoint (pieces i) (pieces j)))
    (aiE : ⋃ i, pieces i = J.space ∩ f₀ ⁻¹' (f₁ '' S₁))
    (hconn : ∀ i, IsConnected (pieces i)) :
    ∃ k : P2 → X, e5 e k J.space ∧
      IsEmbedding (fun x : J.space ↦ k x) ∧ MapsTo k J.space R ∧
      EqOn k f₀ (J.space ∩ H₀) ∧ MapsTo k (J.space ∩ Q₀) F ∧
      (∀ x ∈ J.space, k x ∈ frontier R ↔ x ∈ Q₀ ∪ H₀) ∧
      J.space ∩ k ⁻¹' (f₁ '' S₁) ⊆ J.space ∩ f₀ ⁻¹' (f₁ '' S₁) ∧
      EqOn k f₀ (J.space ∩ k ⁻¹' (f₁ '' S₁)) ∧
      Nat.card (ConnectedComponents (J.space ∩ k ⁻¹' (f₁ '' S₁) : Set P2)) <
        Nat.card (ConnectedComponents (J.space ∩ f₀ ⁻¹' (f₁ '' S₁) : Set P2)) ∧
      ∃ W : Set X, IsOpen W ∧ (f₁ '' S₁) ∩ (k '' J.space) ⊆ W ∧
        ∀ z ∈ W, z ∈ k '' J.space ↔ z ∈ f₀ '' J.space := by
  obtain ⟨N, C, U, V, g, hN, hC, hNS, hcover, agh, hNH, a3i,
    hg, hgi, hgR, hgO, a5W, e1z, eCl, aQQ⟩ :=
    acwM hR he hO hT₀ hD₀ hE₀ hU₀ cww
      a5N cLX hD₁ egS a8F c4M hc₀ hi₀ hc₁ hi₁ cSC cL1
      dgD e1A bRV bHG (J.adC hJ) hS₁ hE₁ e1B dIn cL2
      dIo ft3 dtI hf₀ hf₁ bQT bK5 b3l b7M e1x e1y hp₀ hp₁ cL3
      hτ hτi hτR hτO a4U ba4 a5v cLF dtH
  have h00 : ((0, 0) : P2) ∈ source := by norm_num [source]
  have hcenter : c₀ (0, 0) ∈ c₀ '' arm 0 := ⟨(0, 0), by norm_num [arm], rfl⟩
  have hvalue : f₁ (c₁ (0, 0)) = f₀ (c₀ (0, 0)) := by
    rw [cLF _ h00, dtH _ h00]
    simp
  have iPb : ((J.space ∩ f₀ ⁻¹' (f₁ '' S₁)) \ C).Nonempty :=
    ⟨c₀ (0, 0), ⟨cSC h00, ⟨c₁ (0, 0), cL1 h00, hvalue⟩⟩, (a3i hcenter).2⟩
  obtain ⟨k, hk, _, hke, hkN, hkC, aMM, rBs, dgC⟩ :=
    qUm he.compatible J hJ hN hC hNS
      hcover agh hf₀ bQT hg hgi a5W eCl e1z pieces hclosed hdis aiE hconn iPb
  obtain ⟨hkR, hkH, aRx, hkF⟩ := acwO hcover hNH hkN hkC
    b3l hgR hgO hp₀ aQQ aZ8 i1G
  refine ⟨k, hk, hke, hkR, hkH, hkF, aRx, ?_, ?_, dgC, ?_⟩
  · exact rBs.subset.trans inter_subset_left
  · intro x hx
    have hxc := rBs.subset hx
    exact hkC ⟨hxc.1.1, hxc.2⟩
  · exact acwP hN hNS hcover agh hf₀ bQT
      hg a5W e1z aMM
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Rect" => (I ×ˢ I : Set P2)
local notation "Ann" => m9 8 1
theorem dKp.aci9
    {X ι : Type*} [Qa X] [T2Space X]
    {e : ι → Qb X V3} {Q : Set X} {center : Set P2}
    {c g : P2 → P2} {f : P2 → X}
    (M : dKp c f Q center)
    (hf : e5 e f Ann) (hfi : InjOn f Ann)
    (hg : fF g Rect) (d0v : BijOn g Rect M.carrier)
    (fq : g '' frontier Rect = frontier M.carrier) :
    e5 e (f ∘ g) Rect ∧ IsEmbedding (fun x : Rect => f (g x)) ∧
      MapsTo (f ∘ g) Rect Q ∧
      (∀ x ∈ Rect, f (g x) ∈ frontier Q ↔ x ∈ frontier Rect) := by
  have cQO : frontier Rect ⊆ Rect :=
    (isClosed_Icc.prod isClosed_Icc).frontier_subset
  have aQQ (x : P2) (hx : x ∈ Rect) :
      g x ∈ frontier M.carrier ↔ x ∈ frontier Rect := by
    rw [← fq]
    exact d0v.2.1.mem_image_iff cQO hx
  have hk : e5 e (f ∘ g) Rect := by
    have hg' := hg
    obtain ⟨K,hK,hKs,_⟩ := hg'
    exact hKs ▸ hf.afH K hK (hKs.symm ▸ hg)
      (fun x hx => M.ejW (d0v.1 (hKs.subset hx)))
  have hki : InjOn (f ∘ g) Rect := fun x hx y hy hxy =>
    d0v.2.1 hx hy (hfi (M.ejW (d0v.1 hx))
      (M.ejW (d0v.1 hy)) hxy)
  let : CompactSpace Rect := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  refine ⟨hk,?_,fun x hx => M.ndB (d0v.1 hx),?_⟩
  · exact (hk.continuousOn.domRestrict.isClosedEmbedding
      (fun x y hxy => Subtype.ext (hki x.property y.property hxy))).isEmbedding
  · intro x hx
    exact (M.proper _ (d0v.1 hx)).trans (aQQ x hx)
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aht
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem af0.aclb
    {X ι : Type*} [Qa X] [T2Space X]
    {e : ι → Qb X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qe R) (hI : alo e R)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    alo e (R \ U.map '' akT r) :=
  hI.acla
    (af0.i1Z U hR hI.1 hr hr1)
    (af0.aclc U hr hr1.le).isPreconnected
    (af0.acld U hr hr1.le)
end PoincareMT.aY.dO.Annuli.aht
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bgt
open aht aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
variable {X ι : Type*} [Qa X] [T2Space X]
  {e : ι → Qb X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
def gY8 (U : af0 e R W S T C D f₀ f₁) : C3 → X := U.map
theorem i2o (U : af0 e R W S T C D f₀ f₁)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    e5 e (gY8 U) (bbB r ×ˢ I) ∧
      IsEmbedding (fun p : bbB r ×ˢ I => gY8 U p) ∧
      MapsTo (gY8 U) (bbB r ×ˢ I) R ∧
      gY8 U '' (bbB r ×ˢ I) = U.map '' aS6 r ∧
      (∀ p ∈ bbB r ×ˢ I, gY8 U p ∈ frontier R ↔ p.2 = 0 ∨ p.2 = 1) := by
  have hsub := bHl hr1
  have hPL := (aht.af0.ej0 U hr hr1).1
  let : CompactSpace (aS6 r) :=
    isCompact_iff_compactSpace.mp (i19 r)
  have hinj : InjOn (gY8 U) (bbB r ×ˢ I) := by
    intro p hp q hq hpq
    exact congrArg Subtype.val (U.embedding.injective
      (a₁ := ⟨p,hsub hp⟩) (a₂ := ⟨q,hsub hq⟩) hpq)
  refine ⟨hPL,(hPL.continuousOn.domRestrict.isClosedEmbedding
    (fun p q h => Subtype.ext (hinj p.property q.property h))).isEmbedding,
    ?_,rfl,fun p hp => U.brS p (hsub hp)⟩
  exact fun p hp => U.cwC (hsub hp)
end PoincareMT.aY.dO.Annuli.bgt
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Rect" => (I ×ˢ I : Set P2)
private theorem acl3
    {E s₀ s₁ l r : Set P2} {a b c d : P2}
    (hE : c8 P2 E (frontier E))
    (e₀ : I ≃ₜ s₀) (e₁ : I ≃ₜ s₁) (d₀ : I ≃ₜ l) (d₁ : I ≃ₜ r)
    (he₀ : e₀.f8) (he₁ : e₁.f8)
    (hd₀ : d₀.f8) (hd₁ : d₁.f8)
    (krq : (e₀ ⟨0,by norm_num⟩ : P2) = a)
    (krr : (e₀ ⟨1,by norm_num⟩ : P2) = b)
    (krs : (e₁ ⟨0,by norm_num⟩ : P2) = c)
    (krt : (e₁ ⟨1,by norm_num⟩ : P2) = d)
    (kru : (d₀ ⟨0,by norm_num⟩ : P2) = a)
    (krv : (d₀ ⟨1,by norm_num⟩ : P2) = c)
    (krw : (d₁ ⟨0,by norm_num⟩ : P2) = b)
    (krx : (d₁ ⟨1,by norm_num⟩ : P2) = d)
    (i2c : Disjoint s₀ s₁) (kql : Disjoint l r)
    (h₀l : s₀ ∩ l = {a}) (h₀r : s₀ ∩ r = {b})
    (h₁l : s₁ ∩ l = {c}) (h₁r : s₁ ∩ r = {d})
    (cW : frontier E = (s₀ ∪ s₁) ∪ (l ∪ r)) :
    ∃ G : Rect ≃ₜ E, G.f8 ∧
      (∀ t : I, (G ⟨(t,0),⟨t.property,by norm_num⟩⟩ : P2) = e₀ t) ∧
      (∀ t : I, (G ⟨(t,1),⟨t.property,by norm_num⟩⟩ : P2) = e₁ t) ∧
      (∀ t : I, (G ⟨(0,t),⟨by norm_num,t.property⟩⟩ : P2) = d₀ t) ∧
      (∀ t : I, (G ⟨(1,t),⟨by norm_num,t.property⟩⟩ : P2) = d₁ t) := by
  classical
  let height : P2 → ℝ := fun x =>
    if hx : x ∈ l then (d₀.symm ⟨x,hx⟩ : ℝ)
    else if hx : x ∈ r then (d₁.symm ⟨x,hx⟩ : ℝ)
    else if x ∈ s₁ then 1 else 0
  have hleft (t : I) : height (d₀ t) = (t : ℝ) := by
    simp only [height,dif_pos (d₀ t).property]
    exact congrArg Subtype.val (d₀.symm_apply_apply t)
  have hright (t : I) : height (d₁ t) = (t : ℝ) := by
    have hn : (d₁ t : P2) ∉ l := fun hx =>
      Set.disjoint_left.mp kql hx (d₁ t).property
    simp only [height,dif_neg hn,dif_pos (d₁ t).property]
    exact congrArg Subtype.val (d₁.symm_apply_apply t)
  have acR (t : I) : height (e₀ t) = 0 := by
    by_cases hx : (e₀ t : P2) ∈ l
    · have hv : (e₀ t : P2) = a := h₀l.subset ⟨(e₀ t).property,hx⟩
      rw [hv,← kru]
      exact hleft ⟨0,by norm_num⟩
    by_cases hy : (e₀ t : P2) ∈ r
    · have hv : (e₀ t : P2) = b := h₀r.subset ⟨(e₀ t).property,hy⟩
      rw [hv,← krw]
      exact hright ⟨0,by norm_num⟩
    have hz : (e₀ t : P2) ∉ s₁ := Set.disjoint_left.mp i2c (e₀ t).property
    simp only [height,dif_neg hx,dif_neg hy,if_neg hz]
  have htop (t : I) : height (e₁ t) = 1 := by
    by_cases hx : (e₁ t : P2) ∈ l
    · have hv : (e₁ t : P2) = c := h₁l.subset ⟨(e₁ t).property,hx⟩
      rw [hv,← krv]
      exact hleft ⟨1,by norm_num⟩
    by_cases hy : (e₁ t : P2) ∈ r
    · have hv : (e₁ t : P2) = d := h₁r.subset ⟨(e₁ t).property,hy⟩
      rw [hv,← krx]
      exact hright ⟨1,by norm_num⟩
    simp only [height,dif_neg hx,dif_neg hy,if_pos (e₁ t).property]
  obtain ⟨B,hB,_,hBb,hBt,hBl,hBr⟩ :=
    Homeomorph.iPC zero_lt_one e₀ e₁ d₀ d₁
      he₀ he₁ hd₀ hd₁ height acR htop hleft hright kql
      (krq.trans kru.symm) (krr.trans krw.symm)
      (krs.trans krv.symm) (krt.trans krx.symm)
  have gY2 := cji zero_le_one zero_le_one
  let H : frontier Rect ≃ₜ frontier E :=
    (Homeomorph.setCongr gY2).trans (B.trans (Homeomorph.setCongr cW.symm))
  have hH : H.f8 := hB.setCongr gY2.symm cW.symm
  have afm : c8 P2 Rect (frontier Rect) := by
    have h := (aa2 zero_lt_one).prod
      (aa2 zero_lt_one)
    simpa only [frontier_prod_eq,isClosed_Icc.closure_eq,frontier_Icc zero_le_one,
      union_comm] using h
  obtain ⟨G,hG,aas,_⟩ := afm.exists_extension hE H hH
  refine ⟨G,hG,?_,?_,?_,?_⟩
  · intro t
    have hx : ((t : ℝ),0) ∈ frontier Rect :=
      gY2.symm.subset (Or.inl (Or.inl ⟨t.property,rfl⟩))
    exact (congrArg Subtype.val (aas ⟨(t,0),hx⟩)).trans (hBb t)
  · intro t
    have hx : ((t : ℝ),1) ∈ frontier Rect :=
      gY2.symm.subset (Or.inl (Or.inr ⟨t.property,rfl⟩))
    exact (congrArg Subtype.val (aas ⟨(t,1),hx⟩)).trans (hBt t)
  · intro t
    have hx : (0,(t : ℝ)) ∈ frontier Rect :=
      gY2.symm.subset (Or.inr (Or.inl ⟨rfl,t.property⟩))
    exact (congrArg Subtype.val (aas ⟨(0,t),hx⟩)).trans (hBl t)
  · intro t
    have hx : (1,(t : ℝ)) ∈ frontier Rect :=
      gY2.symm.subset (Or.inr (Or.inr ⟨rfl,t.property⟩))
    exact (congrArg Subtype.val (aas ⟨(1,t),hx⟩)).trans (hBr t)
open aef wZ
theorem ryc
    {c : P2 → P2} (hc : fF c source) (hci : InjOn c source)
    {t₀ t₁ v : ℝ} (horder : (t₀ = 0 ∧ t₁ = 1) ∨ (t₀ = 1 ∧ t₁ = 0))
    (hv : v ∈ Icc (-1 : ℝ) 1) :
    ∃ d : I ≃ₜ (c '' arm v), d.f8 ∧
      ∀ t : I, (d t : P2) = c ((1-t)*t₀+t*t₁,v) := by
  let p : ℝ →ᴬ[ℝ] P2 := (ContinuousAffineMap.lineMap t₀ t₁).prod
    (ContinuousAffineMap.const ℝ ℝ v)
  have anH (t : ℝ) : p t = ((1-t)*t₀+t*t₁,v) := by
    change (AffineMap.lineMap (k := ℝ) t₀ t₁ t,v) = _
    simp only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,smul_eq_mul]
    congr 1
    ring
  have hpI : MapsTo p I source := by
    intro t ht
    rw [anH]
    rcases horder with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [mul_zero,mul_one,zero_add,add_zero] <;>
      exact ⟨⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩,hv⟩
  have hpi : InjOn p I := by
    intro t ht u hu h
    have hfst := congrArg Prod.fst h
    rw [anH,anH] at hfst
    rcases horder with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      dsimp at hfst <;> nlinarith
  have aSN : p '' I = arm v := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨(hpI ht).1,by rw [anH]; rfl⟩
    · rintro ⟨ht,hv'⟩
      rcases horder with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · refine ⟨x.1,ht,?_⟩
        rw [anH]
        simp only [mul_zero,mul_one,zero_add]
        exact Prod.ext rfl hv'.symm
      · refine ⟨1-x.1,⟨by linarith [ht.2],by linarith [ht.1]⟩,?_⟩
        rw [anH]
        apply Prod.ext
        · dsimp; ring
        · exact hv'.symm
  have hI := aa2 (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKI,_⟩,_⟩,_⟩ := hI
  have hp : fF p I := ⟨K,hK,hKI,K.wY p⟩
  have hcp : fF (c ∘ p) I := hc.comp hp hpI
  have k4a : InjOn (c ∘ p) I := fun x hx y hy h => hpi hx hy (hci (hpI hx) (hpI hy) h)
  have himage : (c ∘ p) '' I = c '' arm v :=
    (image_image c p I).symm.trans (congrArg (fun s => c '' s) aSN)
  obtain ⟨d,hd,aSG⟩ := hcp.akI k4a
  refine ⟨d.trans (Homeomorph.setCongr himage),hd.setCongr rfl himage,?_⟩
  intro t
  exact (aSG t).trans (congrArg c (anH t))
private theorem kry
    {g : P2 → P2} {s : Set P2} (d : I ≃ₜ s)
    (v : ℝ → P2) (hval : ∀ t : I, g (v t) = d t) :
    g '' (v '' I) = s := by
  ext x
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    rw [hval ⟨t,ht⟩]
    exact (d ⟨t,ht⟩).property
  · intro hx
    let t := d.symm ⟨x,hx⟩
    exact ⟨v t,mem_image_of_mem v t.property,
      (hval t).trans (congrArg Subtype.val (d.apply_symm_apply _))⟩
theorem dKp.aci8
    {X : Type*} [Qa X] {c : P2 → P2} {f : P2 → X}
    {exterior : Set X} {center : Set P2}
    (M : dKp c f exterior center)
    (hc : fF c source) (hci : InjOn c source) :
    ∃ g : P2 → P2, fF g Rect ∧ InjOn g Rect ∧
      g '' Rect = M.carrier ∧ g '' frontier Rect = frontier M.carrier ∧
      g '' (I ×ˢ {(0 : ℝ)}) = M.carrier ∩ frontier br9 ∧
      g '' (I ×ˢ {(1 : ℝ)}) = M.carrier ∩ frontier bw7 ∧
      g '' ({(0 : ℝ)} ×ˢ I) = c '' arm (-1) ∧
      g '' ({(1 : ℝ)} ×ˢ I) = c '' arm 1 ∧
      (∀ t ∈ I, g (0,t) = c ((1-t)*M.bVh+t*M.bVi,-1)) ∧
      (∀ t ∈ I, g (1,t) = c ((1-t)*M.bVh+t*M.bVi,1)) ∧
      g (0,0) = c (M.bVh,-1) ∧ g (1,0) = c (M.bVh,1) ∧
      g (0,1) = c (M.bVi,-1) ∧ g (1,1) = c (M.bVi,1) := by
  have hab : c (M.bVh,-1) ≠ c (M.bVh,1) := fun h =>
    Set.disjoint_left.mp M.i2d
      (M.krz.1 (show c (M.bVh,-1) ∈
        ({c (M.bVh,-1),c (M.bVi,-1)} : Set P2) by simp))
      (h.symm ▸ M.krA.1 (show c (M.bVh,1) ∈
        ({c (M.bVh,1),c (M.bVi,1)} : Set P2) by simp))
  have hcd : c (M.bVi,-1) ≠ c (M.bVi,1) := fun h =>
    Set.disjoint_left.mp M.i2d
      (M.krz.1 (show c (M.bVi,-1) ∈
        ({c (M.bVh,-1),c (M.bVi,-1)} : Set P2) by simp))
      (h.symm ▸ M.krA.1 (show c (M.bVi,1) ∈
        ({c (M.bVh,1),c (M.bVi,1)} : Set P2) by simp))
  obtain ⟨e₀,he₀,krq,krr⟩ := M.i2e.aDH hab
  obtain ⟨e₁,he₁,krs,krt⟩ := M.ndX.aDH hcd
  obtain ⟨d₀,hd₀,i2f⟩ := ryc hc hci M.gYV
    (by norm_num : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1)
  obtain ⟨d₁,hd₁,i2g⟩ := ryc hc hci M.gYV
    (by norm_num : (1 : ℝ) ∈ Icc (-1 : ℝ) 1)
  have kru : (d₀ ⟨0,by norm_num⟩ : P2) = c (M.bVh,-1) := by
    simpa using i2f ⟨0,by norm_num⟩
  have krv : (d₀ ⟨1,by norm_num⟩ : P2) = c (M.bVi,-1) := by
    simpa using i2f ⟨1,by norm_num⟩
  have krw : (d₁ ⟨0,by norm_num⟩ : P2) = c (M.bVh,1) := by
    simpa using i2g ⟨0,by norm_num⟩
  have krx : (d₁ ⟨1,by norm_num⟩ : P2) = c (M.bVi,1) := by
    simpa using i2g ⟨1,by norm_num⟩
  obtain ⟨G,hG,hGb,hGt,hGl,hGr⟩ := acl3 M.ball
    e₀ e₁ d₀ d₁ he₀ he₁ hd₀ hd₁ krq krr krs krt kru krv krw krx
    M.ndY M.i2d
    (M.krB (-1) (Or.inl rfl)) (M.krB 1 (Or.inr rfl))
    (M.krC (-1) (Or.inl rfl)) (M.krC 1 (Or.inr rfl)) M.frontier_eq
  obtain ⟨g,hg,hval⟩ := hG
  have hgb (t : I) : g (t,0) = e₀ t :=
    (hval ⟨(t,0),⟨t.property,by norm_num⟩⟩).symm.trans (hGb t)
  have hgt (t : I) : g (t,1) = e₁ t :=
    (hval ⟨(t,1),⟨t.property,by norm_num⟩⟩).symm.trans (hGt t)
  have hgl (t : I) : g (0,t) = d₀ t :=
    (hval ⟨(0,t),⟨by norm_num,t.property⟩⟩).symm.trans (hGl t)
  have hgr (t : I) : g (1,t) = d₁ t :=
    (hval ⟨(1,t),⟨by norm_num,t.property⟩⟩).symm.trans (hGr t)
  have aPC (v : ℝ) : (fun t : ℝ => (t,v)) '' I = I ×ˢ {v} :=
    (prod_singleton (s := I) (b := v)).symm
  have aJ1 (v : ℝ) : (fun t : ℝ => (v,t)) '' I = {v} ×ˢ I := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩; exact ⟨rfl,ht⟩
    · rintro ⟨hx,hy⟩; exact ⟨x.2,hy,Prod.ext hx.symm rfl⟩
  have hb := kry e₀ (fun t => (t,0)) hgb
  have ht := kry e₁ (fun t => (t,1)) hgt
  have hl := kry d₀ (fun t => (0,t)) hgl
  have hr := kry d₁ (fun t => (1,t)) hgr
  rw [aPC] at hb ht
  rw [aJ1] at hl hr
  refine ⟨g,hg,?_,?_,?_,hb,ht,hl,hr,?_,?_,?_,?_,?_,?_⟩
  · intro x hx y hy hxy
    exact congrArg Subtype.val (G.injective (Subtype.ext
      ((hval ⟨x,hx⟩).trans (hxy.trans (hval ⟨y,hy⟩).symm))))
  · ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [← hval ⟨y,hy⟩]
      exact (G ⟨y,hy⟩).property
    · intro hx
      let y := G.symm ⟨x,hx⟩
      exact ⟨y,y.property,(hval y).symm.trans (congrArg Subtype.val (G.apply_symm_apply _))⟩
  · rw [cji zero_le_one zero_le_one,
      image_union,image_union,image_union,hb,ht,hl,hr,← M.frontier_eq]
  · intro t ht
    exact (hgl ⟨t,ht⟩).trans (i2f ⟨t,ht⟩)
  · intro t ht
    exact (hgr ⟨t,ht⟩).trans (i2g ⟨t,ht⟩)
  · exact (hgb ⟨0,by norm_num⟩).trans krq
  · exact (hgb ⟨1,by norm_num⟩).trans krr
  · exact (hgt ⟨0,by norm_num⟩).trans krs
  · exact (hgt ⟨1,by norm_num⟩).trans krt
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aht.aAr
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qa X]
  {e : ι → Qb X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
theorem rya
    (U : af0 e R W S T C D f₀ f₁)
    {r δ : ℝ} (hδ : 0 < δ) (hδr : δ < r) (hr1 : r ≤ 1) :
    (⋃ i, U.map '' rE r δ i) ∪ (⋃ i, U.map '' panel r δ i) = U.map '' arn r ∧
      (U.map '' arn r) \ (⋃ i, U.map '' bZa r δ i) = ⋃ i, U.map '' panel r δ i ∧
      (∀ i j, (U.map '' rE r δ i) ∩ (U.map '' panel r δ j) =
        if incident i j then U.map '' ({gdZ r δ i j.1} ×ˢ Icc (0 : ℝ) 1) else ∅) ∧
      Pairwise (fun i j : Bool × Bool => Disjoint (U.map '' panel r δ i) (U.map '' panel r δ j)) := by
  have ayS : arn r ⊆ iG := (b3Q r).trans (bHl hr1)
  have sW (i : Bool × Bool) : rE r δ i ⊆ iG :=
    (ejY hδ.le hδr.le i).trans ayS
  have bNL (i : Bool × Bool) : panel r δ i ⊆ iG :=
    (gdY hδ hδr i).trans ayS
  have hinj : InjOn U.map iG := fun z hz w hw h => congrArg Subtype.val
    (U.embedding.injective (a₁ := ⟨z,hz⟩) (a₂ := ⟨w,hw⟩) h)
  refine ⟨?_,?_,?_,?_⟩
  · rw [← aclL hδ hδr,image_union,image_iUnion,image_iUnion]
  · have ho : (⋃ i, bZa r δ i) ⊆ arn r := by
      apply iUnion_subset
      intro i
      exact (prod_mono (fyC r δ i) Subset.rfl).trans
        (ejY hδ.le hδr.le i)
    have hh := ((hinj.mono ayS).image_sdiff (t := ⋃ i, bZa r δ i)).symm
    have himage : (U.map '' arn r) \ U.map '' (⋃ i, bZa r δ i) =
        U.map '' (arn r \ (⋃ i, bZa r δ i)) := by
      simpa only [inter_eq_right.mpr ho] using hh
    rw [image_iUnion] at himage
    rw [himage,i2b hδ hδr,image_iUnion]
  · intro i j
    rw [← hinj.image_inter (sW i) (bNL j),aclR hδ hδr]
    by_cases hij : incident i j
    · rw [if_pos hij,if_pos hij]
    · rw [if_neg hij,if_neg hij,image_empty]
  · intro i j hij
    apply disjoint_left.mpr
    rintro x ⟨z,hz,rfl⟩ ⟨w,hw,hwz⟩
    have heq : w = z := hinj (bNL j hw) (bNL i hz) hwz
    exact disjoint_left.mp (aclV hδ hδr hij) hz (heq ▸ hw)
end PoincareMT.aY.dO.Annuli.aht.aAr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
open Poincare.Topology.Orientation.ProjectivePlane
namespace PoincareMT.aY
open aqa dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
theorem j3.aciX
    {X ι : Type} [Qa X] [T2Space X]
    (O : aqA X)
    {e : ι → Qb X V3} {R S₀ S₁ : Set X}
    (he : j3 e R) (cff : Qe R) (hR : IsConnected R)
    (hS₀ : S₀ ⊆ frontier R) (hS₁ : S₁ ⊆ frontier R)
    (hdis : Disjoint S₀ S₁) (x₀ : S₀) (x₁ : S₁)
    (b8b : _root_.connectedComponentIn (frontier R) (x₀ : X) = S₀)
    (bY8 : _root_.connectedComponentIn (frontier R) (x₁ : X) = S₁)
    (hinj : Function.Injective (FundamentalGroup.map
      (ContinuousMap.inclusion (hS₀.trans he.closed.frontier_subset)) x₀))
    (k₀ : Path
      ((ContinuousMap.inclusion (hS₀.trans he.closed.frontier_subset)) x₀)
      ((ContinuousMap.inclusion (hS₁.trans he.closed.frontier_subset)) x₁))
    (hcomm : (FundamentalGroup.map
      (ContinuousMap.inclusion (hS₀.trans he.closed.frontier_subset)) x₀).range.Commensurable
      (((FundamentalGroup.fundamentalGroupMulEquivOfPath k₀.symm).toMonoidHom.comp
        (FundamentalGroup.map
          (ContinuousMap.inclusion (hS₁.trans he.closed.frontier_subset)) x₁)).range))
    {p₀ p₁ : ℝ} [Fact (0 < p₀)] [Fact (0 < p₁)]
    (h₀ : (Qc p₀ × Qc p₀) ≃ₜ S₀)
    (h₁ : (Qc p₁ × Qc p₁) ≃ₜ S₁)
    (v₀ v₁ : ℝ × ℝ → X)
    (hv₀ : e5 e v₀ (aMN p₀))
    (hv₁ : e5 e v₁ (aMN p₁))
    (ndy : ∀ z : Square p₀, v₀ (z.1, z.2) = (h₀ (projection p₀ z) : X))
    (ndz : ∀ z : Square p₁, v₁ (z.1, z.2) = (h₁ (projection p₁ z) : X)) :
    ∃ (s₀ s₁ : Finset R)
      (K₀ : SimplicialComplex ℝ (s₀ → ℝ × V3))
      (K₁ : SimplicialComplex ℝ (s₁ → ℝ × V3))
      (F₀ : (s₀ → ℝ × V3) → X) (F₁ : (s₁ → ℝ × V3) → X)
      (H₀ : K₀.space ≃ₜ S₀) (H₁ : K₁.space ≃ₜ S₁)
      (M₀ : aGT p₀ K₀) (M₁ : aGT p₁ K₁)
      (g : Bool → V1 × V2 → X) (q : Bool → Q2 ≃ₜ Qc p₀)
      (r : Bool → ℝ → ℝ × ℝ),
      K₀.faces.Finite ∧ K₁.faces.Finite ∧
      e5 e F₀ K₀.space ∧ e5 e F₁ K₁.space ∧
      (∀ z : K₀.space, F₀ z = (H₀ z : X)) ∧
      (∀ z : K₁.space, F₁ z = (H₁ z : X)) ∧
      (∀ z : Square p₀, h₀ (projection p₀ z) = H₀ (M₀.map z)) ∧
      (∀ z : Square p₁, h₁ (projection p₁ z) = H₁ (M₁.map z)) ∧
      (∀ b, e5 e (g b) source ∧
        InjOn (g b) source ∧ MapsTo (g b) source R ∧
        (∀ z ∈ source, g b z ∈ frontier R ↔ z.1 ∈ sphere (0 : V1) 1) ∧
        (∀ z : Q2, g b (endpoint false, z) =
          (h₀ (if b then (((p₀ / 2 : ℝ) : Qc p₀), q b z)
            else (q b z, ((p₀ / 2 : ℝ) : Qc p₀))) : X)) ∧
        ∀ z : Q2, g b (endpoint true, z) ∈ S₁) ∧
      ∀ b, fF (r b) (Icc (0 : ℝ) 1) ∧
        (∀ t : unitInterval, (h₁ (((r b t).1 : Qc p₁), ((r b t).2 : Qc p₁)) : X) =
          g b (endpoint true, dO.acZ t)) ∧
        (∀ s t : unitInterval,
          (((r b s).1 : Qc p₁), ((r b s).2 : Qc p₁)) =
            (((r b t).1 : Qc p₁), ((r b t).2 : Qc p₁)) ↔
          s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧
        (fun t => (h₁ (((r b t).1 : Qc p₁), ((r b t).2 : Qc p₁)) : X)) '' Icc (0 : ℝ) 1 =
          (fun u => g b (endpoint true, u)) '' Q2 := by
  classical
  obtain ⟨_, s₀, _, K₀, F₀, H₀, M₀, g, q, _, _, hK₀, hF₀, gdT, _,
      e5j, _, hg⟩ :=
    he.aciY O cff hR hS₀ hS₁ hdis
      x₀ x₁ b8b bY8 hinj k₀ hcomm h₀ v₀ hv₀ ndy
  obtain ⟨_, s₁, _, K₁, F₁, H₁, M₁, _, _, hK₁, hF₁, e5k, _,
      dKo, _⟩ :=
    he.rw6 cff hS₁ x₁ bY8
      h₁ v₁ hv₁ ndz
  have lifts (b : Bool) := M₁.aciZ he.compatible H₁ F₁
    hF₁ e5k h₁ dKo (g b) (hg b).1 (hg b).2.1 true (hg b).2.2.2.2.2
  choose r hr using lifts
  exact ⟨s₀, s₁, K₀, K₁, F₀, F₁, H₀, H₁, M₀, M₁, g, q, r, hK₀, hK₁,
    hF₀, hF₁, gdT, e5k, e5j, dKo, hg, hr⟩
end PoincareMT.aY
end
