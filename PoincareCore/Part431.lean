/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Separation.Connected
import PoincareCore.Part428
import PoincareCore.Part429
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => IsCompact
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => MeasurableSpace
local notation:max "Qf" => EuclideanSpace
local notation:max "Qg" => ChartedSpace
local notation:max "Qh" => AddCircle
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qg (Qf ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [Qe M] [BorelSpace M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem vrR (N : d9 g) {x : M}
    (hx : x ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹))
    (hout : x ∉ N.carrier) {b : ℝ}
    (hb : b < N.epsilon⁻¹) : x ∈ closure (N.region b N.epsilon⁻¹) := by
  by_cases kF : b ≤ N.epsilon⁻¹ / 2
  · have hsub : N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆ N.region b N.epsilon⁻¹ :=
      fun _ hy => ⟨hy.1, kF.trans_lt hy.2.1, hy.2.2⟩
    exact closure_mono hsub hx
  have nW : -N.epsilon⁻¹ < N.epsilon⁻¹ / 2 := by
    linarith [inv_pos.mpr N.epsilon_pos]
  let K := N.cO '' (univ ×ˢ Icc (N.epsilon⁻¹ / 2) b)
  have hK : Qc K := N.aOz nW hb
  have hKsub : K ⊆ N.carrier := by
    rintro _ ⟨z, hz, rfl⟩
    exact N.acj ⟨mem_univ _, nW.trans_le hz.2.1, hz.2.2.trans_lt hb⟩
  have hcover : N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆
      K ∪ N.region b N.epsilon⁻¹ := by
    intro y hy
    by_cases hby : b < (N.dD y).2
    · exact Or.inr ⟨hy.1, hby, hy.2.2⟩
    · exact Or.inl ⟨N.dD y,
        ⟨mem_univ _, hy.2.1.le, le_of_not_gt hby⟩,
        N.aif hy.1⟩
  have h := closure_mono hcover hx
  rw [closure_union, hK.isClosed.closure_eq] at h
  exact h.resolve_left (fun hy => hout (hKsub hy))
private theorem igL
    (N P : d9 g) {x : M} {σ : ℝ} (hσ : |σ| = 1)
    (hx : x ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹))
    (hout : x ∉ N.carrier) (hxP : x ∈ P.lK)
    (aWY : ∀ (q : aZ) (a b : ℝ),
      a ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ →
      b ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ → a ≤ b →
      (0.9 : ℝ) * (b - a) ≤ σ * ((P.dD (N.cO (q, b))).2 -
        (P.dD (N.cO (q, a))).2) ∧
      σ * ((P.dD (N.cO (q, b))).2 -
        (P.dD (N.cO (q, a))).2) ≤ (1.1 : ℝ) * (b - a))
    (aE5 : ∀ (q p : aZ) (a : ℝ),
      a ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ →
      |(P.dD (N.cO (q, a))).2 -
        (P.dD (N.cO (p, a))).2| ≤ 5 * Real.pi)
    (q : aZ) {a : ℝ} (ha : a ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹) :
    -(1.1 : ℝ) * (N.epsilon⁻¹ - a) - 5 * Real.pi ≤
        σ * (P.dD (N.cO (q, a))).2 ∧
      σ * (P.dD (N.cO (q, a))).2 ≤
        -(0.9 : ℝ) * (N.epsilon⁻¹ - a) + 5 * Real.pi := by
  let f : M → ℝ := fun y => σ * (P.dD y).2
  let c := f (N.cO (q, a))
  have hcont : ContinuousAt f x := continuousAt_const.mul
    (P.afX.continuousOn.continuousAt
      (P.rO.mem_nhds (P.abQ hxP))).snd
  have hzero : f x = 0 := by
    obtain ⟨p, hp⟩ := P.bkT ▸ hxP
    have igM : (p, (0 : ℝ)) ∈ P.acG :=
      ⟨mem_univ _, neg_neg_of_pos (inv_pos.mpr P.epsilon_pos), inv_pos.mpr P.epsilon_pos⟩
    simp only [f, ← hp, P.aib igM, mul_zero]
  have hbounds (b : ℝ) (hab : a < b) (hb : b < N.epsilon⁻¹) :
      c + (0.9 : ℝ) * (b - a) - 5 * Real.pi ≤ 0 ∧
        0 ≤ c + (1.1 : ℝ) * (N.epsilon⁻¹ - a) + 5 * Real.pi := by
    have bL9 := N.vrR hx hout hb
    have hpoint (y : M) (hy : y ∈ N.region b N.epsilon⁻¹) :
        c + (0.9 : ℝ) * (b - a) - 5 * Real.pi ≤ f y ∧
          f y ≤ c + (1.1 : ℝ) * (N.epsilon⁻¹ - a) + 5 * Real.pi := by
      let z := N.dD y
      have hz : z.2 ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ :=
        ⟨ha.1.trans (hab.trans hy.2.1), hy.2.2⟩
      have hd := aWY z.1 a z.2 ha hz (hab.trans hy.2.1).le
      have ho : |σ * ((P.dD (N.cO (z.1, a))).2 -
          (P.dD (N.cO (q, a))).2)| ≤ 5 * Real.pi := by
        rw [abs_mul, hσ, one_mul]
        exact aE5 z.1 q a ha
      have hmap : N.cO (z.1, z.2) = y := N.aif hy.1
      rw [hmap] at hd
      obtain ⟨hol, hou⟩ := abs_le.mp ho
      dsimp [c, f]
      constructor <;> nlinarith [hy.2.1, hy.2.2]
    have hlo := ContinuousWithinAt.closure_le bL9 continuousWithinAt_const
      hcont.continuousWithinAt (fun y hy => (hpoint y hy).1)
    have hhi := ContinuousWithinAt.closure_le bL9 hcont.continuousWithinAt
      continuousWithinAt_const (fun y hy => (hpoint y hy).2)
    rw [hzero] at hlo hhi
    exact ⟨hlo, hhi⟩
  obtain ⟨b, hab, hb⟩ := exists_between ha.2
  have hlo := (hbounds b hab hb).2
  have j4 : c + (0.9 : ℝ) * (N.epsilon⁻¹ - a) - 5 * Real.pi ≤ 0 := by
    apply le_on_closure (s := Ioo a N.epsilon⁻¹)
      (f := fun b => c + (0.9 : ℝ) * (b - a) - 5 * Real.pi) (g := fun _ => (0 : ℝ))
      (fun b hb => (hbounds b hb.1 hb.2).1)
      (by fun_prop) continuousOn_const
    rw [closure_Ioo ha.2.ne]
    exact ⟨ha.2.le, le_rfl⟩
  change -(1.1 : ℝ) * (N.epsilon⁻¹ - a) - 5 * Real.pi ≤ c ∧
    c ≤ -(0.9 : ℝ) * (N.epsilon⁻¹ - a) + 5 * Real.pi
  constructor <;> linarith
theorem oU8 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qb M]
        [Qg (Qf ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [Qe M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N P : d9 g), N.epsilon ≤ ε₀ → P.epsilon = N.epsilon →
        ∀ x : M, x ∈ frontier N.carrier →
        x ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) →
        x ∈ P.lK →
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          ∀ (q : aZ) (a : ℝ), a ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ →
            -(1.1 : ℝ) * (N.epsilon⁻¹ - a) - 5 * Real.pi ≤
                σ * (P.dD (N.cO (q, a))).2 ∧
              σ * (P.dD (N.cO (q, a))).2 ≤
                -(0.9 : ℝ) * (N.epsilon⁻¹ - a) + 5 * Real.pi := by
  obtain ⟨ε₁, hε₁, cQ, aor⟩ :=
    lqH.{u}
  obtain ⟨ε₂, hε₂, _, aAg⟩ := vrS.{u}
  obtain ⟨ε₃, hε₃, _, mJ⟩ := oWh.{u}
  obtain ⟨ε₄, hε₄, _, lr6⟩ := vrM.{u}
  refine ⟨min ε₁ (min ε₂ (min ε₃ ε₄)), lt_min hε₁ (lt_min hε₂ (lt_min hε₃ hε₄)),
    (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N P hε heq x ag8 hx hxP
  have hN₁ := hε.trans (min_le_left _ _)
  have hN₂ := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hN₃ := hε.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hN₄ := hε.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hr : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  let S := Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹
  have hdom : S ⊆ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    intro a ha
    exact ⟨by dsimp [S] at ha; linarith [ha.1], ha.2⟩
  have aiw := aor N P hN₁ heq ⟨x, hx, hxP⟩
  have hmem (q : aZ) (a : ℝ) (ha : a ∈ S) :
      N.cO (q, a) ∈ P.carrier := by
    apply aiw
    apply subset_closure
    have hqa : (q, a) ∈ N.acG := ⟨mem_univ _, hdom ha⟩
    refine ⟨N.acj hqa, ?_⟩
    simpa only [N.aib hqa, S, mem_Ioo] using ha
  have aWY (q : aZ) (a b : ℝ) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) :=
    (mJ P N (heq ▸ hN₃) hN₃ q S isPreconnected_Ioo hdom (hmem q)).2 a ha b hb hab
  have aE5 (q p : aZ) (a : ℝ) (ha : a ∈ S) :=
    lr6 P N (heq ▸ hN₄) hN₄ (hdom ha) (fun q => hmem q a ha) q p
  have hnontrivial : ∃ a ∈ S, ∃ b ∈ S, a < b := by
    refine ⟨3 * N.epsilon⁻¹ / 4, ?_, 7 * N.epsilon⁻¹ / 8, ?_, ?_⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · linarith
  have hout : x ∉ N.carrier := (N.rO.frontier_eq ▸ ag8).2
  rcases aAg P N (heq ▸ hN₂) hN₂ S isPreconnected_Ioo hdom hmem hnontrivial with
    hmono | hanti
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro q a ha
    refine igL N P (σ := 1)
      (by norm_num) hx hout hxP ?_ aE5 q ha
    intro p a b ha hb hab
    have hd := aWY p a b ha hb hab
    have hnonneg := sub_nonneg.mpr ((hmono p).monotoneOn ha hb hab)
    simpa only [abs_of_nonneg hnonneg, one_mul] using hd
  · refine ⟨-1, Or.inr rfl, ?_⟩
    intro q a ha
    refine igL N P (σ := -1)
      (by norm_num) hx hout hxP ?_ aE5 q ha
    intro p a b ha hb hab
    have hd := aWY p a b ha hb hab
    have atw := sub_nonpos.mpr ((hanti p).antitoneOn ha hb hab)
    simpa only [abs_of_nonpos atw, neg_one_mul] using hd
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
theorem ac7F :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qg (Qf ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [Qe M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N N' : d9 g),
      N.epsilon ≤ oB → N'.epsilon = N.epsilon →
      N.IsSeparating →
      N'.center ∈ closure (N.region 0 N.epsilon⁻¹) →
      N'.center ∉ N.carrier → N'.IsSeparating := by
  obtain ⟨oB, hpos, hcap, aAg⟩ := gxT.{u}
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g N N' cQ hepsilon hsep hy aoF
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let L := N.epsilon⁻¹
  let t := 3 * L / 4
  let r := L / 2
  let c := 3 * L / 4
  have hL : 0 < L := inv_pos.mpr N.epsilon_pos
  have hr : 0 < r := half_pos hL
  have hrc : r < c := by dsimp only [r, c]; linarith
  have hcL : c < L := by dsimp only [c]; linarith
  have ht : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    change -L < t ∧ t < L
    dsimp only [t]
    constructor <;> linarith
  obtain ⟨R, f, atG, hf, hdom, bBU, r7⟩ :=
    aAg N N' cQ hepsilon hy aoF
  have heR : R.epsilon = N.epsilon := by
    rcases atG with rfl | rfl <;> exact hepsilon
  have hcR : R.center = N'.center := by
    rcases atG with rfl | rfl <;> rfl
  have rTJ (q : aZ) : -(3 * L / 10) < f q ∧ f q < -(L / 5) :=
    bBU q
  have abH (q : aZ) : f q < 0 := by
    linarith [(rTJ q).2]
  change range (fun q : aZ => N.cO (q, t)) =
    range (fun q : aZ => R.cO (q, f q)) at r7
  obtain ⟨a, b, ha, hb, _, _, _, _, _, hcover⟩ :=
    N.es2 hsep
  obtain ⟨H, hH, lU, aec, aeB, _, _⟩ :=
    N.ePm hsep a b ha hb
  have hout {x : M} (hxC : x ∈ connectedComponent N.center) (hx : x ∉ N.carrier) :
      H x = -L ∨ H x = L := by
    rw [← hcover] at hxC
    rcases hxC with (hxA | hxS) | hxB
    · exact Or.inl (aec x ⟨hxA, hx⟩)
    · exact False.elim (hx (N.abQ hxS))
    · exact Or.inr (aeB x ⟨hxB, hx⟩)
  have hyC : N'.center ∈ connectedComponent N.center :=
    closure_minimal (fun _ hx => N.a86 hx.1)
      isClosed_connectedComponent hy
  have hyH : H N'.center = L := by
    have aKe : N.region 0 N.epsilon⁻¹ ⊆ {x | 0 ≤ H x} := by
      intro x hx
      change 0 ≤ H x
      rw [lU x hx.1]
      exact hx.2.1.le
    have hypos : 0 ≤ H N'.center :=
      closure_minimal aKe (isClosed_le continuous_const hH) hy
    rcases hout hyC aoF with h | h
    · linarith
    · exact h
  have xO : connectedComponent R.center = connectedComponent N.center := by
    rw [hcR]
    exact (connectedComponent_eq hyC).symm
  have hRC : R.carrier ⊆ connectedComponent N.center := by
    rw [← xO]
    exact R.a86
  have oW (x : M) (hxC : x ∈ connectedComponent N.center) :
      H x = t ↔ x ∈ range (fun q : aZ => N.cO (q, t)) := by
    by_cases hx : x ∈ N.carrier
    · rw [lU x hx]
      constructor
      · intro hs
        refine ⟨(N.dD x).1, ?_⟩
        change N.cO ((N.dD x).1, t) = x
        rw [← hs]
        exact N.an7 hx
      · rintro ⟨q, rfl⟩
        rw [N.aon (q, t) ht]
    · have hne : H x ≠ t := by
        rcases hout hxC hx with h | h <;> dsimp only [t] <;> linarith
      refine iff_of_false hne ?_
      rintro ⟨q, hq⟩
      exact hx (hq ▸ N.acj ⟨mem_univ _, ht⟩)
  have ao6 := N.oQF R H hH lU ht
    (fun x hx => oW x (hRC hx)) f hf.continuous hdom abH r7
    (by rw [hcR, hyH]; dsimp only [t]; linarith)
  let oF : ℝ → ℝ := fun s => Real.smoothTransition ((c - |s|) / (c - r))
  have alb : Continuous oF :=
    Real.smoothTransition.continuous.comp
      ((continuous_const.sub continuous_abs).div_const (c - r))
  have fOd (s : ℝ) : 0 ≤ oF s ∧ oF s ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have dMX {s : ℝ} (hs : |s| ≤ r) : oF s = 1 := by
    apply Real.smoothTransition.one_of_one_le
    exact (le_div_iff₀ (sub_pos.mpr hrc)).mpr (by linarith)
  have jB5 {s : ℝ} (hs : c ≤ |s|) : oF s = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hrc).le)
  let K := R.cO '' (univ ×ˢ Icc (-c) c)
  have hK : Qc K := by
    apply R.aOz
    · rw [heR]
      change -L < -c
      linarith
    · rw [heR]
      exact hcL
  have hKR : K ⊆ R.carrier := by
    rintro x ⟨z, hz, rfl⟩
    apply R.acj
    rw [acG, heR]
    exact ⟨mem_univ _, (neg_lt_neg hcL).trans_le hz.2.1, hz.2.2.trans_lt hcL⟩
  have es7 {x : M} (hx : x ∈ R.carrier)
      (hs : |(R.dD x).2| ≤ c) : x ∈ K :=
    ⟨R.dD x, ⟨mem_univ _, abs_le.mp hs⟩, R.an7 hx⟩
  let G : M → ℝ := fun x => if x ∈ R.carrier then
    oF (R.dD x).2 * ((R.dD x).2 - (H x - t)) else 0
  have aoQ {x : M} (hx : x ∉ K) : G x = 0 := by
    by_cases hxR : x ∈ R.carrier
    · have hs : c ≤ |(R.dD x).2| :=
        (lt_of_not_ge (fun h => hx (es7 hxR h))).le
      simp only [G, if_pos hxR, jB5 hs, zero_mul]
    · simp only [G, if_neg hxR]
  have hG : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ R.carrier
    · have hc := R.afX.continuousOn.continuousAt
        (R.rO.mem_nhds hx)
      have hlocal : ContinuousAt (fun y : M => oF (R.dD y).2 *
          ((R.dD y).2 - (H y - t))) x :=
        (alb.continuousAt.comp hc.snd).mul
          (hc.snd.sub (hH.continuousAt.sub continuousAt_const))
      apply hlocal.congr_of_eventuallyEq
      filter_upwards [R.rO.mem_nhds hx] with y hyR
      simp only [G, if_pos hyR]
    · have hxK : x ∉ K := fun h => hx (hKR h)
      apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hyK
      exact aoQ hyK
  let F : M → ℝ := fun x => H x - t + G x
  have hF : Continuous F := (hH.sub continuous_const).add hG
  have bVT (x : M) (hx : x ∈ R.carrier) :
      F x = (1 - oF (R.dD x).2) * (H x - t) +
        oF (R.dD x).2 * (R.dD x).2 := by
    simp only [F, G, if_pos hx]
    ring
  have iJ (x : M) (hx : x ∈ R.carrier)
      (hs : |(R.dD x).2| ≤ r) : F x = (R.dD x).2 := by
    simp only [F, G, if_pos hx, dMX hs, one_mul]
    ring
  have hneg (x : M) (hx : x ∈ R.carrier)
      (hs : (R.dD x).2 < -r) : F x < 0 := by
    have hbelow : (R.dD x).2 < f (R.dD x).1 := by
      dsimp only [r] at hs
      linarith [(rTJ (R.dD x).1).1]
    have hold : H x - t < 0 := sub_neg.mpr ((ao6 x hx).1.mpr hbelow)
    have bLj : (R.dD x).2 < 0 := by linarith
    rw [bVT x hx]
    by_cases hz : oF (R.dD x).2 = 0
    · simpa only [hz, sub_zero, one_mul, zero_mul, add_zero] using hold
    · have hcp : 0 < oF (R.dD x).2 :=
        lt_of_le_of_ne (fOd _).1 (Ne.symm hz)
      exact add_neg_of_nonpos_of_neg
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (fOd _).2) hold.le)
        (mul_neg_of_pos_of_neg hcp bLj)
  have adiZ (x : M) (hx : x ∈ R.carrier)
      (hs : r < (R.dD x).2) : 0 < F x := by
    have habove : f (R.dD x).1 < (R.dD x).2 := by
      linarith [abH (R.dD x).1]
    have hold : 0 < H x - t := sub_pos.mpr ((ao6 x hx).2.mpr habove)
    have agR : 0 < (R.dD x).2 := hr.trans hs
    rw [bVT x hx]
    by_cases hz : oF (R.dD x).2 = 0
    · simpa only [hz, sub_zero, one_mul, zero_mul, add_zero] using hold
    · have hcp : 0 < oF (R.dD x).2 :=
        lt_of_le_of_ne (fOd _).1 (Ne.symm hz)
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr (fOd _).2) hold.le) (mul_pos hcp agR)
  have hzero (x : M) (hxC : x ∈ connectedComponent N.center) :
      F x = 0 ↔ x ∈ R.lK := by
    by_cases hx : x ∈ R.carrier
    · by_cases hs : |(R.dD x).2| ≤ r
      · rw [iJ x hx hs]
        exact ((R.aDr x).trans (and_iff_right hx)).symm
      · have acH : r < |(R.dD x).2| := lt_of_not_ge hs
        have hne : (R.dD x).2 ≠ 0 := by
          intro heq
          rw [heq, abs_zero] at acH
          linarith
        have hFn : F x ≠ 0 := by
          by_cases hsign : 0 ≤ (R.dD x).2
          · rw [abs_of_nonneg hsign] at acH
            exact (adiZ x hx acH).ne'
          · have d4C : (R.dD x).2 ≤ 0 := (lt_of_not_ge hsign).le
            rw [abs_of_nonpos d4C] at acH
            exact (hneg x hx (by linarith)).ne
        exact iff_of_false hFn (fun hxS => hne ((R.aDr x).mp hxS).2)
    · have hFn : F x ≠ 0 := by
        intro hz
        have hxH : H x = t := by
          simpa only [F, G, if_neg hx, add_zero, sub_eq_zero] using hz
        have hxS := (oW x hxC).mp hxH
        rw [r7] at hxS
        obtain ⟨q, hq⟩ := hxS
        exact hx (hq ▸ R.acj ⟨mem_univ _, hdom q⟩)
      exact iff_of_false hFn (fun hxS => hx (R.abQ hxS))
  let q := (R.dD R.center).1
  have hpoint (s : ℝ) (hs : s ∈ Ioo (-L) L) (hs0 : s ≠ 0) (hsr : |s| ≤ r) :
      R.cO (q, s) ∈ connectedComponent R.center \ R.lK ∧
        F (R.cO (q, s)) = s := by
    have hsR : s ∈ Ioo (-R.epsilon⁻¹) R.epsilon⁻¹ := by simpa only [heR] using hs
    have hxR := R.acj (show (q, s) ∈ R.acG from
      ⟨mem_univ _, hsR⟩)
    refine ⟨⟨R.a86 hxR, ?_⟩, ?_⟩
    · intro hxS
      have h := ((R.aDr _).mp hxS).2
      rw [R.aon (q, s) hsR] at h
      exact hs0 h
    · rw [iJ _ hxR (by simpa only [R.aon (q, s) hsR] using hsr),
        R.aon (q, s) hsR]
  have hrL : r < L := hrc.trans hcL
  have hp := hpoint r ⟨by linarith, hrL⟩ hr.ne'
    (by rw [abs_of_pos hr])
  have hm := hpoint (-r) ⟨by linarith, by linarith⟩ (by linarith)
    (by rw [abs_neg, abs_of_pos hr])
  have adi0 : R.IsSeparating := by
    refine ⟨R.lnt, ?_⟩
    intro hconn
    have adi1 : connectedComponent R.center \ R.lK ⊆
        {x | F x < 0} ∪ {x | 0 < F x} := by
      intro x hx
      have hne : F x ≠ 0 := fun h => hx.2 ((hzero x (xO ▸ hx.1)).mp h)
      exact lt_or_gt_of_ne hne
    have hdisj : Disjoint {x : M | F x < 0} {x | 0 < F x} := by
      apply disjoint_left.mpr
      intro x hn hp'
      exact lt_asymm (show F x < 0 from hn) (show 0 < F x from hp')
    rcases hconn.isPreconnected.subset_or_subset
      (isOpen_lt hF continuous_const) (isOpen_lt continuous_const hF) hdisj adi1 with
      hn | hp'
    · have hbad := hn hp.1
      change F (R.cO (q, r)) < 0 at hbad
      rw [hp.2] at hbad
      exact lt_asymm hbad hr
    · have hbad := hp' hm.1
      change 0 < F (R.cO (q, -r)) at hbad
      rw [hm.2] at hbad
      linarith
  rcases atG with rfl | rfl <;> exact adi0
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
theorem oVK :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qg (Qf ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [Qe M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N N' : d9 g),
      N.epsilon ≤ oB → N'.epsilon ≤ oB →
      N'.center ∈ N.region (-(1 : ℝ) / 2) (1 / 2) →
      (N.IsSeparating ↔ N'.IsSeparating) := by
  obtain ⟨baE, bbN, b0u, r7⟩ :=
    va8.{u} (κ := 1 / 2) (by norm_num)
  obtain ⟨avU, aAO, _, abC⟩ :=
    whw.{u} (L := 1) (κ := 1 / 2)
      (by norm_num) (by norm_num)
  obtain ⟨bg9, hCpos, _, aRG⟩ := dRi.{u}
  refine ⟨min baE (min avU bg9),
    lt_min bbN (lt_min aAO hCpos), (min_le_left _ _).trans b0u, ?_⟩
  intro M _ _ _ _ _ _ g N N' hN hN' hcenter
  have hNG : N.epsilon ≤ baE := hN.trans (min_le_left _ _)
  have hN'G : N'.epsilon ≤ baE := hN'.trans (min_le_left _ _)
  have hNS : N.epsilon ≤ avU :=
    hN.trans ((min_le_right _ _).trans (min_le_left _ _))
  have lna : N'.epsilon ≤ avU :=
    hN'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hNC : N.epsilon ≤ bg9 :=
    hN.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hN'C : N'.epsilon ≤ bg9 :=
    hN'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ju : |(N.dD N'.center).2| < (1 : ℝ) / 2 := by
    apply abs_lt.mpr
    constructor <;> linarith [hcenter.2.1, hcenter.2.2]
  have hepsilon : N.epsilon ≤ 1 := by linarith [hNG.trans b0u]
  have yQ : (1 : ℝ) ≤ N.epsilon⁻¹ := by
    have h : (1 : ℝ) ≤ 1 / N.epsilon :=
      (le_div_iff₀ N.epsilon_pos).mpr (by simpa only [one_mul] using hepsilon)
    simpa only [one_div] using h
  have agG : |(N.dD N'.center).2| ≤
      (1 - (1 : ℝ) / 2) * N.epsilon⁻¹ := by nlinarith
  obtain ⟨_, ⟨f, hf, avs, bFy⟩, _⟩ :=
    r7 N N' hNG hN'G hcenter.1 agG
  have lWv := abC N N' hNS lna hcenter.1 agG
  have sO (q : aZ) : N.cO (q, 0) ∈ N'.carrier := by
    have hz : (q, (0 : ℝ)) ∈ univ ×ˢ
        Icc ((N.dD N'.center).2 - 1)
          ((N.dD N'.center).2 + 1) := by
      refine ⟨mem_univ _, ?_, ?_⟩ <;> linarith [hcenter.2.1, hcenter.2.2]
    exact (lWv hz).2
  obtain ⟨⟨f', hf', ac6Z, j8z⟩, _⟩ :=
    aRG N' N hN'C hNC 0 N.dRj sO
  rw [N.cRx] at j8z
  constructor
  · intro hsep
    exact N.oQZ N' hsep f hf.continuous
      avs bFy.symm
  · intro hsep
    exact N'.oQZ N hsep f' hf'.continuous
      ac6Z j8z.symm
end PoincareMT.d9
namespace PoincareMT.axp
theorem lrp :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qg (Qf ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [Qe M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : axp g), H.epsilon ≤ oB →
      ∃ label : LocallyConstant H.X Bool,
        ∀ N ∈ H.vP, ∀ hx : N.center ∈ H.X,
          (label ⟨N.center, hx⟩ = true ↔ N.IsSeparating) := by
  classical
  obtain ⟨oB, hpos, hcap, hagree⟩ :=
    d9.oVK.{u}
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ ePg g H hH
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ ePg)
  have atG (x : H.X) : ∃ N : d9 g, N ∈ H.vP ∧ N.center = x.val :=
    H.bCK x.val x.property
  choose b9 hmem hcenter using atG
  have hepsilon (x : H.X) : (b9 x).epsilon ≤ oB := by
    rw [H.aR8 (b9 x) (hmem x)]
    exact hH
  have hself (N : d9 g) : N.center ∈ N.region (-(1 : ℝ) / 2) (1 / 2) := by
    have hc := (N.aDr N.center).mp N.aay
    refine ⟨hc.1, ?_⟩
    rw [hc.2]
    norm_num
  let b : H.X → Bool := fun x => decide ((b9 x).IsSeparating)
  have hb : IsLocallyConstant b := by
    apply (IsLocallyConstant.iff_exists_open b).mpr
    intro x
    refine ⟨(Subtype.val : H.X → M) ⁻¹'
      (b9 x).region (-(1 : ℝ) / 2) (1 / 2),
      ((b9 x).a5F _ _).preimage continuous_subtype_val, ?_, ?_⟩
    · change x.val ∈ (b9 x).region (-(1 : ℝ) / 2) (1 / 2)
      simpa only [hcenter x] using hself (b9 x)
    · intro y hy
      have iJ : (b9 y).center ∈ (b9 x).region (-(1 : ℝ) / 2) (1 / 2) := by
        rw [hcenter y]
        exact hy
      change decide ((b9 y).IsSeparating) = decide ((b9 x).IsSeparating)
      exact decide_eq_decide.mpr
        (hagree (b9 x) (b9 y) (hepsilon x) (hepsilon y) iJ).symm
  refine ⟨⟨b, hb⟩, ?_⟩
  intro N hN hx
  have aY0 : N.epsilon ≤ oB := by
    rw [H.aR8 N hN]
    exact hH
  have iJ : N.center ∈ (b9 ⟨N.center, hx⟩).region (-(1 : ℝ) / 2) (1 / 2) := by
    simpa only [hcenter ⟨N.center, hx⟩] using hself (b9 ⟨N.center, hx⟩)
  change decide ((b9 ⟨N.center, hx⟩).IsSeparating) = true ↔ N.IsSeparating
  exact decide_eq_true_iff.trans
    (hagree (b9 ⟨N.center, hx⟩) N (hepsilon _) aY0 iJ)
theorem ztN :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qg (Qf ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [Qe M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : axp g), H.epsilon ≤ oB → H.X = univ →
        (∀ N ∈ H.vP, N.IsSeparating) ∨
          (∀ N ∈ H.vP, N.bAz) := by
  classical
  obtain ⟨oB, hpos, hcap, agN⟩ := lrp.{u}
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g H hH oL
  obtain ⟨label, agN⟩ := agN H hH
  let : PreconnectedSpace H.X := Subtype.preconnectedSpace H.bho.isPreconnected
  obtain ⟨x0, hx0⟩ := H.bho.nonempty
  by_cases hvalue : label ⟨x0, hx0⟩ = true
  · left
    intro N hN
    have hx : N.center ∈ H.X := by rw [oL]; exact mem_univ _
    apply (agN N hN hx).mp
    exact (label.apply_eq_of_preconnectedSpace ⟨N.center, hx⟩ ⟨x0, hx0⟩).trans hvalue
  · right
    intro N hN
    have hx : N.center ∈ H.X := by rw [oL]; exact mem_univ _
    have hnot : ¬ N.IsSeparating := by
      intro hsep
      apply hvalue
      exact (label.apply_eq_of_preconnectedSpace ⟨x0, hx0⟩ ⟨N.center, hx⟩).trans
        ((agN N hN hx).mpr hsep)
    by_contra hn
    exact hnot ((N.jCd).mpr hn)
end PoincareMT.axp
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
private theorem igF {h : ℝ → ℝ}
    (hd : DifferentiableAt ℝ h 0) (hz : h 0 = 0)
    {r : ℝ} (hr : 0 < r) (hp : ∀ t, 0 < t → t < r → 0 < h t) :
    0 ≤ deriv h 0 := by
  apply ge_of_tendsto hd.hasDerivAt.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with t ht htr
  have ht0 : 0 < t := ht
  have hht : 0 ≤ h t := (hp t ht0 htr).le
  simpa only [zero_add, hz, sub_zero, smul_eq_mul] using
    mul_nonneg (inv_nonneg.mpr ht0.le) hht
theorem aduW :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qg (Qf ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [Qe M] [BorelSpace M] [T2Space M] [T3Space M]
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
        ∃ (r : ℝ) (G : Diffeomorph CylModel CylModel
            e8 e8 ∞),
          0 < r ∧
          (∀ p : e8, (G p).2 ≤ 0 ↔ p.2 ≤ 0) ∧
          (∀ p : e8, (G p).2 = 0 ↔ p.2 = 0) ∧
          ∀ t : ℝ, |t| < r →
            s + t ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ ∧
            (∀ q : aZ, B.cO (q, s + t) ∈ A.carrier) ∧
            ∀ q : aZ,
              G (q, t) =
                ((A.dD (B.cO (q, s + t))).1,
                  (A.dD (B.cO (q, s + t))).2 -
                    f (A.dD (B.cO (q, s + t))).1) := by
  obtain ⟨ε₀, hε₀, bvP, aC5⟩ := aduV.{u}
  refine ⟨ε₀, hε₀, bvP, ?_⟩
  intro M _ _ _ _ _ _ _ g A B hA hB s hs hc f hf hfd hrange kH
  obtain ⟨R, D, F, hR, hF, axY, ct1, _, bxg, hagree⟩ :=
    aC5 A B hA hB s hs hc
  let h : e8 → ℝ := fun p => (F p).2 - f p.1
  have hh : ContMDiff CylModel 𝓘(ℝ, ℝ) ∞ h :=
    (contMDiff_snd.comp hF).sub (hf.comp contMDiff_fst)
  have hz (q : aZ) : h (q, 0) = 0 := by
    have ha := (hagree 0 (by simpa using hR)).2.2 q
    let z := (D.symm (q, 0)).1
    have hx : B.cO (z, s) ∈ range (fun q => A.cO (q, f q)) := by
      rw [hrange]
      exact mem_range_self z
    obtain ⟨v, hv⟩ := hx
    have hi := congrArg A.dD hv
    rw [A.aib ⟨mem_univ _, hfd v⟩] at hi
    have hFq : F (q, 0) = (v, f v) := by
      simp only [add_zero] at ha
      exact ha.trans hi.symm
    have hvq : v = q := by simpa only [hFq] using ct1 (q, 0)
    dsimp [h]
    rw [hFq, hvq]
    exact sub_self _
  have hp (q : aZ) : 0 < deriv (fun t : ℝ => h (q, t)) 0 := by
    have hdiff := (((hh.comp ((contMDiff_const (c := q)).prodMk contMDiff_id)).contDiff).differentiable
      (by simp)) 0
    have hpos (t : ℝ) (ht0 : 0 < t) (htR : t < R) : 0 < h (q, t) := by
      obtain ⟨ht, hct, ha⟩ := hagree t (by rwa [abs_of_pos ht0])
      let z := (D.symm (q, t)).1
      let x := B.cO (z, s + t)
      have hxA : x ∈ A.carrier := hct z
      have hxB : x ∈ B.carrier := B.acj ⟨mem_univ _, ht⟩
      have hi : B.dD x = (z, s + t) :=
        B.aib ⟨mem_univ _, ht⟩
      have hlt := (kH x ⟨hxA, hxB⟩).mp (by rw [hi]; dsimp; linarith)
      have ha' : F (q, t) = A.dD x := ha q
      rw [← ha', ct1] at hlt
      exact sub_pos.mpr hlt
    have hn := igF hdiff (hz q) hR hpos
    have hdf := (((contMDiff_snd.comp hF).comp
      ((contMDiff_const (c := q)).prodMk contMDiff_id)).contDiff.differentiable (by simp)) 0
    have hd := (hdf.hasDerivAt.sub_const (f q)).deriv
    change deriv (fun t : ℝ => h (q, t)) 0 = deriv (fun t : ℝ => (F (q, t)).2) 0 at hd
    have hne : deriv (fun t : ℝ => h (q, t)) 0 ≠ 0 := hd ▸ bxg q
    exact lt_of_le_of_ne hn hne.symm
  obtain ⟨r, K, hr, dRS, a0F, e95, d8K, igG⟩ :=
    aOB.jD9 h hh hz hp
  refine ⟨min R r, D.trans K, lt_min hR hr, ?_, ?_, ?_⟩
  · intro p
    change (K (D p)).2 ≤ 0 ↔ p.2 ≤ 0
    rw [d8K, axY]
  · intro p
    have hzK := congrArg Prod.snd (a0F (D p).1)
    have cGo := (e95 (D p).1).injective.eq_iff
      (a := (D p).2) (b := 0)
    change (K (D p)).2 = (K ((D p).1, 0)).2 ↔ (D p).2 = 0 at cGo
    rw [hzK, axY] at cGo
    exact cGo
  · intro t ht
    obtain ⟨hts, hct, ha⟩ := hagree t (ht.trans_le (min_le_left _ _))
    refine ⟨hts, hct, ?_⟩
    intro q
    have hDp : D (q, t) = ((D (q, t)).1, t) := by
      apply Prod.ext
      · rfl
      · exact axY (q, t)
    have hFa := ha (D (q, t)).1
    rw [← hDp, D.symm_apply_apply] at hFa
    change K (D (q, t)) = _
    rw [hDp, igG _ _ (ht.trans_le (min_le_right _ _))]
    dsimp only [h]
    have fO : (D (q, t)).1 =
        (A.dD (B.cO (q, s + t))).1 := by
      rw [← hFa, ct1]
    rw [← hDp, hFa, fO]
end PoincareMT.d9
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ _root_.dO
namespace PoincareMT.aY
open dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem aaHu
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qa X V3} {R : Set X}
    (hR : Qc R) (he : j3 e R)
    (J : SimplicialComplex ℝ P2) (hJ : J.faces.Finite) (bze : Convex ℝ J.space)
    {K B : Set P2} (hK : Qc K) {f g : P2 → X}
    (hf : e5 e f J.space) (hg : e5 e g K)
    (hfi : InjOn f J.space) (hgi : InjOn g K)
    (hfR : MapsTo f J.space R) (hgR : MapsTo g K R)
    (aBq : ∀ x ∈ J.space, f x ∈ frontier R ↔ x ∈ frontier J.space)
    (aQQ : ∀ x ∈ K, g x ∈ frontier R ↔ x ∈ B)
    (C : aIt J.space K f g B)
    (D : aIt K J.space g f (frontier J.space))
    (adX : ∃ i, ∃ (n : ℕ) (P : Polygon P2 (n+3)), Function.Injective P ∧ P.vH ∧
      P.boundary ℝ = C.pieces i ∧ closure P.inside ⊆ interior K \ B)
    (abp : ∀ x ∈ J.space \ frontier J.space, f x ∈ g '' K →
      Nonempty (aes e (g '' K) (f '' J.space) (f x) false)) :
    ∃ k : P2 → X, e5 e k J.space ∧
      IsEmbedding (fun x : J.space => k x) ∧ MapsTo k J.space R ∧
      EqOn k f (frontier J.space) ∧
      (∀ x ∈ J.space, k x ∈ frontier R ↔ x ∈ frontier J.space) ∧
      J.space ∩ k ⁻¹' (g '' K) ⊆ J.space ∩ f ⁻¹' (g '' K) ∧
      (∀ x ∈ J.space ∩ k ⁻¹' (g '' K), k x = f x) ∧
      Nat.card (ConnectedComponents (J.space ∩ k ⁻¹' (g '' K) : Set P2)) <
        Nat.card (ConnectedComponents (J.space ∩ f ⁻¹' (g '' K) : Set P2)) ∧
      (∃ W : Set X, IsOpen W ∧ frontier R ⊆ W ∧
        ∀ z ∈ W, z ∈ k '' J.space ↔ z ∈ f '' J.space) ∧
      ∀ (y : X) (boundary : Bool), y ∈ (g '' K) ∩ (k '' J.space) →
        aes e (g '' K) (f '' J.space) y boundary →
        Nonempty (aes e (g '' K) (k '' J.space) y boundary) := by
  classical
  have apy : ∀ x ∈ J.space, ∀ y ∈ K, f x = g y →
      (x ∈ frontier J.space ↔ y ∈ B) := by
    intro x hx y hy hxy
    rw [← aBq x hx,← aQQ y hy,hxy]
  obtain ⟨i,j,n,m,P,Q,hPi,hP,hQi,hQ,hPb,hQb,csv,bt4,b5o,cVt,himage,
    _,kO⟩ := aaHv bze C D apy adX
  have c4A : closure P.inside ⊆ interior K := fun _ hx => (b5o hx).1
  have hQC : Qc (Q.boundary ℝ) := hQb.symm ▸ (D.topology j).1
  have hPC : Qc (P.boundary ℝ) := hPb.symm ▸ (C.topology i).1
  have mJS : IsConnected (Q.boundary ℝ) := hQb.symm ▸ (D.topology j).2.1
  have iOY : MapsTo f (Q.boundary ℝ) (interior R) := by
    intro x hx
    have aJB := cVt (bt4.1 hx)
    rw [← self_sdiff_frontier]
    exact ⟨hfR (interior_subset aJB),fun hh =>
      ((aBq x (interior_subset aJB)).mp hh).2 aJB⟩
  have mJT : IsClosed ((J.space ∩ f ⁻¹' (g '' K)) \ Q.boundary ℝ) := by
    rw [hQb]
    exact D.gSn j
  have mJU : IsClosed ((K ∩ g ⁻¹' (f '' J.space)) \ P.boundary ℝ) := by
    rw [hPb]
    exact C.gSn i
  have mJV (x : P2) (hx : x ∈ Q.boundary ℝ) :
      Nonempty (aes e (f '' J.space) (g '' K) (f x) false) := by
    have aJB := cVt (bt4.1 hx)
    obtain ⟨y,hy,hyx⟩ := himage.symm.subset ⟨x,hx,rfl⟩
    obtain ⟨H⟩ := abp x ⟨interior_subset aJB,
      fun hh => hh.2 aJB⟩ ⟨y,interior_subset (c4A (csv.1 hy)),hyx⟩
    exact ⟨H.swap⟩
  obtain ⟨T⟩ := qTq he (J.adC hJ)
    hK hf hg hfi hgi hfR hgR hQC hPC mJS
    (bt4.1.trans cVt) (csv.1.trans c4A) himage.symm iOY
    mJT mJU mJV (L := 8) (d := 1) (by norm_num) (by norm_num)
  obtain ⟨bjM,bKd,hinner⟩ := T.qTr Q P hQ hQi hP hPi
    rfl rfl cVt c4A kO
  obtain ⟨aaHw,_⟩ := mJW T.depth_pos T.a7g
    T.cVu P hP hPi T.keO
  have h5J : MapsTo g (closure T.cVu.inner.inside) (interior R) := by
    intro x hx
    have aJB := b5o (subset_closure (aaHw hx))
    exact (mem_interior_iff_notMem_frontier (hgR (interior_subset aJB.1))).mpr
      (fun hh => aJB.2 ((aQQ x (interior_subset aJB.1)).mp hh))
  let := D.dtC
  have hcover : ⋃ i, D.pieces i = J.space ∩ f ⁻¹' (g '' K) :=
    D.cover.symm.trans D.bcY
  obtain ⟨k,hk,hki,hkR,aas,cW,kZ,hsource,hcount,mD⟩ :=
    qTs hR he J hJ T.depth_pos T.a7g T.ciW
      T.cVu f g hK hf hg hfi hgi hfR aBq bjM
      (bKd.trans interior_subset) h5J
      T.iG T.iG_PL T.iG_interior T.iG_fibers hinner
      T.keP T.keQ T.keR T.keS D.pieces
      (fun i => (D.topology i).1.isClosed) D.disjoint hcover (fun i => (D.topology i).2.1)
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
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option quotPrecheck false
set_option maxHeartbeats 1200000
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
local notation "Rect" => (J ×ˢ I)
local notation "Ends" => (({0,1} : Set ℝ) ×ˢ I)
local notation "Sides" => (J ×ˢ ({-1,1} : Set ℝ))
local notation "Corners" => (({0,1} : Set ℝ) ×ˢ ({-1,1} : Set ℝ))
local notation "RectRim" => Ends ∪ Sides
local notation "Wide" => (Icc (-1 : ℝ) 2 ×ˢ I)
local notation "WideRim" => ((({-1,2} : Set ℝ) ×ˢ I) ∪ (Icc (-1 : ℝ) 2 ×ˢ ({-1,1} : Set ℝ)))
theorem aiV.aaGX
    {ι κ α V : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D S W : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (s : oG e S) (hSR : S ⊆ interior (p7 ι κ L))
    (hn : ¬∃ B,B ⊆ p7 ι κ L ∧ Nonempty (adW e B S))
    (hW : j3 e W) (hWS : frontier W = S) :
    let X := lY ι κ L
    let R := p7 ι κ L
    let E := closure (R \ D)
    ∀ (_hcross : ∀ x ∈ S ∩ frontier E,∃ H : OpenPartialHomeomorph X V3,
      x ∈ H.source ∧ H x = 0 ∧
      (∀ i,(e i).symm.trans H ∈ jz V3) ∧
      (∀ y ∈ H.source,y ∈ S ↔ H y 1 = 0) ∧
      ∀ y ∈ H.source,y ∈ frontier E ↔ H y 0 = 0)
      {j : V2 → X} (P : uY e (E ∩ W) j)
      (_hNfront : frontier (E ∩ W) = (E ∩ W) ∩ (frontier E ∪ S))
      (_hPO : MapsTo P.map (Disk ×ˢ I) (interior R))
      {d U C : Set V} {a₀ a₁ : V}
      (_hd : c8 P2 d (U ∪ C))
      (_hU : c8 ℝ U {a₀,a₁}) (_hC : c8 ℝ C {a₀,a₁})
      (_hab : a₀ ≠ a₁) (_hUC : U ∩ C = {a₀,a₁})
      (H : Disk ≃ₜ d) (_hH : H.f8)
      (_hHrim : ∀ z : Disk,(z : V2) ∈ Rim ↔ (H z : V) ∈ U ∪ C)
      {f : V → X} (_hj : ∀ z : Disk,j z = f (H z))
      (_hjU : ∀ z : Disk,j z ∈ frontier E ↔ (H z : V) ∈ U)
      (_hjC : ∀ z : Disk,j z ∈ S ↔ (H z : V) ∈ C)
      (_hmark : ∀ z ∈ Rim,∀ t ∈ I,
        (P.map (z,t) ∈ frontier E ↔ j z ∈ frontier E) ∧
        (P.map (z,t) ∈ S ↔ j z ∈ S)),
    ∃ (S' : Set X) (r : P2 → X),
      Nonempty (oG e S') ∧ S' ⊆ interior R ∧
      (¬∃ A,A ⊆ R ∧ Nonempty (adW e A S')) ∧
      e5 e r Rect ∧ InjOn r Rect ∧
      r '' Rect ⊆ frontier E ∩ D ∧ r (0,0) = f a₀ ∧ r (1,0) = f a₁ ∧
      r '' Rect ∩ (S ∩ frontier E) = r '' Ends ∧
      S' ∩ frontier E = ((S ∩ frontier E) \ (r '' Ends \ r '' Corners)) ∪ r '' Sides ∧
      ∀ x ∈ S' ∩ frontier E,∃ G : OpenPartialHomeomorph X V3,
        x ∈ G.source ∧ G x = 0 ∧
        (∀ i,(e i).symm.trans G ∈ jz V3) ∧
        (∀ y ∈ G.source,y ∈ S' ↔ G y 1 = 0) ∧
        ∀ y ∈ G.source,y ∈ frontier E ↔ G y 0 = 0 := by
  classical
  intro X R E mD j P bDX hPO d U C a₀ a₁ hd hU hC hab hUC H hH aRy f hj hjU hjC hmark
  obtain ⟨k,B,T,r,a,cap,hk,hki,hk0,hkP,hB,hT,hball,hBE,hBR,hkE,hkS,
    hr,hri,aNN,dIa,hBF,hTF,bpp,dX9,hr0,hr1,hrS,ha,hai,aM5,mJN,haT,har,haF,
    hcap,mJO,qTf,eMm,csc,e1t,mJP,mJQ,fYW,hret,
    Q,T',S',f',g,d',q',⟨bQ⟩,hQ,hQR,aaHk,hf',hfi',hQS,hfT,
    hd',hg,hgi,hgd,hgq,hSp,hs',hSR',hn',mJR,qTg,hnew⟩ :=
    b.aaHl he hdim hi s hSR hn hW hWS mD
      P bDX hPO hd hU hC hab hUC H hH aRy hj hjU hjC hmark
  obtain ⟨Hc,v,c,vInv,hHc,hv,hHv,hc,hci,afys,hHi,afyt,keN,K,q,Pc,hPc,afyu⟩ := hret
  have bJC : v '' Disk = Rect := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact hHv ⟨z,hz⟩ ▸ (Hc ⟨z,hz⟩).property
    · intro z hz
      refine ⟨Hc.symm ⟨z,hz⟩,(Hc.symm ⟨z,hz⟩).property,?_⟩
      rw [←hHv,Hc.apply_symm_apply]
  have qTh : (r ∘ v) '' Disk = r '' Rect := by rw [image_comp,bJC]
  have dQA : B = P.map '' (Disk ×ˢ Icc (-1/2 : ℝ) (1/2)) := by
    rw [hB]
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      refine ⟨(H.symm ⟨z.1,hz.1⟩,z.2/2),⟨(H.symm ⟨z.1,hz.1⟩).property,?_⟩,
        (hkP z hz).symm⟩
      constructor <;> linarith [hz.2.1,hz.2.2]
    · rintro _ ⟨z,hz,rfl⟩
      have ht : 2*z.2 ∈ I := by constructor <;> linarith [hz.2.1,hz.2.2]
      refine ⟨((H ⟨z.1,hz.1⟩ : V),2*z.2),⟨(H ⟨z.1,hz.1⟩).property,ht⟩,?_⟩
      rw [hkP _ ⟨(H ⟨z.1,hz.1⟩).property,ht⟩]
      simp only [H.symm_apply_apply]
      congr 1
      apply Prod.ext
      · rfl
      · dsimp
        ring
  have qTi : cap '' (Rect ×ˢ J) = Pc.map '' (Disk ×ˢ J) := by rw [hPc]; exact keN
  have qTj : Q = B ∪ Pc.map '' (Disk ×ˢ J) := by rw [←qTi]; exact hQ
  have qTk : B ∩ frontier E = (r ∘ v) '' Disk := hBF.trans qTh.symm
  have aaHm : Pc.map '' (Disk ×ˢ J) ∩ E = (r ∘ v) '' Disk := by
    rw [←qTi,mJQ,qTh]
  have qTl : f' '' Wide ⊆ S := fun _ hx => (hQS.symm.subset hx).2
  have bYQ : (S \ f' '' Wide).Nonempty := by
    by_contra hnone
    have hSQ : S ⊆ Q := by
      intro x hx
      apply (hQS.symm.subset ?_).1
      by_contra hnot
      exact hnone ⟨x,hx,hnot⟩
    obtain ⟨A,hAQ,hA⟩ := s.qSp he.compatible bQ hSQ
    exact hn ⟨A,hAQ.trans (hQR.trans interior_subset),hA⟩
  have qTm : Sides ⊆ Rect := by
    rintro z ⟨hz,ht⟩
    refine ⟨hz,?_⟩
    rcases ht with ht | ht <;> norm_num [show z.2 = _ from ht]
  have gR8 : (T' \ f' '' Wide).Nonempty := by
    have hz : ((1/2,1) : P2) ∈ Sides := ⟨by norm_num,by simp⟩
    have hxg := (qTg.symm.subset ⟨(1/2,1),hz,rfl⟩).1
    refine ⟨r (1/2,1),(hgd.subset hxg).1,?_⟩
    intro hx
    have hbad := (hrS (1/2,1) (qTm hz)).mp (qTl hx)
    norm_num at hbad
  have gSr : S' = (S \ (f' '' Wide \ f' '' WideRim)) ∪
      (T' \ (f' '' Wide \ f' '' WideRim)) := by rw [hSp,hgd]
  have mJF : r '' Rect ⊆ frontier E ∩ D := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨(dX9 hz).1.1,b.ball.aoY
      ((b.eCh he hdim hi (dX9 hz).2).mp (dX9 hz).1.1)⟩
  have htrace : r '' Rect ∩ (S ∩ frontier E) = r '' Ends := by
    apply Subset.antisymm
    · rintro _ ⟨⟨z,hz,rfl⟩,hzS,hzF⟩
      exact ⟨z,⟨(hrS z hz).mp hzS,hz.2⟩,rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      have hzR : z ∈ Rect := by
        refine ⟨?_,hz.2⟩
        rcases hz.1 with h | h <;> norm_num [show z.1 = _ from h]
      exact ⟨⟨z,hzR,rfl⟩,(hrS z hzR).mpr hz.1,(dX9 hzR).1.1⟩
  refine ⟨S',r,hs',hSR',hn',hr,hri,mJF,?_,?_,htrace,hnew,?_⟩
  · rw [hr0 0 (by norm_num),hk0 a₀ (hd.1 (Or.inl (hU.1 (by simp))))]
  · rw [hr1 0 (by norm_num),hk0 a₁ (hd.1 (Or.inl (hU.1 (by simp))))]
  · intro x hx
    by_cases hxQ : x ∈ Q
    · have qTn : x ∈ r '' Sides := qTg.subset ⟨mJR.subset ⟨hxQ,hx.1⟩,hx.2⟩
      by_cases hxS : x ∈ S
      · have aaHn : x ∈ r '' Corners := by
          obtain ⟨z,hz,rfl⟩ := qTn
          exact ⟨z,⟨(hrS z (qTm hz)).mp hxS,hz.2⟩,rfl⟩
        obtain ⟨endpoint,qTo,positive,ftR,afyv,u,hw,hq,hqi,hqd,hq0,
          hu,hui,aw6,hu0,e1r,huF,huS,huB⟩ :=
          P.aaHf bDX hPO hd hU hC hab hUC H hH aRy
            hj hjU hjC hmark hkP hr0 hr1 aaHn
        obtain ⟨G,hxG,hGx,hGe,hGS,hGF⟩ := b.aaG5
          he hdim hi s hW hWS bQ Pc qTj hBE aaHm qTk aaHk f' hf' hfi'
          hQS hfT bYQ gR8 hu hui (image_subset_iff.mp e1r) huF huS
          (fun z hz => by rw [dQA]; exact huB z hz) mD
        refine ⟨G,hu0 ▸ hxG,hu0 ▸ hGx,hGe,?_,hGF⟩
        simpa only [gSr] using hGS
      · obtain ⟨z,brL,_,positive,hxP'⟩ := P.aaDP
          (fun y hy => hd.1 (Or.inl hy)) H aRy hkP dIa qTn
        have hxP := hxP'.symm
        obtain ⟨G,hxG,hGx,_,hGe,hGS,hGF⟩ := b.aaHp
          he hdim hi hWS s.isCompact.isClosed P bDX hPO Pc bQ
          (qTj.trans (by rw [dQA])) (by rw [←dQA]; exact qTk)
          qTl brL positive (by simpa only [hxP] using hxS)
        refine ⟨G,hxP ▸ hxG,hxP ▸ hGx,hGe,?_,hGF⟩
        simpa only [gSr] using hGS
    · obtain ⟨G,hxG,hGx,_,hGe,hGS,hGF⟩ := bQ.aaHq hfT mD
        x ⟨gSr ▸ hx.1,hx.2⟩ hxQ
      refine ⟨G,hxG,hGx,hGe,?_,hGF⟩
      simpa only [gSr] using hGS
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set
namespace PoincareMT.aY
theorem aaCg
    {X Y κ : Type*} [Qb X] [Qb Y]
    {P A R : Set X} (hAP : A ⊆ P) (cW : frontier P ⊆ A)
    (Q : κ → Set X) (C : κ → Set Y)
    (hcover : A ∪ ⋃ i, Q i = P) (hQR : ∀ i, Q i ⊆ R)
    (f : X → Y) (G : P ≃ₜ (f '' A ∪ ⋃ i, C i : Set Y))
    (hG : ∀ (x : X) (hx : x ∈ A), (G ⟨x,hAP hx⟩ : Y) = f x)
    (hGQ : ∀ i (x : P), (x : X) ∈ Q i ↔ (G x : Y) ∈ C i) :
    (∀ x : P, (x : X) ∈ R ↔ (G x : Y) ∈ f '' (A ∩ R) ∪ ⋃ i, C i) ∧
    ∃ H : interior P ≃ₜ
      ((f '' A ∪ ⋃ i, C i) \ f '' frontier P : Set Y),
      (∀ x : interior P, (H x : Y) = G ⟨x,interior_subset x.property⟩) ∧
      (∀ x : interior P, (x : X) ∈ A → (H x : Y) = f x) ∧
      ∀ x : interior P, (x : X) ∈ R ↔ (H x : Y) ∈ f '' (A ∩ R) ∪ ⋃ i, C i := by
  have hinner (x : P) : (x : X) ∈ R ↔ (G x : Y) ∈ f '' (A ∩ R) ∪ ⋃ i, C i := by
    constructor
    · intro hxR
      rcases hcover.symm.subset x.property with hxA | hxQ
      · exact Or.inl ⟨x,⟨hxA,hxR⟩,(hG x hxA).symm⟩
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hxQ
        exact Or.inr (mem_iUnion.mpr ⟨i,(hGQ i x).mp hi⟩)
    · rintro (⟨y,hy,a0u⟩ | hxC)
      · have heq : G ⟨y,hAP hy.1⟩ = G x := Subtype.ext ((hG y hy.1).trans a0u)
        exact congrArg Subtype.val (G.injective heq) ▸ hy.2
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hxC
        exact hQR i ((hGQ i x).mpr hi)
  have fq (x : P) : (x : X) ∈ frontier P ↔ (G x : Y) ∈ f '' frontier P := by
    constructor
    · intro hx
      exact ⟨x,hx,(hG x (cW hx)).symm⟩
    · rintro ⟨y,hy,a0u⟩
      have heq : G ⟨y,hAP (cW hy)⟩ = G x :=
        Subtype.ext ((hG y (cW hy)).trans a0u)
      exact congrArg Subtype.val (G.injective heq) ▸ hy
  have hmark (x : P) : (x : X) ∈ interior P ↔
      (G x : Y) ∈ (f '' A ∪ ⋃ i, C i) \ f '' frontier P := by
    rw [mem_sdiff,and_iff_right (G x).property,←fq]
    exact mem_interior_iff_notMem_frontier x.property
  let H : interior P ≃ₜ ((f '' A ∪ ⋃ i, C i) \ f '' frontier P : Set Y) :=
    G.aqz interior_subset sdiff_subset hmark
  exact ⟨hinner,H,fun _ => rfl,fun x hx => hG x hx,
    fun x => hinner ⟨x,interior_subset x.property⟩⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Square" => Set.prod (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1)
local notation "Cube" => Set.prod Square (Icc (-1 : ℝ) 1)
local notation "OpenCube" => Set.prod (Set.prod (Ioo (-1 : ℝ) 1) (Ioo (-1 : ℝ) 1)) (Ioo (-1 : ℝ) 1)
section
variable {ι κ α β E : Type*} [Fintype ι] [Fintype κ] [Finite β] [DecidableEq β]
  [Qd E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
local notation "X" => lY ι κ L
local notation "R" => p7 ι κ L
theorem aiV.aaBV
    {e : α → Qa X V3} {f : X → E} {D Q₀ : Set X}
    (b : aiV ι κ L e D)
    (he : j3 e R)
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 2)
    (O₀ S : β → Set X) (sS : ∀ i, oG e (S i))
    (W₀ : ∀ i, (S i × unitInterval) ≃ₜ closure (O₀ i))
    (a7a : Q₀ = R \ ⋃ i, O₀ i) (hQ₀ : Qc Q₀) (aVX : j3 e Q₀)
    (hO₀ : ∀ i, IsOpen (O₀ i)) (aYm : ∀ i, closure (O₀ i) ⊆ interior R)
    (a2c : Pairwise fun i j => Disjoint (closure (O₀ i)) (closure (O₀ j)))
    (aEU : ∀ i z, (W₀ i z : X) ∈ O₀ i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (aKi : ∀ i z, (W₀ i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    (aQz : ∀ i, S i ⊆ closure (O₀ i))
    (B₀ : β × Bool → Set X) (sB₀ : ∀ i, oG e (B₀ i))
    (a3r : Pairwise fun i j => Disjoint (B₀ i) (B₀ j))
    (a7b : ∀ i, B₀ i ⊆ closure (O₀ i.1))
    (aJg : frontier Q₀ = frontier R ∪ ⋃ i, B₀ i)
    (hno : ank e f Q₀)
    (K : SimplicialComplex ℝ E) (g : E → X)
    (hf : ∀ j, k7 (f ∘ (e j).symm) (e j).target)
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hreal : ∀ x ∈ R, f x ∈ K.space ∧ g (f x) = x) :
    ∃ (p : P3 → X) (t : ℝ),
      t ∈ Ioo (-(1/2 : ℝ)) (1/2) ∧
      e5 e p Cube ∧ InjOn p Cube ∧ p '' Cube = D ∧
      (∀ z ∈ Cube, p z ∈ frontier R ↔ |z.1.1| = 1 ∨ |z.1.2| = 1) ∧
      MapsTo p OpenCube (interior R) ∧
      ∃ (S' : β → Set X) (_sS' : ∀ i, oG e (S' i)),
        Pairwise (fun i j => Disjoint (S' i) (S' j)) ∧ (∀ i, S' i ⊆ interior R) ∧
        Disjoint (⋃ i, S' i) (p '' (Square ×ˢ {t})) ∧
        ∃ (O' : β → Set X) (W' : ∀ i, (S' i × unitInterval) ≃ₜ closure (O' i))
          (B' : β × Bool → Set X) (_sB' : ∀ i, oG e (B' i)),
          (∀ i, IsOpen (O' i) ∧ closure (O' i) ⊆ interior R) ∧
          Pairwise (fun i j => Disjoint (closure (O' i)) (closure (O' j))) ∧
          (∀ i z, (W' i z : X) ∈ O' i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) ∧
          (∀ i z, (W' i z : X) ∈ S' i ↔ (z.2 : ℝ) = 1/2) ∧
          (∀ i, S' i ⊆ closure (O' i)) ∧
          Qc (R \ ⋃ i, O' i) ∧ j3 e (R \ ⋃ i, O' i) ∧
          ank e f (R \ ⋃ i, O' i) ∧
          Pairwise (fun i j => Disjoint (B' i) (B' j)) ∧
          (∀ i, B' i ⊆ closure (O' i.1)) ∧ frontier (R \ ⋃ i, O' i) = frontier R ∪ ⋃ i, B' i := by
  have hdis : Pairwise fun i j => Disjoint (S i) (S j) :=
    fun i j hij => (a2c hij).mono (aQz i) (aQz j)
  have hSR : ∀ i, S i ⊆ interior R := fun i => (aQz i).trans (aYm i)
  obtain ⟨p,Q,J,t,ht,hp,hpi,hpD,hQs,hQt,bs3,hQ,hJ,hJQ,bze,hJR,
      hall,_,hinner,hpres,lU,mD,_,kZ⟩ :=
    b.aaBW he hdim hi S sS hdis hSR
  obtain ⟨S',sS',aKY,hSR',hsupport,hfree,j8⟩ :=
    aaBX O₀ S sS hdis W₀ a7a hQ₀ aVX
      hO₀ aYm a2c aEU aKi aQz B₀ sB₀ a3r a7b aJg hno
      (bDR ι κ L) he hSR K g hf hg hgi hreal
      Q hQ J hJ hJQ bze hJR bbq t hpres lU mD
  have qRs : Square ×ˢ {t} ⊆ Cube := by
    intro z hz
    have hzt : z.2 = t := hz.2
    exact ⟨hz.1,by constructor <;> linarith [ht.1,ht.2]⟩
  have w7 : ∀ z ∈ Square ×ˢ {t}, p z ∈ ⋃ i, S' i →
      bbq.symm z ∈ interior J.space := by
    apply aaBY p hpi Q bbq
      (fun _ hx => hJQ (interior_subset hx)) hQt bs3 _ qRs ?_ hsupport
    intro z hz hzS
    have hzt : z.2 = t := hz.2
    exact hall z (qRs hz) (hzt ▸ ht) hzS
  refine ⟨p,t,ht,hp,hpi,hpD,kZ,hinner,S',sS',aKY,hSR',?_,j8⟩
  exact aaBZ _ p Q bbq
    J.space hJQ hQt bs3 t (fun z hz hzS => interior_subset (w7 z hz hzS)) hfree
end
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aavX
    {E X ι κ : Type*} [Qd E] [NormedSpace ℝ E]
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
    (hSZ : Disjoint (⋃ i, S i) Z) (hSV : Disjoint (⋃ i, S i) (g '' K.vertices))
    (alO : ∀ a ∈ K.faces, a.card = 2 →
      ((⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (k9 : ∀ i a, a ∈ K.faces → a.card = 2 → apP e (S i) K g a)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (Q : K.acf 3 → Qa X V3)
    (hQ : ∀ s i, (e i).symm.trans (Q s) ∈ jz V3)
    (A : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (hA : ∀ s, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set E)))
    (dgo : ∀ s, b7G (Q s) (⋃ i, S i) g s.1 (A s))
    (t : Finset (K.acf 3)) :
    ∃ (S' : κ → Set X) (_sS' : ∀ i, oG e (S' i)),
      (Pairwise fun i j => Disjoint (S' i) (S' j)) ∧
      Disjoint (⋃ i, S' i) Z ∧ (∀ i, S' i ⊆ interior R) ∧
      Disjoint (⋃ i, S' i) (g '' K.vertices) ∧
      (∀ a ∈ K.faces, a.card = 2 →
        ((⋃ i, S' i) ∩ (g '' convexHull ℝ (a : Set E))).Finite) ∧
      (∀ i a, a ∈ K.faces → a.card = 2 → apP e (S' i) K g a) ∧
      (∀ a ∈ K.faces, a.card ≤ 2 →
        (⋃ i, S' i) ∩ (g '' convexHull ℝ (a : Set E)) ⊆
          (⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))) ∧
      (∀ s, b7G (Q s) (⋃ i, S' i) g s.1 (A s)) ∧
      (∀ s ∈ t, a4S (Q s) (⋃ i, S' i) g s.1 (A s)) ∧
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
  induction t using Finset.induction_on generalizing S Q₀ O₀ B₀ with
  | empty =>
    exact ⟨S,sS,hdis,hSZ,hSR,hSV,alO,k9,(fun _ _ _ => Subset.rfl),
      dgo,(by simp),O₀,W₀,B₀,sB₀,(fun i => ⟨hO₀ i,aYm i⟩),
      a2c,aEU,aKi,aQz,a7a ▸ hQ₀,a7a ▸ aVX,a7a ▸ hno,
      a3r,a7b,a7a ▸ aJg⟩
  | @insert s t hst ih =>
    obtain ⟨S0,sS0,iCW,hSZ0,gEN,hSV0,aav1,iNO,aav2,qPB,aav3,
      O0,W0,B0,sB0,hO0,aav5,hW0,aav6,hSC0,aav8,aav9,hno0,aawb,aawc,boM⟩ :=
      ih (S := S) (sS := sS) (hdis := hdis) (hSR := hSR)
        (O₀ := O₀) (W₀ := W₀) (a7a := a7a) (hQ₀ := hQ₀) (aVX := aVX)
        (hO₀ := hO₀) (aYm := aYm) (a2c := a2c) (aEU := aEU)
        (aKi := aKi) (aQz := aQz) (B₀ := B₀) (sB₀ := sB₀)
        (a3r := a3r) (a7b := a7b) (aJg := aJg) (hno := hno)
        (hSZ := hSZ) (hSV := hSV) (alO := alO) (k9 := k9) (dgo := dgo)
    obtain ⟨G,hG,hGT,hdim,a5u,hint,hext,hfinite,mD,aqe⟩ := qPB s
    obtain ⟨S1,H,sS1,eWS,mGi,iNL,mGj,abZ,hHG,hH,hHT,mGk,mGl,
      e0S,kdj,mGm,aawd,f6x,kcU,gvG⟩ :=
      aavq S0 sS0 iCW K N hK hNK g hg hgi
        hKR hR aZc gEN f6f hZ hmark hf hreal O0 W0 rfl aav8 aav9
        (fun i => (hO0 i).1) (fun i => (hO0 i).2) aav5 hW0 aav6 hSC0 B0 sB0
        aawb aawc boM hno0 s.2.1 s.2.2 (Q s) (A s) (hmap s) (hA s)
        G hG hGT a5u hSZ0 hdim hfinite hint hext he hcover (hQ s) mD iNO
    have hdegree (v : H.vertices) :
        (H.lJ.pZ.neighborSet v).ncard =
          (G.lJ.pZ.neighborSet ⟨v.val,hHG v.property⟩).ncard := by
      by_cases hv : (v : V3) ∈ intrinsicInterior ℝ (convexHull ℝ (A s '' (s.1 : Set E)))
      · exact (e0S v hv).trans (hint ⟨v.val,hHG v.property⟩ hv).symm
      · exact (kdj v hv).trans (hext ⟨v.val,hHG v.property⟩ hv).symm
    have hnew : a4S (Q s) (⋃ i, S1 i) g s.1 (A s) :=
      ⟨H,hH,hHT,mGk,mGl,e0S,kdj,mGm,f6x,
        G.mFX H hG hHG hdegree s.1 (A s) aqe,aawd⟩
    have axW (a : Finset E) (ha : a ∈ K.faces) (hac : a.card ≤ 2) :
        (⋃ i, S1 i) ∩ (g '' convexHull ℝ (a : Set E)) ⊆
          (⋃ i, S0 i) ∩ (g '' convexHull ℝ (a : Set E)) := by
      apply abZ a ha (by omega)
      intro hh
      have := congrArg Finset.card hh
      have := s.2.2
      omega
    have mGG : Disjoint (⋃ i, S1 i) (g '' K.vertices) := by
      apply disjoint_left.mpr
      rintro x hx ⟨z,hz,rfl⟩
      have n8 : ({z} : Finset E) ∈ K.faces := hz
      have ca6 : g z ∈ g '' convexHull ℝ (({z} : Finset E) : Set E) := by
        apply mem_image_of_mem
        simp
      exact disjoint_left.mp hSV0
        (axW {z} n8 (by simp) ⟨hx,ca6⟩).1 ⟨z,hz,rfl⟩
    refine ⟨S1,sS1,eWS,mGi,iNL,mGG,
      (fun a ha ha2 => (aav1 a ha ha2).subset (axW a ha ha2.le)),
      mGj,(fun a ha hac => (axW a ha hac).trans (aav2 a ha hac)),
      ?_,?_,gvG⟩
    · intro q
      by_cases hqs : q = s
      · subst q
        exact hnew.aatv
      · exact (kcU q.1 q.2.1 q.2.2 (fun h => hqs (Subtype.ext h)) (Q q) (A q)).1
          (qPB q)
    · intro q hq
      by_cases hqs : q = s
      · subst q
        exact hnew
      · exact (kcU q.1 q.2.1 q.2.2 (fun h => hqs (Subtype.ext h)) (Q q) (A q)).2
          (aav3 q ((Finset.mem_insert.mp hq).resolve_left hqs))
theorem aawe
    {E X ι κ : Type*} [Qd E] [NormedSpace ℝ E]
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
    (hSZ : Disjoint (⋃ i, S i) Z) (hSV : Disjoint (⋃ i, S i) (g '' K.vertices))
    (alO : ∀ a ∈ K.faces, a.card = 2 →
      ((⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (k9 : ∀ i a, a ∈ K.faces → a.card = 2 → apP e (S i) K g a)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (Q : K.acf 3 → Qa X V3)
    (hQ : ∀ s i, (e i).symm.trans (Q s) ∈ jz V3)
    (A : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (hA : ∀ s, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set E)))
    (dgo : ∀ s, b7G (Q s) (⋃ i, S i) g s.1 (A s))
    :
    ∃ (S' : κ → Set X) (_sS' : ∀ i, oG e (S' i)),
      (Pairwise fun i j => Disjoint (S' i) (S' j)) ∧
      Disjoint (⋃ i, S' i) Z ∧ (∀ i, S' i ⊆ interior R) ∧
      Disjoint (⋃ i, S' i) (g '' K.vertices) ∧
      (∀ a ∈ K.faces, a.card = 2 →
        ((⋃ i, S' i) ∩ (g '' convexHull ℝ (a : Set E))).Finite) ∧
      (∀ i a, a ∈ K.faces → a.card = 2 → apP e (S' i) K g a) ∧
      (∀ a ∈ K.faces, a.card ≤ 2 →
        (⋃ i, S' i) ∩ (g '' convexHull ℝ (a : Set E)) ⊆
          (⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))) ∧
      (∀ s, b7G (Q s) (⋃ i, S' i) g s.1 (A s)) ∧
      (∀ s, a4S (Q s) (⋃ i, S' i) g s.1 (A s)) ∧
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
  let := K.bwK hK 3
  let := Fintype.ofFinite (K.acf 3)
  obtain ⟨S',sS',aKY,mE5,hSR',mFV,aawf,bQO,aawg,aawh,aGM,dm6⟩ :=
    aavX S sS hdis K N hK hNK g hg hgi
      hKR hR aZc hSR f6f hZ hmark hf hreal O₀ W₀ a7a hQ₀ aVX hO₀ aYm
      a2c aEU aKi aQz B₀ sB₀ a3r a7b aJg hno hSZ hSV alO
      k9 he hcover Q hQ A hmap hA dgo Finset.univ
  exact ⟨S',sS',aKY,mE5,hSR',mFV,aawf,bQO,aawg,aawh,
    fun s => aGM s (Finset.mem_univ s),dm6⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
universe u
local notation "V3" => (Fin 3 → ℝ)
theorem ank.aaAk
    {E : Type u} {X ι κ : Type*}
    [Qd E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] [MetricSpace X] [Finite κ]
    {e : ι → Qa X V3} {f : X → E}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (Q : K.acf 3 → Qa X V3)
    (hQ : ∀ s j, (e j).symm.trans (Q s) ∈ jz V3)
    (A : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (hA : ∀ s, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set E)))
    {R : Set X} (hR : Qc R) (aZc : j3 e R)
    (hKR : g '' K.space ⊆ R)
    (hf : ∀ j, k7 (f ∘ (e j).symm) (e j).target)
    (hreal : ∀ x ∈ R, f x ∈ K.space ∧ g (f x) = x)
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hS : ∀ i, S i ⊆ g '' K.space) (hSR : ∀ i, S i ⊆ interior R)
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (kO : Disjoint (⋃ i, S i) (g '' K.vertices))
    (u6 : ∀ i a, a ∈ K.faces → a.card = 2 → apP e (S i) K g a)
    (alO : ∀ a ∈ K.faces, a.card = 2 →
      ((⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (arx : ∀ s,
      a4S (Q s) (⋃ i, S i) g s.1 (A s))
    (O₀ : κ → Set X) (W₀ : ∀ i, (S i × unitInterval) ≃ₜ closure (O₀ i))
    (hQ₀ : Qc (R \ ⋃ i, O₀ i)) (aVX : j3 e (R \ ⋃ i, O₀ i))
    (hO₀ : ∀ i, IsOpen (O₀ i)) (aYm : ∀ i, closure (O₀ i) ⊆ interior R)
    (a2c : Pairwise fun i j => Disjoint (closure (O₀ i)) (closure (O₀ j)))
    (aEU : ∀ i z, (W₀ i z : X) ∈ O₀ i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (aKi : ∀ i z, (W₀ i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    (aQz : ∀ i, S i ⊆ closure (O₀ i))
    (B₀ : κ × Bool → Set X) (sB₀ : ∀ j, oG e (B₀ j))
    (a3r : Pairwise fun j k => Disjoint (B₀ j) (B₀ k))
    (a7b : ∀ j, B₀ j ⊆ closure (O₀ j.1))
    (aJg : frontier (R \ ⋃ i, O₀ i) = frontier R ∪ ⋃ j, B₀ j)
    (hno : ank e f (R \ ⋃ i, O₀ i)) :
    ∃ (N : κ → Set X) (sN : ∀ i, oG e (N i)),
      (∀ i, N i ⊆ g '' K.space) ∧ (∀ i, N i ⊆ interior R) ∧
      Pairwise (fun i j => Disjoint (N i) (N j)) ∧
      Disjoint (⋃ i, N i) (g '' K.vertices) ∧
      (∀ i a, a ∈ K.faces → a.card = 2 → apP e (N i) K g a) ∧
      (∀ a ∈ K.faces, a.card = 2 →
        ((⋃ i, N i) ∩ (g '' convexHull ℝ (a : Set E))).Finite) ∧
      (∀ s, a4S (Q s) (⋃ i, N i) g s.1 (A s)) ∧
      cEq K hK g (⋃ i, N i) = 0 ∧
      Nonempty (aeQ.bgl K g (⋃ i, N i)) ∧
      ∃ (O : κ → Set X) (W : ∀ i, (N i × unitInterval) ≃ₜ closure (O i)),
        Qc (R \ ⋃ i, O i) ∧ j3 e (R \ ⋃ i, O i) ∧
        ank e f (R \ ⋃ i, O i) ∧
        (∀ i, IsOpen (O i)) ∧ (∀ i, closure (O i) ⊆ interior R) ∧
        Pairwise (fun i j => Disjoint (closure (O i)) (closure (O j))) ∧
        (∀ i z, (W i z : X) ∈ O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) ∧
        (∀ i z, (W i z : X) ∈ N i ↔ (z.2 : ℝ) = 1/2) ∧
        (∀ i, N i ⊆ closure (O i)) ∧
        ∃ (B : κ × Bool → Set X) (_sB : ∀ j, oG e (B j)),
          Pairwise (fun j k => Disjoint (B j) (B k)) ∧
          (∀ j, B j ⊆ closure (O j.1)) ∧
          frontier (R \ ⋃ i, O i) = frontier R ∪ ⋃ j, B j := by
  classical
  have hfi : InjOn f (g '' K.space) := by
    intro x hx y hy hxy
    exact (hreal x (hKR hx)).2.symm.trans
      ((congrArg g hxy).trans (hreal y (hKR hy)).2)
  induction hn : cEq K hK g (⋃ i, S i)
      using Nat.strong_induction_on generalizing S O₀ B₀ with
  | h n ih =>
    by_cases hz : n = 0
    · refine ⟨S,sS,hS,hSR,hdis,kO,u6,alO,arx,hn.trans hz,?_,
        O₀,W₀,hQ₀,aVX,hno,hO₀,aYm,a2c,aEU,aKi,aQz,
        B₀,sB₀,a3r,a7b,aJg⟩
      apply aeQ.aaRR
      intro t ht ht4
      exact hno.aaRS aZc.compatible
        K hK g hg hgi Q A hmap hA S sS hS hdis kO alO arx
        hQ₀ aVX B₀ sB₀ a3r aJg hf hfi O₀ W₀ rfl hO₀ (fun i => (aYm i).trans interior_subset) a2c
        aQz aEU aKi ht ht4
        ((image_mono (K.convexHull_subset_space ht)).trans hKR)
        (aaRT K hK g (⋃ i, S i) (hn.trans hz) ht ht4)
    obtain ⟨t,ht,ht4,mo⟩ := aaRU
      K hK g (⋃ i, S i) (by rwa [hn])
    obtain ⟨N,sN,O,W,B,sB,hNK,hNR,coO,dFE,dez,e0t,aF8,
        hcard,aRe,hO,blM,amu,bkS,hNC,j8,b25,dgi,avM,hBsub,cW⟩ :=
      hno.aaRC K hK g hg hgi Q hQ A hmap hA
        S sS hS hdis kO u6 alO arx ht ht4 hR aZc hSR
        ((image_mono (K.convexHull_subset_space ht)).trans hKR) hf hreal
        O₀ W₀ rfl hQ₀ aVX hO₀ aYm a2c aEU aKi
        aQz B₀ sB₀ a3r a7b aJg mo
    have hlt : cEq K hK g (⋃ i, N i) < n := by
      rwa [hn] at aRe
    exact ih _ hlt N sN hNK hNR coO dFE e0t dez aF8 O W
      j8 b25 (fun i => (hO i).1) (fun i => (hO i).2)
      blM amu bkS hNC B sB avM hBsub cW dgi rfl
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem dYv
    {E : Type*} [Qb E] {A B M : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (G : Square ≃ₜ M)
    (hMB : M ⊆ B) (flip : Bool)
    (oA : ∀ (u t : I),
      (H.symm ⟨G ⟨(u,afQ flip t),u.property,(afQ flip t).property⟩,
        hMB (G _).property⟩ : E × ℝ) =
        ((G ⟨(u,afQ flip 0),u.property,(afQ flip 0).property⟩ : E),(t : ℝ)))
    (u t : I) :
    (H.symm ⟨G ⟨(u,t),u.property,t.property⟩,hMB (G _).property⟩ : E × ℝ) =
      ((G ⟨(u,afQ flip 0),u.property,(afQ flip 0).property⟩ : E),
        (afQ flip t : ℝ)) := by
  simpa only [aaUy] using oA u (afQ flip t)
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
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
theorem ab7n
    {ι : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (phi psi oF : C(H0, H0)) {R A : Set X0}
    (heR : j3 e R) (hA : IsCompact A) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 psi x = q5 phi x)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (hreg : ∀ theta ∈ ({a, b} : Set ℝ),
      bEk e R phi (theta : C0))
    (geometry : b3M e R psi a b)
    (kJ : wM oF = wM psi)
    (fq : (frontier R ∩ wM phi ⁻¹' {(a : C0)}).Nonempty) :
    ∀ side : Bool,
      let N := R ∩ wM oF ⁻¹'
        AddCircle.nV p (if side then b else a) (if side then a + p else b)
      ∀ x : N, Function.Injective
        (FundamentalGroup.map (ContinuousMap.inclusion (inter_subset_left : N ⊆ R)) x) := by
  classical
  let : Fact (0 < p) := ⟨by norm_num⟩
  let : TopologicalSpace.MetrizableSpace X0 :=
    (afz.trans ahg).isEmbedding.metrizableSpace
  let : MetricSpace X0 := TopologicalSpace.metrizableSpaceMetric X0
  let q := wM psi
  let face (theta : ℝ) := R ∩ q ⁻¹' {(theta : C0)}
  let lo (side : Bool) : ℝ := if side then b else a
  let up (side : Bool) : ℝ := if side then a + p else b
  let cut (side : Bool) : ℝ := if side then (a + b) / 2 else 0
  let slab (side : Bool) := R ∩ q ⁻¹' AddCircle.nV p (lo side) (up side)
  have e43 : (face a).Nonempty := by
    obtain ⟨x, hxB, hxq⟩ := fq
    have hxA : x ∉ A := fun h => hxB.2 (hAR h)
    have bvl : q x = wM phi x := by
      rw [bnI, bnI, nT x hxA]
    exact ⟨x, heR.closed.frontier_subset hxB, bvl.trans hxq⟩
  have hinj (side : Bool) (theta : ℝ) (ht : theta ∈ ({a, b} : Set ℝ)) :
      ∃ hSN : face theta ⊆ slab side, ∀ x : face theta,
        Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hSN) x) :=
    (geometry.aHW side).2.2 theta ht
  have aCa (side : Bool) (theta : ℝ) (ht : theta ∈ ({a, b} : Set ℝ))
      (x : X0) (hx : x ∈ face theta ∩ frontier R) :
      ∃ (normal tangent : V3 →ᴬ[ℝ] ℝ) (w v : V3) (G : OpenPartialHomeomorph X0 V3),
        normal.contLinear w = 1 ∧ normal.contLinear v = 0 ∧ tangent.contLinear v = 1 ∧
        x ∈ G.source ∧ (∀ y ∈ G.source, y ∈ slab side ↔ 0 ≤ normal (G y)) ∧
        ∀ y ∈ G.source, y ∈ face theta ↔ normal (G y) = 0 ∧ tangent (G y) ≤ 0 := by
    obtain ⟨theta', ht', heq⟩ : ∃ theta' ∈ ({lo side, up side} : Set ℝ),
        (theta' : C0) = (theta : C0) := by
      cases side with
      | false => exact ⟨theta, ht, rfl⟩
      | true =>
        rcases ht with ht | ht
        · exact ⟨a + p, Or.inr rfl, by rw [AddCircle.coe_add_period, show theta = a from ht]⟩
        · exact ⟨b, Or.inl rfl, by rw [show theta = b from ht]⟩
    have hl : cut side < lo side := by cases side <;> dsimp [cut, lo] <;> linarith
    have hlu : lo side < up side := by cases side <;> dsimp [lo, up] <;> linarith
    have hu : up side < cut side + p := by cases side <;> dsimp [cut, up] <;> linarith
    have a2v : bEk e R phi (theta' : C0) := heq.symm ▸ hreg theta ht
    have hx' : x ∈ (R ∩ wM psi ⁻¹' {(theta' : C0)}) ∩ frontier R :=
      heq.symm ▸ hx
    obtain ⟨normal, tangent, w, v, G, hw, hv, htv, hxG, _, _, hN, _, hS⟩ :=
      rs8 e phi psi hA.isClosed hAR
        nT hl hlu hu ht' a2v hx'
    refine ⟨normal, tangent, w, v, G, hw, hv, htv, hxG, hN, ?_⟩
    simpa only [heq] using hS
  have hclosed (theta : ℝ) : IsClosed (face theta) :=
    heR.closed.inter (isClosed_singleton.preimage q.continuous)
  have hdis : Disjoint (face a) (face b) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show a ∈ Ico (0 : ℝ) (0 + p) by constructor <;> linarith)
      (show b ∈ Ico (0 : ℝ) (0 + p) by constructor <;> linarith)).mp (hx.2.symm.trans hy.2))
  have afn := acr.gX0 p ha hab (by simpa using hb)
  have gdi := (AddCircle.br5 p a b).isClosed
  have gdj : AddCircle.nV p a b ∩ AddCircle.nV p b (a + p) =
      {(a : C0), (b : C0)} := by
    calc
      _ = frontier (AddCircle.nV p a b) := by
        rw [frontier, gdi.closure_eq]
        change _ = AddCircle.nV p a b ∩ (interior (AddCircle.nV p a b))ᶜ
        rw [afn]
      _ = _ := AddCircle.dJZ p ha hab.le hb
  have hcover : slab false ∪ slab true = R := by
    apply Subset.antisymm (union_subset inter_subset_left inter_subset_left)
    intro x hx
    by_cases h : q x ∈ interior (AddCircle.nV p a b)
    · exact Or.inl ⟨hx, show q x ∈ AddCircle.nV p a b from interior_subset h⟩
    · exact Or.inr ⟨hx, show q x ∈ AddCircle.nV p b (a + p) from afn ▸ h⟩
  have nZ : slab false ∩ slab true = face a ∪ face b := by
    ext x
    change (x ∈ R ∧ q x ∈ AddCircle.nV p a b) ∧
      (x ∈ R ∧ q x ∈ AddCircle.nV p b (a + p)) ↔ _
    rw [and_and_and_comm, and_self, ← mem_inter_iff, gdj]
    simp only [mem_insert_iff, mem_singleton_iff, mem_union, face, mem_inter_iff, mem_preimage]
    tauto
  have a2j := rrj e
    (inter_subset_left : slab false ⊆ R) (inter_subset_left : slab true ⊆ R) hcover nZ
    (e43.mono subset_union_left) isClosed_frontier (hclosed a) (hclosed b) hdis (by
      intro T hT
      obtain ⟨side, rfl⟩ : ∃ side : Bool, T = slab side := by
        rcases hT with h | h
        · exact ⟨false, h⟩
        · exact ⟨true, h⟩
      obtain ⟨heN, hfN, _⟩ := geometry.aHW side
      refine ⟨a09.of_isClosed_subset heN.closed (subset_univ _),
        heN, hfN, ?_⟩
      intro P hP
      obtain ⟨theta, ht, rfl⟩ : ∃ theta ∈ ({a, b} : Set ℝ), P = face theta := by
        rcases hP with h | h
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨b, Or.inr rfl, h⟩
      exact ⟨hinj side theta ht, aCa side theta ht⟩)
  intro side
  dsimp only
  rw [kJ]
  cases side with
  | false => exact a2j.1
  | true => exact a2j.2
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem ab69
    (phi : C(H0, H0)) {R S : Set X0} {alpha beta : C0}
    (cW : frontier R ⊆ rG phi ⁻¹' {alpha, beta})
    (H : Ann ≃ₜ S)
    (lW : ∀ z : Ann,
      depth 8 (z : ℝ × ℝ) = -1 ∨ depth 8 (z : ℝ × ℝ) = 1 ↔
        (H z : X0) ∈ frontier R) :
    ∃ label : Bool → Bool, ∀ side : Bool, ∀ z : Circle,
      rG phi (H (dO.ab3 side z)) =
        if label side then beta else alpha := by
  classical
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  have kH (side : Bool) : ∃ b : Bool, ∀ z : Circle,
      rG phi (H (dO.ab3 side z)) =
        if b then beta else alpha := by
    let f : Circle → C0 := fun z => rG phi (H (dO.ab3 side z))
    have hf : Continuous f := (rG phi).continuous.comp
      (continuous_subtype_val.comp (H.continuous.comp (dO.b3t side)))
    have hpair (z : Circle) : f z ∈ ({alpha, beta} : Set C0) := by
      apply cW
      apply (lW _).mp
      rw [dO.bcZ]
      cases side <;> simp
    have hfin : (range f).Finite := ((finite_singleton beta).insert alpha).subset (by
      rintro _ ⟨z, rfl⟩
      exact hpair z)
    have hconstant (z : Circle) : f z = f 0 := by
      by_contra hne
      exact ((isPreconnected_range hf).infinite_of_nontrivial
        ⟨f z, mem_range_self z, f 0, mem_range_self 0, hne⟩) hfin
    rcases hpair 0 with ha | hb
    · exact ⟨false, fun z => (hconstant z).trans ha⟩
    · exact ⟨true, fun z => (hconstant z).trans hb⟩
  choose label agN using kH
  exact ⟨label, agN⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
open Set Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
open Classical in
theorem rtb
    {ι : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (phi psi : C(H0, H0)) {R A : Set X0}
    (heR : j3 e R) (hA : IsCompact A) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 psi x = q5 phi x)
    {theta other : C0} (hne : theta ≠ other)
    (hreg : bEk e R phi theta)
    {a b : ℝ}
    (hN : j3 e (R ∩ wM psi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (R ∩ wM psi ⁻¹' AddCircle.nV p a b) =
      ((R ∩ wM psi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ wM psi ⁻¹' {theta}) ∪
          (R ∩ wM psi ⁻¹' {other}))) :
    let S := R ∩ wM psi ⁻¹' {theta}
    ∃ (n : ℕ) (T : Fin n → Set X0),
      (⋃ i, T i) = S ∧ Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      ∀ i, IsCompact (T i) ∧ IsPathConnected (T i) ∧
        ∀ x ∈ T i, connectedComponentIn S x = T i := by
  classical
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let S := R ∩ wM psi ⁻¹' {theta}
  obtain ⟨s, F, K, _, g, hFc, hFi, _, hK, _, _, hKs, _,
    abw, hgi, hFg, hgS, _⟩ :=
    kqh e phi psi heR hA hAR nT hne hreg hN cW
  let : DecidableEq (s → ℝ × V3) := Classical.decEq _
  let : Finite K.vertices := (K.asy hK).to_subtype
  let I := K.lJ.pZ.ConnectedComponent
  let : Fintype I := Fintype.ofFinite I
  let U (i : I) := g '' (K.abX i).space
  have hsub (i : I) : (K.abX i).space ⊆ K.space :=
    SimplicialComplex.zV (K.aqj i)
  have hUS (i : I) : U i ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    exact hgS.subset ⟨z, hsub i hz, rfl⟩
  have hUK (i : I) : IsCompact (U i) :=
    ((K.abX i).adC
      (hK.subset (K.aqj i))).image_of_continuousOn
        (abw.continuousOn.mono (hsub i))
  have dhF (i : I) : IsPathConnected (U i) :=
    (K.bD4 i).image' (abw.continuousOn.mono (hsub i))
  have hUcover : (⋃ i, U i) = S := by
    change (⋃ i, g '' (K.abX i).space) = _
    rw [← image_iUnion, K.eCq]
    exact hgS
  have dIz : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    have heq := hgi (hsub j hw) (hsub i hz) hwz
    exact disjoint_left.mp (K.c4W hij) hz (heq ▸ hw)
  have hFK (y : X0) (hy : y ∈ S) : F y ∈ K.space := hKs.symm.subset ⟨y, hy, rfl⟩
  have hgF (y : X0) (hy : y ∈ S) : g (F y) = y := hFi (hFg (F y) (hFK y hy))
  have xO (i : I) (x : X0) (hx : x ∈ U i) : connectedComponentIn S x = U i := by
    apply Subset.antisymm
    · have hxS := hUS i hx
      have hxP : F x ∈ (K.abX i).space := by
        obtain ⟨z, hz, rfl⟩ := hx
        rw [hFg z (hsub i hz)]
        exact hz
      have hm := hFc.continuousOn.image_connectedComponentIn_subset hxS
      rw [← hKs, acr.iZ9 K hK i hxP] at hm
      intro y hy
      exact ⟨F y, hm ⟨y, hy, rfl⟩, hgF y (connectedComponentIn_subset S x hy)⟩
    · exact (dhF i).isConnected.isPreconnected.subset_connectedComponentIn hx (hUS i)
  let r := Fintype.equivFin I
  refine ⟨Fintype.card I, fun i => U (r.symm i), ?_, ?_, ?_⟩
  · calc
      (⋃ i, U (r.symm i)) = ⋃ i, U i := by
        ext x
        constructor
        · intro hx
          obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          exact mem_iUnion.mpr ⟨r.symm i, hi⟩
        · intro hx
          obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          exact mem_iUnion.mpr ⟨r i, by simpa using hi⟩
      _ = S := hUcover
  · intro i j hij
    exact dIz (fun h => hij (r.symm.injective h))
  · intro i
    exact ⟨hUK (r.symm i), dhF (r.symm i), xO (r.symm i)⟩
theorem ab7k
    {ι : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (aSF psi : C(H0, H0)) {R A : Set X0}
    (heR : j3 e R) (hA : IsCompact A) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 psi x = q5 aSF x)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (hreg : ∀ theta ∈ ({a, b} : Set ℝ), bEk e R aSF (theta : C0))
    (geometry : b3M e R psi a b)
    (hcover : ∀ theta ∈ ({a, b} : Set ℝ),
      IsCoveringMap (bnJ aSF (frontier R) theta))
    (yP : ∀ theta ∈ ({a, b} : Set ℝ), ∀ T : Set X0, T.Nonempty →
      T ⊆ R ∩ wM psi ⁻¹' {(theta : C0)} →
      (∀ x ∈ T, connectedComponentIn
        (R ∩ wM psi ⁻¹' {(theta : C0)}) x = T) →
      (T ∩ frontier R).Nonempty) :
    ∀ theta ∈ ({a, b} : Set ℝ),
      let S := R ∩ wM psi ⁻¹' {(theta : C0)}
      ∃ (n : ℕ) (T : Fin n → Set X0),
        (⋃ i, T i) = S ∧ Pairwise (fun i j => Disjoint (T i) (T j)) ∧
        ∀ i, IsCompact (T i) ∧ IsPathConnected (T i) ∧
          (∀ x ∈ T i, connectedComponentIn S x = T i) ∧
          ∃ H : m9 8 1 ≃ₜ T i, ∃ f : (ℝ × ℝ) → X0,
            e5 e f (m9 8 1) ∧
            (∀ z : m9 8 1, f z = (H z : X0)) ∧
            ∀ z : m9 8 1,
              depth 8 (z : ℝ × ℝ) = -1 ∨ depth 8 (z : ℝ × ℝ) = 1 ↔
                (H z : X0) ∈ frontier R := by
  have hne : (a : C0) ≠ (b : C0) := by
    intro h
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show a ∈ Ico (0 : ℝ) (0 + p) by constructor <;> linarith)
      (show b ∈ Ico (0 : ℝ) (0 + p) by constructor <;> linarith)).mp h)
  have csG := ab7M e aSF psi heR hA hAR nT
    ha hab hb hreg geometry hcover yP
  intro theta lX S
  have acg : ∃ (n : ℕ) (T : Fin n → Set X0),
      (⋃ i, T i) = S ∧ Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      ∀ i, IsCompact (T i) ∧ IsPathConnected (T i) ∧
        ∀ x ∈ T i, connectedComponentIn S x = T i := by
    rcases lX with rfl | rfl
    · exact rtb e aSF psi heR hA hAR nT
        hne (hreg _ (Or.inl rfl)) (geometry.aHW false).1 (geometry.aHW false).2.1
    · exact rtb e aSF psi heR hA hAR nT
        hne.symm (hreg _ (Or.inr rfl)) (geometry.aHW false).1
        (by simpa only [union_comm] using (geometry.aHW false).2.1)
  obtain ⟨n, T, hT, hdis, aDX⟩ := acg
  refine ⟨n, T, hT, hdis, ?_⟩
  intro i
  have hiS : T i ⊆ S := by rw [← hT]; exact subset_iUnion T i
  exact ⟨(aDX i).1, (aDX i).2.1, (aDX i).2.2,
    csG theta lX (T i) (aDX i).2.1.nonempty hiS (aDX i).2.2⟩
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
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
theorem rro
    (phi : C(H0, H0)) (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {S : Set X0} {cut alpha beta aZj u v i0D a b : ℝ}
    (aal : cut < alpha) (aam : beta < cut + p)
    (hu : aZj < u) (hv : v < aZj + p)
    (ha : i0D < a) (hb : b < i0D + p)
    (fO : S ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (kJ : S ⊆ wM phi ⁻¹' AddCircle.nV p u v)
    (apq : S ⊆ aau phi ⁻¹' AddCircle.nV p a b)
    (x : S)
    (hinj : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X0)) x)) :
    Subsingleton (FundamentalGroup S x) := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  let inc : C(S, X0) := ⟨Subtype.val, continuous_subtype_val⟩
  let ambient : C(X0, H0) := afz
  let coords : C(H0, (C0 × C0) × C0) := ahg
  let f := coords.comp (phi.comp (ambient.comp inc))
  have hf : Function.Injective (FundamentalGroup.map f x) := by
    change Function.Injective (FundamentalGroup.map (coords.comp (phi.comp (ambient.comp inc))) x)
    rw [FundamentalGroup.map_comp, FundamentalGroup.map_comp, FundamentalGroup.map_comp]
    exact (ahg.bjn
      (phi (ambient (inc x)))).injective.comp
      ((F.eji (ambient (inc x))).1.comp
        ((afz.bjn (inc x)).injective.comp hinj))
  let J := AddCircle.openPartialHomeomorphCoe p cut
  let K := AddCircle.openPartialHomeomorphCoe p aZj
  let L := AddCircle.openPartialHomeomorphCoe p i0D
  have hJ (y : S) : (f y).2 ∈ J.target := by
    obtain ⟨r, hr, he⟩ := fO y.property
    change rG phi y ∈ J.target
    rw [← he]
    exact J.map_source ⟨aal.trans_le hr.1, hr.2.trans_lt aam⟩
  have hK (y : S) : (f y).1.2 ∈ K.target := by
    obtain ⟨r, hr, he⟩ := kJ y.property
    change wM phi y ∈ K.target
    rw [← he]
    exact K.map_source ⟨hu.trans_le hr.1, hr.2.trans_lt hv⟩
  have hL (y : S) : (f y).1.1 ∈ L.target := by
    obtain ⟨r, hr, he⟩ := apq y.property
    change aau phi y ∈ L.target
    rw [← he]
    exact L.map_source ⟨ha.trans_le hr.1, hr.2.trans_lt hb⟩
  let lift : C(S, (ℝ × ℝ) × ℝ) :=
    ⟨fun y => ((L.symm (f y).1.1, K.symm (f y).1.2), J.symm (f y).2),
      ((L.continuousOn_symm.comp_continuous f.continuous.fst.fst hL).prodMk
        (K.continuousOn_symm.comp_continuous f.continuous.fst.snd hK)).prodMk
        (J.continuousOn_symm.comp_continuous f.continuous.snd hJ)⟩
  let bwC : C((ℝ × ℝ) × ℝ, (C0 × C0) × C0) :=
    ⟨fun z => (((z.1.1 : C0), (z.1.2 : C0)), (z.2 : C0)),
      (((AddCircle.continuous_mk' p).comp continuous_fst.fst).prodMk
        ((AddCircle.continuous_mk' p).comp continuous_fst.snd)).prodMk
        ((AddCircle.continuous_mk' p).comp continuous_snd)⟩
  have xg : bwC.comp lift = f := by
    apply ContinuousMap.ext
    intro y
    exact Prod.ext (Prod.ext (L.right_inv (hL y)) (K.right_inv (hK y))) (J.right_inv (hJ y))
  rw [← xg, FundamentalGroup.map_comp] at hf
  have hg : Function.Injective (FundamentalGroup.map lift x) :=
    Function.Injective.of_comp hf
  exact hg.subsingleton
theorem ab3K
    {ι : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (phi psi : C(H0, H0)) (auY : (ContinuousMap.id H0).HomotopyRel psi B0)
    {R A : Set X0} (heR : j3 e R)
    (a2j : ∀ x : R, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(R, X0)) x))
    (hA : IsCompact A) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 psi x = q5 phi x)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (hreg : ∀ theta ∈ ({a, b} : Set ℝ), bVg e R phi (theta : C0))
    (geometry : cFe e R psi a b)
    (fq : (frontier R ∩ aau phi ⁻¹' {(a : C0)}).Nonempty)
    {cut alpha beta aZj u v : ℝ}
    (aal : cut < alpha) (aam : beta < cut + p)
    (hu : aZj < u) (hv : v < aZj + p)
    (fO : R ⊆ rG psi ⁻¹' AddCircle.nV p alpha beta)
    (kJ : R ⊆ wM psi ⁻¹' AddCircle.nV p u v) :
    ∀ side : Bool,
      let N := R ∩ aau psi ⁻¹'
        AddCircle.nV p (if side then b else a) (if side then a + p else b)
      ∀ x : N, Subsingleton (FundamentalGroup N x) := by
  have ao6 := ab3Q e phi psi heR hA hAR nT
    ha hab hb hreg geometry fq
  intro side
  dsimp only
  let N := R ∩ aau psi ⁻¹'
    AddCircle.nV p (if side then b else a) (if side then a + p else b)
  intro x
  have hi : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(N, X0)) x) := by
    let incl := ContinuousMap.inclusion (inter_subset_left : N ⊆ R)
    let ambient : C(R, X0) := ⟨Subtype.val, continuous_subtype_val⟩
    change Function.Injective (FundamentalGroup.map (ambient.comp incl) x)
    rw [FundamentalGroup.map_comp]
    exact (a2j (incl x)).comp (ao6 side x)
  have kp0 := (inter_subset_left : N ⊆ R).trans fO
  have kp1 := (inter_subset_left : N ⊆ R).trans kJ
  cases side
  · exact rro psi auY aal aam hu hv
      (i0D := 0) ha (by change b < 0 + p; linarith) kp0 kp1 inter_subset_right x hi
  · exact rro psi auY aal aam hu hv
      (i0D := (a + b) / 2) (by change (a + b) / 2 < b; linarith)
      (by change a + p < (a + b) / 2 + p; linarith) kp0 kp1 inter_subset_right x hi
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
theorem naX
    {a b u v alpha beta : ℝ} {z : (ℝ × ℝ) × ℝ}
    (hz : z ∈ (Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta) :
    z ∈ frontier ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta) ↔
      (z.1.1 = u ∨ z.1.1 = v) ∨ (z.1.2 = a ∨ z.1.2 = b) ∨
        (z.2 = alpha ∨ z.2 = beta) := by
  have ahM {x l r : ℝ} (hx : x ∈ Icc l r) :
      ¬ x ∈ Ioo l r ↔ x = l ∨ x = r := by
    constructor
    · intro h
      simp only [mem_Ioo, not_and_or, not_lt] at h
      rcases h with h | h
      · exact Or.inl (le_antisymm h hx.1)
      · exact Or.inr (le_antisymm hx.2 h)
    · rintro (rfl | rfl) <;> simp
  rw [(isClosed_Icc.prod isClosed_Icc |>.prod isClosed_Icc).frontier_eq]
  simp only [mem_sdiff, interior_prod_eq, interior_Icc, mem_prod,
    not_and_or, ahM hz.1.1, ahM hz.1.2, ahM hz.2]
  simp only [mem_prod] at hz
  tauto
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem rsx
    (phi : C(H0, H0)) {S : Set X0} {alpha beta a b u v : ℝ}
    (gdA : beta < alpha + p) (gdB : b < a + p) (i06 : v < u + p)
    (fO : S ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (kJ : S ⊆ wM phi ⁻¹' AddCircle.nV p a b)
    (apq : S ⊆ aau phi ⁻¹' AddCircle.nV p u v) :
    ∃ lift : C(S, (ℝ × ℝ) × ℝ),
      (∀ x, lift x ∈ (Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta) ∧
      (∀ x : S, Q0 (q5 phi x) =
        ((((lift x).1.1 : C0), ((lift x).1.2 : C0)), ((lift x).2 : C0))) ∧
      ∀ x, lift x ∈ frontier ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta) ↔
        (aau phi x = (u : C0) ∨
          aau phi x = (v : C0)) ∨
        (wM phi x = (a : C0) ∨
          wM phi x = (b : C0)) ∨
        (rG phi x = (alpha : C0) ∨
          rG phi x = (beta : C0)) := by
  let inc : C(S, X0) := ⟨Subtype.val, continuous_subtype_val⟩
  let first := AddCircle.gdC gdA ((rG phi).comp inc)
    (fun x => fO x.property)
  let second := AddCircle.gdC gdB ((wM phi).comp inc)
    (fun x => kJ x.property)
  let third := AddCircle.gdC i06 ((aau phi).comp inc)
    (fun x => apq x.property)
  let lift := (third.prodMk second).prodMk first
  have hmem (x : S) : lift x ∈ (Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta :=
    ⟨⟨AddCircle.i07 i06 _ _ x,
      AddCircle.i07 gdB _ _ x⟩,
      AddCircle.i07 gdA _ _ x⟩
  refine ⟨lift, hmem, ?_, ?_⟩
  · intro x
    exact (Prod.ext (Prod.ext (AddCircle.i08 i06 _ _ x)
      (AddCircle.i08 gdB _ _ x))
      (AddCircle.i08 gdA _ _ x)).symm
  · intro x
    rw [naX (hmem x)]
    have hab : a ≤ b := (hmem x).1.2.1.trans (hmem x).1.2.2
    have huv : u ≤ v := (hmem x).1.1.1.trans (hmem x).1.1.2
    have aal : alpha ≤ beta := (hmem x).2.1.trans (hmem x).2.2
    change (third x = u ∨ third x = v) ∨ (second x = a ∨ second x = b) ∨
      (first x = alpha ∨ first x = beta) ↔ _
    rw [AddCircle.gYn i06 _ _ x ⟨le_rfl, huv⟩,
      AddCircle.gYn i06 _ _ x ⟨huv, le_rfl⟩,
      AddCircle.gYn gdB _ _ x ⟨le_rfl, hab⟩,
      AddCircle.gYn gdB _ _ x ⟨hab, le_rfl⟩,
      AddCircle.gYn gdA _ _ x ⟨le_rfl, aal⟩,
      AddCircle.gYn gdA _ _ x ⟨aal, le_rfl⟩]
    rfl
theorem cFe.ab5Z
    {ι : Type*} {e : ι → OpenPartialHomeomorph X0 (Fin 3 → ℝ)}
    {N : Set X0} {phi : C(H0, H0)} {u v a b alpha beta : ℝ}
    (geometry : cFe e N phi u v)
    (cW : ∀ x ∈ frontier N,
      (wM phi x = (a : C0) ∨
        wM phi x = (b : C0)) ∨
      (rG phi x = (alpha : C0) ∨
        rG phi x = (beta : C0))) (side : Bool) :
    let T := N ∩ aau phi ⁻¹'
      AddCircle.nV p (if side then v else u) (if side then u + p else v)
    ∀ x ∈ frontier T,
      (aau phi x = ((if side then v else u : ℝ) : C0) ∨
        aau phi x = ((if side then u + p else v : ℝ) : C0)) ∨
      (wM phi x = (a : C0) ∨
        wM phi x = (b : C0)) ∨
      (rG phi x = (alpha : C0) ∨
        rG phi x = (beta : C0)) := by
  dsimp only
  intro x hx
  rw [(geometry.aHW side).2.1] at hx
  rcases hx with hx | hx | hx
  · exact Or.inr (cW x hx.2)
  · left
    have h : aau phi x = (u : C0) := hx.2
    cases side <;> simp [h]
  · left
    have h : aau phi x = (v : C0) := hx.2
    cases side <;> simp [h]
theorem ab50
    {ι : Type*} {e : ι → OpenPartialHomeomorph X0 (Fin 3 → ℝ)}
    {N : Set X0} {phi : C(H0, H0)} {u v a b alpha beta : ℝ}
    (geometry : cFe e N phi u v)
    (huv : u < v) (oT : v < u + p)
    (gdA : beta < alpha + p) (gdB : b < a + p)
    (fO : N ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (kJ : N ⊆ wM phi ⁻¹' AddCircle.nV p a b)
    (cW : ∀ x ∈ frontier N,
      (wM phi x = (a : C0) ∨
        wM phi x = (b : C0)) ∨
      (rG phi x = (alpha : C0) ∨
        rG phi x = (beta : C0))) (side : Bool) :
    let T := N ∩ aau phi ⁻¹'
      AddCircle.nV p (if side then v else u) (if side then u + p else v)
    let Box := (Icc (if side then v else u) (if side then u + p else v) ×ˢ Icc a b) ×ˢ
      Icc alpha beta
    ∃ aCm : C(frontier T, frontier Box), ∀ x : frontier T,
      Q0 (q5 phi x) =
        (((((aCm x : (ℝ × ℝ) × ℝ).1.1) : C0),
          (((aCm x : (ℝ × ℝ) × ℝ).1.2) : C0)),
          (((aCm x : (ℝ × ℝ) × ℝ).2) : C0)) := by
  dsimp only
  let T := N ∩ aau phi ⁻¹'
    AddCircle.nV p (if side then v else u) (if side then u + p else v)
  have o8 : (if side then u + p else v) < (if side then v else u) + p := by
    cases side <;> dsimp <;> linarith
  have hTN : T ⊆ N := inter_subset_left
  obtain ⟨lift, _, hvalue, q7⟩ := rsx phi
    gdA gdB o8 (hTN.trans fO) (hTN.trans kJ) inter_subset_right
  have hFT : frontier T ⊆ T := (geometry.aHW side).1.closed.frontier_subset
  let inc : C(frontier T, T) := ContinuousMap.inclusion hFT
  have hmem (x : frontier T) : lift (inc x) ∈ frontier
      ((Icc (if side then v else u) (if side then u + p else v) ×ˢ Icc a b) ×ˢ
        Icc alpha beta) :=
    (q7 (inc x)).mpr (geometry.ab5Z cW side x x.property)
  refine ⟨⟨fun x => ⟨lift (inc x), hmem x⟩,
    (lift.continuous.comp inc.continuous).subtype_mk _⟩, ?_⟩
  intro x
  exact hvalue (inc x)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
local notation "Ann" => m9 8 1
theorem abWv
    {α β : Type*} (e : α → Qa X V3)
    (d : β → Qa X V3)
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (hI : alo e R)
    (F0 : (ContinuousMap.id H).HomotopyRel phi B) :
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      ∃ (eta : C(H, H)) (K : Set X) (bh8 : (ContinuousMap.id H).HomotopyRel eta B),
        Qc K ∧ K ⊆ interior R ∧
        (∀ x : H, ((aoO (Fin 1) (Fin 2) L).symm x : X) ∉ K →
          eta x = phi x) ∧
        aa8 e d (acD (Fin 1) (Fin 2) L eta) ∧
        Nonempty (phi.HomotopyRel eta B) ∧ eta ⁻¹' B = phi ⁻¹' B ∧
        cxi e eta a b ∧
        (∀ uv ∈ ({(a, b), (b, a + p)} : Set (ℝ × ℝ)),
          alo e (wQ eta uv.1 uv.2)) ∧
        ∀ theta ∈ ({a, b} : Set ℝ),
          ∃ (A : Ann ≃ₜ v7 eta (theta : C)) (q : ℝ × ℝ → X),
            e5 e q Ann ∧ (∀ x : Ann, (A x : X) = q x) ∧
            (∀ side z, (A (dO.ab3 side z) : X) =
              (aU9 eta (theta : C) bh8 (aQb side)
                (beK side)
                (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p
                  (by norm_num) (by norm_num) z) : X)) ∧
            Nonempty ((dvl eta (theta : C) A).HomotopyRel
              (dvl (ContinuousMap.id H) (theta : C)
                (bw2 (theta : C))) dO.bpH) := by
  obtain ⟨a, ha, b, hb, eta, K, bh8, hK, hKR, nT, jh, buz, hB,
      geometry, hirr, csG⟩ :=
    abXg e d hd phi jw hI F0
  refine ⟨a, ha, b, hb, eta, K, bh8, hK, hKR, nT, jh, buz, hB,
    geometry, hirr, ?_⟩
  intro theta lX
  obtain ⟨A, q, hq, hA, hmarks⟩ := csG theta lX
  obtain ⟨A', q', hq', hA', cEO, hhom⟩ :=
    abXe e eta (theta : C) bh8 A q hq hA hmarks
  refine ⟨A', q', hq', hA', ?_, hhom⟩
  intro side z
  rw [cEO]
  exact hmarks side z
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.acr
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
local notation "C32" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
local notation "Q" => aoO (Fin 1) (Fin 2) L
private instance : T2Space X := ((Homeomorph.refl (Fin 1 → ℝ)).prodCongr
  (aHc (Fin 2))).isEmbedding.t2Space
noncomputable def b77 (phi : C(H, H)) (a b : ℝ) :
    C(frontier (wQ phi a b), H) where
  toFun x := Q ⟨x, a7n phi a b
    ((bRh phi a b).isClosed.frontier_subset x.property)⟩
  continuous_toFun := by fun_prop
private theorem abXu
    (phi : C(H, H)) (theta : C) (F : (ContinuousMap.id H).HomotopyRel phi B)
    (A : Ann ≃ₜ v7 phi theta) (scale : C32 ≃ₜ C)
    (hA : ∀ side z, (A (dO.ab3 side z) : X) =
      (aU9 phi theta F (aQb side)
        (beK side) (scale z) : X))
    (x : v7 phi theta) (hx : (x : X) ∈ frontier R) :
    A.symm x ∈ dO.bpH := by
  obtain ⟨side, c, hc⟩ := m8K phi theta F ⟨x.property, hx⟩
  have hAx : A (dO.ab3 side (scale.symm c)) = x := by
    apply Subtype.ext
    rw [hA, scale.apply_symm_apply]
    exact hc
  rw [← hAx, A.symm_apply_apply]
  cases side
  · exact Or.inl ⟨scale.symm c, rfl⟩
  · exact Or.inr ⟨scale.symm c, rfl⟩
theorem abWH
    (phi : C(H, H)) (F : (ContinuousMap.id H).HomotopyRel phi B)
    {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (cW : frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
      (v7 phi (a : C) ∪ v7 phi (b : C)))
    (A : ∀ theta ∈ ({(a : C), (b : C)} : Set C), Ann ≃ₜ v7 phi theta)
    (hA : ∀ theta (lX : theta ∈ ({(a : C), (b : C)} : Set C)), ∀ side z,
      (A theta lX (dO.ab3 side z) : X) =
        (aU9 phi theta F (aQb side)
          (beK side)
          (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p
            (by norm_num) (by norm_num) z) : X))
    (hhom : ∀ theta (lX : theta ∈ ({(a : C), (b : C)} : Set C)),
      Nonempty ((dvl phi theta (A theta lX)).HomotopyRel
        (dvl (ContinuousMap.id H) theta (bw2 theta))
        dO.bpH)) :
    ∃ E : ↥(frontier (wQ phi a b)) ≃ₜ
        ↥(frontier (wQ (ContinuousMap.id H) a b)),
      (∀ x : frontier (wQ phi a b), (x : X) ∈ frontier R → (E x : X) = x) ∧
      (∀ theta (lX : theta ∈ ({(a : C), (b : C)} : Set C))
        (x : v7 phi theta),
        (E ⟨x, cW.symm ▸ Or.inr (by
          rcases lX with rfl | rfl
          · exact Or.inl x.property
          · exact Or.inr x.property)⟩ : X) =
          bw2 theta ((A theta lX).symm x)) ∧
      Nonempty ((phi.comp (b77 phi a b)).HomotopyRel
        ((b77 (ContinuousMap.id H) a b).comp ⟨E, E.continuous⟩)
        {x | (x : X) ∈ frontier R}) := by
  classical
  obtain ⟨E, cJT, gXM⟩ := abXv
    phi F ha hab hb cW A hA
  let T (theta : C) (lX : theta ∈ ({(a : C), (b : C)} : Set C)) :=
    Classical.choice (hhom theta lX)
  let W (theta : C) (lX : theta ∈ ({(a : C), (b : C)} : Set C)) :
      C(unitInterval × v7 phi theta, H) :=
    (T theta lX).toHomotopy.toContinuousMap.comp
      ⟨fun z => (z.1, (A theta lX).symm z.2), by fun_prop⟩
  have aRb (theta : C) (lX : theta ∈ ({(a : C), (b : C)} : Set C))
      (x : v7 phi theta) :
      W theta lX (0, x) = phi (Q ⟨x, bw0 phi theta x.property⟩) := by
    change T theta lX (0, (A theta lX).symm x) = _
    rw [(T theta lX).apply_zero]
    change phi (Q ⟨A theta lX ((A theta lX).symm x), _⟩) = _
    apply congrArg phi
    apply congrArg Q
    exact Subtype.ext (congrArg (fun y : v7 phi theta => (y : X))
      ((A theta lX).apply_symm_apply x))
  have lZG (theta : C) (lX : theta ∈ ({(a : C), (b : C)} : Set C))
      (x : v7 phi theta) :
      W theta lX (1, x) = Q ⟨bw2 theta ((A theta lX).symm x),
        bw0 (ContinuousMap.id H) theta
          (bw2 theta ((A theta lX).symm x)).property⟩ := by
    change T theta lX (1, (A theta lX).symm x) = _
    rw [(T theta lX).apply_one]
    rfl
  have kpj (theta : C) (lX : theta ∈ ({(a : C), (b : C)} : Set C))
      (t : unitInterval) (x : v7 phi theta) (hx : (x : X) ∈ frontier R) :
      W theta lX (t, x) = phi (Q ⟨x, bw0 phi theta x.property⟩) := by
    change T theta lX (t, (A theta lX).symm x) = _
    rw [(T theta lX).eq_fst t (abXu phi theta F (A theta lX)
      (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p (by norm_num) (by norm_num))
      (hA theta lX) x hx)]
    change phi (Q ⟨A theta lX ((A theta lX).symm x), _⟩) = _
    apply congrArg phi
    apply congrArg Q
    exact Subtype.ext (congrArg (fun y : v7 phi theta => (y : X))
      ((A theta lX).apply_symm_apply x))
  have hne : (a : C) ≠ (b : C) := by
    let : Fact (0 < p) := ⟨by norm_num⟩
    intro hh
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show a ∈ Ico c (c + p) from ⟨ha.le, hab.trans hb⟩)
      (show b ∈ Ico c (c + p) from ⟨(ha.trans hab).le, hb⟩)).mp hh)
  have hdis : Disjoint (v7 phi (a : C)) (v7 phi (b : C)) := by
    rw [bpG, bpG]
    exact disjoint_left.mpr fun x hx hy => hne (hx.2.symm.trans hy.2)
  obtain ⟨Wph, hWa, hWb⟩ := ContinuousMap.roJ
    (b3K phi (a : C)).isClosed (b3K phi (b : C)).isClosed
    (W (a : C) (Or.inl rfl)) (W (b : C) (Or.inr rfl))
    (fun _ _ hx hy => (disjoint_left.mp hdis hx hy).elim)
  let S := v7 phi (a : C) ∪ v7 phi (b : C)
  let O := wQ phi a b ∩ frontier R
  let old : C(unitInterval × O, H) := ⟨fun z => phi (Q
    ⟨z.2, a7n phi a b z.2.property.1⟩), by fun_prop⟩
  obtain ⟨Full, roM, abXx⟩ := ContinuousMap.roJ
    ((b3K phi (a : C)).union (b3K phi (b : C))).isClosed
    ((bRh phi a b).inter_right isClosed_frontier).isClosed Wph old (by
      intro t x hxS xQ
      rcases hxS with hxa | hxb
      · rw [hWa t ⟨x, hxa⟩]
        exact kpj (a : C) (Or.inl rfl) t ⟨x, hxa⟩ xQ.2
      · rw [hWb t ⟨x, hxb⟩]
        exact kpj (b : C) (Or.inr rfl) t ⟨x, hxb⟩ xQ.2)
  have hdecomp : frontier (wQ phi a b) = S ∪ O := by
    rw [cW]
    exact union_comm _ _
  let j := Homeomorph.setCongr hdecomp
  let V : C(unitInterval × frontier (wQ phi a b), H) :=
    Full.comp ⟨fun z => (z.1, j z.2), by fun_prop⟩
  have aC6 (t : unitInterval) (x : frontier (wQ phi a b))
      (hx : (x : X) ∈ frontier R) : V (t, x) = phi (b77 phi a b x) := by
    have xQ : (x : X) ∈ O :=
      ⟨(bRh phi a b).isClosed.frontier_subset x.property, hx⟩
    exact abXx t ⟨x, xQ⟩
  have e4O (theta : C) (lX : theta ∈ ({(a : C), (b : C)} : Set C))
      (t : unitInterval) (x : frontier (wQ phi a b))
      (hx : (x : X) ∈ v7 phi theta) : V (t, x) = W theta lX (t, ⟨x, hx⟩) := by
    rcases lX with rfl | rfl
    · exact (roM t ⟨x, Or.inl hx⟩).trans (hWa t ⟨x, hx⟩)
    · exact (roM t ⟨x, Or.inr hx⟩).trans (hWb t ⟨x, hx⟩)
  refine ⟨E, cJT, gXM, ⟨{
    toFun := V
    continuous_toFun := V.continuous
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩⟩
  · intro x
    rcases cW.subset x.property with hx | hx | hx
    · exact aC6 0 x hx.2
    · exact (e4O (a : C) (Or.inl rfl) 0 x hx).trans (aRb (a : C) (Or.inl rfl) ⟨x, hx⟩)
    · exact (e4O (b : C) (Or.inr rfl) 0 x hx).trans (aRb (b : C) (Or.inr rfl) ⟨x, hx⟩)
  · intro x
    have hpoint (theta : C) (lX : theta ∈ ({(a : C), (b : C)} : Set C))
        (hx : (x : X) ∈ v7 phi theta) :
        V (1, x) = b77 (ContinuousMap.id H) a b (E x) := by
      rw [e4O theta lX 1 x hx, lZG]
      apply congrArg Q
      apply Subtype.ext
      exact (gXM theta lX ⟨x, hx⟩).symm
    rcases cW.subset x.property with hx | hx | hx
    · rw [aC6 1 x hx.2]
      have hxB : b77 phi a b x ∈ B := by
        exact (Set.ext_iff.mp (eja
          (Fin 1) (Fin 2) L) _).mpr hx.2
      have hfix : phi (b77 phi a b x) =
          b77 phi a b x :=
        (F.apply_one _).symm.trans (F.eq_fst 1 hxB)
      rw [hfix]
      apply congrArg Q
      apply Subtype.ext
      exact (cJT x hx.2).symm
    · exact hpoint (a : C) (Or.inl rfl) hx
    · exact hpoint (b : C) (Or.inr rfl) hx
  · intro t x hx
    exact aC6 t x hx
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
theorem qUC
    {E : Type*} {D B : Set E} {c : P2 → E}
    (agh : D ∩ B = c '' arm 0) (kF : c '' aow false ⊆ B) :
    D ∩ (c '' aow false) = c '' arm 0 := by
  apply Subset.antisymm
  · exact fun _ hx ↦ agh.subset ⟨hx.1, kF hx.2⟩
  · exact fun _ hx ↦ ⟨(agh.superset hx).1,
      image_mono (cVX false) hx⟩
theorem qUA
    {E : Type*} [Qd E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T Q D B S H : Set E} {c : P2 → E}
    (hT : c8 P2 T Q)
    (hc : fF c source) (hci : InjOn c source)
    (hcS : MapsTo c source S) (hST : S ⊆ T) (hDS : D ⊆ S)
    (hcQ : ∀ p ∈ source, c p ∈ Q ↔ p.1 = 0 ∨ p.1 = 1)
    (hB : c8 P2 B ((B ∩ Q) ∪ c '' arm 0))
    (hcover : D ∪ B = T) (agh : D ∩ B = c '' arm 0)
    (kF : c '' aow false ⊆ B)
    (hDH : Disjoint D H) (hcH : Disjoint (c '' source) H) :
    ∃ N C U V : Set E,
      c8 P2 N (U ∪ c '' arm (-1)) ∧
      c8 P2 C ((c '' arm (-1)) ∪ V) ∧
      c8 ℝ U {c (0, -1), c (1, -1)} ∧
      U ∩ (c '' arm (-1)) = {c (0, -1), c (1, -1)} ∧
      N ∪ C = T ∧ N ∩ C = c '' arm (-1) ∧ N ∩ Q = U ∧
      N = D ∪ c '' aow false ∧ C = B \ ((c '' aow false) \ c '' arm (-1)) ∧
      N ⊆ S ∧ Disjoint N H ∧
      c '' arm 0 ⊆ N \ C ∧ Disjoint C (c '' arm 0) := by
  obtain ⟨N, C, U, V, hN, hC, hU, _, hNC, mpL, hNU, _,
    _, _, _, dYT, _, hcenter, bNh, aLJ⟩ :=
    acwl hT c false hc hci
      (fun _ hp ↦ hST (hcS hp)) hcQ hB hcover agh kF
  have h9t : c '' arm (-1) ⊆ N := subset_union_left.trans hN.1
  have hUf : U ∩ (c '' arm (-1)) = {c (0, -1), c (1, -1)} := by
    rw [← hNU, inter_assoc, inter_eq_right.mpr (inter_subset_right.trans h9t)]
    exact gSC (by norm_num) hcQ
  refine ⟨N, C, U, V, ?_, hC, hU, hUf, hNC, mpL, hNU, bNh, aLJ, ?_, ?_,
    hcenter, dYT⟩
  · simpa only [adl, Bool.false_eq_true, if_false, union_comm] using hN
  · rw [bNh]
    exact union_subset hDS ((image_mono (bNo false)).trans hcS.image_subset)
  · rw [bNh]
    exact disjoint_union_left.mpr ⟨hDH, hcH.mono_left (image_mono (bNo false))⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ _root_.dO
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
theorem acqR
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qa X V3} {R F : Set X}
    (hR : Qc R) (he : j3 e R) (hF : F ⊆ frontier R) {f g : P2 → X}
    (hf : e5 e f Ann) (hg : e5 e g Ann)
    (hfi : InjOn f Ann) (hgi : InjOn g Ann)
    (hfR : MapsTo f Ann R) (hgR : MapsTo g Ann R)
    (aBq : ∀ x ∈ Ann, f x ∈ frontier R ↔ x ∈ frontier Ann)
    (aQQ : ∀ x ∈ Ann, g x ∈ frontier R ↔ x ∈ frontier Ann)
    (aZ8 : ∀ x ∈ Ann, f x ∈ F ↔ depth 8 x = -1)
    (a5U : ∀ x ∈ Ann, g x ∈ F ↔ depth 8 x = -1)
    (p : X) (hpoint : ((f '' Ann) ∩ (g '' Ann)) ∩ F = {p})
    (fq : ∀ x ∈ Ann ∩ frontier Ann, f x ∈ g '' Ann →
      ∃ B : aes e (g '' Ann) (f '' Ann) (f x) true,
        (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔
          0 ≤ (B.coordinates z).1.2) ∧
        ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔
          (B.coordinates z).1.2 = 0)
    (hinterior : ∀ x ∈ Ann \ frontier Ann, f x ∈ g '' Ann →
      Nonempty (aes e (g '' Ann) (f '' Ann) (f x) false)) :
    ∃ k : P2 → X, e5 e k Ann ∧
      IsEmbedding (fun x : Ann => k x) ∧ MapsTo k Ann R ∧ EqOn k f (frontier Ann) ∧
      (∀ x ∈ Ann, k x ∈ frontier R ↔ x ∈ frontier Ann) ∧
      Ann ∩ k ⁻¹' (g '' Ann) ⊆ Ann ∩ f ⁻¹' (g '' Ann) ∧
      (∀ x ∈ Ann ∩ k ⁻¹' (g '' Ann), k x = f x) ∧
      Nat.card (ConnectedComponents (Ann ∩ k ⁻¹' (g '' Ann) : Set P2)) ≤
        Nat.card (ConnectedComponents (Ann ∩ f ⁻¹' (g '' Ann) : Set P2)) ∧
      (∀ x : (Ann ∩ g ⁻¹' (k '' Ann) : Set P2),
        ∃ y : (Ann ∩ g ⁻¹' (k '' Ann) : Set P2),
          ConnectedComponents.mk x = ConnectedComponents.mk y ∧ (y : P2) ∈ frontier Ann) ∧
      (∀ x ∈ Ann ∩ frontier Ann, k x ∈ g '' Ann →
        ∃ B : aes e (g '' Ann) (k '' Ann) (k x) true,
          (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔
            0 ≤ (B.coordinates z).1.2) ∧
          ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔
            (B.coordinates z).1.2 = 0) ∧
      (∀ x ∈ Ann \ frontier Ann, k x ∈ g '' Ann →
        Nonempty (aes e (g '' Ann) (k '' Ann) (k x) false)) := by
  classical
  generalize hn : Nat.card (ConnectedComponents (Ann ∩ f ⁻¹' (g '' Ann) : Set P2)) = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    have aaj : ∀ x ∈ Ann ∩ frontier Ann, f x ∈ g '' Ann →
        Nonempty (aes e (g '' Ann) (f '' Ann) (f x) true) := by
      intro x hx hxy
      obtain ⟨B,_,_⟩ := fq x hx hxy
      exact ⟨B⟩
    rcases acqS hR he hf hg hfi hgi hfR hgR
      aBq aQQ aZ8 a5U p hpoint aaj hinterior with yP | hstep
    · let : CompactSpace Ann := isCompact_iff_compactSpace.mp dJr
      have hemb : IsEmbedding (fun x : Ann => f x) :=
        (hf.continuousOn.domRestrict.isClosedEmbedding
          (fun x y hxy => Subtype.ext (hfi x.property y.property hxy))).isEmbedding
      exact ⟨f,hf,hemb,hfR,fun _ _ => rfl,aBq,Subset.rfl,fun _ _ => rfl,
        hn.le,yP,fq,hinterior⟩
    · obtain ⟨k,hk,hki,hkR,cW,kZ,hsub,aas,hcount,⟨W,hW,hFW,dVL⟩,
        _,ne6⟩ := hstep
      have bB0 : InjOn k Ann := by
        intro x hx y hy hxy
        exact congrArg Subtype.val (hki.injective (show
          (fun z : Ann => k z) ⟨x,hx⟩ = (fun z : Ann => k z) ⟨y,hy⟩ from hxy))
      have dij : ∀ x ∈ Ann, k x ∈ F ↔ depth 8 x = -1 := by
        intro x hx
        exact (rzW hF aBq kZ cW x hx).trans (aZ8 x hx)
      have dKs : ((k '' Ann) ∩ (g '' Ann)) ∩ F = {p} :=
        (rzX hF aBq kZ cW).trans hpoint
      have acqT : ∀ x ∈ Ann ∩ frontier Ann, k x ∈ g '' Ann →
          ∃ B : aes e (g '' Ann) (k '' Ann) (k x) true,
            (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔
              0 ≤ (B.coordinates z).1.2) ∧
            ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔
              (B.coordinates z).1.2 = 0 := by
        intro x hx hxy
        have hv := cW hx.2
        obtain ⟨B,hBR,hBF⟩ := fq x hx (hv ▸ hxy)
        have hyW : f x ∈ W := hFW ((aBq x hx.1).mpr hx.2)
        obtain ⟨B',iNC,ne7⟩ := acqU B hBR hBF hW hyW dVL
        exact hv.symm ▸ ⟨B',iNC,ne7⟩
      have hlt : Nat.card (ConnectedComponents (Ann ∩ k ⁻¹' (g '' Ann) : Set P2)) < n :=
        hn ▸ hcount
      obtain ⟨k',hk',hki',fyI,arA,a3J,hsub',dI4,eCf,evD,bFu,iM7⟩ :=
        ih _ hlt hk bB0 hkR kZ dij dKs acqT ne6 rfl
      refine ⟨k',hk',hki',fyI,fun x hx => (arA hx).trans (cW hx),a3J,
        hsub'.trans hsub,?_,eCf.trans hlt.le,evD,bFu,iM7⟩
      intro x hx
      exact (dI4 x hx).trans (aas x (hsub' hx))
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
namespace e5n
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {Q : Set X} {j₀ j₁ : V2 → X}
theorem eEM (P : uY e Q j₀) :
    P.agy = P.slice (-(1 / 2 : ℝ)) '' Disk ∪ P.slice (1 / 2 : ℝ) '' Disk := by
  rw [P.d6S, P.d6S]
  change P.map '' (Disk ×ˢ ({-(1 / 2 : ℝ), 1 / 2} : Set ℝ)) = _
  rw [show ({-(1 / 2 : ℝ), 1 / 2} : Set ℝ) =
    {-(1 / 2 : ℝ)} ∪ {(1 / 2 : ℝ)} by ext x; simp [or_comm]]
  rw [prod_union, image_union]
theorem acoF
    (P₀ : uY e Q j₀) (P₁ : uY e P₀.vY j₁)
    (hdis : Disjoint P₀.wR P₁.wR)
    (aJg : frontier P₀.vY = (frontier Q \ P₀.acw) ∪ P₀.agy)
    (ctT : frontier P₁.vY =
      (frontier P₀.vY \ P₁.acw) ∪ P₁.agy) :
    frontier P₁.vY = (frontier Q \ (P₀.acw ∪ P₁.acw)) ∪
      (P₀.slice (-(1 / 2 : ℝ)) '' Disk ∪ P₀.slice (1 / 2 : ℝ) '' Disk) ∪
      (P₁.slice (-(1 / 2 : ℝ)) '' Disk ∪ P₁.slice (1 / 2 : ℝ) '' Disk) := by
  have ndC : P₀.agy ⊆ P₀.wR := by
    rw [← P₀.b7A]
    exact sdiff_subset
  have bkR : P₁.acw ⊆ P₁.wR :=
    image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self)
  rw [← eEM, ← eEM, ctT, aJg]
  ext x
  have kO : x ∈ P₀.agy → x ∉ P₁.acw :=
    fun hx hy => Set.disjoint_left.mp hdis (ndC hx) (bkR hy)
  simp only [mem_union, mem_sdiff]
  tauto
theorem acoG
    (P₀ : uY e Q j₀) (P₁ : uY e P₀.vY j₁)
    (hdis : Disjoint P₀.wR P₁.wR)
    (iGx : P₀.wR ∩ P₀.vY = P₀.agy)
    (a5N : P₀.wR ∪ P₀.vY = Q)
    (gYW : P₁.wR ∩ P₁.vY = P₁.agy)
    (a8F : P₁.wR ∪ P₁.vY = P₀.vY) :
    (P₀.wR ∪ P₁.wR) ∪ P₁.vY = Q ∧
      (P₀.wR ∪ P₁.wR) ∩ P₁.vY =
        (P₀.slice (-(1 / 2 : ℝ)) '' Disk ∪ P₀.slice (1 / 2 : ℝ) '' Disk) ∪
        (P₁.slice (-(1 / 2 : ℝ)) '' Disk ∪ P₁.slice (1 / 2 : ℝ) '' Disk) := by
  constructor
  · rw [union_assoc, a8F, a5N]
  · rw [← eEM, ← eEM,
      ← iGx, ← gYW]
    ext x
    have kO : x ∈ P₀.wR → x ∉ P₁.wR :=
      fun hx hy => Set.disjoint_left.mp hdis hx hy
    have hcover := Set.ext_iff.mp a8F x
    simp only [mem_union, mem_inter_iff] at hcover ⊢
    tauto
end e5n
namespace aht
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X} {j₀ j₁ : V2 → X}
theorem af0.ndW
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qc R) (he : j3 e R)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (P₀ : uY e (R \ U.map '' akT r) j₀)
    (P₁ : uY e P₀.vY j₁)
    (hdis : Disjoint P₀.wR P₁.wR)
    (aJg : frontier P₀.vY =
      (frontier (R \ U.map '' akT r) \ P₀.acw) ∪ P₀.agy)
    (ctT : frontier P₁.vY =
      (frontier P₀.vY \ P₁.acw) ∪ P₁.agy)
    (iGx : P₀.wR ∩ P₀.vY = P₀.agy)
    (a5N : P₀.wR ∪ P₀.vY = R \ U.map '' akT r)
    (gYW : P₁.wR ∩ P₁.vY = P₁.agy)
    (a8F : P₁.wR ∪ P₁.vY = P₀.vY) :
    frontier P₁.vY =
        (frontier R \ (U.map '' akT r ∪ P₀.acw ∪ P₁.acw)) ∪
        (U.map '' arn r \ (P₀.acw ∪ P₁.acw)) ∪
        (P₀.slice (-(1 / 2 : ℝ)) '' Disk ∪ P₀.slice (1 / 2 : ℝ) '' Disk) ∪
        (P₁.slice (-(1 / 2 : ℝ)) '' Disk ∪ P₁.slice (1 / 2 : ℝ) '' Disk) ∧
      P₁.vY = R \ (U.map '' akT r ∪ P₀.acw ∪ P₁.acw) ∧
      (U.map '' aS6 r) ∩ P₁.vY =
        U.map '' arn r \ (P₀.acw ∪ P₁.acw) ∧
      (P₀.wR ∪ P₁.wR) ∩ P₁.vY =
        (P₀.slice (-(1 / 2 : ℝ)) '' Disk ∪ P₀.slice (1 / 2 : ℝ) '' Disk) ∪
        (P₁.slice (-(1 / 2 : ℝ)) '' Disk ∪ P₁.slice (1 / 2 : ℝ) '' Disk) ∧
      U.map '' aS6 r ∪ (P₀.wR ∪ P₁.wR) ∪ P₁.vY = R := by
  obtain ⟨hcover, adq⟩ := e5n.acoG
    P₀ P₁ hdis iGx a5N gYW a8F
  refine ⟨?_, ?_, ?_, adq, ?_⟩
  · rw [e5n.acoF P₀ P₁ hdis aJg ctT,
      af0.dvz U hR he hr hr1]
    ext x
    simp only [mem_union, mem_sdiff]
    tauto
  · ext x
    simp only [uY.vY, mem_sdiff, mem_union]
    tauto
  · have h := af0.ndP U hr hr1
    ext x
    have hx := Set.ext_iff.mp h x
    simp only [uY.vY, mem_sdiff, mem_inter_iff,
      mem_union] at hx ⊢
    tauto
  · rw [union_assoc, hcover, af0.aclf U hr1]
end aht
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
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
noncomputable def a2n
    (U : af0 e R W S T C D f₀ f₁) (r : ℝ) (i : Bool × Bool) : P2 → X :=
  U.map ∘ bEl r i
theorem rxm
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qc R) (he : j3 e R)
    {r δ : ℝ} (hδ : 0 < δ) (hδr : δ < r) (hr1 : r ≤ 1) (i : Bool × Bool) :
    e5 e (a2n U r i) (parameter δ) ∧
      IsEmbedding (fun p : parameter δ => a2n U r i p) ∧
      MapsTo (a2n U r i) (parameter δ) (frontier (R \ U.map '' akT r)) ∧
      (∀ p ∈ parameter δ, a2n U r i p ∈ f₀ '' S ↔ i.1 = i.2 ∧ p.1 = 0) ∧
      (∀ p ∈ parameter δ, a2n U r i p ∈ f₁ '' T ↔ i.1 ≠ i.2 ∧ p.1 = 0) ∧
      (∀ p ∈ parameter δ, a2n U r i p ∈ frontier R ↔ p.2 = 0 ∨ p.2 = 1) ∧
      a2n U r i '' parameter δ = U.map '' rE r δ i := by
  have hmap : MapsTo (bEl r i) (parameter δ) iG :=
    fun p hp => bHl hr1 (b3Q r
      (rxX hδ.le hδr.le i hp))
  have hPL : e5 e (a2n U r i) (parameter δ) := by
    have hf := rxY r hδ i
    have hf' := hf
    obtain ⟨K,hK,hKs,_⟩ := hf'
    have h := U.pl.afH K hK (hKs.symm ▸ hf)
      (fun p hp => hmap (hKs.subset hp))
    exact hKs ▸ h
  let : CompactSpace (parameter δ) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hinj : InjOn (a2n U r i) (parameter δ) := by
    intro p hp q hq hpq
    apply aclE r i
    exact congrArg Subtype.val (U.embedding.injective
      (a₁ := ⟨_,hmap hp⟩) (a₂ := ⟨_,hmap hq⟩) hpq)
  refine ⟨hPL,?_,?_,?_,?_,?_,?_⟩
  · exact (hPL.continuousOn.domRestrict.isClosedEmbedding
      (fun p q h => Subtype.ext (hinj p.property q.property h))).isEmbedding
  · intro p hp
    rw [aht.af0.dvz U hR he (hδ.trans hδr) hr1]
    exact Or.inr ⟨_,rxX hδ.le hδr.le i hp,rfl⟩
  · intro p hp
    exact (U.cVr _ (hmap hp)).trans (aclF hδ.le hδr i hp.1)
  · intro p hp
    exact (U.cVs _ (hmap hp)).trans (aclG hδ.le hδr i hp.1)
  · intro p hp
    exact U.brS _ (hmap hp)
  · change (U.map ∘ bEl r i) '' _ = _
    rw [← i15 hδ.le i,image_image]
    rfl
end PoincareMT.aY.dO.Annuli.aht.aAr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aht.aAr
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
def incident (i j : Bool × Bool) : Prop := j.2 = if j.1 then i.2 else i.1
instance (i j : Bool × Bool) : Decidable (incident i j) :=
  inferInstanceAs (Decidable (j.2 = if j.1 then i.2 else i.1))
noncomputable def gdZ (r δ : ℝ) (i : Bool × Bool) (axis : Bool) : P2 :=
  bpI r i (if axis then δ else -δ)
theorem rx6 {r δ : ℝ} (hδ : 0 < δ) (hδr : δ < r)
    (i j : Bool × Bool) :
    footprint r δ i ∩ d0C r δ j =
      if incident i j then {gdZ r δ i j.1} else ∅ := by
  classical
  rcases i with ⟨a,b⟩
  rcases j with ⟨axis,s⟩
  cases a <;> cases b <;> cases axis <;> cases s <;> ext z
  all_goals simp only [footprint,d0C,incident,gdZ,bpI,sign,
    Bool.false_eq_true,Bool.true_eq_false,if_false,if_true,one_mul,neg_one_mul,
    max_eq_right hδ.le,max_eq_left (neg_nonpos.mpr hδ.le),sub_zero,
    mem_inter_iff,mem_ofPred_eq,mem_prod,mem_Icc,mem_singleton_iff,
    mem_empty_iff_false,Prod.ext_iff]
  all_goals aesop (add safe (by linarith))
theorem aclR {r δ : ℝ} (hδ : 0 < δ) (hδr : δ < r)
    (i j : Bool × Bool) :
    rE r δ i ∩ panel r δ j =
      if incident i j then {gdZ r δ i j.1} ×ˢ Icc (0 : ℝ) 1 else ∅ := by
  classical
  have h := rx6 hδ hδr i j
  by_cases hij : incident i j
  · rw [if_pos hij] at h ⊢
    ext z
    have hz := Set.ext_iff.mp h z.1
    simp only [rE,panel,mem_inter_iff,mem_prod,mem_singleton_iff] at hz ⊢
    tauto
  · rw [if_neg hij] at h ⊢
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact notMem_empty z.1 (h.subset ⟨hz.1.1,hz.2.1⟩)
theorem aclS {r δ : ℝ} (hδ : 0 < δ) (hδr : δ < r) :
    Pairwise (fun i j : Bool × Bool => Disjoint (d0C r δ i) (d0C r δ j)) := by
  rintro ⟨aclT,s₀⟩ ⟨aclU,s₁⟩ hij
  apply disjoint_left.mpr
  intro z hz hw
  cases aclT <;> cases s₀ <;> cases aclU <;> cases s₁
  all_goals simp only [d0C,sign,Bool.false_eq_true,if_false,if_true,
    one_mul,neg_one_mul,mem_prod,mem_singleton_iff,mem_Icc] at hz hw
  all_goals first | exact hij rfl | linarith [hz.1,hz.2,hw.1,hw.2]
theorem aclV {r δ : ℝ} (hδ : 0 < δ) (hδr : δ < r) :
    Pairwise (fun i j : Bool × Bool => Disjoint (panel r δ i) (panel r δ j)) := by
  intro i j hij
  exact disjoint_left.mpr (fun z hi hj =>
    disjoint_left.mp (aclS hδ hδr hij) hi.1 hj.1)
end PoincareMT.aY.dO.Annuli.aht.aAr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aht
open aef
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
theorem af0.aclB
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qc R) (he : j3 e R)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    closure (interior ((Subtype.val : R → X) ⁻¹' (R \ U.map '' akT r))) =
      (Subtype.val : R → X) ⁻¹' (R \ U.map '' akT r) :=
  kfy
    (af0.dKq U hR he hr hr1.le).isClosed sdiff_subset
    (af0.acly U hR he hr hr1)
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
theorem ndT (j : Bool) {p : P2} (hp : p ∈ source) :
    aIu j p ∈ arn 1 ↔ p ∈ arm (-1) ∪ arm 1 := by
  have cW : frontier (bbB 1) =
      (Icc (-1 : ℝ) 1 ×ˢ ({-1,1} : Set ℝ)) ∪
      (({-1,1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) := by
    rw [bbB,frontier_prod_eq,isClosed_Icc.closure_eq,
      frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
  have hn : -p.2 ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [hp.2.1,hp.2.2]
  cases j <;>
    simp [arn,cW,aIu,arm,hp.1,hp.2,hn,
      neg_eq_iff_eq_neg,or_comm]
theorem krg
    {X : Type*} {S E : Set P2} {f : P2 → X} {c : P2 → P2} {τ : C3 → X}
    (j : Bool) (hτ : InjOn τ iG)
    (hpre : S ∩ f ⁻¹' (τ '' iG) = c '' source)
    (aer : ∀ p ∈ source, f (c p) = τ (aIu j p))
    (hES : E ⊆ S)
    (kS : E ∩ (c '' source) = c '' (arm (-1) ∪ arm 1)) :
    ∀ x ∈ E, f x ∉ τ '' akT 1 ∧
      (f x ∈ τ '' arn 1 ↔ x ∈ c '' (arm (-1) ∪ arm 1)) := by
  have harm : arm (-1) ∪ arm 1 ⊆ source := by
    rintro p (hp | hp)
    all_goals exact ⟨hp.1,by rw [show p.2 = _ from hp.2]; norm_num⟩
  have ajU : aS6 1 = iG := rfl
  have acH (x : P2) (hx : x ∈ E) (hp : f x ∈ τ '' iG) :
      x ∈ c '' (arm (-1) ∪ arm 1) :=
    kS.subset ⟨hx,hpre.subset ⟨hES hx,hp⟩⟩
  intro x hx
  constructor
  · rintro ⟨z,hz,hzx⟩
    obtain ⟨p,hp,hpx⟩ := acH x hx
      ⟨z,ajU.subset (d0B 1 hz),hzx⟩
    have hpS := harm hp
    have heq : aIu j p = z := hτ (brU j hpS)
      (ajU.subset (d0B 1 hz)) ((aer p hpS).symm.trans (hpx ▸ hzx.symm))
    have ayS := (ndT j hpS).mpr hp
    rw [heq,← ejZ 1] at ayS
    exact ayS.2 hz
  · constructor
    · rintro ⟨z,hz,hzx⟩
      exact acH x hx ⟨z,ajU.subset (b3Q 1 hz),hzx⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨aIu j p,(ndT j (harm hp)).mpr hp,
        (aer p (harm hp)).symm⟩
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
theorem rxc
    {S E : Set P2} {f : P2 → X} {c : P2 → P2} {τ : C3 → X}
    (j : Bool) (hfR : MapsTo f S R) (hτ : InjOn τ iG)
    (hpre : S ∩ f ⁻¹' (τ '' iG) = c '' source)
    (aer : ∀ p ∈ source, f (c p) = τ (aIu j p))
    (hES : E ⊆ S) (hcover : E ∪ c '' source = S)
    (kS : E ∩ (c '' source) = c '' (arm (-1) ∪ arm 1)) :
    (f '' S) ∩ (R \ τ '' akT 1) = f '' E := by
  have h := krg j hτ hpre aer hES kS
  ext x
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,_,hn⟩
    have hpE : p ∈ E := by
      rcases hcover.symm.subset hp with hE | ⟨q,hq,rfl⟩
      · exact hE
      · have hl : aIu j q ∈ arn 1 := by
          rw [← ejZ 1]
          refine ⟨brU j hq,?_⟩
          intro hqU
          exact hn ⟨aIu j q,hqU,(aer q hq).symm⟩
        exact (kS.symm.subset
          ⟨q,(ndT j hq).mp hl,rfl⟩).1
    exact ⟨p,hpE,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨p,hES hp,rfl⟩,hfR (hES hp),(h p hp).1⟩
theorem af0.aclr
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qc R) (he : j3 e R)
    (hfR : MapsTo f₀ S R)
    (aBq : ∀ x ∈ S, f₀ x ∈ frontier R ↔ x ∈ frontier S)
    {E : Set P2} (hES : E ⊆ S)
    (kS : E ∩ (U.first '' source) = U.first '' (arm (-1) ∪ arm 1))
    (fq : frontier E = (E ∩ frontier S) ∪ U.first '' (arm (-1) ∪ arm 1)) :
    MapsTo f₀ E (R \ U.map '' akT 1) ∧
      ∀ x ∈ E, f₀ x ∈ frontier (R \ U.map '' akT 1) ↔ x ∈ frontier E := by
  have hi : InjOn U.map iG := fun x hx y hy h =>
    congrArg Subtype.val (U.embedding.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) h)
  have h := krg false hi U.d0w U.cwD hES kS
  refine ⟨fun x hx => ⟨hfR (hES hx),(h x hx).1⟩,?_⟩
  intro x hx
  rw [af0.dvz U hR he (by norm_num : (0 : ℝ) < 1) le_rfl,
    fq]
  simp only [mem_union,mem_sdiff,mem_inter_iff,hx,true_and,
    (h x hx).2,(h x hx).1,not_false_eq_true,and_true,aBq x (hES hx)]
theorem af0.acls
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qc R) (he : j3 e R)
    (hfR : MapsTo f₁ T R)
    (aBq : ∀ x ∈ T, f₁ x ∈ frontier R ↔ x ∈ frontier T)
    {E : Set P2} (hES : E ⊆ T)
    (kS : E ∩ (U.second '' source) = U.second '' (arm (-1) ∪ arm 1))
    (fq : frontier E = (E ∩ frontier T) ∪ U.second '' (arm (-1) ∪ arm 1)) :
    MapsTo f₁ E (R \ U.map '' akT 1) ∧
      ∀ x ∈ E, f₁ x ∈ frontier (R \ U.map '' akT 1) ↔ x ∈ frontier E := by
  have hi : InjOn U.map iG := fun x hx y hy h =>
    congrArg Subtype.val (U.embedding.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) h)
  have h := krg true hi U.d0x U.cEj hES kS
  refine ⟨fun x hx => ⟨hfR (hES hx),(h x hx).1⟩,?_⟩
  intro x hx
  rw [af0.dvz U hR he (by norm_num : (0 : ℝ) < 1) le_rfl,
    fq]
  simp only [mem_union,mem_sdiff,mem_inter_iff,hx,true_and,
    (h x hx).2,(h x hx).1,not_false_eq_true,and_true,aBq x (hES hx)]
end PoincareMT.aY.dO.Annuli.aht
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ Geometry.aaU
open Poincare.Topology.Orientation.ProjectivePlane
namespace PoincareMT.aY.aqa
open PoincareMT.aY.dO PoincareMT.aY.dO.afx
local notation "P2" => (ℝ × ℝ)
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem aGT.aci0
    {E : Type*} {X ι : Type} [Qb X] [T2Space X]
    [Qd E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {p : ℝ} [Fact (0 < p)] {K : SimplicialComplex ℝ E}
    (M : aGT p K) (O : aqA X)
    {e : ι → Qa X V3} {R : Set X}
    (he : j3 e R) (cff : Qc R) (hR : IsConnected R)
    {S₀ S₁ : Set X} (hS₀ : S₀ ⊆ frontier R) (hS₁ : S₁ ⊆ frontier R)
    (hdis : Disjoint S₀ S₁) (x₀ : S₀) (x₁ : S₁)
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
    ∃ (h : (Qh p × Qh p) ≃ₜ S₀) (g : Bool → V1 × V2 → X)
        (q : Bool → Q2 ≃ₜ Qh p),
      (∀ z : Square p, h (projection p z) = H (M.map z)) ∧
      (∀ b, e5 e (g b) source ∧
        InjOn (g b) source ∧ MapsTo (g b) source R ∧
        (∀ z ∈ source, g b z ∈ frontier R ↔ z.1 ∈ sphere (0 : V1) 1) ∧
        (∀ z : Q2, g b (endpoint false, z) =
          (h (if b then (((p / 2 : ℝ) : Qh p), q b z)
            else (q b z, ((p / 2 : ℝ) : Qh p))) : X)) ∧
        ∀ z : Q2, g b (endpoint true, z) ∈ S₁) := by
  classical
  obtain ⟨h, hvalue, kH⟩ := M.aci1 O
    he cff hR hS₀ hS₁ hdis x₀ x₁ b8b bY8 hinj k₀ hcomm H F hF aos
  have hex (side : Bool) :
      ∃ (g : V1 × V2 → X) (q : Q2 ≃ₜ Qh p),
        e5 e g source ∧ InjOn g source ∧ MapsTo g source R ∧
        (∀ z ∈ source, g z ∈ frontier R ↔ z.1 ∈ sphere (0 : V1) 1) ∧
        (∀ z : Q2, g (endpoint false, z) =
          (h (if side then (((p / 2 : ℝ) : Qh p), q z)
            else (q z, ((p / 2 : ℝ) : Qh p))) : X)) ∧
        ∀ z : Q2, g (endpoint true, z) ∈ S₁ := by
    obtain ⟨B, hBS, A, j, _, gdU, hj, aOM, hopen, lP, retract, hret,
        g, original, hg, hemb, hval, kZ, hmark, anv⟩ := kH side
    have hfalse (z : Q2) : g (endpoint false, z) ∈ a6b A := hmark false z
    have aRU (z : Q2) : g (endpoint true, z) ∈ S₁ := hmark true z
    have abZ (z : Q2) : g (endpoint true, z) ∉ a6b A := by
      intro hz
      exact Set.disjoint_left.mp hdis
        (hBS (cM3 A hz)) (aRU z)
    obtain ⟨G, q, g', moved, _, _, _, _, _, hg', f5Y, _,
        b0b, a3J, _, cte, lW, _, _, _⟩ :=
      br8.acee
        he cff (he.cDZ hR).nonempty isOpen_univ (subset_univ _)
        A (hBS.trans hS₀) gdU j hj aOM hopen g original hg hemb hval kZ anv
        hfalse abZ
    let q' : Q2 ≃ₜ Qh p := q.trans
      (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p (by norm_num)
        (Fact.out : (0 : ℝ) < p).ne')
    refine ⟨g', q', hg', ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      exact congrArg Subtype.val (f5Y.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
    · intro x hx
      rw [b0b ⟨x, hx⟩]
      exact (moved ⟨x, hx⟩).property
    · intro x hx
      exact a3J ⟨x, hx⟩
    · intro z
      exact (cte z).trans (lP (q z))
    · intro z
      have hnew : g' (endpoint true, z) = (a8s moved true z : X) :=
        b0b ⟨(endpoint true, z), sphere_subset_closedBall (aOb true), z.property⟩
      rw [hnew, lW]
      have hold : (a8s original true z : X) = g (endpoint true, z) :=
        (hval ⟨(endpoint true, z), sphere_subset_closedBall (aOb true), z.property⟩).symm
      rw [hold]
      exact aRU z
  choose g q hg using hex
  exact ⟨h, g, q, hvalue, hg⟩
end PoincareMT.aY.aqa
end
