/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part404
import PoincareCore.Part403
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem xQE
    {H : uO.{u}} {F : kW.{u}}
    {C : l5.{u}} {origin Q : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : abI H C origin Q I U) (hU : IsOpen U)
    (R : aG8 H F) (h0 : (0 : ℝ) ∈ I)
    (ht : origin + 0 / Q ∈ H.interval)
    {g : RiemannianMetric 3 C.carrier} (N : d9 g) (hsource : N.carrier ⊆ U)
    (z : e8) (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v w : aiK z) :
    oP (M13.ado (F.metric (origin + 0 / Q)) Q e.iO)
        (cCx e hU R 0 h0 ht ∘ N.cO) z v w =
      avJ e N.cO 0 z v w := by
  let f := cCx e hU R 0 h0 ht
  have hx : N.cO z ∈ U := hsource (N.a4z hz)
  have hf : MDifferentiableAt (𝓡 3) (𝓡 3) f (N.cO z) :=
    f.mdifferentiableAt (by simp)
      (by rw [ddH]; exact hx)
  have hmap : MDifferentiableAt Ic (𝓡 3) N.cO z :=
    (N.acz.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)).mdifferentiableAt (by simp)
  simp only [avJ, dif_pos h0, oP]
  change Q * (F.metric (origin + 0 / Q)).inner (f (N.cO z))
      (mfderiv Ic (𝓡 3) (f ∘ N.cO) z v)
      (mfderiv Ic (𝓡 3) (f ∘ N.cO) z w) = _
  rw [mfderiv_comp z hf hmap]
  exact jU4 e hU R 0 h0 ht hx _ _
variable {V : aew.{u}} {J : Set ℝ}
  (G : ab9 V J)
private local instance : TopologicalSpace G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : ChartedSpace E₃ G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance : IsManifold (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem xQD
    (P : alX.{u}) (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (V.flow i) (F i))
    (N : d9 (G.limit.flow.metric 0))
    {K : Set G.limit.rS.carrier} (hK : IsCompact K) (hNK : N.carrier ⊆ K)
    {rho : ℝ} (jD : 0 < rho) :
    ∀ᶠ k in atTop,
      let f := bll G F R k
      let g := M13.ado
        ((F (G.subsequence k)).metric
          ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
        (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
      let B : abl := fun z v w => N.scale⁻¹ ^ 2 *
        oP g (f ∘ N.cO) z v w
      K ⊆ G.exhaustion.space k ∧ akJ N.epsilon B ∧
        ∀ (q : aZ) (z : ℝ), z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
        ∀ j ≤ Nat.floor N.epsilon⁻¹, ∀ a b : Fin 3,
          ‖iteratedFDeriv ℝ j (fun y =>
            vh B (chartAt E₂ q) y a b -
              vh (fun z v w => N.scale⁻¹ ^ 2 *
                oP (G.limit.flow.metric 0) N.cO z v w)
                  (chartAt E₂ q) y a b) (0, z)‖ ≤ rho := by
  let alpha := N.scale⁻¹ ^ 2
  have aal : 0 ≤ alpha := sq_nonneg _
  let delta := rho / (alpha + 1)
  have hdelta : 0 < delta := div_pos jD (by positivity)
  have cQ : alpha * delta ≤ rho := by
    have he : (alpha + 1) * delta = rho := by dsimp only [delta]; field_simp
    nlinarith
  filter_upwards [xQq G P N
    (Nat.floor N.epsilon⁻¹) le_rfl hK hNK hdelta] with k hk
  let f := bll G F R k
  let g := M13.ado
    ((F (G.subsequence k)).metric
      ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
    (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
  let B0 := oP g (f ∘ N.cO)
  let D0 := oP (G.limit.flow.metric 0) N.cO
  let T0 := avJ (G.embedding k) N.cO 0
  have h0 : (0 : ℝ) ∈ Icc (-G.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩
  have hsource : N.carrier ⊆ f.source := by
    change N.carrier ⊆ (bll G F R k).source
    rw [bll, ddH]
    exact hNK.trans hk.1
  have hsmooth : ContMDiffOn Ic (𝓡 3) ∞ (f ∘ N.cO)
      (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :=
    f.contMDiffOn_toFun.comp N.acz
      (fun _ hz => hsource (N.a4z hz.2))
  have hB0 : akJ N.epsilon B0 :=
    b2g g hsmooth
  have hD0 : akJ N.epsilon D0 :=
    b2g
      (G.limit.flow.metric 0) N.acz
  have yA (z : e8) (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
      (v w : aiK z) : B0 z v w = T0 z v w :=
    xQE (G.embedding k) (G.exhaustion.ak0 k)
      (R (G.subsequence k)) h0 (dU0 G k)
      N (hNK.trans hk.1) z hz v w
  refine ⟨hk.1, hB0.const_mul, ?_⟩
  intro q z hz j hj a b
  have hcenter : (0, z) ∈ (chartAt E₂ q).target ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    refine ⟨?_, hz⟩
    simpa only [aVm] using (chartAt E₂ q).map_source (mem_chart_source E₂ q)
  have hnew := (hB0 q a b).contDiffAt
    (((chartAt E₂ q).open_target.prod isOpen_Ioo).mem_nhds hcenter)
  have hold := (hD0 q a b).contDiffAt
    (((chartAt E₂ q).open_target.prod isOpen_Ioo).mem_nhds hcenter)
  have heq : (fun y => vh B0 (chartAt E₂ q) y a b -
      vh D0 (chartAt E₂ q) y a b) =ᶠ[𝓝 (0, z)]
      (fun y => vh T0 (chartAt E₂ q) y a b -
        vh D0 (chartAt E₂ q) y a b) := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show (0, z) ∈ (univ : Set E₂) ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ from
        ⟨mem_univ _, hz⟩)] with y hy
    exact congrArg (fun r : ℝ => r - vh D0
      (chartAt E₂ q) y a b) (yA ((chartAt E₂ q).symm y.1, y.2) hy.2 _ _)
  have z8 : ‖iteratedFDeriv ℝ j (fun y =>
      vh B0 (chartAt E₂ q) y a b -
        vh D0 (chartAt E₂ q) y a b) (0, z)‖ ≤ delta := by
    rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
    exact (hk.2 q z hz j hj a b).le
  have jg : (fun y =>
      vh (fun z v w => alpha * B0 z v w) (chartAt E₂ q) y a b -
        vh (fun z v w => alpha * D0 z v w) (chartAt E₂ q) y a b) =
      (fun y => alpha • (vh B0 (chartAt E₂ q) y a b -
        vh D0 (chartAt E₂ q) y a b)) := by
    funext y
    simp only [vh, smul_eq_mul]
    ring
  change ‖iteratedFDeriv ℝ j (fun y =>
    vh (fun z v w => alpha * B0 z v w) (chartAt E₂ q) y a b -
      vh (fun z v w => alpha * D0 z v w) (chartAt E₂ q) y a b)
        (0, z)‖ ≤ rho
  rw [jg, iteratedFDeriv_const_smul_apply'
    ((hnew.sub hold).of_le (show (j : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg aal]
  exact (mul_le_mul_of_nonneg_left z8 aal).trans cQ
end PoincareMT.je
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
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
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
private theorem gdz (a b : ℝ) :
    AddCircle.nV p (a + p) (b + p) = AddCircle.nV p a b := by
  ext z
  constructor
  · rintro ⟨t, ht, htz⟩
    refine ⟨t - p, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    have h := AddCircle.coe_add_period p (t - p)
    rw [sub_add_cancel] at h
    exact h.symm.trans htz
  · rintro ⟨t, ht, htz⟩
    exact ⟨t + p, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      (AddCircle.coe_add_period p t).trans htz⟩
private structure i0W {ι κ : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3) (d : κ → OpenPartialHomeomorph X0 V3)
    (phi : C(H0, H0)) (R : Set X0) (a b : ℝ) where
  map : C(H0, H0)
  support : Set X0
  cDk : IsCompact support
  dhT : support ⊆ interior R
  fixed : ∀ x ∉ support, q5 map x = q5 phi x
  normal : rG map = rG phi
  second : wM map = wM phi
  pl : aa8 e d (acD (Fin 0) (Fin 3) L0 map)
  cFb : phi.HomotopyRel map B0
  cdr : (ContinuousMap.id H0).HomotopyRel map B0
  relative : (q5 phi).HomotopyRel (q5 map) (interior R)ᶜ
  domain : ∀ side : Bool, j3 e (R ∩ aau map ⁻¹' AddCircle.nV p (if side then b else a) (if side then a + p else b))
  frontier_eq : ∀ side : Bool, frontier (R ∩ aau map ⁻¹' AddCircle.nV p (if side then b else a) (if side then a + p else b)) =
    ((R ∩ aau map ⁻¹' AddCircle.nV p (if side then b else a) (if side then a + p else b)) ∩ frontier R) ∪
      ((R ∩ aau map ⁻¹' {(a : C0)}) ∪
        (R ∩ aau map ⁻¹' {(b : C0)}))
  model : ∀ k : Bool, arQ e univ
    (R ∩ aau map ⁻¹' {((if k then b else a : ℝ) : C0)})
private theorem naL
    {ι : Type*} {e : ι → OpenPartialHomeomorph X0 V3} {F F' : Set X0}
    (h : F = F') (M : arQ e univ F) (M' : arQ e univ F')
    [T2Space X0] : M.complexity = M'.complexity := by
  subst F'
  exact M.rsd M' (subset_univ _)
set_option maxHeartbeats 800000 in
theorem ab5s
    {ι κ : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F0 : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} (heR : j3 e R) {c a b : ℝ}
    (ha : c < a) (hab : a < b) (hb : b < c + p)
    (he : j3 e (R ∩ aau phi ⁻¹' AddCircle.nV p a b))
    (heC : j3 e (R ∩ aau phi ⁻¹'
      AddCircle.nV p b (a + p)))
    (cW : frontier (R ∩ aau phi ⁻¹' AddCircle.nV p a b) =
      ((R ∩ aau phi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ aau phi ⁻¹' {(a : C0)}) ∪
          (R ∩ aau phi ⁻¹' {(b : C0)})))
    (hreg : ∀ theta ∈ ({a, b} : Set ℝ), bVg e R phi (theta : C0))
    (hne : ∀ theta ∈ ({a, b} : Set ℝ),
      (R ∩ aau phi ⁻¹' {(theta : C0)}).Nonempty) :
    ∃ (psi : C(H0, H0)) (A : Set X0), IsCompact A ∧ A ⊆ interior R ∧
      (∀ x ∉ A, q5 psi x = q5 phi x) ∧
      rG psi = rG phi ∧
      wM psi = wM phi ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧ Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      Nonempty ((q5 phi).HomotopyRel (q5 psi) (interior R)ᶜ) ∧
      ∀ side : Bool,
      let N := R ∩ aau psi ⁻¹'
        AddCircle.nV p (if side then b else a) (if side then a + p else b)
      j3 e N ∧ frontier N = (N ∩ frontier R) ∪
        ((R ∩ aau psi ⁻¹' {(a : C0)}) ∪
          (R ∩ aau psi ⁻¹' {(b : C0)})) ∧
      ∀ theta ∈ ({a, b} : Set ℝ),
      let S := R ∩ aau psi ⁻¹' {(theta : C0)}
      let M := S \ frontier R
      ∃ hMN : M ⊆ N, ∀ x : M, ∀ gamma : FundamentalGroup M x,
        FundamentalGroup.map (ContinuousMap.inclusion hMN) x gamma = 1 →
          FundamentalGroup.map (ContinuousMap.inclusion (sdiff_subset : M ⊆ S)) x gamma = 1 := by
  classical
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  let : Fact (0 < p) := ⟨by norm_num⟩
  let lo (side : Bool) : ℝ := if side then b else a
  let up (side : Bool) : ℝ := if side then a + p else b
  let cut (side : Bool) : ℝ := if side then (a + b) / 2 else c
  have hlo (side : Bool) : cut side < lo side := by
    cases side <;> dsimp [cut, lo] <;> linarith
  have hlu (side : Bool) : lo side < up side := by
    cases side <;> dsimp [lo, up] <;> linarith
  have hup (side : Bool) : up side < cut side + p := by
    cases side <;> dsimp [up, cut] <;> linarith
  let theta (k : Bool) : ℝ := if k then b else a
  have lX (k : Bool) : theta k ∈ ({a, b} : Set ℝ) := by cases k <;> simp [theta]
  have hcompact (f : C(H0, H0)) (t : C0) :
      IsCompact (R ∩ aau f ⁻¹' {t}) :=
    a09.of_isClosed_subset
      (heR.closed.inter (isClosed_singleton.preimage (aau f).continuous))
      (subset_univ _)
  have z5 (k : Bool) : Nonempty (arQ e univ
      (R ∩ aau phi ⁻¹' {(theta k : C0)})) :=
    kqa e
      a09 heR (hcompact phi (theta k)) (hne _ (lX k))
      (hreg _ (lX k)).gdl
  let initial : i0W e d phi R a b := {
    map := phi
    support := ∅
    cDk := isCompact_empty
    dhT := empty_subset _
    fixed := fun _ _ => rfl
    normal := rfl
    second := rfl
    pl := jw
    cFb := ContinuousMap.HomotopyRel.refl phi B0
    cdr := F0
    relative := ContinuousMap.HomotopyRel.refl (q5 phi) (interior R)ᶜ
    domain := fun side => by cases side; exact he; exact heC
    frontier_eq := fun side => by
      cases side
      · exact cW
      · exact kqb (aau phi)
          heR.closed ha hab hb he cW
    model := fun k => Classical.choice (z5 k) }
  let measure (s : i0W e d phi R a b) :=
    (s.model false).complexity + (s.model true).complexity
  have hex : ∃ n : ℕ, ∃ s : i0W e d phi R a b, measure s = n :=
    ⟨measure initial, initial, rfl⟩
  obtain ⟨s, hs⟩ := Nat.find_spec hex
  have aFM (t : i0W e d phi R a b) : measure s ≤ measure t := by
    rw [hs]
    exact Nat.find_min' hex ⟨t, rfl⟩
  let face (f : C(H0, H0)) (k : Bool) := R ∩ aau f ⁻¹' {(theta k : C0)}
  have habq : (a : C0) ≠ (b : C0) := by
    intro h
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show a ∈ Ico c (c + p) by constructor <;> linarith)
      (show b ∈ Ico c (c + p) by constructor <;> linarith)).mp h)
  have e49 (f : C(H0, H0)) : Disjoint (face f false) (face f true) :=
    disjoint_left.mpr (fun _ hx hy => habq (hx.2.symm.trans hy.2))
  have hdis (f : C(H0, H0)) (k : Bool) : Disjoint (face f k) (face f (!k)) := by
    cases k with
    | false => exact e49 f
    | true => exact (e49 f).symm
  refine ⟨s.map, s.support, s.cDk, s.dhT, s.fixed, s.normal, s.second, s.pl,
    ⟨s.cFb⟩, ⟨s.cdr⟩, ⟨s.relative⟩, ?_⟩
  intro side
  let N := R ∩ aau s.map ⁻¹' AddCircle.nV p (lo side) (up side)
  have hNc : IsCompact N :=
    a09.of_isClosed_subset (s.domain side).closed (subset_univ _)
  have i0X (k : Bool) : frontier N = (N ∩ frontier R) ∪ (face s.map k ∪ face s.map (!k)) := by
    cases k with
    | false => exact s.frontier_eq side
    | true => simpa only [face, theta, Bool.false_eq_true, Bool.not_true, if_false, if_true,
        union_comm] using s.frontier_eq side
  have i0Y : frontier N = (N ∩ frontier R) ∪
      ((R ∩ aau s.map ⁻¹' {(lo side : C0)}) ∪
        (R ∩ aau s.map ⁻¹' {(up side : C0)})) := by
    cases side with
    | false => exact s.frontier_eq false
    | true => simpa only [N, lo, up, if_true, AddCircle.coe_add_period, union_comm] using
        s.frontier_eq true
  have naM : Disjoint
      (R ∩ aau s.map ⁻¹' {(lo side : C0)})
      (R ∩ aau s.map ⁻¹' {(up side : C0)}) := by
    cases side with
    | false => exact e49 s.map
    | true => simpa only [lo, up, face, theta, if_true, Bool.false_eq_true, if_false,
        AddCircle.coe_add_period] using (e49 s.map).symm
  refine ⟨s.domain side, s.frontier_eq side, ?_⟩
  intro value hvalue
  obtain ⟨k, rfl⟩ : ∃ k : Bool, value = theta k := by
    rcases hvalue with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  let endpoint : Bool := if side then !k else k
  let selected : ℝ := if endpoint then up side else lo side
  have aeG : selected ∈ ({lo side, up side} : Set ℝ) := by
    cases he : endpoint <;> simp [selected, he]
  have e5a : (selected : C0) = (theta k : C0) := by
    cases side <;> cases k <;> simp [selected, endpoint, lo, up, theta]
  have naN : ((if !endpoint then up side else lo side : ℝ) : C0) =
      (theta (!k) : C0) := by
    cases side <;> cases k <;> simp [endpoint, lo, up, theta]
  let S := face s.map k
  have csR := ab5u e s.map heR.closed
    (s.domain side) i0Y naM selected aeG
  rw [e5a] at csR
  obtain ⟨hMN, halt⟩ := csR
  refine ⟨hMN, ?_⟩
  intro x
  obtain hker | ⟨j, rim, hj, hi, hjN, blP, kZ, kO, anv⟩ := halt x
  · exact hker
  · have lW (z : V2) (hz : z ∈ Q) :
        j z ∈ R ∩ aau s.map ⁻¹' {(selected : C0)} := by
      rw [e5a]
      exact (blP ⟨z, hz⟩) ▸ (rim ⟨z, hz⟩).property.1
    obtain ⟨P, psi, A, G, hPB, j8, j1B, hA, heA, hSA, hAR,
      hstart, j6, nT, hnormal, d0r, aad, ⟨H⟩, ⟨auY⟩, fO, kJ,
      hGa, hGb, abC, hopen, kH⟩ :=
      ab5v hd s.pl s.cdr endpoint
        (hlo side) (hlu side) (hup side) hNc (s.domain side) i0Y
        hj hi hjN kZ lW kO
    change R ∩ aau psi ⁻¹' {(selected : C0)} =
      (R ∩ aau s.map ⁻¹' {(selected : C0)}) \ P.acw ∪ P.agy at hGa
    rw [e5a] at hGa
    rw [naN] at hGb
    change face psi k = (face s.map k \ P.acw) ∪ P.agy at hGa
    change face psi (!k) = face s.map (!k) at hGb
    change ∀ z ∈ D ×ˢ Icc (-1 : ℝ) 1, P.map z ∈ frontier N →
      P.map z ∈ R ∩ aau s.map ⁻¹' {(selected : C0)} at kH
    rw [e5a] at kH
    have ajC (y : X0) (hy : y ∉ s.support ∪ A) :
        q5 psi y = q5 phi y := by
      rw [← j6, nT 1 y (fun h => hy (Or.inr (interior_subset h)))]
      exact s.fixed y (fun h => hy (Or.inl h))
    have i0Z : s.support ∪ A ⊆ interior R := union_subset s.dhT hAR
    have bjJ := P.rse hNc (i0X k) (hdis s.map k) hopen hPB kH
    have i00 : frontier (R ∩ aau psi ⁻¹' AddCircle.nV p (lo side) (up side)) =
        ((R ∩ aau psi ⁻¹' AddCircle.nV p (lo side) (up side)) ∩ frontier R) ∪
          (face psi k ∪ face psi (!k)) := by
      rw [abC, hGa, hGb, ← union_assoc]
      exact bjJ.1
    have dKm : frontier (R ∩ aau psi ⁻¹' AddCircle.nV p (lo side) (up side)) =
        ((R ∩ aau psi ⁻¹' AddCircle.nV p (lo side) (up side)) ∩ frontier R) ∪
          ((R ∩ aau psi ⁻¹' {(a : C0)}) ∪
            (R ∩ aau psi ⁻¹' {(b : C0)})) := by
      cases k with
      | false => exact i00
      | true => simpa only [face, theta, Bool.false_eq_true, Bool.not_true, if_false, if_true,
          union_comm] using i00
    have bwL : j3 e
        (R ∩ aau psi ⁻¹' AddCircle.nV p (lo side) (up side)) := abC ▸ j8
    have i01 : frontier
        (R ∩ aau psi ⁻¹' AddCircle.nV p (lo side) (up side)) =
        ((R ∩ aau psi ⁻¹' AddCircle.nV p (lo side) (up side)) ∩ frontier R) ∪
          ((R ∩ aau psi ⁻¹' {(lo side : C0)}) ∪
            (R ∩ aau psi ⁻¹' {(up side : C0)})) := by
      cases side with
      | false => exact dKm
      | true => simpa only [lo, up, if_true, AddCircle.coe_add_period, union_comm] using dKm
    have naO : j3 e (R ∩ aau s.map ⁻¹'
        AddCircle.nV p (up side) (lo side + p)) := by
      cases side with
      | false => exact s.domain true
      | true => simpa only [lo, up, if_true, Bool.false_eq_true, if_false, gdz]
          using s.domain false
    have i02 := rsg
      (aau s.map) (aau psi) heR.closed
      (hlo side) (hlu side) (hup side) naO bwL i01 hA.isClosed hAR
      (by
        intro y hy
        have heq : q5 psi y = q5 s.map y := by
          rw [← j6]
          exact nT 1 y (fun h => hy (interior_subset h))
        simp only [bBy, heq])
    have i03 := kqb
      (aau psi) heR.closed (hlo side) (hlu side) (hup side)
      bwL i01
    have naP (v : Bool) : j3 e (R ∩ aau psi ⁻¹'
        AddCircle.nV p (lo v) (up v)) := by
      cases side <;> cases v
      · exact bwL
      · exact i02
      · simpa only [lo, up, if_true, Bool.false_eq_true, if_false, gdz] using i02
      · exact bwL
    have naQ (v : Bool) : frontier
        (R ∩ aau psi ⁻¹' AddCircle.nV p (lo v) (up v)) =
        ((R ∩ aau psi ⁻¹' AddCircle.nV p (lo v) (up v)) ∩ frontier R) ∪
          ((R ∩ aau psi ⁻¹' {(a : C0)}) ∪
            (R ∩ aau psi ⁻¹' {(b : C0)})) := by
      cases side <;> cases v
      · exact dKm
      · exact i03
      · simpa only [lo, up, if_true, Bool.false_eq_true, if_false, gdz, AddCircle.coe_add_period,
          union_comm] using i03
      · exact dKm
    have naR (u : Bool) : frontier
        (R ∩ aau psi ⁻¹' AddCircle.nV p (lo side) (up side)) =
        ((R ∩ aau psi ⁻¹' AddCircle.nV p (lo side) (up side)) ∩ frontier R) ∪
          (face psi u ∪ face psi (!u)) := by
      cases u with
      | false => exact dKm
      | true => simpa only [face, theta, Bool.false_eq_true, Bool.not_true, if_false, if_true,
          union_comm] using dKm
    have ejK (u : Bool) : (face psi u).Nonempty := by
      by_cases hu : u = k
      · subst u
        rw [hGa]
        exact ⟨P.map (0, (1 / 2 : ℝ)), Or.inr
          ⟨(0, 1 / 2), ⟨mem_closedBall_self zero_le_one, Or.inr rfl⟩, rfl⟩⟩
      · have hueq : u = !k := by
          cases u <;> cases k <;> first | rfl | exact (hu rfl).elim
        rw [hueq, hGb]
        let i : Fin (s.model (!k)).count := ⟨0, (s.model (!k)).positive⟩
        exact ((s.model (!k)).component i).2.1.nonempty.mono
          ((s.model (!k)).component i).2.2.1
    have ayf (u : Bool) : Nonempty (arQ e univ (face psi u)) := by
      have hlocal := kp3 bwL isClosed_frontier
        (hcompact psi (theta (!u))).isClosed (naR u) (hdis psi u)
        (s.cDk.union hA).isClosed
        (disjoint_interior_frontier.mono_left i0Z)
        (S := face phi u)
        (by
          intro y hy
          have hq : aau psi y = aau phi y := by
            simp only [bBy, ajC y hy]
          simp only [face, mem_inter_iff, mem_preimage, mem_singleton_iff, hq])
        (by
          intro y hy
          obtain ⟨T, hyT, lV, ayi⟩ := (hreg _ (lX u)).gdl y hy.1
          rcases ayi with ⟨_, _, _, _, hdis⟩ | ⟨ell, psi, u, v, hu, hv, huv, hS, hB⟩
          · exact (disjoint_left.mp hdis hyT hy.2).elim
          · exact ⟨T, ell, psi, u, v, hyT, lV, hu, hv, huv, hS, hB⟩)
      exact kqa e
        a09 heR (hcompact psi (theta u)) (ejK u) hlocal
    let dh5 (u : Bool) := Classical.choice (ayf u)
    let naS : (q5 s.map).HomotopyRel
        (q5 psi) (interior R)ᶜ := {
      toFun := G
      continuous_toFun := G.continuous
      map_zero_left := hstart
      map_one_left := j6
      prop' := fun t y hy => nT t y (fun h => hy (hAR (interior_subset h))) }
    let t : i0W e d phi R a b := {
      map := psi
      support := s.support ∪ A
      cDk := s.cDk.union hA
      dhT := i0Z
      fixed := ajC
      normal := fO.trans s.normal
      second := kJ.trans s.second
      pl := aad
      cFb := s.cFb.trans H
      cdr := auY
      relative := s.relative.trans naS
      domain := naP
      frontier_eq := naQ
      model := dh5 }
    let c5p : C(Q, S) := (ContinuousMap.inclusion (sdiff_subset : S \ frontier R ⊆ S)).comp rim
    have bNk (z : Q) : (c5p z : X0) = j z := blP z |>.symm
    have aRe := P.rsh hNc (s.domain side)
      (fun _ hx => (i0X k).symm.subset (Or.inr (Or.inl hx))) hopen kH hGa
      (subset_univ _) c5p bNk anv (s.model k) (dh5 k)
    have aap := naL hGb (dh5 (!k)) (s.model (!k))
    have hmin := aFM t
    change (s.model false).complexity + (s.model true).complexity ≤
      (dh5 false).complexity + (dh5 true).complexity at hmin
    cases k with
    | false =>
      change (dh5 true).complexity = (s.model true).complexity at aap
      omega
    | true =>
      change (dh5 false).complexity = (s.model false).complexity at aap
      omega
end PoincareMT.aY
end
