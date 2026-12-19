/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IsLUB
import PoincareCore.Part319
import PoincareCore.Part320
import PoincareCore.Part321
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => AddCircle
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => TangentSpace
local notation:max "Qg" => ContinuousOn
local notation:max "Qh" => MeasurableSpace
local notation:max "Qi" => IntervalIntegrable
local notation:max "Qj" => BorelSpace
local notation:max "Qk" => ContMDiffOn
local notation:max "Ql" => IsCompact
local notation:max "Qm" => ContDiffOn
local notation:max "Qn" => Continuous
local notation:max "Qo" => NormedAddCommGroup
local notation:max "Qp" => ContDiffAt
local notation:max "Qq" => HasDerivWithinAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT.u9
open amv
theorem ogo
    {L : ℝ} {ι : Type*} [Fintype ι] {T : ℝ} (hT : 0 ≤ T)
    (w : State ((ℤ × Fin 2) × ι)) (F : aiB ((ℤ × Fin 2) × ι) T)
    (u : State ((ℤ × Fin 2) × ι) → aiB ((ℤ × Fin 2) × ι) T)
    (htrace : Qp ℝ ∞ (fun w' => avR
      (fun p : (ℤ × Fin 2) × ι => aTn L p.1) w' hT (u w')) w)
    (hw : Qp ℝ ∞ (fun s : ℝ => arK (L := L) s w) 0)
    (ajQ : ∀ᶠ s : ℝ in 𝓝 0,
      u (arK (L := L) s w) =
        (arK (L := L) s).compLpL 2 (aeL T) F) :
    Qp ℝ ∞ (fun s : ℝ => avR
      (fun p : (ℤ × Fin 2) × ι => aTn L p.1)
      (arK (L := L) s w) hT
      ((arK (L := L) s).compLpL 2 (aeL T) F)) 0 := by
  have hw0 : arK (L := L) 0 w = w := by
    rw [jpP, ContinuousLinearMap.id_apply]
  rw [← hw0] at htrace
  have hcomp := htrace.comp 0 hw
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [ajQ] with s hs
  dsimp only [Function.comp_def]
  rw [hs]
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology NNReal
universe u v
namespace PoincareMT.u9
variable {n : Nat} {M : Type u} [Qb M]
  [Qd (Qa Real (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : Real}
local notation "W" => EuclideanSpace Real ι
local notation "X" => C(AddCircle c9, W)
local notation "XR" => C(AddCircle c9, Real)
theorem tGY
    [T2Space M] (F : bY n M (Icc a b))
    (hcompact : Ql (univ : Set M))
    {alpha tau S : Real} (haa : a ≤ alpha) (hat : alpha < tau)
    (htS : tau < S) (hSb : S ≤ b)
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(Real, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U)
    {ρ : W → M} (hρ : Qk 𝓘(Real, W) (𝓡 n) ∞ ρ U)
    (hρe : ∀ p, ρ (e p) = p)
    {c : Real → Real → M}
    (hc : bxP F c (Icc alpha S))
    (qO : ∀ i : Nat, ∃ K : Real, 0 ≤ K ∧
      ∀ t ∈ Ioo tau S, ∀ x : Real,
        (F.metric t).cV (c x t) (abb F c i t x) ≤ K)
    (awQ : ∃ G : Real, 0 ≤ G ∧
      ∀ t ∈ Ioo tau S, ∀ x : Real, |deriv (oc F c t) x| ≤ G) :
    ∃ η : Nat → C(Icc tau S, X),
      (∀ i (t : Icc tau S) (x : Real),
        η i t (x : Qc c9) =
          mfderiv (𝓡 n) 𝓘(Real, W) e (c x t) (abb F c i t x)) ∧
      (∀ i (t : Icc tau S) (x : Real),
        HasDerivAt (fun y : Real => η i t (y : Qc c9))
          (oc F c t x •
            (HAdd.hAdd (α := W) (β := W) (γ := W)
              (η (i + 1) t (x : Qc c9))
              (auE (F.connection t) e (c x t)
                (afv F c t x) (abb F c i t x)))) x) ∧
      (∀ i (t : Icc tau S),
        ContMDiff 𝓘(Real, Real) ((𝓡 n).prod (𝓡 n)) 1
          (fun x => (⟨c x t, abb F c i t x⟩ : TangentBundle (𝓡 n) M))) ∧
      ∀ i, Qg
        (fun z : Real × Real =>
          (⟨c z.1 z.2, abb F c i z.2 z.1⟩ : TangentBundle (𝓡 n) M))
        (univ ×ˢ Icc tau S) := by
  classical
  let : Fact (0 < c9) := ⟨Real.two_pi_pos⟩
  have haS : alpha < S := hat.trans htS
  have fH8 : Icc alpha S ⊆ Icc a b := Icc_subset_Icc haa hSb
  let F0 := bkh F alpha S fH8 haS
  have hc0 : aeE F0 c :=
    bLl hc alpha S Subset.rfl haS
  have dOP (i : Nat) (t x : Real) :
      abb F0 c i t x = abb F c i t x := by
    induction i generalizing x with
    | zero => rfl
    | succ i ih =>
      change arh F c t (fun y => abb F0 c i t y) x =
        arh F c t (fun y => abb F c i t y) x
      rw [show (fun y => abb F0 c i t y) =
        (fun y => abb F c i t y) from funext ih]
  let C := Icc tau S
  let Path := C(C, X)
  let endTime : C := ⟨S, htS.le, le_rfl⟩
  let pi : Real → C := projIcc tau S htS.le
  have hpi (t : Real) (ht : t ∈ C) : pi t = ⟨t, ht⟩ := projIcc_of_mem htS.le ht
  have hC : C ⊆ Icc alpha S := Icc_subset_Icc_left hat.le
  have htime (t : Real) (ht : t ∈ Ico tau S) : t ∈ Ioo alpha S :=
    ⟨hat.trans_le ht.1, ht.2⟩
  let A : Nat → Real × Real → W := fun i z =>
    mfderiv (𝓡 n) 𝓘(Real, W) e (c z.1 z.2) (abb F0 c i z.2 z.1)
  let Ω : Set (Real × Real) := univ ×ˢ Ioo alpha S
  have hΩ : IsOpen Ω := isOpen_univ.prod isOpen_Ioo
  have hpush : ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(Real, W) ∞
      (fun p : TangentBundle (𝓡 n) M => (mfderiv (𝓡 n) 𝓘(Real, W) e p.1 p.2 : W)) :=
    (contMDiff_snd_tangentBundle_modelSpace (n := ∞) W 𝓘(Real, W)).comp
      (he.contMDiff_tangentMap (by simp))
  have hA (i : Nat) : Qm Real ∞ (A i) Ω :=
    (hpush.comp_contMDiffOn (bsO F0 c hc0 i)).contDiffOn
  have hdx (i : Nat) (t : Real) (ht : t ∈ Ico tau S) (x : Real) :
      HasDerivAt (fun y => A i (y, t)) (M08.aue (A i) (x, t)) x :=
    M08.bkj (A i) (p := (x, t))
      (((hA i).contDiffAt (hΩ.mem_nhds ⟨mem_univ _, htime t ht⟩)).differentiableAt
        (by simp))
  have descend (J : Set Real) (f : Real × Real → W)
      (hf : Qg f (univ ×ˢ J))
      (hp : ∀ t ∈ J, Function.Periodic (fun x => f (x, t)) c9) :
      ∃ g : Real → X, Qg g J ∧
        ∀ t ∈ J, ∀ x : Real, g t (x : Qc c9) = f (x, t) := by
    let g : Real → X := fun t => if ht : t ∈ J then
      ⟨(hp t ht).lift,
        (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples c9)).continuous_iff.mpr
          (hf.comp_continuous (continuous_id.prodMk continuous_const)
            (fun _ => ⟨mem_univ _, ht⟩))⟩ else 0
    have hg (t : Real) (ht : t ∈ J) (x : Real) :
        g t (x : Qc c9) = f (x, t) := by
      simp only [g, dif_pos ht, ContinuousMap.coe_mk, Function.Periodic.lift_coe]
    refine ⟨g, continuousOn_iff_continuous_domRestrict.mpr ?_, hg⟩
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hquot : IsOpenQuotientMap
        (fun p : J × Real => (p.1, (p.2 : Qc c9))) :=
      IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    apply hquot.continuous_comp_iff.mp
    exact (hf.comp_continuous
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
      (fun p => ⟨mem_univ _, p.1.2⟩)).congr (fun p => (hg p.1 p.1.2 p.2).symm)
  have cZn {f : Real → W} (hp : Function.Periodic f c9) :
      Function.Periodic (deriv f) c9 := by
    intro x
    rw [← deriv_comp_add_const]
    exact congrArg (fun g : Real → W => deriv g x) (funext hp)
  have z4 := b9I (b0q hc0) he
  have b5d (t : Real) (ht : t ∈ Icc alpha S) :
      Function.Periodic (fun x => e (c x t)) c9 :=
    fun x => congrArg e (hc0.periodic t ht x)
  obtain ⟨r0, hr0, fcQ⟩ := descend C (fun z => e (c z.1 z.2))
    (z4.2.2.1.mono (prod_mono Subset.rfl hC)) (fun t ht => b5d t (hC ht))
  let r : Path := ⟨fun t => r0 t, hr0.domRestrict⟩
  have hYr := oY.bdE F0 c hc0
  have alA (t : Real) (ht : t ∈ Icc alpha S) (x : Real) :
      0 < oc F0 c t x := oY.aDl F0 c hc0 ht x
  let aie : Real × Real → W := fun z =>
    (oc F0 c z.2 z.1)⁻¹ • deriv (fun y => e (c y z.2)) z.1
  have bb1 : Qg aie (univ ×ˢ Icc alpha S) :=
    (hYr.inv₀ (fun z hz => (alA z.2 hz.2 z.1).ne')).smul z4.2.2.2.1
  have kYJ (t : Real) (ht : t ∈ Icc alpha S) (x : Real) :
      aie (x, t) = mfderiv (𝓡 n) 𝓘(Real, W) e (c x t)
        (afv F0 c t x) := by
    dsimp only [aie]
    rw [(z4.2.1 t ht x).deriv, afv, map_smul]
  have tGZ (t : Real) (ht : t ∈ C) :
      Function.Periodic (fun x => aie (x, t)) c9 := by
    intro x
    dsimp only [aie]
    rw [oY.czl F0 c hc0 (hC ht) x, cZn (b5d t (hC ht)) x]
  obtain ⟨s0, hs0, fcR⟩ := descend C aie
    (bb1.mono (prod_mono Subset.rfl hC)) tGZ
  let sigma : Path := ⟨fun t => s0 t, hs0.domRestrict⟩
  obtain ⟨fIe, biK, _hHsmooth⟩ := hWk F0 c haS hc0 he
  obtain ⟨h0, hh0, biO⟩ := descend C (A 0)
    (biK.mono (prod_mono Subset.rfl hC)) (fun t ht => fIe t (hC ht))
  let H : Path := ⟨fun t => h0 t, hh0.domRestrict⟩
  let v : C(C, XR) := ⟨fun t =>
    ⟨(oY.czl F0 c hc0 (hC t.property)).lift,
      (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples c9)).continuous_iff.mpr
        (hYr.comp_continuous (continuous_id.prodMk continuous_const)
          (fun _ => ⟨mem_univ _, hC t.property⟩))⟩, by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hquot : IsOpenQuotientMap
        (fun p : C × Real => (p.1, (p.2 : Qc c9))) :=
      IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    apply hquot.continuous_comp_iff.mp
    change Continuous (fun p : C × Real =>
      (oY.czl F0 c hc0 (hC p.1.property)).lift (p.2 : Qc c9))
    simpa only [Function.Periodic.lift_coe, Function.comp_def] using!
      hYr.comp_continuous
        (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
        (fun p => ⟨mem_univ _, hC p.1.2⟩)⟩
  have ck2 (t : C) (x : Real) : v t (x : Qc c9) = oc F0 c t x := by
    change (oY.czl F0 c hc0 (hC t.property)).lift (x : AddCircle c9) = _
    exact Function.Periodic.lift_coe _ x
  have dOQ (t : C) (z : Qc c9) : 0 < v t z := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [ck2]
    exact alA t (hC t.property) x
  let iv : C(C, XR) := ⟨fun t => ⟨fun z => (v t z)⁻¹,
    (v t).continuous.inv₀ (fun z => (dOQ t z).ne')⟩, by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact v.uncurry.continuous.inv₀ (fun z => (dOQ z.1 z.2).ne')⟩
  let V : Real := ‖v‖
  have hV : 0 ≤ V := norm_nonneg v
  have ckJ (t : C) (x : Real) : oc F0 c t x ≤ V := by
    rw [← ck2]
    exact (le_abs_self _).trans ((ContinuousMap.norm_coe_le_norm (v t)
      (x : AddCircle c9)).trans (ContinuousMap.norm_coe_le_norm v t))
  obtain ⟨E1, E2, E3, ⟨hE1, hE2, hE3⟩, hE⟩ :=
    epv F hcompact he
  choose K hK bKL using qO
  obtain ⟨G, hG, a1t⟩ := awQ
  let bound (i : Nat) := G * (E2 * K i + E1 * K (i + 1)) +
    V ^ 2 * (E3 * K i + E2 * K 0 * K i + 2 * E2 * K (i + 1) + E1 * K (i + 2))
  have hbound (i : Nat) : 0 ≤ bound i := by
    dsimp only [bound]
    exact add_nonneg
      (mul_nonneg hG (add_nonneg (mul_nonneg hE2 (hK i))
        (mul_nonneg hE1 (hK (i + 1)))))
      (mul_nonneg (sq_nonneg V)
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hE3 (hK i))
          (mul_nonneg (mul_nonneg hE2 (hK 0)) (hK i)))
          (mul_nonneg (mul_nonneg (by norm_num) hE2) (hK (i + 1))))
          (mul_nonneg hE1 (hK (i + 2)))))
  have kJ (i : Nat) (t : Real) (ht : t ∈ Ioo tau S) (x : Real) :
      ‖deriv (deriv (fun y => A i (y, t))) x‖ ≤ bound i := by
    have ht0 : t ∈ Ioo alpha S := ⟨hat.trans ht.1, ht.2⟩
    have htf : t ∈ Icc a b := fH8 (Ioo_subset_Icc_self ht0)
    have hb := kXw F0 c hc0 he i ht0 x
      hE1 hE2 hE3 (fun Z => (hE t htf (c x t) Z 0 0).1)
      (fun Z Q => (hE t htf (c x t) Z Q 0).2.1)
      (fun Z Q P => (hE t htf (c x t) Z Q P).2.2)
    have hv : oc F0 c t x ≤ V := ckJ ⟨t, ht.1.le, ht.2.le⟩ x
    have hv0 : 0 ≤ oc F0 c t x := (alA t (Ioo_subset_Icc_self ht0) x).le
    have hkb (k : Nat) : (F0.metric t).cV (c x t)
        (abb F0 c k t x) ≤ K k := by
      rw [dOP]
      exact bKL k t ht x
    have hk : ah2 F0 c t x ≤ K 0 := hkb 0
    have hk0 : 0 ≤ ah2 F0 c t x := Real.sqrt_nonneg _
    have hni (k : Nat) : 0 ≤ (F0.metric t).cV (c x t)
        (abb F0 c k t x) := Real.sqrt_nonneg _
    have tDD : 0 ≤ E2 * K 0 := mul_nonneg hE2 (hK 0)
    have hlin : 0 ≤ E2 * (F0.metric t).cV (c x t)
        (abb F0 c i t x) + E1 * (F0.metric t).cV (c x t)
          (abb F0 c (i + 1) t x) :=
      add_nonneg (mul_nonneg hE2 (hni i)) (mul_nonneg hE1 (hni (i + 1)))
    have afR : 0 ≤ E3 * (F0.metric t).cV (c x t)
        (abb F0 c i t x) + E2 * ah2 F0 c t x *
          (F0.metric t).cV (c x t) (abb F0 c i t x) +
        2 * E2 * (F0.metric t).cV (c x t) (abb F0 c (i + 1) t x) +
        E1 * (F0.metric t).cV (c x t) (abb F0 c (i + 2) t x) :=
      add_nonneg (add_nonneg (add_nonneg (mul_nonneg hE3 (hni i))
        (mul_nonneg (mul_nonneg hE2 hk0) (hni i)))
        (mul_nonneg (mul_nonneg (by norm_num) hE2) (hni (i + 1))))
        (mul_nonneg hE1 (hni (i + 2)))
    apply hb.trans
    dsimp only [bound]
    gcongr <;> first
      | exact hlin
      | exact afR
      | exact hni i
      | exact a1t t ht x
      | exact hv
      | exact hk
      | exact hkb i
      | exact hkb (i + 1)
      | exact hkb (i + 2)
  let B := fun (t : Real) (z p q : W) => auE (F0.connection t) e (ρ z)
    (mfderiv 𝓘(Real, W) (𝓡 n) ρ z p) (mfderiv 𝓘(Real, W) (𝓡 n) ρ z q)
  have hBC : Qg
      (fun z : (Real × W) × (W × W) => B z.1.1 z.1.2 z.2.1 z.2.2)
      ((Icc alpha S ×ˢ U) ×ˢ univ) :=
    (epD F0 he hU hρ).continuousOn
  have hrU (t : C) (z : Qc c9) : r t z ∈ U := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [show r t (x : AddCircle c9) = e (c x t) from fcQ t t.property x]
    exact heU (mem_range_self _)
  let c8Y (q : XR × X) : X :=
    ⟨fun z => q.1 z • q.2 z, q.1.continuous.smul q.2.continuous⟩
  have fcI : Qn c8Y := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (XR × X) × AddCircle c9 => p.1.1 p.2 • p.1.2 p.2)
    have fO : Qn (fun p : (XR × X) × Qc c9 => p.1.1 p.2) :=
      continuous_fst.fst.eval continuous_snd
    have kJ : Qn (fun p : (XR × X) × Qc c9 => p.1.2 p.2) :=
      continuous_fst.snd.eval continuous_snd
    exact fO.smul kJ
  have hleft := (boq he hU heU hρ hρe).2.2
  let T := Ioo tau S
  let l : Filter T := Filter.comap (Subtype.val : T → Real) (𝓝[<] S)
  have hrange : range (Subtype.val : T → Real) ∈ 𝓝[<] S := by
    simpa only [Subtype.range_coe] using Ioo_mem_nhdsLT htS
  let : l.NeBot := (inferInstance : (𝓝[<] S).NeBot).comap_of_range_mem hrange
  let : l.IsCountablyGenerated := inferInstance
  let inc : T → C := fun t => ⟨t, t.2.1.le, t.2.2.le⟩
  have hinc : Tendsto inc l (𝓝 endTime) := by
    apply tendsto_subtype_rng.mpr
    exact (tendsto_comap : Tendsto (Subtype.val : T → Real) l (𝓝[<] S)).mono_right
      nhdsWithin_le_nhds
  have ogZ : Tendsto pi (𝓝[<] S) (𝓝 endTime) := by
    have hp : Tendsto pi (𝓝 S) (𝓝 (pi S)) := continuous_projIcc.tendsto S
    simpa only [pi, projIcc_of_mem htS.le (show S ∈ C from ⟨htS.le, le_rfl⟩)] using
      hp.mono_left nhdsWithin_le_nhds
  let State (i : Nat) := {q : Path // ∀ (t : C), (t : Real) < S → ∀ x : Real,
    q t (x : Qc c9) = A i (x, t)}
  have step (i : Nat) (Q : State i) : ∃ Q' : State (i + 1),
      ∀ (t : C) (x : Real), HasDerivAt (fun y : Real => Q.1 t (y : Qc c9))
        (v t (x : Qc c9) •
          (Q'.1 t (x : Qc c9) + B t (r t (x : Qc c9))
            (sigma t (x : Qc c9)) (Q.1 t (x : Qc c9)))) x := by
    let DX := M08.aue (A i)
    have hDX : Qm Real ∞ DX Ω := M08.b48 hΩ (A i) (hA i)
    have bLc (t : Real) (ht : t ∈ Ico tau S) :
        (fun x => DX (x, t)) = deriv (fun x => A i (x, t)) :=
      funext fun x => (hdx i t ht x).deriv.symm
    have hper (t : Real) (ht : t ∈ Ico tau S) :
        Function.Periodic (fun x => DX (x, t)) c9 := by
      rw [bLc t ht]
      apply cZn
      intro x
      change A i (x + c9, t) = A i (x, t)
      erw [← Q.2 ⟨t, ht.1, ht.2.le⟩ ht.2 (x + c9),
        ← Q.2 ⟨t, ht.1, ht.2.le⟩ ht.2 x, AddCircle.coe_add_period]
    obtain ⟨df, hdf, kYK⟩ := descend (Ico tau S) DX
      (hDX.continuousOn.mono (fun z hz => ⟨mem_univ _, htime z.2 hz.2⟩)) hper
    have hder (t : T) (x : Real) : HasDerivAt
        (fun y : Real => Q.1 (inc t) (y : Qc c9))
        (df t (x : Qc c9)) x := by
      rw [kYK t ⟨t.2.1.le, t.2.2⟩]
      exact (hdx i t ⟨t.2.1.le, t.2.2⟩ x).congr_of_eventuallyEq
        (Eventually.of_forall (Q.2 (inc t) t.2.2))
    have zO (t : T) : LipschitzWith (⟨bound i, hbound i⟩ : NNReal)
        (fun x : Real => df t (x : Qc c9)) := by
      have hs : ContDiff Real ∞ (fun x => DX (x, t)) :=
        hDX.comp_contDiff (contDiff_id.prodMk contDiff_const)
          (fun _ => ⟨mem_univ _, htime t ⟨t.2.1.le, t.2.2⟩⟩)
      have heq : (fun x : Real => df t (x : Qc c9)) =
          fun x => DX (x, t) := funext (kYK t ⟨t.2.1.le, t.2.2⟩)
      rw [heq]
      apply lipschitzWith_of_nnnorm_deriv_le (hs.differentiable (by simp))
      intro x
      change ‖deriv (fun y => DX (y, t)) x‖ ≤ bound i
      rw [bLc t ⟨t.2.1.le, t.2.2⟩]
      exact kJ i t t.property x
    obtain ⟨dg, hdg, kXy⟩ := og0 l
      (fun t => Q.1 (inc t)) (fun t => df t) (Q.1 endTime) hder zO
      (Q.1.continuous.tendsto endTime |>.comp hinc)
    have tG0 : Tendsto df (𝓝[<] S) (𝓝 dg) :=
      (tendsto_comap'_iff hrange).mp hdg
    let bIc : C × Qc c9 → (Real × W) × (W × W) :=
      fun z => ((z.1.1, r z.1 z.2), (sigma z.1 z.2, Q.1 z.1 z.2))
    have anc : Qn bIc :=
      ((continuous_subtype_val.comp continuous_fst).prodMk r.uncurry.continuous).prodMk
        (sigma.uncurry.continuous.prodMk Q.1.uncurry.continuous)
    let Bq : Path := (⟨fun z => B z.1 (r z.1 z.2) (sigma z.1 z.2) (Q.1 z.1 z.2),
      hBC.comp_continuous (f := bIc) anc
        (fun z => ⟨⟨hC z.1.2, hrU z.1 z.2⟩, mem_univ _⟩)⟩ :
          C(C × Qc c9, W)).curry
    let fn : Real → X := fun t => c8Y (iv (pi t), df t) - Bq (pi t)
    let gn : X := c8Y (iv endTime, dg) - Bq endTime
    have hfn : Qg fn (Ico tau S) :=
      (fcI.comp_continuousOn
        ((iv.continuous.comp continuous_projIcc).continuousOn.prodMk hdf)).sub
        (Bq.continuous.comp continuous_projIcc).continuousOn
    have ae0l : Tendsto fn (𝓝[<] S) (𝓝 gn) :=
      ((fcI.tendsto _).comp
        (((iv.continuous.tendsto endTime).comp ogZ).prodMk_nhds tG0)).sub
        ((Bq.continuous.tendsto endTime).comp ogZ)
    have bCc : Qg (Function.update fn S gn) C := by
      rw [continuousOn_update_iff, Icc_sdiff_right]
      refine ⟨hfn, fun _ => ?_⟩
      rwa [nhdsWithin_Ico_eq_nhdsLT htS]
    let og1 : Path := ⟨fun t => Function.update fn S gn t, bCc.domRestrict⟩
    have cG4 (t : C) (ht : (t : Real) < S) (x : Real) :
        B t (r t (x : Qc c9)) (sigma t (x : Qc c9))
          (Q.1 t (x : Qc c9)) =
          auE (F0.connection t) e (c x t)
            (afv F0 c t x) (abb F0 c i t x) := by
      dsimp only [B]
      rw [show r t (x : AddCircle c9) = e (c x t) from fcQ t t.property x,
        show sigma t (x : AddCircle c9) =
          mfderiv (𝓡 n) 𝓘(Real, W) e (c x t) (afv F0 c t x) from
            (fcR t t.property x).trans (kYJ t (hC t.property) x), Q.2 t ht x]
      dsimp only [A]
      erw [hleft (c x t) (afv F0 c t x),
        hleft (c x t) (abb F0 c i t x), hρe (c x t)]
    have tG1 (t : C) (ht : (t : Real) < S) (x : Real) :
        df t (x : Qc c9) = v t (x : Qc c9) •
          (A (i + 1) (x, t) + B t (r t (x : Qc c9))
            (sigma t (x : Qc c9)) (Q.1 t (x : Qc c9))) := by
      rw [kYK t ⟨t.2.1, ht⟩, ck2, cG4 t ht]
      exact (hdx i t ⟨t.2.1, ht⟩ x).unique
        (hT5 F0 c hc0 he i
          (htime t ⟨t.2.1, ht⟩) x)
    have og2 (t : C) (ht : (t : Real) < S) (x : Real) :
        og1 t (x : Qc c9) = A (i + 1) (x, t) := by
      change Function.update fn S gn t (x : AddCircle c9) = _
      rw [Function.update_of_ne ht.ne]
      change (v (pi t) (x : AddCircle c9))⁻¹ • df t (x : AddCircle c9) -
        B (pi t) (r (pi t) (x : Qc c9))
          (sigma (pi t) (x : Qc c9)) (Q.1 (pi t) (x : Qc c9)) = _
      rw [hpi t t.property, tG1 t ht, smul_smul,
        inv_mul_cancel₀ (dOQ t (x : AddCircle c9)).ne', one_smul,
        add_sub_cancel_right]
    refine ⟨⟨og1, og2⟩, ?_⟩
    intro t x
    by_cases ht : (t : Real) = S
    · have hte : t = endTime := Subtype.ext ht
      subst t
      apply (kXy x).congr_deriv
      change dg (x : AddCircle c9) = v endTime (x : AddCircle c9) •
        (Function.update fn S gn S (x : Qc c9) +
          B S (r endTime (x : Qc c9)) (sigma endTime (x : Qc c9))
            (Q.1 endTime (x : Qc c9)))
      rw [Function.update_self]
      change dg (x : AddCircle c9) = v endTime (x : AddCircle c9) •
        ((v endTime (x : Qc c9))⁻¹ • dg (x : Qc c9) -
          B S (r endTime (x : Qc c9)) (sigma endTime (x : Qc c9))
            (Q.1 endTime (x : Qc c9)) +
          B S (r endTime (x : Qc c9)) (sigma endTime (x : Qc c9))
            (Q.1 endTime (x : Qc c9)))
      rw [sub_add_cancel, smul_smul,
        mul_inv_cancel₀ (dOQ endTime (x : AddCircle c9)).ne', one_smul]
    · have hlt : (t : Real) < S := lt_of_le_of_ne t.2.2 ht
      rw [og2 t hlt, ck2, cG4 t hlt]
      exact (hT5 F0 c hc0 he i
        (htime t ⟨t.2.1, hlt⟩) x).congr_of_eventuallyEq
          (Eventually.of_forall (Q.2 t hlt))
  choose next hnext using step
  let initial : State 0 := ⟨H, fun t _ x => biO t t.property x⟩
  let seq : (i : Nat) → State i := fun i => Nat.rec (motive := State) initial
    (fun j q => next j q) i
  let η : Nat → Path := fun i => (seq i).1
  have hrec (i : Nat) (t : C) (x : Real) :
      HasDerivAt (fun y : Real => η i t (y : Qc c9))
        (v t (x : Qc c9) •
          (η (i + 1) t (x : Qc c9) + B t (r t (x : Qc c9))
            (sigma t (x : Qc c9)) (η i t (x : Qc c9)))) x :=
    hnext i (seq i) t x
  have hid := kXu F0 hat htS le_rfl
    he hU heU hρ hρe (bsM (b0q hc0) hC) η
    (fun t x => biO t t.property x) (by
      intro i t x
      have hd := hrec i t x
      rw [ck2, show r t (x : AddCircle c9) = e (c x t) from fcQ t t.property x,
        show sigma t (x : AddCircle c9) =
          mfderiv (𝓡 n) 𝓘(Real, W) e (c x t) (afv F0 c t x) from
            (fcR t t.property x).trans (kYJ t (hC t.property) x)] at hd
      exact hd)
  refine ⟨η, ?_, ?_, ?_, ?_⟩
  · simpa only [dOP] using hid.1
  · intro i t x
    have hd := hrec i t x
    have hb : B t (r t (x : Qc c9)) (sigma t (x : Qc c9))
        (η i t (x : Qc c9)) =
        auE (F0.connection t) e (c x t)
          (afv F0 c t x) (abb F0 c i t x) := by
      dsimp only [B]
      rw [show r t (x : AddCircle c9) = e (c x t) from fcQ t t.property x,
        show sigma t (x : AddCircle c9) =
          mfderiv (𝓡 n) 𝓘(Real, W) e (c x t) (afv F0 c t x) from
            (fcR t t.property x).trans (kYJ t (hC t.property) x), hid.1 i t x]
      erw [hleft (c x t) (afv F0 c t x),
        hleft (c x t) (abb F0 c i t x), hρe (c x t)]
    rw [ck2, hb] at hd
    change HasDerivAt (fun y : Real => η i t (y : AddCircle c9))
      (oc F c t x • (η (i + 1) t (x : Qc c9) +
        auE (F.connection t) e (c x t)
          (afv F c t x) (abb F0 c i t x))) x at hd
    simpa only [dOP] using hd
  · simpa only [dOP] using hid.2.1
  · simpa only [dOP] using hid.2.2
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology RealInnerProductSpace
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem oiJ
    (F : bY n M (Icc a b)) {e : M → W}
    (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {N : Set W} (hN : IsOpen N) (heN : range e ⊆ N) {rho : W → M}
    (jD : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ rho N) (hret : ∀ p, rho (e p) = p)
    (q : ℝ → ℝ → M) {t : ℝ}
    (oD : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 (fun y => q y t))
    (ajq : ∀ y, jV (n := n) (fun z => q z t) y ≠ 0)
    {r : ℝ → W} (hr : ContDiff ℝ ∞ r)
    (hnormal : ∀ y, ⟪e (q y t) - r y, deriv r y⟫ = 0)
    (x : ℝ) (adx : ⟪deriv (fun y => e (q y t)) x, deriv r x⟫ ≠ 0) :
    let U : ℝ → W := fun y => e (q y t) - r y
    let V := deriv (fun y => e (q y t)) x
    let eta : W := mfderiv (𝓡 n) 𝓘(ℝ, W) e (q x t) (adK F q t x)
    let A := awC F rho t (e (q x t)) V
    let B0 := aHn F e rho t (e (q x t)) V
    eta - (⟪eta, deriv r x⟫ / ⟪V, deriv r x⟫) • V =
      A • deriv (deriv U) x + dzq A B0
        (deriv r x) (deriv (deriv r) x) (deriv (deriv (deriv r)) x)
        (U x) (deriv U x) := by
  dsimp only
  let f : ℝ → W := fun y => e (q y t)
  let U : ℝ → W := fun y => f y - r y
  let X := jV (n := n) (fun y => q y t) x
  let V := deriv f x
  let eta : W := mfderiv (𝓡 n) 𝓘(ℝ, W) e (q x t) (adK F q t x)
  let A := awC F rho t (e (q x t)) V
  let B0 := aHn F e rho t (e (q x t)) V
  have hf : ContDiff ℝ 2 f :=
    ((he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp oD).contDiff
  have hr2 : ContDiff ℝ 2 r := hr.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hU : ContDiff ℝ 2 U := hf.sub hr2
  have fO : deriv U = fun y => deriv f y - deriv r y :=
    funext fun y => deriv_sub (hf.differentiable (by norm_num) y)
      (hr2.differentiable (by norm_num) y)
  have hV : V = deriv r x + deriv U x := by
    rw [fO]
    dsimp only [V]
    abel
  have kJ : deriv (deriv f) x = deriv (deriv r) x + deriv (deriv U) x := by
    rw [fO, deriv_fun_sub (hf.differentiable_deriv_two x) (hr2.differentiable_deriv_two x)]
    abel
  have hpush : V = mfderiv (𝓡 n) 𝓘(ℝ, W) e (q x t) X := by
    have hchain : fderiv ℝ f x =
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e (q x t)).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun y => q y t) x) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp x (he.mdifferentiable (by simp)).mdifferentiableAt
        ((oD x).mdifferentiableAt (by norm_num))
    exact congrArg (fun L : ℝ →L[ℝ] W => L 1) hchain
  have hleft := (boq he hN heN jD hret).2.2
  have hA : A = (oc F q t x ^ 2)⁻¹ := by
    dsimp only [A, awC]
    rw [hpush]
    erw [hleft (q x t) X, hret (q x t)]
    rw [oY.cr6]
  have hB0 : B0 = -(A • auE (F.connection t) e (q x t) X X) := by
    dsimp only [B0, aHn]
    have hH : auE (F.connection t) e (rho (e (q x t)))
        (mfderiv 𝓘(ℝ, W) (𝓡 n) rho (e (q x t)) V)
        (mfderiv 𝓘(ℝ, W) (𝓡 n) rho (e (q x t)) V) =
          auE (F.connection t) e (q x t) X X := by
      rw [hpush]
      erw [hleft (q x t) X, hret (q x t)]
    rw [hH]
  have kq : eta = A • (deriv (deriv r) x + deriv (deriv U) x) + B0 -
      (deriv (oc F q t) x / oc F q t x ^ 3) •
        (deriv r x + deriv U x) := by
    have h := fHL F he q oD ajq x
    change eta = (oc F q t x ^ 2)⁻¹ •
      (deriv (deriv f) x - auE (F.connection t) e (q x t) X X) -
        (deriv (oc F q t) x / oc F q t x ^ 3) • V at h
    rw [← hA, kJ, hV, smul_sub] at h
    rw [hB0]
    simpa only [sub_eq_add_neg, add_assoc] using h
  have hden : ⟪deriv r x + deriv U x, deriv r x⟫ ≠ 0 := by
    rw [← hV]
    exact adx
  have r8 := tJ5 hden
    (tKT hU hr hnormal x) kq
  rw [← hV] at r8
  exact r8
theorem tKU
    {F : bY n M (Icc a b)} {e : M → W}
    (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {N : Set W} (hN : IsOpen N) (heN : range e ⊆ N) {rho : W → M}
    (jD : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ rho N) (hret : ∀ p, rho (e p) = p)
    {c : ℝ → ℝ → M} {J : Set ℝ} (hc : akG F c J)
    {r : ℝ → W} (hr : ContDiff ℝ ∞ r) (psi : ℝ → ℝ → ℝ)
    {t x : ℝ} (ht : t ∈ interior J)
    (ae0 : ContDiff ℝ 2 (fun y => psi y t))
    (hpos : ∀ y, 0 < deriv (fun z => psi z t) y)
    (htime : DifferentiableAt ℝ (psi x) t)
    (hnormal : ∀ s ∈ J, ∀ y, ⟪e (c (psi y s) s) - r y, deriv r y⟫ = 0)
    (adx : ⟪deriv (fun y => e (c (psi y t) t)) x, deriv r x⟫ ≠ 0) :
    let q : ℝ → ℝ → M := fun y s => c (psi y s) s
    let U : ℝ → ℝ → W := fun y s => e (q y s) - r y
    let V := deriv (fun y => e (q y t)) x
    let A := awC F rho t (e (q x t)) V
    let B0 := aHn F e rho t (e (q x t)) V
    HasDerivAt (U x)
      (A • deriv (deriv (fun y => U y t)) x + dzq A B0
        (deriv r x) (deriv (deriv r) x) (deriv (deriv (deriv r)) x)
        (U x t) (deriv (fun y => U y t) x)) t := by
  dsimp only
  let q : ℝ → ℝ → M := fun y s => c (psi y s) s
  let U : ℝ → ℝ → W := fun y s => e (q y s) - r y
  let V := deriv (fun y => e (q y t)) x
  let eta : W := mfderiv (𝓡 n) 𝓘(ℝ, W) e (q x t) (adK F q t x)
  let A := awC F rho t (e (q x t)) V
  let B0 := aHn F e rho t (e (q x t)) V
  let delta := deriv (fun y => psi y t) x
  let w := deriv (psi x) t
  let beta := w / delta
  let Y := deriv (fun y => e (c y t)) (psi x t)
  have htJ : t ∈ J := interior_subset ht
  have ag1 := hc.wA_regular t htJ
  have kZ4 : Differentiable ℝ (fun y => psi y t) :=
    ae0.differentiable (by norm_num)
  have d5q : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 (fun y => q y t) :=
    ag1.comp ae0.contMDiff
  have jqF (y : ℝ) : jV (n := n) (fun z => q z t) y ≠ 0 := by
    have abx := b47 (phi := fun z => psi z t) (x := y)
      ((ag1 (psi y t)).mdifferentiableAt (by norm_num))
      (kZ4 y).hasDerivAt
    change jV (n := n) (fun z => q z t) y = _ at abx
    rw [abx]
    exact smul_ne_zero (hpos y).ne' (hc.immersed t htJ (psi y t))
  have aAx := oiJ F he hN heN jD hret q
    d5q jqF hr (hnormal t htJ) x adx
  change eta - (⟪eta, deriv r x⟫ / ⟪V, deriv r x⟫) • V =
    A • deriv (deriv (fun y => U y t)) x + dzq A B0
      (deriv r x) (deriv (deriv r) x) (deriv (deriv (deriv r)) x)
      (U x t) (deriv (fun y => U y t) x) at aAx
  have hS := b9M F c ag1 (hc.immersed t htJ)
  have acn : adK F q t x = adK F c t (psi x t) :=
    dOy F c (ag1.mdifferentiable (by norm_num))
      kZ4 hpos ((hS (psi x t)).mdifferentiableAt (by simp))
  have jh : eta = (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c (psi x t) t)
      (adK F c t (psi x t)) : W) := by
    dsimp only [eta, q]
    rw [acn]
  obtain ⟨hC1, tKV⟩ := epw hc he
  have kZ5 : ContDiff ℝ 2 (fun y => e (c y t)) :=
    (b9I hc he).1 t htJ
  have hy : HasDerivAt (fun y => e (c y t)) Y (psi x t) :=
    (kZ5.differentiable (by norm_num) (psi x t)).hasDerivAt
  have hV : V = delta • Y := by
    have hd := hy.scomp (h := fun y => psi y t) x (kZ4 x).hasDerivAt
    exact hd.deriv
  let C : ℝ × ℝ → W := fun z => e (c z.1 z.2)
  let D := fderiv ℝ C (psi x t, t)
  have hD : HasFDerivAt C D (psi x t, t) :=
    ((hC1.contDiffAt ((isOpen_univ.prod isOpen_interior).mem_nhds
      ⟨mem_univ _, ht⟩)).differentiableAt (by norm_num)).hasFDerivAt
  have hDx : D (1, 0) = Y :=
    (hD.comp_hasDerivAt (f := fun y : ℝ => (y, t)) (psi x t)
      ((hasDerivAt_id (psi x t)).prodMk (hasDerivAt_const (psi x t) t))).unique hy
  have hDt : D (0, 1) = eta := by
    have hd := (hD.comp_hasDerivAt (f := fun s : ℝ => (psi x t, s)) t
      ((hasDerivAt_const t (psi x t)).prodMk (hasDerivAt_id t))).unique
        (tKV t ht (psi x t))
    exact hd.trans jh.symm
  have hsum : D (w, 1) = w • Y + eta := by
    have hp : (w, (1 : ℝ)) = w • ((1 : ℝ), (0 : ℝ)) + (0, 1) := by
      ext <;> simp
    rw [hp, map_add, map_smul, hDx, hDt]
  have kZ6 : beta • V = w • Y := by
    rw [hV, smul_smul]
    dsimp only [beta]
    rw [div_mul_cancel₀ w (hpos x).ne']
  have jqG : HasDerivAt (U x) (eta + beta • V) t := by
    have hd : HasDerivAt (fun s => e (q x s)) (D (w, 1)) t :=
      hD.comp_hasDerivAt (f := fun s => (psi x s, s)) t
        (htime.hasDerivAt.prodMk (hasDerivAt_id t))
    apply (hd.sub_const (r x)).congr_deriv
    rw [hsum, kZ6, add_comm]
  have hzero : HasDerivAt (fun s => ⟪U x s, deriv r x⟫) 0 t := by
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [isOpen_interior.mem_nhds ht] with s hs
    exact hnormal s (interior_subset hs) x
  have hinner : ⟪eta, deriv r x⟫ + beta * ⟪V, deriv r x⟫ = 0 := by
    have h := (jqG.inner ℝ (hasDerivAt_const t (deriv r x))).unique hzero
    simpa only [inner_zero_right, zero_add, inner_add_left, real_inner_smul_left] using h
  have aam : beta = -(⟪eta, deriv r x⟫ / ⟪V, deriv r x⟫) := by
    apply (eq_neg_iff_add_eq_zero).mpr
    apply (mul_right_cancel₀ adx)
    rw [add_mul, div_mul_cancel₀ _ adx, zero_mul]
    linarith only [hinner]
  apply jqG.congr_deriv
  rw [aam, neg_smul, ← sub_eq_add_neg]
  exact aAx
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b T : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem k0A (P : oY.ac5 F circumference)
    (hlocal : b46 P.flow) (c : ℝ → ℝ → P.charts.Point)
    (hc : akG P.flow c (Icc a T))
    {t : ℝ} (ht : t ∈ Ioo a T) : ContDiff ℝ 2 (aoD P c t) := by
  let := P.charts.chartedSpace
  have hT : a < T := ht.1.trans ht.2
  have hTb : T ≤ b := (hc.aIH ⟨hT.le, le_rfl⟩).2
  obtain ⟨tau, biQ, bdG⟩ := exists_between ht.1
  obtain ⟨s, hts, hsT⟩ := exists_between ht.2
  have a0z := bdG.trans hts
  have hsub : Icc tau s ⊆ Icc a b := Icc_subset_Icc biQ.le (hsT.le.trans hTb)
  let Q := kWl P tau s hsub a0z
  obtain ⟨phi, d, jw, _, hpos, _, hd, _, hcd⟩ :=
    hlocal.eK2 T hT hTb (Icc a T) (Or.inl rfl) c hc tau s
      biQ a0z hsT.le (Icc_subset_Icc biQ.le hsT.le)
  have hdM : aeE Q.flow d := bLl hd tau s Subset.rfl a0z
  have ht' : t ∈ Icc tau s := ⟨bdG.le, hts.le⟩
  have heq : aoD P c t = fun x => aoD Q d t (phi x) :=
    funext fun _ => jq1 Q hdM
      (jw.differentiable (by norm_num)) hpos ht' (hcd t ht')
  rw [heq]
  have hu : ContDiff ℝ ∞ (aoD Q d t) :=
    (ojs Q d hdM).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, bdG, hts⟩)
  exact (hu.of_le (by decide)).comp jw
theorem jq2 (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (hc : akG P.flow c (Icc a T))
    {t : ℝ} (ht : t ∈ Icc a T) :
    Function.Periodic (aoD P c t) c9 := by
  let := P.charts.chartedSpace
  have hv := grO
    ((hc.wA_regular t ht).mdifferentiable (by norm_num)) (hc.periodic t ht)
  intro x
  have hvx : jV (fun y => c y t) (x + c9) =
      jV (fun y => c y t) x := hv x
  have hcx : c (x + c9) t = c x t := hc.periodic t ht x
  simp only [aoD, afv]
  erw [ojt P.flow c hc ht x, hvx, hcx]
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u v w
namespace PoincareMT.M30
private theorem p8F {R : ℝ} (hR : 4 < R) :
    R ^ (-1 / 2 : ℝ) < 1 / 2 := by
  calc
    _ < (4 : ℝ) ^ (-1 / 2 : ℝ) :=
      Real.rpow_lt_rpow_of_neg (by norm_num) hR (by norm_num)
    _ = _ := by norm_num [neg_div, Real.rpow_neg, ← Real.sqrt_eq_rpow]
private theorem p8G
    {X : Type u} [Qb X]
    [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
    (g : RiemannianMetric 3 X) {Q C R rho : ℝ} (hQ : 0 < Q) (hC : 0 < C)
    (hR : 4 < R / Q) (jD : C / 2 < rho) {x z : X}
    (hdist : g.edist x z < ENNReal.ofReal (C * R ^ (-1 / 2 : ℝ))) :
    z ∈ RiemannianMetric.ball (M13.ado g Q hQ) x rho := by
  have aja : 0 < R := ((div_pos_iff.mp (show 0 < R / Q by linarith)).resolve_right
    (fun h => (not_lt_of_ge hQ.le) h.2)).1
  have hpow : Real.sqrt Q * R ^ (-1 / 2 : ℝ) = (R / Q) ^ (-1 / 2 : ℝ) := by
    rw [show R / Q = Q⁻¹ * R by ring, Real.mul_rpow (inv_nonneg.mpr hQ.le) aja.le,
      Real.inv_rpow hQ.le, neg_div, Real.rpow_neg hQ.le, inv_inv, Real.sqrt_eq_rpow]
  have hpos : 0 < rho := (half_pos hC).trans jD
  change RiemannianMetric.edist (ac3 g Q hQ) x z < ENNReal.ofReal rho
  rw [beT]
  calc
    _ < ENNReal.ofReal (Real.sqrt Q) * ENNReal.ofReal (C * R ^ (-1 / 2 : ℝ)) :=
      ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hQ)).ne'
        ENNReal.ofReal_ne_top hdist
    _ = ENNReal.ofReal (C * (R / Q) ^ (-1 / 2 : ℝ)) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg Q)]
      congr 1
      rw [← hpow]
      ring
    _ < ENNReal.ofReal rho := (ENNReal.ofReal_lt_ofReal_iff hpos).mpr
      ((mul_lt_mul_of_pos_left (p8F hR) hC).trans (by linarith))
private theorem yOy
    {X : Type u} [Qb X] [T3Space X]
    [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
    [Qh X] [Qj X]
    {g : RiemannianMetric 3 X} (A : nJ g) {C : ℝ}
    (hC : A.aan ≤ C) {x : X} (hx : x ∈ A.carrier) :
    1 < C ∧ (∀ y ∈ A.carrier, ∀ z ∈ A.carrier,
      A.connection.aF y ≤ C * A.connection.aF z) ∧
      ∀ z ∈ A.carrier, adk g A.carrier x z <
        ENNReal.ofReal (C * A.connection.aF x ^ (-1 / 2 : ℝ)) := by
  obtain ⟨beta, aam, hratio⟩ := A.aKj
  have hxpos := A.ahx x hx
  have fXR : 1 ≤ beta := by nlinarith [hratio x hx x hx]
  have mgq : 1 < C := fXR.trans_lt (aam.trans_le hC)
  have hbounded : BddAbove (range (fun z : A.carrier => A.connection.aF z.1)) := by
    refine ⟨beta * A.connection.aF x, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hratio x hx z.1 z.2
  have hsup : A.connection.aF x ≤
      aem g A.connection A.carrier := le_csSup hbounded ⟨⟨x, hx⟩, rfl⟩
  have hpow := Real.rpow_le_rpow_of_nonpos hxpos hsup (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  have hdiam : aog g A.carrier <
      ENNReal.ofReal (C * A.connection.aF x ^ (-1 / 2 : ℝ)) :=
    A.aPT.trans_le (ENNReal.ofReal_le_ofReal
      (mul_le_mul hC hpow
        (Real.rpow_nonneg (hxpos.le.trans hsup) _) (by linarith)))
  refine ⟨mgq, ?_, ?_⟩
  · intro y hy z hz
    exact (hratio z hz y hy).trans (mul_le_mul_of_nonneg_right
      (aam.le.trans hC) (A.ahx z hz).le)
  · intro z hz
    exact (le_sSup (show adk g A.carrier x z ∈
      range (fun p : A.carrier × A.carrier => adk g A.carrier p.1 p.2) from
        ⟨(⟨x, hx⟩, ⟨z, hz⟩), rfl⟩)).trans_lt hdiam
private theorem yOz
    {X : Type u} [Qb X]
    [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
    {g : RiemannianMetric 3 X} {D : aO g} {C : ℝ}
    (A : aBD g D C) {x : X} (hx : x ∈ A.carrier) :
    ∀ z ∈ A.carrier, g.edist x z <
      ENNReal.ofReal (C * D.aF x ^ (-1 / 2 : ℝ)) := by
  have hnonneg (z : A.carrier) : 0 ≤ D.aF z.1 := by
    simpa only [mul_zero] using D.ltq
      z.1 (fun v w hvw => (A.bPk z.1 z.2 v w hvw).le)
  have hbounded : BddBelow (range (fun z : A.carrier => D.aF z.1 ^ (-1 / 2 : ℝ))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact Real.rpow_nonneg (hnonneg z) _
  have hinf := csInf_le hbounded (show D.aF x ^ (-1 / 2 : ℝ) ∈
    range (fun z : A.carrier => D.aF z.1 ^ (-1 / 2 : ℝ)) from ⟨⟨x, hx⟩, rfl⟩)
  have hdiam := A.bvH.trans_le (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hinf A.an2.le))
  intro z hz
  exact ((g.bqQ A.carrier x z).trans
    (le_sSup (show adk g A.carrier x z ∈
      range (fun p : A.carrier × A.carrier => adk g A.carrier p.1 p.2) from
        ⟨(⟨x, hx⟩, ⟨z, hz⟩), rfl⟩))).trans_lt hdiam
private theorem p8H
    {M : Type v} [Qb M] [T2Space M] [ConnectedSpace M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {X : Type u} [Qb X]
    [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
    (e : PartialDiffeomorph (𝓡 3) (𝓡 3) M X ∞)
    {A : Set X} (hA : Ql A) (hopen : IsOpen A) (hne : A.Nonempty)
    (bzP : A ⊆ e.target) : Ql (univ : Set M) := by
  have hcompact : Ql (e.symm '' A) :=
    hA.image_of_continuousOn (e.contMDiffOn_invFun.continuousOn.mono bzP)
  have hopen' : IsOpen (e.symm '' A) :=
    e.toOpenPartialHomeomorph.isOpen_image_symm_of_subset_target hopen bzP
  have heq := (show IsClopen (e.symm '' A) from ⟨hcompact.isClosed, hopen'⟩).eq_univ
    (hne.image e.symm)
  rwa [heq] at hcompact
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem yOA :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 400 ∧
      ∀ {M : Type v} [TopologicalSpace M] [T3Space M]
        [ConnectedSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M]
        {ι : Type w} [Finite ι]
        (g : RiemannianMetric 3 M) (D : aO g)
        (x : M), 4 < D.aF x →
      ∀ (epsilon C : ℝ), 0 < epsilon → epsilon ≤ oB →
      ∀ (F : ℕ → uO.{u})
        (t Q : ℕ → ℝ) (hQ : ∀ k, 0 < Q k)
        (f : ∀ k, M → ((F k).slice (t k)).carrier)
        (U K : Set M),
        IsOpen U → IsCompact K → K ⊆ U → x ∈ K →
      ∀ (q : ι → M)
        (L : ι → Set (EuclideanSpace ℝ (Fin 3))),
        (∀ i, IsCompact (L i)) →
        (∀ i, L i ⊆ (extChartAt (𝓡 3) (q i)).target) →
        (∀ i, (extChartAt (𝓡 3) (q i)).symm '' L i ⊆ U) →
        K ⊆ ⋃ i, (extChartAt (𝓡 3) (q i)).symm '' L i →
        TendstoUniformlyOn
          (fun k y => (F k).scalar ⟨t k, f k y⟩ / Q k)
          D.aF atTop K →
        (∀ᶠ k in atTop, Nonempty
          (aRg (F := F k)
            (t k) (f k x) epsilon C)) →
        let h : ∀ k, RiemannianMetric 3 ((F k).slice (t k)).carrier :=
          fun k => M13.ado ((F k).metric (t k)) (Q k) (hQ k)
        let rho :=
          max (max ((2 * Real.pi + 2 * epsilon⁻¹) / 2) (C / 2)) 8 + 1
        (∀ᶠ k in atTop, ∃ e : PartialDiffeomorph (𝓡 3) (𝓡 3)
            M ((F k).slice (t k)).carrier ∞,
          e.source = U ∧
          (e : M → ((F k).slice (t k)).carrier) = f k ∧
          (h k).ball (f k x) rho ⊆ f k '' K) →
        (∀ i m, m ≤ ⌊(2 * epsilon)⁻¹⌋₊ + 1 → TendstoUniformlyOn
          (fun k => iteratedFDeriv ℝ m
            ((h k).c7
              (f k ∘ (extChartAt (𝓡 3) (q i)).symm)))
          (iteratedFDeriv ℝ m
            (g.c7 (extChartAt (𝓡 3) (q i)).symm))
          atTop (L i)) →
        (∃ N : d9 g,
          N.epsilon = 2 * epsilon ∧ N.connection = D ∧ N.center = x) ∨
        (∃ N : d9 g, ∃ W : Set M,
          N.epsilon = 2 * epsilon ∧ N.connection = D ∧
          IsOpen W ∧ IsCompact (closure W) ∧ x ∈ W ∧ x ∉ N.carrier ∧
          frontier W = N.lK ∧
          W ∩ N.carrier = N.region (-N.epsilon⁻¹) 0 ∧
          closure W ⊆ g.ball x
            (8 * max 1 C * D.aF x ^ (-1 / 2 : ℝ)) ∧
          (4 * max 1 C * D.aF x)⁻¹ ≤ N.scale ^ 2 ∧
          N.scale ^ 2 ≤ 4 * max 1 C / D.aF x) ∨
        IsCompact (univ : Set M) := by
  classical
  obtain ⟨mgr, mgs, _, iwX⟩ :=
    nF.iG.oTB.{u} (show (0 : ℝ) < 1 by norm_num)
  refine ⟨min mgr (1 / 400), lt_min mgs (by norm_num),
    min_le_right _ _, ?_⟩
  intro M _ _ _ _ _ ι _ g D x hx epsilon C hepsilon aQs
    F t Q hQ f U K hU hK hKU hxK q L hL htarget j0Y hcover hscalar ae8
  dsimp only
  intro hmaps qO
  by_cases hcompact : IsCompact (univ : Set M)
  · exact Or.inr (Or.inr hcompact)
  let h : ∀ k, RiemannianMetric 3 ((F k).slice (t k)).carrier :=
    fun k => M13.ado ((F k).metric (t k)) (Q k) (hQ k)
  let aMJ : ∀ k, aO (h k) := fun k =>
    asA ((F k).metric (t k)) ((F k).connection (t k)) (Q k) (hQ k)
  let rho := max (max ((2 * Real.pi + 2 * epsilon⁻¹) / 2) (C / 2)) 8 + 1
  let r := D.aF x
  let d := max 1 C
  let a := r / (2 * d)
  let b := 2 * d * r
  let Result : Prop :=
    (∃ N : d9 g, N.epsilon = 2 * epsilon ∧ N.connection = D ∧ N.center = x) ∨
    (∃ N : d9 g, ∃ W : Set M,
      N.epsilon = 2 * epsilon ∧ N.connection = D ∧
      IsOpen W ∧ IsCompact (closure W) ∧ x ∈ W ∧ x ∉ N.carrier ∧
      frontier W = N.lK ∧ W ∩ N.carrier = N.region (-N.epsilon⁻¹) 0 ∧
      closure W ⊆ g.ball x (8 * d * r ^ (-1 / 2 : ℝ)) ∧
      (4 * d * r)⁻¹ ≤ N.scale ^ 2 ∧ N.scale ^ 2 ≤ 4 * d / r)
  have hr : 4 < r := hx
  have hrpos : 0 < r := by linarith
  have hd : 1 ≤ d := le_max_left _ _
  have akF : 0 < d := by linarith
  have ha : 0 < a := div_pos hrpos (mul_pos (by norm_num) akF)
  have dnS : epsilon ≤ 1 / 400 := aQs.trans (min_le_right _ _)
  have j0Z : epsilon < 1 / 2 := by linarith
  have jh : 2 * epsilon < 1 / 2 := by linarith
  have mgt : epsilon < 2 * epsilon := by linarith
  have horder : ⌊(2 * epsilon)⁻¹⌋₊ + 1 ≤ ⌊epsilon⁻¹⌋₊ := by
    apply Nat.le_floor
    have hinv : 400 ≤ epsilon⁻¹ := by
      have hh := inv_anti₀ hepsilon dnS
      norm_num at hh
      exact hh
    have hf : (⌊(2 * epsilon)⁻¹⌋₊ : ℝ) ≤ (2 * epsilon)⁻¹ :=
      Nat.floor_le (inv_pos.mpr (mul_pos (by norm_num) hepsilon)).le
    have heq : (2 * epsilon)⁻¹ = epsilon⁻¹ / 2 := by rw [mul_inv_rev, div_eq_mul_inv]
    rw [heq] at hf ⊢
    push_cast
    linarith
  have eyT (k : ℕ) (z : ((F k).slice (t k)).carrier) :
      (aMJ k).aF z = (F k).scalar ⟨t k, z⟩ / Q k := by
    change (asA _ _ _ _).aF z = _
    rw [bnW]
    change _ = ((F k).connection (t k)).aF z / Q k
    ring
  have hconv : TendstoUniformlyOn
      (fun k y => (aMJ k).aF (f k y)) D.aF atTop K := by
    simpa only [eyT] using hscalar
  let delta := min (r / 4) (min ((r - 4) / 2) (r / (4 * d)))
  have hdelta : 0 < delta := by dsimp only [delta]; positivity
  have aPB : delta ≤ r / 4 := min_le_left _ _
  have bov : delta ≤ (r - 4) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have yOB : delta ≤ r / (4 * d) := (min_le_right _ _).trans (min_le_right _ _)
  have aiw : 0 < r / (4 * d) := by positivity
  have iem : a = 2 * (r / (4 * d)) := by dsimp only [a]; ring
  have hfloor : a ≤ r / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * d)).mpr
    nlinarith [mul_nonneg hrpos.le (sub_nonneg.mpr hd)]
  have j4 : 2 * r ≤ b := by
    dsimp only [b]
    nlinarith [mul_nonneg hrpos.le (sub_nonneg.mpr hd)]
  have iDk : (2 * Real.pi + 2 * epsilon⁻¹) / 2 < rho := by
    have h1 := le_max_left ((2 * Real.pi + 2 * epsilon⁻¹) / 2) (C / 2)
    have h2 := le_max_left (max ((2 * Real.pi + 2 * epsilon⁻¹) / 2) (C / 2)) 8
    dsimp only [rho]
    linarith
  have fpH : C / 2 < rho := by
    have h1 := le_max_right ((2 * Real.pi + 2 * epsilon⁻¹) / 2) (C / 2)
    have h2 := le_max_left (max ((2 * Real.pi + 2 * epsilon⁻¹) / 2) (C / 2)) 8
    dsimp only [rho]
    linarith
  have yOC : 8 < rho := by
    dsimp only [rho]
    linarith [le_max_right (max ((2 * Real.pi + 2 * epsilon⁻¹) / 2) (C / 2)) 8]
  have htail : ∀ᶠ k in atTop, ∃ e : PartialDiffeomorph (𝓡 3) (𝓡 3)
      M ((F k).slice (t k)).carrier ∞,
      e.source = U ∧ (e : M → ((F k).slice (t k)).carrier) = f k ∧
      ∃ N : d9 (h k), N.epsilon = epsilon ∧ N.carrier ⊆ e '' K ∧
        (a ≤ (aMJ k).aF N.center ∧ (aMJ k).aF N.center ≤ b) ∧
        ∀ V : d9 g, V.epsilon = 2 * epsilon → V.connection = D →
          V.center = e.symm N.center → V.cO = e.symm ∘ N.cO →
          (∀ z ∈ e '' K, ∀ w : TangentSpace (𝓡 3) z,
            g.cV (e.symm z) (mfderiv (𝓡 3) (𝓡 3) e.symm z w) ≤
              2 * (h k).cV z w) → Result := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv delta hdelta,
      ae8, hmaps] with k zL hcan hmap
    obtain ⟨e, hsource, he, hball⟩ := hmap
    have yJ (y : M) (hy : y ∈ K) :
        |(aMJ k).aF (f k y) - D.aF y| < delta := by
      simpa only [Real.dist_eq, abs_sub_comm] using zL y hy
    have gLF := abs_lt.mp (yJ x hxK)
    change -delta < (aMJ k).aF (f k x) - r ∧
      (aMJ k).aF (f k x) - r < delta at gLF
    have tW : 4 < (aMJ k).aF (f k x) := by linarith
    have yOD : r / 2 ≤ (aMJ k).aF (f k x) := by linarith
    have yOE : (aMJ k).aF (f k x) ≤ 2 * r := by linarith
    have gLG : 4 < ((F k).connection (t k)).aF (f k x) / Q k := by
      simpa only [eyT, uO.scalar] using tW
    have ax7 : x ∈ e.source := hsource.symm ▸ hKU hxK
    have iDl : e '' K ⊆ e.target := by
      rintro _ ⟨y, hy, rfl⟩
      exact e.map_source (hsource.symm ▸ hKU hy)
    refine ⟨e, hsource, he, ?_⟩
    rcases hcan with ⟨hcan⟩
    cases hcan with
    | b9 A hcenter =>
      let N : d9 (h k) := (nF.bPt A j0Z).rescale (Q k) (hQ k)
      have bFc : N.epsilon = epsilon := rfl
      have baI : N.center = f k x := hcenter
      have jg : N.scale < 1 / 2 := by
        rw [N.aye, N.connection.aMm (aMJ k), baI]
        exact p8F tW
      have hcap : N.carrier ⊆ e '' K := by
        intro z hz
        rw [he]
        apply hball
        change (h k).edist (f k x) z < ENNReal.ofReal rho
        rw [← baI]
        refine (N.eSf hz).trans_lt ?_
        rw [bFc]
        have hcoeff : 0 < 2 * Real.pi + 2 * epsilon⁻¹ := by positivity
        exact (ENNReal.ofReal_lt_ofReal_iff ((half_pos hcoeff).trans iDk)).mpr
          ((mul_lt_mul_of_pos_left jg hcoeff).trans (by linarith))
      refine ⟨N, bFc, hcap, ?_, ?_⟩
      · rw [baI]
        exact ⟨hfloor.trans yOD, yOE.trans j4⟩
      · intro V eyS aNL eW3 _hVcoord _hnorm
        apply Or.inl
        refine ⟨V, eyS, aNL, ?_⟩
        rw [eW3, baI, ← he]
        exact e.left_inv ax7
    | cap A oQ hconstant aeS aj8 =>
      have hxA : f k x ∈ A.carrier :=
        (A.al8 ▸
          interior_subset (A.ar6 ▸ aj8)).1
      obtain ⟨hC, hratio, cHh⟩ := yOy A hconstant hxA
      have hCpos : 0 < C := by linarith
      have hdC : d = C := max_eq_right hC.le
      have bFC : A.carrier ⊆ e '' K := by
        intro z hz
        rw [he]
        apply hball
        apply p8G ((F k).metric (t k)) (hQ k) hCpos gLG fpH
        have hh := (((F k).metric (t k)).bqQ A.carrier (f k x) z).trans_lt
          (cHh z hz)
        simpa only [aeS] using hh
      let N : d9 (h k) := A.j9.rescale (Q k) (hQ k)
      have bFc : N.epsilon = epsilon := A.afa.trans oQ
      have hcap : N.carrier ⊆ e '' K := fun z hz => bFC (A.aoh hz)
      have hzA : N.center ∈ A.carrier := A.aoh
        (A.j9.abQ A.j9.aay)
      have afoY : (aMJ k).aF (f k x) ≤
          C * (aMJ k).aF N.center := by
        simp only [eyT, uO.scalar]
        have hh := hratio (f k x) hxA N.center hzA
        rw [aeS] at hh
        simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hh (hQ k).le
      have afoZ : (aMJ k).aF N.center ≤
          C * (aMJ k).aF (f k x) := by
        simp only [eyT, uO.scalar]
        have hh := hratio N.center hzA (f k x) hxA
        rw [aeS] at hh
        simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hh (hQ k).le
      have hbounds : a ≤ (aMJ k).aF N.center ∧
          (aMJ k).aF N.center ≤ b := by
        constructor
        · dsimp only [a]
          rw [hdC]
          apply (div_le_iff₀ (by positivity : 0 < 2 * C)).mpr
          nlinarith
        · dsimp only [b]
          rw [hdC]
          nlinarith
      refine ⟨N, bFc, hcap, hbounds, ?_⟩
      intro V eyS aNL eW3 hz7 hnorm
      have p8I := A.ahx (f k x) hxA
      have yOF (z : ((F k).slice (t k)).carrier) (hz : z ∈ A.carrier)
          (w : TangentSpace (𝓡 3) z) :
          g.cV (e.symm z) (mfderiv (𝓡 3) (𝓡 3) e.symm z w) ≤
            (2 * Real.sqrt (Q k)) * ((F k).metric (t k)).cV z w := by
        have hh := hnorm z (bFC hz) w
        rw [M13.dkM] at hh
        simpa only [mul_assoc] using hh
      obtain ⟨W, amu, biE, hxW, h7v, cW, adq, dVJ⟩ :=
        yOt g ((F k).metric (t k)) A e
          (bFC.trans iDl) V
          (by rw [oQ, eyS]; linarith) hz7 ax7
          (by simpa only [he] using aj8)
          (mul_pos (by norm_num) (Real.sqrt_pos.mpr (hQ k)))
          (mul_pos hCpos (Real.rpow_pos_of_pos p8I _)) yOF
          (by intro z hz; simpa only [he] using cHh z hz)
      have hpow : Real.sqrt (Q k) * A.connection.aF (f k x) ^ (-1 / 2 : ℝ) =
          ((aMJ k).aF (f k x)) ^ (-1 / 2 : ℝ) := by
        rw [eyT]
        change _ = (((F k).connection (t k)).aF (f k x) / Q k) ^ (-1 / 2 : ℝ)
        rw [← aeS, show A.connection.aF (f k x) / Q k =
          (Q k)⁻¹ * A.connection.aF (f k x) by ring,
          Real.mul_rpow (inv_nonneg.mpr (hQ k).le) p8I.le,
          Real.inv_rpow (hQ k).le, neg_div, Real.rpow_neg (hQ k).le,
          inv_inv, Real.sqrt_eq_rpow]
      have yOG : ((aMJ k).aF (f k x)) ^ (-1 / 2 : ℝ) ≤
          2 * r ^ (-1 / 2 : ℝ) := by
        calc
          _ ≤ (r / 4) ^ (-1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
          _ = _ := by
            rw [Real.div_rpow hrpos.le (by norm_num : (0 : ℝ) ≤ 4)]
            norm_num [neg_div, Real.rpow_neg, ← Real.sqrt_eq_rpow]
            ring
      have uoE : 0 < r ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos hrpos _
      have aao : (2 * Real.sqrt (Q k)) *
          (C * A.connection.aF (f k x) ^ (-1 / 2 : ℝ)) ≤
            8 * d * r ^ (-1 / 2 : ℝ) := by
        calc
          _ = 2 * C * ((aMJ k).aF (f k x)) ^ (-1 / 2 : ℝ) := by
            rw [← hpow]
            ring
          _ ≤ 4 * C * r ^ (-1 / 2 : ℝ) := by
            calc
              _ ≤ (2 * C) * (2 * r ^ (-1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left yOG (by positivity)
              _ = _ := by ring
          _ ≤ 8 * d * r ^ (-1 / 2 : ℝ) := by rw [hdC]; nlinarith
      obtain ⟨y, hy, heq⟩ := hcap (N.abQ N.aay)
      have hinv : e.symm N.center = y := (congrArg e.symm heq).symm.trans
        (e.left_inv (hsource.symm ▸ hKU hy))
      have j00 := abs_lt.mp (yJ y hy)
      have hfy : f k y = N.center := he ▸ heq
      rw [hfy, ← hinv, ← eW3] at j00
      have p8J : r / (4 * d) ≤ D.aF V.center := by
        rw [iem] at hbounds
        linarith [hbounds.1]
      have yOH : D.aF V.center ≤ 4 * d * r := by
        have gLH : b = 2 * d * r := rfl
        have hdr : r ≤ d * r := by nlinarith [mul_nonneg hrpos.le (sub_nonneg.mpr hd)]
        linarith [hbounds.2]
      have p8K := aiw.trans_le p8J
      have dM9 : V.scale ^ 2 = (D.aF V.center)⁻¹ := by
        rw [V.aye, aNL, ← Real.rpow_mul_natCast p8K.le (-1 / 2) 2]
        norm_num [Real.rpow_neg_one]
      apply Or.inr
      refine ⟨V, W, eyS, aNL, amu, biE, hxW, h7v, cW, adq, ?_, ?_, ?_⟩
      · intro z hz
        exact (dVJ hz).trans_le (ENNReal.ofReal_le_ofReal aao)
      · rw [dM9]
        exact inv_anti₀ p8K yOH
      · rw [dM9]
        have hh := inv_anti₀ aiw p8J
        simpa only [inv_div] using hh
    | component A hxA =>
      exfalso
      apply hcompact
      have bFC : A.carrier ⊆ e '' K := by
        intro z hz
        rw [he]
        exact hball (p8G ((F k).metric (t k)) (hQ k)
          A.an2 gLG fpH (yOz A hxA z hz))
      let : LocallyConnectedSpace ((F k).slice (t k)).carrier :=
        ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
      have hopen : IsOpen A.carrier := by rw [A.arX]; exact isOpen_connectedComponent
      exact p8H e A.compact hopen ⟨f k x, hxA⟩ (bFC.trans iDl)
    | round A hxA =>
      exfalso
      apply hcompact
      have aHs := iwX _ ((F k).metric (t k)) ((F k).connection (t k))
        epsilon A (aQs.trans (min_le_left _ _)) (f k x) hxA
      have aeV := yOI ((F k).metric (t k))
        ((F k).connection (t k)) A j0Z.le (hQ k) hxA gLG aHs
      have bFC : A.carrier ⊆ e '' K := by
        intro z hz
        rw [he]
        exact hball ((aeV hz).trans_le (ENNReal.ofReal_le_ofReal yOC.le))
      have hopen : IsOpen A.carrier := A.bPm ▸ A.az5.isOpen_range
      exact p8H e A.compact hopen ⟨f k x, hxA⟩ (bFC.trans iDl)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp htail
  have hshift (k : ℕ) := hN0 (k + N0) (Nat.le_add_left N0 k)
  choose e hsource he N oQ hcap hbounds akj using hshift
  have c68 : TendstoUniformlyOn
      (fun k y => (aMJ (k + N0)).aF (e k y)) D.aF atTop K := by
    simpa only [he] using hconv.seq_tendstoUniformlyOn (fun k => k + N0) (tendsto_add_atTop_nat N0)
  have dnw : ∀ i m, m ≤ ⌊(2 * epsilon)⁻¹⌋₊ + 1 → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m
        ((h (k + N0)).c7 (e k ∘ (extChartAt (𝓡 3) (q i)).symm)))
      (iteratedFDeriv ℝ m (g.c7 (extChartAt (𝓡 3) (q i)).symm)) atTop (L i) := by
    intro i m hm
    simpa only [he] using (qO i m hm).seq_tendstoUniformlyOn
      (fun k => k + N0) (tendsto_add_atTop_nat N0)
  have aE3 := mga
    g D (fun k => h (k + N0)) (fun k => aMJ (k + N0)) hepsilon mgt jh horder
    U hU e hsource N oQ K hK hKU hcap a b ha hbounds c68
    q L hL htarget j0Y hcover dnw
  have hnorm := mf9 g (fun k => h (k + N0)) e K
    (fun k => (hsource k).symm ▸ hKU) q L hL htarget hcover (fun i => dnw i 0 (Nat.zero_le _))
  obtain ⟨k, ⟨V, eyS, eW3, aNL, hz7⟩, hk⟩ := (aE3.and hnorm).exists
  rcases akj k V eyS aNL eW3 hz7 hk with hn | hc
  · exact Or.inl hn
  · exact Or.inr (Or.inl hc)
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u v w
namespace PoincareMT.M30
private theorem yR6
    {X : Type u} [Qb X]
    [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
    (g : RiemannianMetric 3 X) (Q : ℝ) (hQ : 0 < Q) :
    ac3 g Q hQ = M13.ado g Q hQ := rfl
private theorem yR7
    {X : Type u} [Qb X]
    [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
    (g : RiemannianMetric 3 X) (D : aO g) (Q : ℝ) (hQ : 0 < Q)
    (D' : aO (M13.ado g Q hQ)) (z : X) :
    D'.aF z = D.aF z / Q := by
  rw [D'.aMm (asA g D Q hQ),
    bnW]
  ring
private theorem p95 {R : ℝ} (hR : 4 < R) :
    R ^ (-1 / 2 : ℝ) < 1 / 2 := by
  calc
    _ < (4 : ℝ) ^ (-1 / 2 : ℝ) :=
      Real.rpow_lt_rpow_of_neg (by norm_num) hR (by norm_num)
    _ = _ := by norm_num [neg_div, Real.rpow_neg, ← Real.sqrt_eq_rpow]
private theorem p96
    {X : Type u} [Qb X]
    [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
    (g : RiemannianMetric 3 X) {Q C R rho : ℝ} (hQ : 0 < Q) (hC : 0 < C)
    (hR : 4 < R / Q) (jD : C / 2 < rho) {x z : X}
    (hdist : g.edist x z < ENNReal.ofReal (C * R ^ (-1 / 2 : ℝ))) :
    z ∈ RiemannianMetric.ball (M13.ado g Q hQ) x rho := by
  have aja : 0 < R := ((div_pos_iff.mp (show 0 < R / Q by linarith)).resolve_right
    (fun h => (not_lt_of_ge hQ.le) h.2)).1
  have hpow : Real.sqrt Q * R ^ (-1 / 2 : ℝ) = (R / Q) ^ (-1 / 2 : ℝ) := by
    rw [show R / Q = Q⁻¹ * R by ring, Real.mul_rpow (inv_nonneg.mpr hQ.le) aja.le,
      Real.inv_rpow hQ.le, neg_div, Real.rpow_neg hQ.le, inv_inv, Real.sqrt_eq_rpow]
  have hpos : 0 < rho := (half_pos hC).trans jD
  change RiemannianMetric.edist (M13.ado g Q hQ) x z < ENNReal.ofReal rho
  rw [← yR6, beT]
  calc
    _ < ENNReal.ofReal (Real.sqrt Q) * ENNReal.ofReal (C * R ^ (-1 / 2 : ℝ)) :=
      ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hQ)).ne'
        ENNReal.ofReal_ne_top hdist
    _ = ENNReal.ofReal (C * (R / Q) ^ (-1 / 2 : ℝ)) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg Q)]
      congr 1
      rw [← hpow]
      ring
    _ < ENNReal.ofReal rho := (ENNReal.ofReal_lt_ofReal_iff hpos).mpr
      ((mul_lt_mul_of_pos_left (p95 hR) hC).trans
        (by linarith))
private theorem yR8
    {X : Type u} [Qb X]
    [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
    [Qh X] [Qj X] [T2Space X] [T3Space X]
    {g : RiemannianMetric 3 X} (A : nJ g) {C : ℝ}
    (hC : A.aan ≤ C) {x : X} (hx : x ∈ A.carrier) :
    1 < C ∧ (∀ z ∈ A.carrier,
      A.connection.aF x ≤ C * A.connection.aF z) ∧
      ∀ z ∈ A.carrier, g.edist x z <
        ENNReal.ofReal (C * A.connection.aF x ^ (-1 / 2 : ℝ)) := by
  obtain ⟨beta, aam, hratio⟩ := A.aKj
  have hxpos := A.ahx x hx
  have fXR : 1 ≤ beta := by nlinarith [hratio x hx x hx]
  have mgq : 1 < C := fXR.trans_lt (aam.trans_le hC)
  have hbounded : BddAbove (range (fun z : A.carrier => A.connection.aF z.1)) := by
    refine ⟨beta * A.connection.aF x, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hratio x hx z.1 z.2
  have hsup : A.connection.aF x ≤
      aem g A.connection A.carrier := le_csSup hbounded ⟨⟨x, hx⟩, rfl⟩
  have hpow := Real.rpow_le_rpow_of_nonpos hxpos hsup (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  have hdiam : aog g A.carrier <
      ENNReal.ofReal (C * A.connection.aF x ^ (-1 / 2 : ℝ)) :=
    A.aPT.trans_le (ENNReal.ofReal_le_ofReal
      (mul_le_mul hC hpow
        (Real.rpow_nonneg (hxpos.le.trans hsup) _) (by linarith)))
  refine ⟨mgq, ?_, ?_⟩
  · intro z hz
    exact (hratio z hz x hx).trans (mul_le_mul_of_nonneg_right
      (aam.le.trans hC) (A.ahx z hz).le)
  · intro z hz
    exact ((g.bqQ A.carrier x z).trans
      (le_sSup (show adk g A.carrier x z ∈
        range (fun p : A.carrier × A.carrier => adk g A.carrier p.1 p.2) from
          ⟨(⟨x, hx⟩, ⟨z, hz⟩), rfl⟩))).trans_lt hdiam
private theorem yR9
    {X : Type u} [Qb X]
    [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
    {g : RiemannianMetric 3 X} {D : aO g} {C : ℝ}
    (A : aBD g D C) {x : X} (hx : x ∈ A.carrier) :
    ∀ z ∈ A.carrier, g.edist x z <
      ENNReal.ofReal (C * D.aF x ^ (-1 / 2 : ℝ)) := by
  have hnonneg (z : A.carrier) : 0 ≤ D.aF z.1 := by
    simpa only [mul_zero] using D.ltq
      z.1 (fun v w hvw => (A.bPk z.1 z.2 v w hvw).le)
  have hbounded : BddBelow (range (fun z : A.carrier => D.aF z.1 ^ (-1 / 2 : ℝ))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact Real.rpow_nonneg (hnonneg z) _
  have hinf := csInf_le hbounded (show D.aF x ^ (-1 / 2 : ℝ) ∈
    range (fun z : A.carrier => D.aF z.1 ^ (-1 / 2 : ℝ)) from ⟨⟨x, hx⟩, rfl⟩)
  have hdiam := A.bvH.trans_le (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hinf A.an2.le))
  intro z hz
  exact ((g.bqQ A.carrier x z).trans
    (le_sSup (show adk g A.carrier x z ∈
      range (fun p : A.carrier × A.carrier => adk g A.carrier p.1 p.2) from
        ⟨(⟨x, hx⟩, ⟨z, hz⟩), rfl⟩))).trans_lt hdiam
private theorem ySa
    {M : Type v} [Qb M] [T2Space M] [ConnectedSpace M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {X : Type u} [Qb X]
    [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
    (e : PartialDiffeomorph (𝓡 3) (𝓡 3) M X ∞)
    {A : Set X} (hA : Ql A) (hopen : IsOpen A) (hne : A.Nonempty)
    (bzP : A ⊆ e.target) : Ql (univ : Set M) := by
  have hcompact : Ql (e.symm '' A) :=
    hA.image_of_continuousOn (e.contMDiffOn_invFun.continuousOn.mono bzP)
  have hopen' : IsOpen (e.symm '' A) :=
    e.toOpenPartialHomeomorph.isOpen_image_symm_of_subset_target hopen bzP
  have heq := (show IsClopen (e.symm '' A) from ⟨hcompact.isClosed, hopen'⟩).eq_univ
    (hne.image e.symm)
  rwa [heq] at hcompact
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem ySb :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 400 ∧
      ∀ {M : Type v} [TopologicalSpace M] [T3Space M]
        [ConnectedSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M]
        {ι : Type w} [Finite ι]
        (g : RiemannianMetric 3 M) (D : aO g)
        (p x : M),
        D.aF p = 1 → 4 < D.aF x →
      ∀ (epsilon C : ℝ), 0 < epsilon → epsilon ≤ oB →
      ∀ (F : ℕ → uO.{u})
        (t Q : ℕ → ℝ) (hQ : ∀ k, 0 < Q k)
        (f : ∀ k, M → ((F k).slice (t k)).carrier)
        (U K : Set M),
        IsOpen U → IsPreconnected U → IsCompact K → K ⊆ U →
        p ∈ K → x ∈ K →
      ∀ (q : ι → M)
        (L : ι → Set (EuclideanSpace ℝ (Fin 3))),
        (∀ i, IsCompact (L i)) →
        (∀ i, L i ⊆ (extChartAt (𝓡 3) (q i)).target) →
        (∀ i, (extChartAt (𝓡 3) (q i)).symm '' L i ⊆ U) →
        K ⊆ ⋃ i, (extChartAt (𝓡 3) (q i)).symm '' L i →
        TendstoUniformlyOn
          (fun k y => (F k).scalar ⟨t k, f k y⟩ / Q k)
          D.aF atTop K →
        (∀ᶠ k in atTop, Nonempty
          (aRg (F := F k)
            (t k) (f k x) epsilon C)) →
        let h : ∀ k, RiemannianMetric 3 ((F k).slice (t k)).carrier :=
          fun k => M13.ado ((F k).metric (t k)) (Q k) (hQ k)
        let rho := max ((2 * Real.pi + 2 * epsilon⁻¹) / 2) (C / 2) + 1
        (∀ᶠ k in atTop, ∃ e : PartialDiffeomorph (𝓡 3) (𝓡 3)
            M ((F k).slice (t k)).carrier ∞,
          e.source = U ∧
          (e : M → ((F k).slice (t k)).carrier) = f k ∧
          (h k).ball (f k x) rho ⊆ f k '' K) →
        (∀ i m, m ≤ ⌊(2 * epsilon)⁻¹⌋₊ + 1 → TendstoUniformlyOn
          (fun k => iteratedFDeriv ℝ m
            ((h k).c7
              (f k ∘ (extChartAt (𝓡 3) (q i)).symm)))
          (iteratedFDeriv ℝ m
            (g.c7 (extChartAt (𝓡 3) (q i)).symm))
          atTop (L i)) →
        (∃ V : d9 g,
          V.epsilon = 2 * epsilon ∧ V.connection = D ∧
            D.aF x ≤
              max 1 (2 * C) * D.aF V.center) ∨
          IsCompact (univ : Set M) := by
  classical
  obtain ⟨mgr, mgs, _, iwX⟩ :=
    nF.iG.oTC.{u}
  refine ⟨min mgr (1 / 400), lt_min mgs (by norm_num),
    min_le_right _ _, ?_⟩
  intro M _ _ _ _ _ ι _ g D p x hp hx epsilon C hepsilon aQs
    F t Q hQ f U K hU hpre hK hKU hpK hxK q L hL htarget j0Y hcover
    hscalar ae8
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  dsimp only
  intro hmaps qO
  by_cases hcompact : IsCompact (univ : Set M)
  · exact Or.inr hcompact
  left
  let h : ∀ k, RiemannianMetric 3 ((F k).slice (t k)).carrier :=
    fun k => M13.ado ((F k).metric (t k)) (Q k) (hQ k)
  let aMJ : ∀ k, aO (h k) := fun k =>
    asA ((F k).metric (t k)) ((F k).connection (t k)) (Q k) (hQ k)
  let rho := max ((2 * Real.pi + 2 * epsilon⁻¹) / 2) (C / 2) + 1
  let r := D.aF x
  let d := max C 1
  let a := r / (2 * d)
  have hr : 4 < r := hx
  have hrpos : 0 < r := by linarith
  have hd : 1 ≤ d := le_max_right _ _
  have akF : 0 < d := by linarith
  have ha : 0 < a := div_pos hrpos (mul_pos (by norm_num) akF)
  have dnS : epsilon ≤ 1 / 400 := aQs.trans (min_le_right _ _)
  have j0Z : epsilon < 1 / 2 := by linarith
  have jh : 2 * epsilon < 1 / 2 := by linarith
  have mgt : epsilon < 2 * epsilon := by linarith
  have horder : ⌊(2 * epsilon)⁻¹⌋₊ + 1 ≤ ⌊epsilon⁻¹⌋₊ := by
    apply Nat.le_floor
    have hinv : 400 ≤ epsilon⁻¹ := by
      have hh := inv_anti₀ hepsilon dnS
      norm_num at hh
      exact hh
    have hf : (⌊(2 * epsilon)⁻¹⌋₊ : ℝ) ≤ (2 * epsilon)⁻¹ :=
      Nat.floor_le (inv_pos.mpr (mul_pos (by norm_num) hepsilon)).le
    have heq : (2 * epsilon)⁻¹ = epsilon⁻¹ / 2 := by rw [mul_inv_rev, div_eq_mul_inv]
    rw [heq] at hf ⊢
    push_cast
    linarith
  have eyT (k : ℕ) (z : ((F k).slice (t k)).carrier) :
      (aMJ k).aF z = (F k).scalar ⟨t k, z⟩ / Q k :=
    yR7 ((F k).metric (t k)) ((F k).connection (t k))
      (Q k) (hQ k) (aMJ k) z
  have hconv : TendstoUniformlyOn
      (fun k y => (aMJ k).aF (f k y)) D.aF atTop K := by
    simpa only [eyT] using hscalar
  obtain ⟨B, hB⟩ := hK.bddAbove_image D.ayr.continuousOn
  let b := max 1 (B + 1)
  let delta := min (r / 4) (min ((r - 4) / 2) (min (1 / 2) (r / (4 * d))))
  have hdelta : 0 < delta := by
    dsimp only [delta]
    exact lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by norm_num) (by positivity)))
  have aPB : delta ≤ r / 4 := min_le_left _ _
  have bov : delta ≤ (r - 4) / 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have yOB : delta ≤ 1 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have p97 : delta ≤ r / (4 * d) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hfloor : a ≤ 3 * r / 4 := by
    apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) akF)).mpr
    nlinarith [mul_nonneg hrpos.le (sub_nonneg.mpr hd)]
  have iDk : (2 * Real.pi + 2 * epsilon⁻¹) / 2 < rho := by
    dsimp only [rho]
    linarith [le_max_left ((2 * Real.pi + 2 * epsilon⁻¹) / 2) (C / 2)]
  have fpH : C / 2 < rho := by
    dsimp only [rho]
    linarith [le_max_right ((2 * Real.pi + 2 * epsilon⁻¹) / 2) (C / 2)]
  have htail : ∀ᶠ k in atTop, ∃ e : PartialDiffeomorph (𝓡 3) (𝓡 3)
      M ((F k).slice (t k)).carrier ∞,
      e.source = U ∧ (e : M → ((F k).slice (t k)).carrier) = f k ∧
      ∃ N : d9 (h k), N.epsilon = epsilon ∧ N.carrier ⊆ e '' K ∧
        (a ≤ (aMJ k).aF N.center ∧ (aMJ k).aF N.center ≤ b) ∧
        r ≤ max 1 (2 * C) * D.aF (e.symm N.center) := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv delta hdelta,
      ae8, hmaps] with k zL hcan hmap
    obtain ⟨e, hsource, he, hball⟩ := hmap
    have yJ (y : M) (hy : y ∈ K) :
        |(aMJ k).aF (f k y) - D.aF y| < delta := by
      simpa only [Real.dist_eq, abs_sub_comm] using zL y hy
    have gLF := (abs_lt.mp (yJ x hxK)).1
    have eW8 := (abs_lt.mp (yJ p hpK)).2
    have tW : 4 < (aMJ k).aF (f k x) := by
      change -delta < (aMJ k).aF (f k x) - r at gLF
      linarith
    have ySc : 3 * r / 4 ≤ (aMJ k).aF (f k x) := by
      change -delta < (aMJ k).aF (f k x) - r at gLF
      linarith
    have hbase : (aMJ k).aF (f k p) < 3 / 2 := by
      rw [hp] at eW8
      linarith
    have gLG : 4 < ((F k).connection (t k)).aF (f k x) / Q k := by
      simpa only [eyT, uO.scalar] using tW
    have ax7 : x ∈ e.source := hsource.symm ▸ hKU hxK
    have p98 (N : d9 (h k)) (hcap : N.carrier ⊆ e '' K) :
        e.symm N.center ∈ K ∧ f k (e.symm N.center) = N.center := by
      obtain ⟨y, hy, heq⟩ := hcap (N.abQ N.aay)
      have hinv : e.symm N.center = y := (congrArg e.symm heq).symm.trans
        (e.left_inv (hsource.symm ▸ hKU hy))
      refine ⟨hinv.symm ▸ hy, ?_⟩
      rw [hinv, ← he]
      exact heq
    have hcases : ∃ N : d9 (h k), N.epsilon = epsilon ∧ N.carrier ⊆ e '' K ∧
        a ≤ (aMJ k).aF N.center ∧
        r ≤ max 1 (2 * C) * D.aF (e.symm N.center) := by
      rcases hcan with ⟨hcan⟩
      cases hcan with
      | b9 A hcenter =>
        let N : d9 (h k) := (nF.bPt A j0Z).rescale (Q k) (hQ k)
        have bFc : N.epsilon = epsilon := rfl
        have baI : N.center = f k x := hcenter
        have jg : N.scale < 1 / 2 := by
          rw [N.aye, N.connection.aMm (aMJ k), baI]
          exact p95 tW
        have hcap : N.carrier ⊆ e '' K := by
          intro z hz
          rw [he]
          apply hball
          change (h k).edist (f k x) z < ENNReal.ofReal rho
          rw [← baI]
          refine (N.eSf hz).trans_lt ?_
          rw [bFc]
          have hcoeff : 0 < 2 * Real.pi + 2 * epsilon⁻¹ := by positivity
          have hnum : (2 * Real.pi + 2 * epsilon⁻¹) * N.scale < rho :=
            (mul_lt_mul_of_pos_left jg hcoeff).trans (by linarith)
          exact (ENNReal.ofReal_lt_ofReal_iff
            ((half_pos hcoeff).trans iDk)).mpr hnum
        refine ⟨N, bFc, hcap, ?_, ?_⟩
        · rw [baI]
          exact hfloor.trans ySc
        · have hinv : e.symm N.center = x := by
            rw [baI, ← he]
            exact e.left_inv ax7
          rw [hinv]
          simpa only [one_mul, r] using
            mul_le_mul_of_nonneg_right (le_max_left 1 (2 * C)) hrpos.le
      | cap A oQ hconstant aeS aj8 =>
        have hxA : f k x ∈ A.carrier := by
          rw [A.ar6] at aj8
          have hh := interior_subset aj8
          rw [A.al8] at hh
          exact hh.1
        obtain ⟨hC, hratio, hdist⟩ := yR8 A hconstant hxA
        rw [aeS] at hratio hdist
        have hdC : d = C := max_eq_left hC.le
        have bFC : A.carrier ⊆ e '' K := by
          intro z hz
          rw [he]
          exact hball (p96 ((F k).metric (t k)) (hQ k)
            (by linarith) gLG fpH (hdist z hz))
        let N : d9 (h k) := A.j9.rescale (Q k) (hQ k)
        have bFc : N.epsilon = epsilon := A.afa.trans oQ
        have hcap : N.carrier ⊆ e '' K := fun z hz => bFC (A.aoh hz)
        have hzA : N.center ∈ A.carrier := A.aoh
          (A.j9.abQ A.j9.aay)
        have fnI : (aMJ k).aF (f k x) ≤
            C * (aMJ k).aF N.center := by
          simp only [eyT, uO.scalar]
          simpa only [mul_div_assoc] using
            div_le_div_of_nonneg_right (hratio N.center hzA) (hQ k).le
        have hcenter := p98 N hcap
        have j00 := (abs_lt.mp (yJ (e.symm N.center) hcenter.1)).2
        rw [hcenter.2] at j00
        have aed : C * delta ≤ r / 4 := by
          rw [hdC] at p97
          have hh := mul_le_mul_of_nonneg_left p97 (show 0 ≤ C by linarith)
          have heq : C * (r / (4 * C)) = r / 4 := by
            field_simp [ne_of_gt (show 0 < C by linarith)]
          rwa [heq] at hh
        have b1Y : r ≤ 2 * C * D.aF (e.symm N.center) := by
          have hh := mul_lt_mul_of_pos_left j00 (show 0 < C by linarith)
          nlinarith
        have hypos : 0 ≤ D.aF (e.symm N.center) :=
          ((mul_pos_iff_of_pos_left (by linarith : 0 < 2 * C)).mp (hrpos.trans_le b1Y)).le
        refine ⟨N, bFc, hcap, ?_, b1Y.trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 (2 * C)) hypos)⟩
        change r / (2 * d) ≤ (aMJ k).aF N.center
        rw [hdC]
        apply (div_le_iff₀ (by linarith : 0 < 2 * C)).mpr
        nlinarith
      | component A hxA =>
        exfalso
        apply hcompact
        have bFC : A.carrier ⊆ e '' K := by
          intro z hz
          rw [he]
          exact hball (p96 ((F k).metric (t k)) (hQ k)
            A.an2 gLG fpH (yR9 A hxA z hz))
        let : LocallyConnectedSpace ((F k).slice (t k)).carrier :=
          ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
        have hopen : IsOpen A.carrier := by rw [A.arX]; exact isOpen_connectedComponent
        apply ySa (M := M) (X := ((F k).slice (t k)).carrier)
          e A.compact hopen ⟨f k x, hxA⟩
        intro z hz
        obtain ⟨y, hy, rfl⟩ := bFC hz
        exact e.map_source (hsource.symm ▸ hKU hy)
      | round A hxA =>
        exfalso
        have cyK : IsPreconnected (e '' U) := hpre.image e
          (by simpa only [hsource] using e.contMDiffOn_toFun.continuousOn)
        have aIa : f k x ∈ e '' U := by rw [he]; exact mem_image_of_mem _ (hKU hxK)
        have aSN : f k p ∈ e '' U := by rw [he]; exact mem_image_of_mem _ (hKU hpK)
        have hsub : e '' U ⊆ A.carrier := by
          rw [A.arX] at hxA ⊢
          rw [connectedComponent_eq hxA]
          exact cyK.subset_connectedComponent aIa
        have hratio := iwX _ ((F k).metric (t k)) ((F k).connection (t k))
          epsilon A (aQs.trans (min_le_left _ _)) (f k x) hxA (f k p) (hsub aSN)
        have fnI : (aMJ k).aF (f k x) ≤ 2 * (aMJ k).aF (f k p) := by
          simp only [eyT, uO.scalar]
          simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hratio (hQ k).le
        linarith
    obtain ⟨N, oQ, hcap, jG, b1Y⟩ := hcases
    have hcenter := p98 N hcap
    have ySd := (abs_lt.mp (yJ (e.symm N.center) hcenter.1)).2
    rw [hcenter.2] at ySd
    have afpc := hB (mem_image_of_mem D.aF hcenter.1)
    have j4 : (aMJ k).aF N.center ≤ b := by
      have hb : B + 1 ≤ b := le_max_right _ _
      linarith
    exact ⟨e, hsource, he, N, oQ, hcap, ⟨jG, j4⟩, b1Y⟩
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp htail
  have hshift (k : ℕ) := hN0 (k + N0) (Nat.le_add_left N0 k)
  choose e hsource he N oQ hcap hbounds b1Y using hshift
  have c68 : TendstoUniformlyOn
      (fun k y => (aMJ (k + N0)).aF (e k y)) D.aF atTop K := by
    simpa only [he] using hconv.seq_tendstoUniformlyOn (fun k => k + N0) (tendsto_add_atTop_nat N0)
  have dnw : ∀ i m, m ≤ ⌊(2 * epsilon)⁻¹⌋₊ + 1 → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m
        ((h (k + N0)).c7 (e k ∘ (extChartAt (𝓡 3) (q i)).symm)))
      (iteratedFDeriv ℝ m (g.c7 (extChartAt (𝓡 3) (q i)).symm)) atTop (L i) := by
    intro i m hm
    simpa only [he] using (qO i m hm).seq_tendstoUniformlyOn
      (fun k => k + N0) (tendsto_add_atTop_nat N0)
  have aE3 := mga
    g D (fun k => h (k + N0)) (fun k => aMJ (k + N0)) hepsilon mgt jh horder
    U hU e hsource N oQ K hK hKU hcap a b ha hbounds c68
    q L hL htarget j0Y hcover dnw
  obtain ⟨k, V, eyS, eW3, ySe, _⟩ := aE3.exists
  refine ⟨V, eyS, ySe, ?_⟩
  rw [eW3]
  exact b1Y k
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
  [Qh M] [Qj M] [T3Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem loR
    (K : axp g) (D : aO g)
    (hD : ∀ N ∈ K.vP, N.connection = D)
    (hfinite : g.e6 univ ≠ ⊤) {U P : Set M}
    (height : U → ℝ) (hh : Qn height) (j4 : ∀ x, height x < 1)
    (hPK : P ⊆ K.X) (hclosure : closure P ⊆ U)
    (kH : ∀ x : U, (1 / 2 : ℝ) < height x → x.val ∈ P) :
    ∀ B : ℝ, ∃ a : ℝ, 1 / 2 < a ∧ a < 1 ∧
      ∀ x : U, a < height x → B < D.aF x.val := by
  intro B
  obtain ⟨C, hC, w7⟩ := oTj K D hD hfinite
    (show 0 < max B 1 from lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  obtain ⟨a, ha, ha1, kO⟩ := Poincare.vc2
    height hh j4 hclosure kH hC
  refine ⟨a, ha, ha1, ?_⟩
  intro x hx
  by_contra! hscalar
  exact kO x hx (w7
    ⟨hPK (kH x (ha.trans hx)), hscalar.trans (le_max_left _ _)⟩)
end PoincareMT.nF
end
section
open Set
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.aKh
open nF
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qh M] [Qj M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem vun (T : aKh g)
    (N : d9 g) (hNU : N.carrier ⊆ T.iG.carrier)
    (hS : at2 T.iG.carrier N.lK
      T.iG.cylinder.asu)
    (ihG : Disjoint T.cap.carrier N.carrier)
    (cQ : N.epsilon ≤ bqP)
    {η : ℝ → M} {a b L : ℝ} (hab : a ≤ b)
    (hη : Qk 𝓘(ℝ, ℝ) (𝓡 3) 1 η (Icc a b))
    (hηU : MapsTo η (Icc a b) T.carrier)
    (hη0 : η a ∈ T.cap.carrier) (hη1 : η b ∈ N.lK)
    (hηL : g.pathELength η a b < ENNReal.ofReal L) :
    ∃ γ : ℝ → M, γ 0 = η a ∧ γ 1 = η b ∧
      Qk 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
      MapsTo γ (Icc (0 : ℝ) 1) T.carrier ∧
      g.pathELength γ 0 1 = adk g T.carrier (η a) (η b) ∧
      g.pathELength γ 0 1 ≠ ⊤ ∧ g.pathELength γ 0 1 < ENNReal.ofReal L := by
  obtain ⟨K, hK, hKU, mD⟩ := T.oW2 N hNU hS ihG
  have hopen : IsOpen T.carrier := by
    rw [T.aCZ_union]
    exact T.cap.rO.union T.iG.rO
  let U : TopologicalSpace.Opens M := ⟨T.carrier, hopen⟩
  obtain ⟨α, hα0, hα1, hα, hαU, ePL⟩ := d8p g hab hη hηU
  have hαL : g.pathELength α 0 1 < ENNReal.ofReal L := ePL ▸ hηL
  have bn2 : ∀ γ : ℝ → M, γ 0 = η a → γ 1 = η b →
      Qg γ (Icc (0 : ℝ) 1) → MapsTo γ (Icc (0 : ℝ) 1) (U : Set M) →
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ K →
        ∃ (i : Bool) (c d : ℝ), 0 ≤ c ∧ c ≤ t ∧ t ≤ d ∧ d ≤ 1 ∧
          γ c ∈ N.lK ∧ γ d ∈ N.lK ∧
          γ t ∉ N.region (-(N.epsilon⁻¹ / 2)) (N.epsilon⁻¹ / 2) := by
    intro γ hγ0 hγ1 hγ hγU t ht hnot
    obtain ⟨c, d, hc, hct, htd, hd, hcs, hds, bqV⟩ :=
      mD γ (hγ0 ▸ hη0) (hγ1 ▸ hη1) hγ hγU t ht hnot
    exact ⟨false, c, d, hc, hct, htd, hd, hcs, hds, bqV⟩
  obtain ⟨_, _, _, hmin⟩ :=
    ifC g U hK hKU
      (fun _ => N) (fun _ => cQ)
      (fun _ => (N.abQ.trans hNU).trans T.iG_subset)
      bn2 hα0 hα1 hα hαU hαL
  exact hmin
end PoincareMT.aKh
end
section
open Set
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.aKh
open nF
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qh M] [Qj M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem vut (T : aKh g)
    (N : d9 g) (hNU : N.carrier ⊆ T.iG.carrier)
    (hS : at2 T.iG.carrier N.lK
      T.iG.cylinder.asu)
    (ihG : Disjoint T.cap.carrier N.carrier)
    (cQ : N.epsilon ≤ bqP)
    {η : ℝ → M} {a b L : ℝ} (hab : a ≤ b)
    (hη : Qk 𝓘(ℝ, ℝ) (𝓡 3) 1 η (Icc a b))
    (hηU : MapsTo η (Icc a b) T.carrier)
    (hη0 : η a ∈ N.lK) (hη1 : η b ∈ T.cap.carrier)
    (hηL : g.pathELength η a b < ENNReal.ofReal L) :
    ∃ γ : ℝ → M, γ 0 = η a ∧ γ 1 = η b ∧
      Qk 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
      MapsTo γ (Icc (0 : ℝ) 1) T.carrier ∧
      g.pathELength γ 0 1 = adk g T.carrier (η a) (η b) ∧
      g.pathELength γ 0 1 ≠ ⊤ ∧ g.pathELength γ 0 1 < ENNReal.ofReal L := by
  obtain ⟨K, hK, hKU, mD⟩ := T.oW2 N hNU hS ihG
  have hopen : IsOpen T.carrier := by
    rw [T.aCZ_union]
    exact T.cap.rO.union T.iG.rO
  let U : TopologicalSpace.Opens M := ⟨T.carrier, hopen⟩
  obtain ⟨α, hα0, hα1, hα, hαU, ePL⟩ := d8p g hab hη hηU
  have hαL : g.pathELength α 0 1 < ENNReal.ofReal L := ePL ▸ hηL
  have bmt : MapsTo (fun s : ℝ => 1 - s) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    intro s hs
    constructor <;> linarith only [hs.1, hs.2]
  have gzr (s : ℝ) : 1 - (1 - s) = s := by ring
  have bn2 : ∀ γ : ℝ → M, γ 0 = η a → γ 1 = η b →
      Qg γ (Icc (0 : ℝ) 1) → MapsTo γ (Icc (0 : ℝ) 1) (U : Set M) →
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ K →
        ∃ (i : Bool) (c d : ℝ), 0 ≤ c ∧ c ≤ t ∧ t ≤ d ∧ d ≤ 1 ∧
          γ c ∈ N.lK ∧ γ d ∈ N.lK ∧
          γ t ∉ N.region (-(N.epsilon⁻¹ / 2)) (N.epsilon⁻¹ / 2) := by
    intro γ hγ0 hγ1 hγ hγU t ht hnot
    let rev : ℝ → M := fun s => γ (1 - s)
    have hrev : Qg rev (Icc (0 : ℝ) 1) :=
      hγ.comp
        (show Continuous (fun s : ℝ => 1 - s) from
          continuous_const.sub continuous_id).continuousOn bmt
    have vuu : MapsTo rev (Icc (0 : ℝ) 1) T.carrier := hγU.comp bmt
    have h8Z : rev 0 ∈ T.cap.carrier := by
      simpa only [rev, sub_zero, hγ1] using hη1
    have vuv : rev 1 ∈ N.lK := by
      simpa only [rev, sub_self, hγ0] using hη0
    have vuw : rev (1 - t) ∉ K := by
      simpa only [rev, gzr] using hnot
    obtain ⟨c, d, hc, hct, htd, hd, hcs, hds, bqV⟩ :=
      mD rev h8Z vuv hrev vuu (1 - t) (bmt ht) vuw
    refine ⟨false, 1 - d, 1 - c, by linarith, by linarith, by linarith,
      by linarith, hds, hcs, ?_⟩
    simpa only [rev, gzr] using bqV
  obtain ⟨_, _, _, hmin⟩ :=
    ifC g U hK hKU
      (fun _ => N) (fun _ => cQ)
      (fun _ => (N.abQ.trans hNU).trans T.iG_subset)
      bn2 hα0 hα1 hα hαU hαL
  exact hmin
end PoincareMT.aKh
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aKh
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qh M] [Qj M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
private theorem oTs (T : aKh g)
    (N₀ N₁ : d9 g)
    (hS₀ : at2 T.iG.carrier N₀.lK T.iG.cylinder.asu)
    (hS₁ : at2 T.iG.carrier N₁.lK T.iG.cylinder.asu)
    (hdisj : Disjoint N₀.carrier N₁.carrier)
    (vhZ : Disjoint T.cap.carrier N₀.carrier) :
    ∃ (k : Bool) (C : Set M), Ql C ∧ IsPreconnected C ∧ C ⊆ T.carrier ∧
      N₀.center ∈ C ∧ N₁.center ∈ C ∧
      (if k then N₁ else N₀).lK ⊆ C ∧
      frontier C ⊆ (if k then N₁ else N₀).lK := by
  obtain ⟨C₀, hC₀, dRA, lo4, c7a, aQz, aJg⟩ :=
    T.lo5 hS₀ (vhZ.mono_right N₀.abQ)
  have aKi : N₀.center ∈ C₀ := aQz N₀.aay
  by_cases b1p : N₁.center ∈ C₀
  · exact ⟨false, C₀, hC₀, dRA, lo4, aKi, b1p, aQz, aJg⟩
  · have oTt : Disjoint N₁.carrier C₀ := by
      apply disjoint_left.mpr
      intro x hxN hxC
      obtain ⟨z, hzN, avH⟩ := N₁.c06.fOp
        hxN hxC (N₁.abQ N₁.aay) b1p
      exact disjoint_left.mp hdisj (N₀.abQ (aJg avH)) hzN
    have vh0 : Disjoint T.cap.carrier N₁.carrier := by
      apply disjoint_left.mpr
      intro x aLX hxN
      exact disjoint_left.mp oTt hxN (interior_subset (c7a aLX))
    obtain ⟨C₁, hC₁, ePP, lo6, lo7, etv, ctT⟩ :=
      T.lo5 hS₁ (vh0.mono_right N₁.abQ)
    have lo8 : C₀ ⊆ C₁ := by
      intro x hx
      by_contra hxnot
      obtain ⟨p, hp⟩ := T.cap.aA1
      have ifG := T.cap.d8q hp
      obtain ⟨z, hzC₀, avH⟩ := dRA.fOp
        (interior_subset (c7a ifG)) (interior_subset (lo7 ifG)) hx hxnot
      exact disjoint_left.mp oTt (N₁.abQ (ctT avH)) hzC₀
    exact ⟨true, C₁, hC₁, ePP, lo6, lo8 aKi,
      etv N₁.aay, etv, ctT⟩
theorem vh1 (T : aKh g)
    (i j : ℤ) (hi : i ∈ T.iG.chain.shape.active) (hj : j ∈ T.iG.chain.shape.active)
    (hdisj : Disjoint (T.iG.chain.b9 i).carrier (T.iG.chain.b9 j).carrier)
    (hcap : Disjoint T.cap.carrier (T.iG.chain.b9 i).carrier ∨
      Disjoint T.cap.carrier (T.iG.chain.b9 j).carrier) :
    ∃ (k : Bool) (C : Set M), Ql C ∧ IsPreconnected C ∧ C ⊆ T.carrier ∧
      (T.iG.chain.b9 i).center ∈ C ∧ (T.iG.chain.b9 j).center ∈ C ∧
      (T.iG.chain.b9 (if k then j else i)).lK ⊆ C ∧
      frontier C ⊆ (T.iG.chain.b9 (if k then j else i)).lK := by
  rcases hcap with hcap | hcap
  · obtain ⟨k, C, hC, hconn, hCU, h₀, h₁, hS, cW⟩ :=
      T.oTs (T.iG.chain.b9 i) (T.iG.chain.b9 j)
        (T.iG.bTb i hi) (T.iG.bTb j hj) hdisj hcap
    refine ⟨k, C, hC, hconn, hCU, h₀, h₁, ?_, ?_⟩
    · cases k <;> exact hS
    · cases k <;> exact cW
  · obtain ⟨k, C, hC, hconn, hCU, h₁, h₀, hS, cW⟩ :=
      T.oTs (T.iG.chain.b9 j) (T.iG.chain.b9 i)
        (T.iG.bTb j hj) (T.iG.bTb i hi) hdisj.symm hcap
    refine ⟨!k, C, hC, hconn, hCU, h₀, h₁, ?_, ?_⟩
    · cases k <;> exact hS
    · cases k <;> exact cW
end PoincareMT.aKh
end
section
open Set
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.auu
open nF
variable {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M} {X : Set M}
theorem loT (T : auu g X)
    (i j : ℤ) (hi : i ∈ T.chain.shape.active) (hj : j ∈ T.chain.shape.active)
    (hdisj : Disjoint (T.chain.b9 i).carrier (T.chain.b9 j).carrier)
    (cQ : T.epsilon ≤ bqP)
    {η : ℝ → M} {a b L : ℝ} (hab : a ≤ b)
    (hη : Qk 𝓘(ℝ, ℝ) (𝓡 3) 1 η (Icc a b))
    (hηU : MapsTo η (Icc a b) T.carrier)
    (hη0 : η a ∈ (T.chain.b9 i).lK)
    (hη1 : η b ∈ (T.chain.b9 j).lK)
    (hηL : g.pathELength η a b < ENNReal.ofReal L) :
    ∃ γ : ℝ → M, γ 0 = η a ∧ γ 1 = η b ∧
      Qk 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
      MapsTo γ (Icc (0 : ℝ) 1) T.carrier ∧
      g.pathELength γ 0 1 = adk g T.carrier (η a) (η b) ∧
      g.pathELength γ 0 1 ≠ ⊤ ∧ g.pathELength γ 0 1 < ENNReal.ofReal L := by
  let N : Bool → d9 g := fun k => T.chain.b9 (if k then j else i)
  have aaD (k : Bool) : (if k then j else i) ∈ T.chain.shape.active := by
    cases k
    · exact hi
    · exact hj
  have aY0 (k : Bool) : (N k).epsilon ≤ bqP := by
    exact (T.chain.aaX _ (aaD k)).trans_le cQ
  have hNU (k : Bool) : (N k).carrier ⊆ T.carrier := by
    rw [T.aCZ_chain_union]
    exact subset_iUnion_of_subset ⟨_, aaD k⟩ Subset.rfl
  obtain ⟨K, hK, hKU, mD⟩ := T.loU i j hi hj hdisj
  let U : TopologicalSpace.Opens M := ⟨T.carrier, T.rO⟩
  obtain ⟨α, hα0, hα1, hα, hαU, ePL⟩ := d8p g hab hη hηU
  have hαL : g.pathELength α 0 1 < ENNReal.ofReal L := ePL ▸ hηL
  have bn2 : ∀ γ : ℝ → M, γ 0 = η a → γ 1 = η b →
      Qg γ (Icc (0 : ℝ) 1) → MapsTo γ (Icc (0 : ℝ) 1) (U : Set M) →
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ K →
        ∃ (k : Bool) (c d : ℝ), 0 ≤ c ∧ c ≤ t ∧ t ≤ d ∧ d ≤ 1 ∧
          γ c ∈ (N k).lK ∧ γ d ∈ (N k).lK ∧
          γ t ∉ (N k).region (-((N k).epsilon⁻¹ / 2)) ((N k).epsilon⁻¹ / 2) := by
    intro γ hγ0 hγ1 hγ hγU t ht hnot
    exact mD γ (hγ0 ▸ hη0) (hγ1 ▸ hη1) hγ hγU t ht hnot
  obtain ⟨_, _, _, hmin⟩ :=
    ifC g U hK hKU N aY0
      (fun k => (N k).abQ.trans (hNU k))
      bn2 hα0 hα1 hα hαU hαL
  exact hmin
end PoincareMT.auu
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology Bundle
universe u
namespace PoincareMT.avV
open nF
variable {M : Type u} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qh M] [Qj M]
  {g : RiemannianMetric 3 M}
def dRP (H : avV g) : TopologicalSpace.Opens M :=
  ⟨H.fPi, H.vqr⟩
variable [SecondCountableTopology M]
def gzb (H : avV g)
    (DV : aO (ag0 g H.dRP)) :
    avV (ag0 g H.dRP) := by
  let V := H.dRP
  let b9 (N : {N : d9 g // N ∈ H.vP ∧ N.center ∈ H.X}) :=
    N.val.restrictOpen V
      (fun _ hx => Or.inl ⟨N.val, N.property.1, N.property.2, hx⟩) DV
  let cap (N : {N : nJ g // N ∈ H.caps ∧ (N.core ∩ H.X).Nonempty}) :=
    N.val.restrictOpen V
      (fun _ hx => Or.inr ⟨N.val, N.property.1, N.property.2, hx⟩) DV
  exact {
    epsilon := H.epsilon
    epsilon_pos := H.epsilon_pos
    bIU := H.bIU
    cgC := H.cgC
    ca8 := H.ca8
    aBZ := H.aBZ
    aan := H.aan
    axN := H.axN
    X := (Subtype.val : V → M) ⁻¹' H.X
    bho := H.bho.preimage_of_isOpenMap Subtype.val_injective
      V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap (by
        intro x hx
        exact ⟨⟨x, H.lru hx⟩, rfl⟩)
    vP := range b9
    caps := range cap
    cAT := by
      intro x hx
      rcases H.cAT (x : M) hx with ⟨N, hN, hcenter⟩ | ⟨N, hN, lP⟩
      · let n : {N : d9 g // N ∈ H.vP ∧ N.center ∈ H.X} :=
          ⟨N, hN, hcenter ▸ hx⟩
        exact Or.inl ⟨b9 n, mem_range_self n, Subtype.ext hcenter⟩
      · let n : {N : nJ g // N ∈ H.caps ∧ (N.core ∩ H.X).Nonempty} :=
          ⟨N, hN, ⟨x, lP, hx⟩⟩
        exact Or.inr ⟨cap n, mem_range_self n, lP⟩
    aR8 := by
      rintro _ ⟨N, rfl⟩
      exact H.aR8 N.val N.property.1
    aPS := by
      rintro _ ⟨N, rfl⟩
      exact H.aPS N.val N.property.1
    bFU := by
      rintro _ ⟨N, rfl⟩
      exact H.bFU N.val N.property.1 }
@[simp] theorem ae3q (H : avV g)
    (DV : aO (ag0 g H.dRP)) :
    (H.gzb DV).epsilon = H.epsilon := rfl
@[simp] theorem vqz (H : avV g)
    (DV : aO (ag0 g H.dRP)) :
    (H.gzb DV).aan = H.aan := rfl
@[simp] theorem ae3r (H : avV g)
    (DV : aO (ag0 g H.dRP)) :
    (H.gzb DV).X =
      (Subtype.val : H.dRP → M) ⁻¹' H.X := rfl
variable [T2Space M]
def lrB (H : avV g) :
    aO (ag0 g H.dRP) :=
  Classical.choice (ctC (ag0 g H.dRP))
def vqA (H : avV g)
    (P : aKf.{u}) (cQ : H.epsilon ≤ P.l8) :
    cIv (ag0 g H.dRP)
      (H.gzb H.lrB) :=
  Classical.choice (P.a21 (ag0 g H.dRP)
    (H.gzb H.lrB) cQ)
end PoincareMT.avV
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qh M] [Qj M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem vkx {X : Set M}
    (T : auu g X) {i : ℤ} (hi : IsLeast T.chain.shape.active i)
    (Q : d9 g) (hε : T.epsilon ≤ 1 / 1000)
    (hQε : Q.epsilon = T.epsilon)
    (jg : (0.999 : ℝ) * (T.chain.b9 i).scale < Q.scale)
    (lZ : Q.center ∈ closure ((T.chain.b9 i).region
      ((255 : ℝ) * T.epsilon⁻¹ / 256) T.epsilon⁻¹))
    {x : M}
    (hx : adk g T.carrier (T.chain.b9 i).center x <
      ENNReal.ofReal ((7 / 4 : ℝ) * (T.chain.b9 i).scale * T.epsilon⁻¹)) :
    x ∈ (T.chain.b9 i).carrier ∪ Q.carrier := by
  let N := T.chain.b9 i
  let A : ℝ := T.epsilon⁻¹
  let s : ℝ := N.scale
  have hNε : N.epsilon = T.epsilon := T.chain.aaX i hi.1
  have oQ : 0 < T.epsilon := hNε ▸ N.epsilon_pos
  have agt : 0 < A := inv_pos.mpr oQ
  have hs : 0 < s := N.iO
  have hA : (1000 : ℝ) ≤ A := by
    have h := mul_le_mul_of_nonneg_right hε agt.le
    rw [mul_inv_cancel₀ oQ.ne'] at h
    linarith only [h]
  have hroot : (0.999 : ℝ) ≤ Real.sqrt (1 - T.epsilon) := by
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - T.epsilon by linarith only [hε])
    nlinarith [Real.sqrt_nonneg (1 - T.epsilon)]
  by_contra hout
  have hxN : x ∉ N.carrier := fun h => hout (Or.inl h)
  have hxQ : x ∉ Q.carrier := fun h => hout (Or.inr h)
  obtain ⟨L, hL, tO⟩ := sInf_lt_iff.mp hx
  obtain ⟨γ, hγ, h0, h1, hγT, rfl⟩ := hL
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hcN : N.center ∈ N.carrier := N.abQ N.aay
  have hc0 : (N.dD N.center).2 = 0 :=
    (N.bqW hcN).mp N.aay
  have hstart : γ 0 ∈ N.region (-A) ((255 : ℝ) * A / 256) := by
    rw [h0]
    exact ⟨hcN, by rw [hc0]; linarith only [agt],
      by rw [hc0]; linarith only [agt]⟩
  have j6 : γ 1 ∉ N.region (-A) ((255 : ℝ) * A / 256) := by
    rw [h1]
    exact fun h => hxN h.1
  obtain ⟨y, ⟨t, ht, rfl⟩, cW⟩ :=
    (isPreconnected_Icc.image γ hγ.continuousOn).fOp
      ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩ hstart
      ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩ j6
  have j8 := T.vhO hi
    (s := (255 : ℝ) * A / 256)
    (by dsimp only [A]; linarith only [agt])
    (by dsimp only [A]; linarith only [agt])
  have dRO : γ t ∈ N.cO '' (univ ×ˢ ({(255 : ℝ) * A / 256} : Set ℝ)) :=
    j8 ▸ And.intro cW (hγT (mem_image_of_mem γ ht))
  obtain ⟨z, hz, hy⟩ := dRO
  have hzA : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    rw [hNε, hz.2]
    constructor <;> linarith only [agt]
  have hyN : γ t ∈ N.carrier := hy ▸ N.btu z hzA
  have bL5 : (N.dD (γ t)).2 = (255 : ℝ) * A / 256 := by
    rw [← hy, N.b1l z hzA]
    exact hz.2
  have fO := N.gyG
    (r := (255 : ℝ) * A / 256) (by positivity)
    (by rw [hNε]; linarith only [agt]) N.aay
    (show γ t ∉ N.region (-((255 : ℝ) * A / 256)) ((255 : ℝ) * A / 256) from
      fun h => (lt_irrefl _) (bL5 ▸ h.2.2))
  have vqf : (0.99 : ℝ) * s * A ≤
      (N.scale * Real.sqrt (1 - N.epsilon)) * ((255 : ℝ) * A / 256) := by
    rw [hNε]
    have h := mul_le_mul_of_nonneg_left hroot hs.le
    have h' := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (255 : ℝ) * A / 256)
    nlinarith only [h', mul_pos hs agt]
  have vqg : ENNReal.ofReal ((0.99 : ℝ) * s * A) ≤ g.pathELength γ 0 t :=
    (ENNReal.ofReal_le_ofReal vqf).trans
      (fO.trans (Manifold.riemannianEDist_le_pathELength
        (hγ.mono (Icc_subset_Icc le_rfl ht.2)) h0 rfl ht.1))
  have iJ := oVG N (by rwa [hNε]) hyN
    (A := A) (by rw [bL5]; linarith only [agt]) lZ
  have vqh : (1.0005 : ℝ) * N.scale *
      (A - (N.dD (γ t)).2 + A / 256 + 7.1) ≤
      (0.015 : ℝ) * s * A := by
    rw [bL5]
    have h : (1.0005 : ℝ) * (A - 255 * A / 256 + A / 256 + 7.1) ≤
        (0.015 : ℝ) * A := by linarith only [hA]
    have h' := mul_le_mul_of_nonneg_left h hs.le
    nlinarith only [h']
  have bpW : g.edist Q.center (γ t) ≤ ENNReal.ofReal ((0.015 : ℝ) * s * A) := by
    simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_comm] using
      iJ.trans (ENNReal.ofReal_le_ofReal vqh)
  have hlast := Q.gyG
    (r := (0.999 : ℝ) * A) (by positivity)
    (by rw [hQε]; linarith only [agt]) Q.aay
    (show x ∉ Q.region (-((0.999 : ℝ) * A)) ((0.999 : ℝ) * A) from
      fun h => hxQ h.1)
  have vqi : (0.99 : ℝ) * s * A ≤
      (Q.scale * Real.sqrt (1 - Q.epsilon)) * ((0.999 : ℝ) * A) := by
    rw [hQε]
    have h := mul_le_mul_of_nonneg_left hroot Q.iO.le
    have h' := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (0.999 : ℝ) * A)
    have h'' := mul_lt_mul_of_pos_right jg agt
    nlinarith only [h', h'', mul_pos hs agt]
  have vqj : ENNReal.ofReal ((0.99 : ℝ) * s * A) ≤
      ENNReal.ofReal ((0.015 : ℝ) * s * A) + g.pathELength γ t 1 := by
    apply (ENNReal.ofReal_le_ofReal vqi).trans
    apply hlast.trans
    exact (Manifold.riemannianEDist_triangle (I := 𝓡 3)
      (x := Q.center) (y := γ t) (z := x)).trans
      (add_le_add bpW (Manifold.riemannianEDist_le_pathELength
        (hγ.mono (Icc_subset_Icc ht.1 le_rfl)) rfl h1 ht.2))
  have hsum := add_le_add vqg vqj
  have hadd : g.pathELength γ 0 t + g.pathELength γ t 1 = g.pathELength γ 0 1 :=
    Manifold.pathELength_add ht.1 ht.2
  have hsum' : ENNReal.ofReal ((1.98 : ℝ) * s * A) ≤
      ENNReal.ofReal ((0.015 : ℝ) * s * A) + g.pathELength γ 0 1 := by
    calc
      ENNReal.ofReal ((1.98 : ℝ) * s * A) =
          ENNReal.ofReal ((0.99 : ℝ) * s * A) +
            ENNReal.ofReal ((0.99 : ℝ) * s * A) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      _ ≤ g.pathELength γ 0 t +
          (ENNReal.ofReal ((0.015 : ℝ) * s * A) + g.pathELength γ t 1) := hsum
      _ = ENNReal.ofReal ((0.015 : ℝ) * s * A) + g.pathELength γ 0 1 := by
        rw [← add_assoc, add_comm (g.pathELength γ 0 t), add_assoc, hadd]
  have j4 : ENNReal.ofReal ((0.015 : ℝ) * s * A) + g.pathELength γ 0 1 <
      ENNReal.ofReal ((1.765 : ℝ) * s * A) := by
    calc
      _ < ENNReal.ofReal ((0.015 : ℝ) * s * A) +
          ENNReal.ofReal ((7 / 4 : ℝ) * s * A) :=
        ENNReal.add_lt_add_left (by simp) tO
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have hreal : (1.765 : ℝ) * s * A ≤ (1.98 : ℝ) * s * A := by
    nlinarith only [mul_pos hs agt]
  exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal hreal)) (hsum'.trans_lt j4)
end PoincareMT.nF
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M]
theorem vqG
    (g : RiemannianMetric 3 M) (V U : TopologicalSpace.Opens M)
    (A : ae2 (V : Set M))
    (hU : (U : Set M) = A.tail true (1 / 2))
    (N : Bool → d9 g)
    (hNU : ∀ i, (N i).carrier ⊆ (U : Set M))
    (ayM ay8 : M → ℝ) {lambda dCa : ℝ}
    (aaY : lambda ∈ Ioo (1 / 2 : ℝ) 1)
    (dby : dCa ∈ Ioo (1 / 2 : ℝ) 1)
    (lrE : Qg ayM (V : Set M))
    (lrF : Qg ay8 (V : Set M))
    (fPl : ∀ x ∈ V, ayM x = 0 ↔ x ∈ (N false).lK)
    (igz : ∀ x ∈ V, ay8 x = 0 ↔ x ∈ (N true).lK)
    (oVU : ∀ x ∈ V, 0 ≤ ayM x → lambda ≤ (A.inverse x).2)
    (lrG : ∀ x ∈ (N false).cO ''
        (univ ×ˢ Icc (-((N false).epsilon⁻¹ / 2)) ((N false).epsilon⁻¹ / 2)),
      lambda ≤ (A.inverse x).2)
    (lrH : ∀ x ∈ (N true).cO ''
        (univ ×ˢ Icc (-((N true).epsilon⁻¹ / 2)) ((N true).epsilon⁻¹ / 2)),
      0 ≤ ayM x)
    (lrI : ∀ x ∈ V, dCa < (A.inverse x).2 → 0 < ay8 x)
    {p q : M} (hpV : p ∈ V) (hqV : q ∈ V)
    (jDY : 0 < ayM p) (jDZ : 0 < ayM q)
    (jD0 : ay8 p < 0) (jD1 : ay8 q < 0) :
    ∃ (K : Set M) (B : ℝ), Ql K ∧ K ⊆ (U : Set M) ∧
      p ∈ K ∧ q ∈ K ∧
      (∀ x ∈ K, lambda ≤ (A.inverse x).2) ∧
      lambda < B ∧ B < 1 ∧ K ⊆ A.bTj lambda B ∧
      ∀ γ : ℝ → M, γ 0 = p → γ 1 = q →
        Qg γ (Icc (0 : ℝ) 1) →
        MapsTo γ (Icc (0 : ℝ) 1) (U : Set M) →
        ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ K →
          ∃ (i : Bool) (c d : ℝ), 0 ≤ c ∧ c ≤ t ∧ t ≤ d ∧ d ≤ 1 ∧
            γ c ∈ (N i).lK ∧ γ d ∈ (N i).lK ∧
            γ t ∉ (N i).region (-((N i).epsilon⁻¹ / 2)) ((N i).epsilon⁻¹ / 2) := by
  have dbz : 0 < lambda := (by norm_num : (0 : ℝ) < 1 / 2).trans aaY.1
  have hUV : (U : Set M) ⊆ (V : Set M) := by
    rw [hU]
    exact A.c0Y true (by norm_num) (by norm_num)
  let fOM := A.bTj lambda dCa
  have ifD : Ql fOM := A.etu dbz dby.2
  have oVV : fOM ⊆ (V : Set M) := A.gyy dbz dby.2
  let J := fOM ∩ ayM ⁻¹' Ici (0 : ℝ)
  have ePO : IsClosed J :=
    (lrE.mono oVV).preimage_isClosed_of_isClosed ifD.isClosed isClosed_Ici
  have hJ : Ql J := ifD.of_isClosed_subset ePO inter_subset_left
  have hJV : J ⊆ (V : Set M) := inter_subset_left.trans oVV
  let Middle := J ∩ ay8 ⁻¹' Iic (0 : ℝ)
  have loX : IsClosed Middle :=
    (lrF.mono hJV).preimage_isClosed_of_isClosed ePO isClosed_Iic
  have loY : Ql Middle := hJ.of_isClosed_subset loX inter_subset_left
  have ifE {x : M} (hx : x ∈ V)
      (aec : 0 ≤ ayM x) (aeB : ay8 x ≤ 0) : x ∈ Middle := by
    refine ⟨⟨(A.b1o dbz dby.2).mpr
      ⟨hx, oVU x hx aec, ?_⟩, aec⟩, aeB⟩
    exact le_of_not_gt (fun tW =>
      (not_lt_of_ge aeB) (lrI x hx tW))
  have loZ : Middle ⊆ (U : Set M) := by
    intro x hx
    have abC := (A.b1o dbz dby.2).mp hx.1.1
    rw [hU]
    exact (A.aIl true (by norm_num) (by norm_num)).mpr
      ⟨abC.1, aaY.1.trans_le abC.2.1⟩
  have vqH (x : M) (hx : x ∈ Middle) :
      lambda ≤ (A.inverse x).2 :=
    ((A.b1o dbz dby.2).mp hx.1.1).2.1
  let D (i : Bool) := (N i).cO ''
    (univ ×ˢ Icc (-((N i).epsilon⁻¹ / 2)) ((N i).epsilon⁻¹ / 2))
  have hD (i : Bool) : Ql (D i) := by
    have hpos : 0 < (N i).epsilon⁻¹ := inv_pos.mpr (N i).epsilon_pos
    exact (N i).cIn (by linarith) (by linarith)
  have hDU (i : Bool) : D i ⊆ (U : Set M) := by
    have hpos : 0 < (N i).epsilon⁻¹ := inv_pos.mpr (N i).epsilon_pos
    exact ((N i).ctQ
      (by linarith) (by linarith)).trans (hNU i)
  have wD (i : Bool) :
      (N i).region (-((N i).epsilon⁻¹ / 2)) ((N i).epsilon⁻¹ / 2) ⊆ D i := by
    intro x hx
    exact ⟨(N i).dD x, ⟨mem_univ _, hx.2.1.le, hx.2.2.le⟩,
      (N i).aif hx.1⟩
  let K := (Middle ∪ D false) ∪ D true
  have hK : Ql K := (loY.union (hD false)).union (hD true)
  have hKU : K ⊆ (U : Set M) :=
    union_subset (union_subset loZ (hDU false)) (hDU true)
  have hpK : p ∈ K :=
    Or.inl (Or.inl (ifE hpV jDY.le jD0.le))
  have hqK : q ∈ K :=
    Or.inl (Or.inl (ifE hqV jDZ.le jD1.le))
  have fhH (x : M) (hx : x ∈ K) : lambda ≤ (A.inverse x).2 := by
    rcases hx with (hx | hx) | hx
    · exact vqH x hx
    · exact lrG x hx
    · exact oVU x (hUV (hDU true hx)) (lrH x hx)
  obtain ⟨a0, B0, ha0, _, hB0, w7⟩ :=
    A.jCW hK (hKU.trans hUV)
  obtain ⟨B, cRM, hB1⟩ := exists_between (max_lt hB0 aaY.2)
  have vqI : lambda < B := (le_max_right _ _).trans_lt cRM
  have lrJ : K ⊆ A.bTj lambda B := by
    intro x hx
    have abC := (A.b1o ha0 hB0).mp (w7 hx)
    exact (A.b1o dbz hB1).mpr
      ⟨abC.1, fhH x hx,
        abC.2.2.trans ((le_max_left _ _).trans_lt cRM).le⟩
  refine ⟨K, B, hK, hKU, hpK, hqK, fhH, vqI, hB1, lrJ, ?_⟩
  intro γ hγ0 hγ1 hγ hγU t ht htK
  have hγV : MapsTo γ (Icc (0 : ℝ) 1) (V : Set M) :=
    fun s hs => hUV (hγU hs)
  have lo0 : γ t ∉ Middle := fun hx => htK (Or.inl (Or.inl hx))
  have vqJ :
      γ t ∉ (N false).region (-((N false).epsilon⁻¹ / 2)) ((N false).epsilon⁻¹ / 2) :=
    fun hx => htK (Or.inl (Or.inr (wD false hx)))
  have vqK :
      γ t ∉ (N true).region (-((N true).epsilon⁻¹ / 2)) ((N true).epsilon⁻¹ / 2) :=
    fun hx => htK (Or.inr (wD true hx))
  by_cases lrK : ayM (γ t) < 0
  · obtain ⟨c, hc, lrL⟩ := lo3
      lrE.neg
      (fun x hx => by simpa only [Pi.neg_apply, neg_eq_zero] using fPl x hx)
      ht.1 ht.2 hγ hγV
      (by simpa only [Pi.neg_apply, hγ0] using neg_neg_of_pos jDY)
      (neg_pos.mpr lrK)
    obtain ⟨d, hd, igA⟩ := lo2
      lrE fPl ht.1 ht.2 hγ hγV lrK
      (by simpa only [hγ1] using jDZ)
    exact ⟨false, c, d, hc.1.le, hc.2.le, hd.1.le, hd.2.le,
      lrL, igA, vqJ⟩
  · have fhI : 0 < ay8 (γ t) := by
      by_contra hnot
      exact lo0 (ifE (hγV ht)
        (le_of_not_gt lrK) (le_of_not_gt hnot))
    obtain ⟨c, hc, lrL⟩ := lo3
      lrF igz ht.1 ht.2 hγ hγV
      (by simpa only [hγ0] using jD0) fhI
    obtain ⟨d, hd, igA⟩ := lo2
      lrF.neg
      (fun x hx => by simpa only [Pi.neg_apply, neg_eq_zero] using igz x hx)
      ht.1 ht.2 hγ hγV (neg_neg_of_pos fhI)
      (by simpa only [Pi.neg_apply, hγ1] using neg_pos.mpr jD1)
    exact ⟨true, c, d, hc.1.le, hc.2.le, hd.1.le, hd.2.le,
      lrL, igA, vqK⟩
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal Bundle
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M]
theorem jCV
    (g : RiemannianMetric 3 M) {U : Set M} {epsilon C A Q : ℝ}
    (hepsilon : 0 < epsilon) (hQ : 0 < Q)
    {γ α β : ℝ → M} {a b : ℝ} {z y : M} (hab : a ≤ b)
    (hγ : Qk 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγU : MapsTo γ (Icc a b) U)
    (hγL : g.pathELength γ a b < ENNReal.ofReal (A * Q ^ (-1 / 2 : ℝ)))
    (hα0 : α 0 = z) (hα1 : α 1 = γ a)
    (hα : Qk 𝓘(ℝ, ℝ) (𝓡 3) 1 α (Icc (0 : ℝ) 1))
    (hαU : MapsTo α (Icc (0 : ℝ) 1) U)
    (hαL : g.pathELength α 0 1 <
      ENNReal.ofReal (bhq epsilon C * Q ^ (-1 / 2 : ℝ)))
    (hβ0 : β 0 = γ b) (hβ1 : β 1 = y)
    (hβ : Qk 𝓘(ℝ, ℝ) (𝓡 3) 1 β (Icc (0 : ℝ) 1))
    (hβU : MapsTo β (Icc (0 : ℝ) 1) U)
    (hβL : g.pathELength β 0 1 <
      ENNReal.ofReal (bhq epsilon C * Q ^ (-1 / 2 : ℝ))) :
    ∃ σ : ℝ → M, σ 0 = z ∧ σ 1 = y ∧
      Qk 𝓘(ℝ, ℝ) (𝓡 3) 1 σ (Icc (0 : ℝ) 1) ∧
      MapsTo σ (Icc (0 : ℝ) 1) U ∧
      g.pathELength σ 0 1 <
        ENNReal.ofReal ((A + 2 * bhq epsilon C) *
          Q ^ (-1 / 2 : ℝ)) := by
  obtain ⟨η, hη0, hη1, hη, hηU, hηL⟩ := d8p g hab hγ hγU
  obtain ⟨τ, hτ0, hτ1, hτ, hτU, hτL⟩ :=
    fhD g hα hη hαU hηU (hα1.trans hη0.symm)
  obtain ⟨σ, hσ0, hσ1, hσ, hσU, hσL⟩ :=
    fhD g hτ hβ hτU hβU ((hτ1.trans hη1).trans hβ0.symm)
  refine ⟨σ, (hσ0.trans hτ0).trans hα0, hσ1.trans hβ1, hσ, hσU, ?_⟩
  have hsource : 0 < A * Q ^ (-1 / 2 : ℝ) :=
    ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hγL)
  have dRF : 0 < bhq epsilon C * Q ^ (-1 / 2 : ℝ) :=
    mul_pos (oTk hepsilon) (Real.rpow_pos_of_pos hQ _)
  rw [hσL, hτL, hηL]
  calc
    g.pathELength α 0 1 + g.pathELength γ a b + g.pathELength β 0 1 <
        ENNReal.ofReal (bhq epsilon C * Q ^ (-1 / 2 : ℝ)) +
          ENNReal.ofReal (A * Q ^ (-1 / 2 : ℝ)) +
          ENNReal.ofReal (bhq epsilon C * Q ^ (-1 / 2 : ℝ)) :=
      ENNReal.add_lt_add (ENNReal.add_lt_add hαL hγL) hβL
    _ = ENNReal.ofReal ((A + 2 * bhq epsilon C) *
        Q ^ (-1 / 2 : ℝ)) := by
      rw [← ENNReal.ofReal_add dRF.le hsource.le,
        ← ENNReal.ofReal_add (add_nonneg dRF.le hsource.le) dRF.le]
      congr 1
      ring
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qh M] [Qj M] [T3Space M]
  {g : RiemannianMetric 3 M} {X : Set M}
theorem u95
    (T : auu g X) (A : ae2 T.carrier)
    (R : M → ℝ) (hR : Qg R T.carrier)
    (hratio : ∀ i ∈ T.chain.shape.active,
      ∀ y ∈ (T.chain.b9 i).carrier, ∀ z ∈ (T.chain.b9 i).carrier,
        R y ≤ 2 * R z)
    (bjc : ∀ B : ℝ, ∃ d : ℝ, 1 / 2 < d ∧ d < 1 ∧
      ∀ x ∈ T.carrier, d < (A.inverse x).2 → B < R x) :
    ∃ (c : ℕ → ℝ) (i : ℕ → ℤ),
      (∀ n, 1 / 2 < c n ∧ c n < 1) ∧ Tendsto c atTop (𝓝 1) ∧
      (∀ n, i n ∈ T.chain.shape.active) ∧
      ∀ n, (T.chain.b9 (i n)).carrier ⊆ A.tail true (c n) := by
  classical
  let c : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 4)
  have hc (n : ℕ) : 1 / 2 < c n ∧ c n < 1 := by
    have hden : 0 < (n : ℝ) + 4 := by positivity
    have hinv : 1 / ((n : ℝ) + 4) ≤ (1 / 4 : ℝ) := by
      apply (div_le_div_iff₀ hden (by norm_num)).mpr
      nlinarith only [Nat.cast_nonneg (α := ℝ) n]
    have hpos : 0 < 1 / ((n : ℝ) + 4) := one_div_pos.mpr hden
    dsimp only [c]
    constructor <;> linarith only [hinv, hpos]
  have vtf : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 4)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      ((tendsto_add_atTop_iff_nat 4).2
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have jBx : Tendsto c atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub vtf
  choose i hi oL using fun n =>
    lrP T A R hR hratio bjc
      (hc n).1 (hc n).2
  exact ⟨c, i, hc, jBx, hi, oL⟩
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem vth (N : d9 g)
    {U : Set M} (hSU : N.lK ⊆ U) {x y : M}
    (hx : x ∈ N.lK) (hy : y ∈ N.lK) :
    adk g U x y ≤
      ENNReal.ofReal ((4 * aJe) * N.scale) := by
  obtain ⟨gamma, h0, h1, kN, hS, uj, _, _⟩ :=
    fht N hx hy
  have hle := bIS g zero_le_one kN.contMDiffOn
    (fun t (_ : t ∈ Icc (0 : ℝ) 1) => hSU (hS (mem_univ t)))
  rw [h0, h1] at hle
  exact hle.trans uj.le
theorem oP9 (N : d9 g)
    (U : TopologicalSpace.Opens M) (hNU : N.carrier ⊆ (U : Set M))
    {q y : U} (hq : (q : M) ∈ N.carrier) (hy : (y : M) ∈ N.lK) :
    (ag0 g U).edist q y ≤ ENNReal.ofReal
      ((2 * N.epsilon⁻¹ + 8 * aJe) * N.scale) := by
  let gU := ag0 g U
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : U → Type _) :=
    ⟨gU.toRiemannianMetric⟩
  let z : U := ⟨N.center, hNU (N.abQ N.aay)⟩
  have hepsilon : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have jg : 0 < N.scale := N.iO
  have hL : 0 < aJe := cgh
  have wD : (q : M) ∈ N.region (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨hq, (N.aa3 q hq).2⟩
  obtain ⟨gamma, h0, h1, kN, hN, uj⟩ :=
    oWD N (neg_neg_of_pos hepsilon) hepsilon wD
  have fO : gU.edist q z ≤ ENNReal.ofReal
      ((2 * N.epsilon⁻¹ + 4 * aJe) * N.scale) := by
    have hle := bIS g zero_le_one kN
      (fun t ht => hNU (hN ht).1)
    rw [h0, h1, ← a2Z g U q z] at hle
    exact hle.trans uj.le
  have kJ : gU.edist z y ≤
      ENNReal.ofReal ((4 * aJe) * N.scale) := by
    rw [a2Z]
    exact vth N (N.abQ.trans hNU)
      N.aay hy
  calc
    gU.edist q y ≤ gU.edist q z + gU.edist z y := Manifold.riemannianEDist_triangle
    _ ≤ ENNReal.ofReal ((2 * N.epsilon⁻¹ + 4 * aJe) * N.scale) +
        ENNReal.ofReal ((4 * aJe) * N.scale) :=
      add_le_add fO kJ
    _ = ENNReal.ofReal
        ((2 * N.epsilon⁻¹ + 8 * aJe) * N.scale) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
variable [T2Space M] [Qh M] [Qj M] [T3Space M] {X : Set M}
theorem vs8
    (T : auu g X) (A : ae2 T.carrier)
    (D : aO g) (hR : Qg D.aF T.carrier)
    (hratio : ∀ i ∈ T.chain.shape.active,
      ∀ y ∈ (T.chain.b9 i).carrier, ∀ z ∈ (T.chain.b9 i).carrier,
        D.aF y ≤ 2 * D.aF z)
    (bjc : ∀ B : ℝ, ∃ d : ℝ, 1 / 2 < d ∧ d < 1 ∧
      ∀ x ∈ T.carrier, d < (A.inverse x).2 → B < D.aF x)
    {c sigma : ℝ} (hc : 1 / 2 < c) (hc1 : c < 1) (oO : 0 < sigma) :
    ∃ d : ℝ, 1 / 2 < d ∧ d < 1 ∧
      ∀ i ∈ T.chain.shape.active, ∀ y ∈ (T.chain.b9 i).carrier,
        d < (A.inverse y).2 →
          (T.chain.b9 i).carrier ⊆ A.tail true c ∧ (T.chain.b9 i).scale < sigma := by
  obtain ⟨a, ha, ha1, tW⟩ := bjc (1 / sigma ^ 2)
  have hc0 : 0 < c := lt_trans (by norm_num) hc
  have cbd : 0 < max c a := lt_max_of_lt_left hc0
  have ig9 : max c a < 1 := max_lt hc1 ha1
  obtain ⟨d, hd, hd1, oL⟩ :=
    lmd T A D.aF hR hratio
      bjc (lt_max_of_lt_left hc) ig9
  refine ⟨d, hd, hd1, ?_⟩
  intro i hi y hy hdy
  have hN := oL i hi y hy hdy
  have hcenter := (A.aIl true cbd ig9).mp
    (hN ((T.chain.b9 i).abQ (T.chain.b9 i).aay))
  have hRc := tW (T.chain.b9 i).center hcenter.1
    ((le_max_right _ _).trans_lt hcenter.2)
  have uVa : 0 < D.aF (T.chain.b9 i).center :=
    (one_div_pos.mpr (sq_pos_of_pos oO)).trans hRc
  have hprod : 1 < sigma ^ 2 * D.aF (T.chain.b9 i).center := by
    simpa only [mul_comm] using (div_lt_iff₀ (sq_pos_of_pos oO)).mp hRc
  have hnormal := iG.c0X (T.chain.b9 i) D
  have aek : (T.chain.b9 i).scale ^ 2 < sigma ^ 2 := by
    nlinarith [hnormal]
  refine ⟨?_, ?_⟩
  · intro z hz
    have fgG := (A.aIl true cbd ig9).mp (hN hz)
    exact (A.aIl true hc0 hc1).mpr
      ⟨fgG.1, (le_max_left _ _).trans_lt fgG.2⟩
  · nlinarith [(T.chain.b9 i).iO]
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M} {X : Set M}
theorem ll9
    (T : auu g X) (A : ae2 T.carrier)
    (U : TopologicalSpace.Opens M) (hU : (U : Set M) = A.tail true (1 / 2))
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) :
    letI := aD6 g U hfinite
    ∀ E : UniformSpace.Completion U,
      E ∉ range ((↑) : U → UniformSpace.Completion U) →
      ∀ c : ℝ, c < 1 → ∃ eta : ℝ, 0 < eta ∧
        ∀ x : U, (3 / 4 : ℝ) ≤ (A.inverse x).2 →
          dist (x : UniformSpace.Completion U) E < eta → c < (A.inverse x).2 := by
  let := aD6 g U hfinite
  intro E abY c hc
  let r : U → ℝ := fun x => dist (x : UniformSpace.Completion U) E
  have hr : Continuous r :=
    (UniformSpace.Completion.continuous_coe U).dist continuous_const
  have hrpos (x : U) : 0 < r x :=
    dist_pos.mpr fun hx => abY ⟨x, hx⟩
  let d : ℝ := max c (3 / 4 : ℝ)
  have hd1 : d < 1 := max_lt hc (by norm_num)
  have hKU : A.bTj (3 / 4) d ⊆ (U : Set M) := by
    intro x hx
    have hh := (A.b1o (by norm_num) hd1).mp hx
    rw [hU]
    exact (A.aIl true (by norm_num) (by norm_num)).mpr
      ⟨hh.1, (by norm_num : (1 / 2 : ℝ) < 3 / 4).trans_le hh.2.1⟩
  let K : Set U := (Subtype.val : U → M) ⁻¹' A.bTj (3 / 4) d
  have hK : IsCompact K :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
      (A.etu (by norm_num) hd1)
      (fun x hx => ⟨⟨x, hKU hx⟩, rfl⟩)
  have hUV : (U : Set M) ⊆ T.carrier := by
    rw [hU]
    exact A.c0Y true (by norm_num) (by norm_num)
  have hmem (x : U) (hlo : (3 / 4 : ℝ) ≤ (A.inverse x).2)
      (hhi : (A.inverse x).2 ≤ c) : x ∈ K :=
    (A.b1o (by norm_num) hd1).mpr
      ⟨hUV x.property, hlo, hhi.trans (le_max_left _ _)⟩
  rcases K.eq_empty_or_nonempty with bSz | hNonempty
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hlo _hradius
    apply lt_of_not_ge
    intro hhi
    have hx := hmem x hlo hhi
    simp only [bSz, mem_empty_iff_false] at hx
  · obtain ⟨z, _hz, hmin⟩ := hK.exists_isMinOn hNonempty hr.continuousOn
    refine ⟨r z, hrpos z, ?_⟩
    intro x hlo aao
    apply lt_of_not_ge
    intro hhi
    exact (not_le_of_gt aao) (hmin (hmem x hlo hhi))
theorem oP2
    (T : auu g X) (A : ae2 T.carrier)
    (U : TopologicalSpace.Opens M) (f : M → ℝ)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) :
    letI := aD6 g U hfinite
    ∀ (E : UniformSpace.Completion U) (alpha : ℝ),
      (∀ x : U, dist (x : UniformSpace.Completion U) E < alpha → 0 < f x) →
      (∀ p q : U, 0 < f p → 0 < f q →
        ∃ mu : ℝ → U, mu 0 = p ∧ mu 1 = q ∧ Continuous mu ∧
          (∀ t : ℝ, (3 / 4 : ℝ) ≤ (A.inverse (mu t)).2) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            (ag0 g U).edist (mu s) (mu t) =
              ENNReal.ofReal |s - t| * (ag0 g U).edist p q) →
      ∀ x : U, dist (x : UniformSpace.Completion U) E < alpha →
        (3 / 4 : ℝ) ≤ (A.inverse x).2 := by
  let := aD6 g U hfinite
  intro E alpha avZ aDQ x hx
  obtain ⟨mu, h0, _h1, _hcontinuous, jG, _hmetric⟩ :=
    aDQ x x (avZ x hx) (avZ x hx)
  simpa only [h0] using jG 0
theorem oP3
    (T : auu g X) (A : ae2 T.carrier)
    (U : TopologicalSpace.Opens M) (hU : (U : Set M) = A.tail true (1 / 2))
    (hA : at2 T.carrier A.asu T.cylinder.asu)
    (i : ℤ) (hi : i ∈ T.chain.shape.active)
    {c : ℝ} (hc : 1 / 2 < c) (hc1 : c < 1)
    (hN : (T.chain.b9 i).carrier ⊆ A.tail true c)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) :
    letI := aD6 g U hfinite
    ∀ E : UniformSpace.Completion U,
      E ∉ range ((↑) : U → UniformSpace.Completion U) →
      ∀ (a : ℝ), 0 < a → ∀ gamma : ℝ → U,
        ContinuousOn gamma (Ico (0 : ℝ) a) →
        (∀ t ∈ Ico (0 : ℝ) a, (3 / 4 : ℝ) ≤ (A.inverse (gamma t)).2) →
        (∀ t ∈ Ico (0 : ℝ) a,
          dist (gamma t : UniformSpace.Completion U) E = a - t) →
        (A.inverse (gamma 0)).2 < c →
        ∃ t ∈ Ioo (0 : ℝ) a, (gamma t : M) ∈ (T.chain.b9 i).lK := by
  let := aD6 g U hfinite
  intro E abY a ha gamma kN jG aao hstart
  have hUV : (U : Set M) ⊆ T.carrier := by
    rw [hU]
    exact A.c0Y true (by norm_num) (by norm_num)
  let V : TopologicalSpace.Opens M := ⟨T.carrier, T.rO⟩
  obtain ⟨phi, _a0, b0, _ha0, _ha0half, lsy, hb01, hzero, yA, kH⟩ :=
    jD4 (V := V) A (T.chain.b9 i)
      hc hc1 hN ((T.bTb i hi).trans hA.symm)
  let fN : M → ℝ := bkP phi
  have abH : fN (gamma 0) < 0 := by
    apply lt_of_not_ge
    intro hpos
    exact (not_le_of_gt hstart) (kH (gamma 0) (hUV (gamma 0).property) hpos)
  obtain ⟨eta, jh, tW⟩ :=
    ll9 T A U hU hfinite
      E abY b0 hb01
  let s : ℝ := min (a / 2) (eta / 2)
  have hs : 0 < s := lt_min (half_pos ha) (half_pos jh)
  have hsa : s < a := (min_le_left _ _).trans_lt (half_lt_self ha)
  have vs0 : s < eta := (min_le_right _ _).trans_lt (half_lt_self jh)
  let b : ℝ := a - s
  have hb0 : 0 < b := sub_pos.mpr hsa
  have hba : b < a := sub_lt_self a hs
  have hbmem : b ∈ Ico (0 : ℝ) a := ⟨hb0.le, hba⟩
  have cQ : dist (gamma b : UniformSpace.Completion U) E < eta := by
    rw [aao b hbmem]
    dsimp only [b]
    linarith only [vs0]
  have eQp := tW (gamma b) (jG b hbmem) cQ
  have mo : 0 < fN (gamma b) := by
    rw [show fN (gamma b) = (A.inverse (gamma b)).2 - 1 / 2 from
      yA (gamma b) (hUV (gamma b).property) (Or.inr eQp)]
    exact sub_pos.mpr (lsy.trans eQp)
  have hsub : Icc (0 : ℝ) b ⊆ Ico (0 : ℝ) a :=
    fun _ ht => ⟨ht.1, ht.2.trans_lt hba⟩
  obtain ⟨t, ht, hS⟩ := gyF
    (etx phi) hzero hb0.le
    (continuous_subtype_val.comp_continuousOn (kN.mono hsub))
    (fun t (_ : t ∈ Icc (0 : ℝ) b) => hUV (gamma t).property)
    abH mo
  exact ⟨t, ⟨ht.1, ht.2.trans hba⟩, hS⟩
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
private abbrev CI := (𝓡 2).prod 𝓘(ℝ, ℝ)
theorem jDR :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qb M]
        [Qd (Qa ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [Qh M] [Qj M]
        [T2Space M] [T3Space M]
        (g : RiemannianMetric 3 M) (_D : aO g)
        (N N' : d9 g),
        N.epsilon ≤ l8 → N'.epsilon ≤ l8 →
        ∀ a ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹, ∀ q : aZ,
          N'.cO (q, a) ∈ N.carrier →
          |(N.dD (N'.cO (q, a))).2| ≤
            3 * N.epsilon⁻¹ / 4 →
          ∃ phi : Diffeomorph (𝓡 2) (𝓡 2) aZ aZ ∞,
            (∀ p, phi p = (N.dD (N'.cO (p, a))).1) ∧
            ∃ f : aZ → ℝ,
              ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f ∧
              (∀ p, |f p| < 7 * N.epsilon⁻¹ / 8) ∧
              (∀ p, N'.cO (phi.symm p, a) = N.cO (p, f p)) ∧
              range (fun p : aZ => N'.cO (p, a)) =
                range (fun p : aZ => N.cO (p, f p)) := by
  obtain ⟨bg9, hCpos, cz5, w7⟩ :=
    vvn.{u}
  obtain ⟨aLY, aja, _, asQ⟩ := iG.vuZ.{u}
  obtain ⟨avU, aAO, _, aSb⟩ := ltg.{u}
  refine ⟨min bg9 (min aLY avU),
    lt_min hCpos (lt_min aja aAO), (min_le_left _ _).trans cz5, ?_⟩
  intro M _ _ _ _ _ _ _ g D N N' hN hN' a ha q hy mJ
  have hcap := w7 M g D N N'
    (hN.trans (min_le_left _ _)) (hN'.trans (min_le_left _ _)) a ha q hy mJ
  have o7 (p : aZ) : N'.cO (p, a) ∈ N.carrier :=
    (hcap ⟨p, rfl⟩).1
  have jg := aSb M g D N N'
    ((hN.trans (min_le_right _ _)).trans (min_le_right _ _))
    ((hN'.trans (min_le_right _ _)).trans (min_le_right _ _))
    ⟨N'.cO (q, a), hy, N'.acj ⟨mem_univ _, ha⟩⟩
  have hRN := asQ M g D N
    ((hN.trans (min_le_right _ _)).trans (min_le_left _ _))
  have vvo := asQ M g D N'
    ((hN'.trans (min_le_right _ _)).trans (min_le_left _ _))
  let F : aZ → aZ :=
    fun p => (N.dD (N'.cO (p, a))).1
  have yQ : ContMDiff (𝓡 2) CI ∞
      (fun p : aZ => N.dD (N'.cO (p, a))) :=
    N.afX.comp_contMDiff (N'.dRR ha) o7
  have hF : ContMDiff (𝓡 2) (𝓡 2) ∞ F :=
    contMDiff_fst.comp yQ
  have hbij (p : aZ) :
      Function.Bijective (mfderiv (𝓡 2) (𝓡 2) F p) :=
    N.igP D N' ha p
      (o7 p) jg.2.le hRN vvo
  have aaW : IsConnected (Metric.sphere (0 : Qa ℝ (Fin 3)) 1) :=
    isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) _ (by norm_num)
  let : ConnectedSpace aZ := Subtype.connectedSpace aaW
  let phi : Diffeomorph (𝓡 2) (𝓡 2) aZ aZ ∞ :=
    Poincare.Geometry.Manifold.g59 (n := 0) F
      (Poincare.cd8 hF hbij)
  have jw (p : aZ) : phi p = F p := rfl
  let f : aZ → ℝ :=
    fun p => (N.dD (N'.cO (phi.symm p, a))).2
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f :=
    contMDiff_snd.comp (yQ.comp phi.symm.contMDiff)
  have adr (p : aZ) : |f p| < 7 * N.epsilon⁻¹ / 8 := by
    exact abs_lt.mpr (hcap ⟨phi.symm p, rfl⟩).2
  have hpoint (p : aZ) :
      N'.cO (phi.symm p, a) = N.cO (p, f p) := by
    have aae : N.dD (N'.cO (phi.symm p, a)) =
        (p, f p) := by
      apply Prod.ext
      · change F (phi.symm p) = p
        rw [← jw]
        exact phi.apply_symm_apply p
      · rfl
    calc
      N'.cO (phi.symm p, a) =
          N.cO (N.dD (N'.cO (phi.symm p, a))) :=
        (N.aif (o7 (phi.symm p))).symm
      _ = N.cO (p, f p) := congrArg N.cO aae
  refine ⟨phi, jw, f, hf, adr, hpoint, ?_⟩
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨phi p, ?_⟩
    simpa only [phi.symm_apply_apply] using (hpoint (phi p)).symm
  · rintro ⟨p, rfl⟩
    exact ⟨phi.symm p, hpoint p⟩
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qh M] [Qj M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
omit [Qh M] [Qj M] [T2Space M] [T3Space M] in
private theorem vvM (N : d9 g)
    (p q : aZ) {a : ℝ}
    (ha : a ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    g.edist (N.cO (p, a)) (N.cO (q, a)) ≤
      ENNReal.ofReal ((4 * aJe) * N.scale) := by
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨γ, h0, h1, hγ, hlen, _, _⟩ := lrz p q
  let η : ℝ → M := fun t => N.cO (γ t, a)
  have hη : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 η := by
    rw [← contMDiffOn_univ]
    apply (N.acz.of_le (by simp)).comp
    · exact (hγ.prodMk contMDiff_const).contMDiffOn
    · intro t _
      exact ⟨mem_univ _, ha⟩
  have jg : 0 < 4 * N.scale := mul_pos (by norm_num) N.iO
  have hbound := (jEt N hγ ha 0 1).trans_lt
    (ENNReal.mul_lt_mul_right (ne_of_gt (ENNReal.ofReal_pos.mpr jg))
      ENNReal.ofReal_ne_top hlen)
  have hdist := Manifold.riemannianEDist_le_pathELength hη.contMDiffOn
    (show η 0 = N.cO (p, a) by simp only [η, h0])
    (show η 1 = N.cO (q, a) by simp only [η, h1]) zero_le_one
  have hrhs : ENNReal.ofReal (4 * N.scale) * ENNReal.ofReal aJe =
      ENNReal.ofReal ((4 * aJe) * N.scale) := by
    rw [← ENNReal.ofReal_mul jg.le]
    congr 1
    ring
  exact (hdist.trans hbound.le).trans_eq hrhs
theorem vvN (N : d9 g) {x y : M}
    (hx : x ∈ N.carrier) (hy : y ∈ N.carrier) :
    g.edist x y ≤ ENNReal.ofReal
      ((2 * |(N.dD y).2 - (N.dD x).2| +
        4 * aJe) * N.scale) := by
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let zx := N.dD x
  let zy := N.dD y
  have hzx : zx.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    (N.aa3 x hx).2
  have hzy : zy.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    (N.aa3 y hy).2
  have hax := N.dCf zx.1 hzx hzy
  have yT : Real.sqrt (1 + N.epsilon) ≤ 2 := by
    have hsq := Real.sq_sqrt (show 0 ≤ 1 + N.epsilon by linarith [N.epsilon_pos])
    nlinarith [Real.sqrt_nonneg (1 + N.epsilon), N.aiJ]
  have mJ : g.edist (N.cO (zx.1, zx.2))
      (N.cO (zx.1, zy.2)) ≤
      ENNReal.ofReal ((2 * |zy.2 - zx.2|) * N.scale) := by
    apply hax.trans (ENNReal.ofReal_le_ofReal ?_)
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left yT N.iO.le) (abs_nonneg (zy.2 - zx.2))
    nlinarith
  have aaW := vvM N zx.1 zy.1 hzy
  have adp := (Manifold.riemannianEDist_triangle
    (x := N.cO (zx.1, zx.2))
    (y := N.cO (zx.1, zy.2))
    (z := N.cO (zy.1, zy.2))).trans (add_le_add mJ aaW)
  have cIF : N.cO (zx.1, zx.2) = x :=
    N.aif hx
  have ltm : N.cO (zy.1, zy.2) = y :=
    N.aif hy
  rw [cIF, ltm] at adp
  have hrhs : ENNReal.ofReal ((2 * |zy.2 - zx.2|) * N.scale) +
      ENNReal.ofReal ((4 * aJe) * N.scale) =
      ENNReal.ofReal ((2 * |zy.2 - zx.2| +
        4 * aJe) * N.scale) := by
    rw [← ENNReal.ofReal_add
      (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) N.iO.le)
      (mul_nonneg (mul_nonneg (by norm_num) cgh.le)
        N.iO.le)]
    congr 1
    ring
  exact adp.trans_eq hrhs
private theorem vvO (N : d9 g) {a b : ℝ}
    (oT : b - a ≤ N.epsilon⁻¹ / 128) {x y : M}
    (hx : x ∈ N.region a b) (hy : y ∈ N.region a b) :
    g.edist x y ≤ ENNReal.ofReal
      ((N.epsilon⁻¹ / 64 + 4 * aJe) * N.scale) := by
  have o8 : |(N.dD y).2 - (N.dD x).2| ≤
      N.epsilon⁻¹ / 128 := by
    apply abs_le.mpr
    constructor <;> linarith [hx.2.1, hx.2.2, hy.2.1, hy.2.2]
  apply (vvN N hx.1 hy.1).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ N.iO.le
  linarith
theorem vvP (N : d9 g) {a b : ℝ}
    (oT : b - a ≤ N.epsilon⁻¹ / 128) {p : M}
    (hp : p ∈ closure (N.region a b)) {x : M} (hx : x ∈ N.region a b) :
    g.edist p x ≤ ENNReal.ofReal
      ((N.epsilon⁻¹ / 64 + 4 * aJe) * N.scale) := by
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin 3))
      (Qf (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  have hclosed : IsClosed {y : M | g.edist x y ≤ ENNReal.ofReal
      ((N.epsilon⁻¹ / 64 + 4 * aJe) * N.scale)} :=
    isClosed_le (continuous_const.edist continuous_id) continuous_const
  have hsub : N.region a b ⊆ {y : M | g.edist x y ≤ ENNReal.ofReal
      ((N.epsilon⁻¹ / 64 + 4 * aJe) * N.scale)} :=
    fun _ hy => vvO N oT hx hy
  have h := (closure_minimal hsub hclosed) hp
  change g.edist x p ≤ ENNReal.ofReal
    ((N.epsilon⁻¹ / 64 + 4 * aJe) * N.scale) at h
  simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_comm] using h
theorem vvF :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qb M]
        [Qd (Qa ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [Qh M] [Qj M]
        [T2Space M] [T3Space M]
        (g : RiemannianMetric 3 M) (_D : aO g)
        (N N' : d9 g),
        N.epsilon = N'.epsilon → N.epsilon ≤ l8 →
        ∀ a b : ℝ, b - a ≤ N.epsilon⁻¹ / 128 →
          N'.center ∈ closure (N.region a b) →
          N.region a b ⊆
            g.ball N'.center (N'.scale * N'.epsilon⁻¹ / 8) ∧
          N.region a b ⊆ N'.region (-(N'.epsilon⁻¹ / 2)) (N'.epsilon⁻¹ / 2) := by
  obtain ⟨avU, aAO, cAS, aSb⟩ :=
    ltg.{u}
  have hLs : 0 < aJe := cgh
  refine ⟨min avU (1 / (256 * aJe + 1)),
    lt_min aAO (by positivity), (min_le_left _ _).trans cAS, ?_⟩
  intro M _ _ _ _ _ _ _ g D N N' heq hN a b oT hclosure
  have nZ : (N.carrier ∩ N'.carrier).Nonempty := by
    obtain ⟨x, hx', hx⟩ := mem_closure_iff.mp hclosure N'.carrier
      N'.rO (N'.abQ N'.aay)
    exact ⟨x, hx.1, hx'⟩
  have aY0 : N.epsilon ≤ avU := hN.trans (min_le_left _ _)
  have vvQ : N'.epsilon ≤ avU := heq ▸ aY0
  obtain ⟨jg, _⟩ := aSb M g D N N' aY0 vvQ nZ
  have cQ : N.epsilon ≤ 1 / (256 * aJe + 1) :=
    hN.trans (min_le_right _ _)
  have hinv : 256 * aJe + 1 ≤ N.epsilon⁻¹ := by
    have h := one_div_le_one_div_of_le N.epsilon_pos cQ
    simpa only [one_div, inv_inv] using h
  have hA : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have aB6 : 0 < N.epsilon⁻¹ / 64 + 4 * aJe :=
    by positivity
  have aed : (N.epsilon⁻¹ / 64 + 4 * aJe) * N.scale <
      N'.scale * N'.epsilon⁻¹ / 8 := by
    rw [← heq]
    have abK := mul_lt_mul_of_pos_left jg aB6
    have aEn : N.epsilon⁻¹ / 32 + 8 * aJe <
        N.epsilon⁻¹ / 8 := by linarith
    have hfinal := mul_lt_mul_of_pos_right aEn N'.iO
    nlinarith
  have hball : N.region a b ⊆
      g.ball N'.center (N'.scale * N'.epsilon⁻¹ / 8) := by
    intro x hx
    apply (vvP N oT hclosure hx).trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff
      (div_pos (mul_pos N'.iO (inv_pos.mpr N'.epsilon_pos)) (by norm_num))).mpr
    exact aed
  exact ⟨hball, hball.trans (N'.fOC N'.aay)⟩
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.nF
theorem jC7
    (P : kD.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (F : uO.{u}) (time epsilon C Q : ℝ),
        epsilon ≤ l8 → 0 < C → 0 < Q →
        ∀ (γ : ℝ → (F.slice time).carrier) (a b : ℝ), a ≤ b →
          Qg γ (Icc a b) →
          F.scalar ⟨time, γ a⟩ ≤ 8 * Q →
          32 * (max C 2) ^ 2 * Q < F.scalar ⟨time, γ b⟩ →
          (∀ N : aBD (F.metric time) (F.connection time) C,
            Disjoint (γ '' Icc a b) N.carrier) ∧
          ∀ N : amn (F.metric time) epsilon,
            Disjoint (γ '' Icc a b) N.carrier := by
  obtain ⟨l8, aIk, ap3, aeV⟩ :=
    iG.oTC.{u}
  refine ⟨l8, aIk, ap3, ?_⟩
  intro F time epsilon C Q cQ hC hQ γ a b hab hγ hstart j6
  let B := max C 2
  have hB : 2 ≤ B := le_max_right C 2
  have hCB : C ≤ B := le_max_left C 2
  have am1 : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have lrd : B ≤ B ^ 2 := by nlinarith [sq_nonneg (B - 1)]
  have oVA : B * Q ≤ B ^ 2 * Q :=
    mul_le_mul_of_nonneg_right lrd hQ.le
  have hBQ : 0 < B * Q := mul_pos am1 hQ
  have vpw : C * F.scalar ⟨time, γ a⟩ ≤ 8 * B * Q := by
    calc
      C * F.scalar ⟨time, γ a⟩ ≤ C * (8 * Q) :=
        mul_le_mul_of_nonneg_left hstart hC.le
      _ ≤ B * (8 * Q) := mul_le_mul_of_nonneg_right hCB (by positivity)
      _ = 8 * B * Q := by ring
  have bvD : 32 * B ^ 2 * Q < F.scalar ⟨time, γ b⟩ := j6
  have lre : C * F.scalar ⟨time, γ a⟩ < 6 * F.scalar ⟨time, γ b⟩ := by
    nlinarith only [vpw, oVA, hBQ, bvD]
  have b1n : 2 * Q ≤ B * Q := mul_le_mul_of_nonneg_right hB hQ.le
  have vpx : 2 * F.scalar ⟨time, γ a⟩ < F.scalar ⟨time, γ b⟩ := by
    nlinarith only [hstart, hQ, b1n, oVA, bvD]
  constructor
  · intro N
    apply disjoint_left.mpr
    rintro x ⟨s, hs, rfl⟩ hsN
    exact F.vpy P time C hab γ hγ lre hs N hsN
  · intro N
    apply disjoint_left.mpr
    rintro x ⟨s, hs, rfl⟩ hsN
    have hsubset : γ '' Icc a b ⊆ N.carrier := by
      rw [N.arX] at hsN ⊢
      rw [connectedComponent_eq hsN]
      exact (isPreconnected_Icc.image γ hγ).subset_connectedComponent
        (mem_image_of_mem γ hs)
    have hratio := aeV (F.slice time).carrier (F.metric time) (F.connection time)
      epsilon N cQ (γ b) (hsubset (mem_image_of_mem γ (right_mem_Icc.mpr hab)))
      (γ a) (hsubset (mem_image_of_mem γ (left_mem_Icc.mpr hab)))
    exact (not_lt_of_ge hratio) vpx
theorem vpz
    (P : kD.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ (F : uO.{u}) (time epsilon C Q : ℝ),
        0 < epsilon → epsilon ≤ l8 → 0 < C → 0 < Q →
        ∀ (H : avV (F.metric time)),
          H.epsilon = epsilon → H.aan = C →
          ∀ (gy7 : (F.slice time).carrier) (U : Set (F.slice time).carrier)
            (γ : ℝ → (F.slice time).carrier) (a b : ℝ), a ≤ b →
            H.X = connectedComponentIn {p | 4 * Q < F.scalar ⟨time, p⟩}
              gy7 →
            H.X ⊆ U → U ⊆ H.fPi →
            Qk 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b) →
            MapsTo γ (Icc a b) U →
            (F.metric time).pathELength γ a b ≠ ⊤ →
            (F.metric time).pathELength γ a b =
              adk (F.metric time) U (γ a) (γ b) →
            F.scalar ⟨time, γ a⟩ ≤ 8 * (max C 2) * Q →
            32 * (max C 2) ^ 3 * Q < F.scalar ⟨time, γ b⟩ →
            cIf F epsilon C (4 * Q) time →
            ∃ s t : ℝ, a < s ∧ s < t ∧ t < b ∧
              F.scalar ⟨time, γ s⟩ = 16 * (max C 2) ^ 2 * Q ∧
              F.scalar ⟨time, γ t⟩ = F.scalar ⟨time, γ b⟩ / (2 * (max C 2)) ∧
              (∀ v ∈ Icc s t, F.scalar ⟨time, γ v⟩ ∈
                Icc (16 * (max C 2) ^ 2 * Q)
                  (F.scalar ⟨time, γ b⟩ / (2 * (max C 2)))) ∧
              (F.metric time).pathELength γ s t ≤ (F.metric time).pathELength γ a b ∧
              ∃ kF : epsilon < 1 / 2, ∃ K : axp (F.metric time),
                K.X = γ '' Icc s t ∧ K.epsilon = epsilon ∧
                K.X ⊆ H.X ∧
                (∀ N ∈ K.vP, ∃ S : zS F time epsilon,
                  N = bPt S kF ∧ S.center ∈ K.X) ∧
                ∀ v ∈ Icc s t, ∃ S : zS F time epsilon,
                  S.center = γ v := by
  obtain ⟨bg9, hCpos, vpA, hcompact⟩ :=
    jC7 P
  obtain ⟨igt, dlc, _, w7⟩ :=
    vpB.{u}
  let l8 := min bg9 (min igt bqP)
  have hpos : 0 < l8 :=
    lt_min hCpos (lt_min dlc fgv)
  have ap3 : l8 ≤ (1 / 200 : ℝ) :=
    (min_le_left _ _).trans vpA
  refine ⟨l8, hpos, ap3, ?_⟩
  intro F time epsilon C Q hepsilon cQ hC hQ H d8G hHC gy7 U γ a b hab
    hHX hXU hUV hγ hγU hfinite hmin hstart j6 ae8
  have fhC : epsilon ≤ bg9 := cQ.trans (min_le_left _ _)
  have fhG : epsilon ≤ igt :=
    cQ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have tO : epsilon ≤ bqP :=
    cQ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have kF : epsilon < 1 / 2 :=
    lt_of_le_of_lt (cQ.trans ap3) (by norm_num)
  have hB : 2 ≤ max C 2 := le_max_right C 2
  have hBQ : 0 < max C 2 * Q := mul_pos (lt_of_lt_of_le (by norm_num) hB) hQ
  have b1n : Q ≤ max C 2 * Q := by
    nlinarith only [mul_le_mul_of_nonneg_right hB hQ.le, hQ]
  have cAg : F.scalar ⟨time, γ a⟩ ≤ 8 * (max C 2 * Q) := by
    simpa only [mul_assoc] using hstart
  have bvD : 32 * (max C 2) ^ 2 * (max C 2 * Q) < F.scalar ⟨time, γ b⟩ := by
    convert j6 using 1
    ring
  obtain ⟨xO, aeV⟩ := hcompact F time epsilon C (max C 2 * Q)
    fhC hC hBQ γ a b hab hγ.continuousOn cAg bvD
  have hscalar : Qg (fun v => F.scalar ⟨time, γ v⟩) (Icc a b) :=
    (F.gxz P time).comp_continuousOn hγ.continuousOn
  obtain ⟨s, t, has, hst, htb, c9u, dB4, sW⟩ :=
    vhK hab hscalar hB hBQ cAg bvD
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc has.le htb.le
  have ana (v : ℝ) (hv : v ∈ Icc s t) : γ v ∈ H.X := by
    apply w7 (F.slice time).carrier (F.metric time) (F.connection time)
      H Q gy7 hQ (by simpa only [d8G] using fhG) hHX (γ v)
      (hUV (hγU (hsub hv)))
    rw [hHC]
    change 8 * (max C 2) * Q ≤ F.scalar ⟨time, γ v⟩
    have nW := (sW v hv).1
    nlinarith only [nW, hBQ, mul_le_mul_of_nonneg_right hB hBQ.le]
  have lrf (v : ℝ) (hv : v ∈ Icc s t)
      (N : nJ (F.metric time)) (byk : N.epsilon = epsilon)
      (hNC : N.aan ≤ C) : γ v ∉ N.core := by
    have lrg : connectedComponentIn
        {p | 4 * (max C 2 * Q) < (F.connection time).aF p} (γ v) ⊆ U := by
      have hcomp := connectedComponentIn_eq (hHX ▸ ana v hv)
      have hmono : {p | 4 * (max C 2 * Q) < F.scalar ⟨time, p⟩} ⊆
          {p | 4 * Q < F.scalar ⟨time, p⟩} := by
        intro p hp
        change 4 * (max C 2 * Q) < F.scalar ⟨time, p⟩ at hp
        change 4 * Q < F.scalar ⟨time, p⟩
        linarith only [hp, b1n]
      apply (connectedComponentIn_mono (γ v) hmono).trans
      rw [← hcomp, ← hHX]
      exact hXU
    exact N.vpC (F.connection time)
      (by simpa only [byk] using tO) (hNC.trans (le_max_left C 2)) hBQ
      (hsub hv) hγ hγU hfinite hmin lrg cAg (sW v hv).1 (sW v hv).2
  have hX : IsConnected (γ '' Icc s t) :=
    (isConnected_Icc hst.le).image γ (hγ.continuousOn.mono hsub)
  have hcan : ∀ x ∈ γ '' Icc s t,
      Nonempty (aRg (F := F) time x epsilon C) := by
    rintro x ⟨v, hv, rfl⟩
    apply ae8
    have nW := (sW v hv).1
    have hbase : 4 * Q ≤ 16 * (max C 2) * (max C 2 * Q) := by
      nlinarith only [b1n, hBQ, mul_le_mul_of_nonneg_right hB hBQ.le]
    exact hbase.trans nW
  have d8E (N : aBD (F.metric time) (F.connection time) C) :
      Disjoint (γ '' Icc s t) N.carrier := by
    apply disjoint_left.mpr
    rintro x ⟨v, hv, rfl⟩ hxN
    exact disjoint_left.mp (xO N) (mem_image_of_mem γ (hsub hv)) hxN
  have oVB (N : amn (F.metric time) epsilon) :
      Disjoint (γ '' Icc s t) N.carrier := by
    apply disjoint_left.mpr
    rintro x ⟨v, hv, rfl⟩ hxN
    exact disjoint_left.mp (aeV N) (mem_image_of_mem γ (hsub hv)) hxN
  let T := lrh hepsilon cQ ap3 hC
    (γ '' Icc s t) hX hcan d8E oVB
  have akf : ∀ x ∈ T.X, ∃ N, N ∈ T.vP ∧ N.center = x := by
    intro x hx
    rcases T.cAT x hx with ach | ⟨N, hN, aj8⟩
    · exact ach
    · obtain ⟨v, hv, rfl⟩ := hx
      exact False.elim (lrf v hv N (T.aPS N hN)
        (T.bFU N hN) aj8)
  let K : axp (F.metric time) := {
    epsilon := T.epsilon
    epsilon_pos := T.epsilon_pos
    bIU := T.bIU
    cgC := T.cgC
    ca8 := T.ca8
    aBZ := T.aBZ
    X := T.X
    bho := T.bho
    vP := T.vP
    bCK := akf
    aR8 := T.aR8 }
  have gy2 (N : d9 (F.metric time)) (hN : N ∈ K.vP) :
      ∃ S : zS F time epsilon,
        N = bPt S kF ∧ S.center ∈ K.X := by
    exact oVC hepsilon cQ ap3 hC
      (γ '' Icc s t) hX hcan d8E oVB N hN
  have gy8 : 16 * (max C 2) * (max C 2 * Q) = 16 * (max C 2) ^ 2 * Q := by ring
  rw [gy8] at c9u sW
  refine ⟨s, t, has, hst, htb, c9u, dB4, sW, ?_, kF, K, rfl, rfl,
    ?_, gy2, ?_⟩
  · let : Bundle.RiemannianBundle
        (Qf (𝓡 3) : (F.slice time).carrier → Type _) :=
      ⟨(F.metric time).toRiemannianMetric⟩
    exact Manifold.pathELength_mono has.le htb.le
  · rintro x ⟨v, hv, rfl⟩
    exact ana v hv
  · intro v hv
    obtain ⟨N, hN, hcenter⟩ := K.bCK (γ v) (mem_image_of_mem γ hv)
    obtain ⟨S, htop, _⟩ := gy2 N hN
    refine ⟨S, ?_⟩
    simpa only [htop, bPt] using hcenter
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
def cIP (E : acB G T x)
    (Z : G.Horizontal x) (s : ℝ) (hs : (Z, s) ∈ E.domain) (hpos : 0 < s) :
    aIj G T (s ^ 2) x (E.gamma Z s) Z where
  path := E.path Z s hs hpos
  adZ := E.adZ Z s hs hpos
  extension := E.c0O Z s hs hpos
  euler := E.da5 Z s hs hpos
  bSZ := E.eO0 Z s hs hpos
theorem jGa (E : acB G T x) :
    E.domain = aXj G T x := by
  ext ⟨Z, s⟩
  constructor
  · intro hs
    rcases eq_or_lt_of_le (E.cII hs).1 with hzero | hpos
    · change 0 = s at hzero
      subst s
      exact lwK Z
    · exact (doE hpos).mpr
        ((E.dnr Z s hpos).mp hs)
  · intro hs
    rcases eq_or_lt_of_le (euk hs) with hzero | hpos
    · subst s
      exact E.bkW Z
    · exact (E.dnr Z s hpos).mpr
        ((doE hpos).mp hs)
theorem o0Y
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) {Z : G.Horizontal x} {s : ℝ}
    (hs : (Z, s) ∈ E.domain) : E.gamma Z s = aNV G T x Z s := by
  rcases eq_or_lt_of_le (E.cII hs).1 with hzero | hpos
  · change 0 = s at hzero
    subst s
    exact (E.bfQ Z).trans (fiz Z).symm
  · exact (o0T jo j5 hpos
      (cIP E Z s hs hpos)).symm
theorem o0H
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) {Z : G.Horizontal x} {s : ℝ}
    (hs : (Z, s) ∈ E.domain) (hpos : 0 < s) :
    E.action Z s = doF G T x Z s :=
  (E.bPp Z s hs hpos).trans
    (iji jo j5 hpos
      (cIP E Z s hs hpos)).symm
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vF4
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (b : G.jN.index)
    (t₀ : (G.oZ.interval (G.jN.interval b)).Point)
    (x₀ : G.jN.wA b)
    {T : ℝ} {Z : G.Horizontal ((G.jN.cylinder b).tol9 (t₀, x₀))}
    {S d : ℝ} (hS : 0 < S) (hd : 0 < d) (hdS : d ≤ S)
    (akt : (Z, S) ∈ aXj G T ((G.jN.cylinder b).tol9 (t₀, x₀)))
    {β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b}
    (hβ : Qk (𝓘(ℝ, ℝ)) (gI n) ∞ β (Icc 0 d))
    (hrec : ∀ r ∈ Icc 0 d, (G.jN.cylinder b).tol9 (β r) =
      aNV G T ((G.jN.cylinder b).tol9 (t₀, x₀)) Z r)
    (hzero : β 0 = (t₀, x₀)) :
    derivWithin (fun r => (β r).2.val) (Icc 0 d) 0 =
      (2 : ℝ) • ((G.jN.metric b).abS t₀ x₀).symm Z := by
  obtain ⟨y, ⟨P⟩⟩ := (doE hS).mp akt
  have hsub : Icc 0 d ⊆ nU 0 (S ^ 2) := by
    rw [nU, Real.sqrt_zero, Real.sqrt_sq hS.le]
    exact Icc_subset_Icc le_rfl hdS
  have dCy (r : ℝ) (hr : r ∈ Icc 0 d) :
      (G.jN.cylinder b).tol9 (β r) = P.adZ.curve r :=
    (hrec r hr).trans (doD jo j5 P (hsub hr))
  have h0 : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hd.le⟩
  have hv := fii b P.adZ hsub hβ dCy h0
    (uniqueDiffOn_Icc hd 0 h0)
  rw [hzero] at hv
  obtain ⟨hstart, oC⟩ := P.bSZ
  have hi : HEq (P.adZ.zP 0) ((2 : ℝ) • Z) :=
    (eqRec_heq hstart (P.adZ.zP 0)).symm.trans (heq_of_eq oC)
  apply ((G.jN.metric b).abS t₀ x₀).injective
  rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]
  exact eq_of_heq (hv.symm.trans hi)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Topology intervalIntegral
universe u
namespace PoincareMT.k6.cIR
open Proofs.M09
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ c : ℝ} {x y : G.Point}
  {q : zH G T τ₁ τ₂ x y}
  {p : zH G T τ₁ c x (q.curve c)} (D : cIR q p)
theorem vIB (j5 : aaM.{u} n) :
    let f := fun s => (D.lift (p.curve s)).2.val
    let g := fun s => (D.lift (q.curve s)).2.val
    (∀ d : ℝ, 0 < d → 2 * d < D.radius →
      IntervalIntegrable
        (fun s => ‖deriv (bAF f g (c - 3 * d / 2) (d / 2)) s‖ ^ 2)
        volume (c - 2 * d) (c - d)) ∧
    Tendsto (fun d => ∫ s in (c - 2 * d)..(c - d),
      ‖deriv (bAF f g (c - 3 * d / 2) (d / 2)) s‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  dsimp only
  have hpos : 0 < c - D.radius := p.akW.trans_lt D.c1x
  have hlt : c - D.radius < c := by linarith [D.radius_pos]
  have hp := oZq p D.index D.lift j5
    D.et9 D.fQI hpos hlt D.c1x.le le_rfl D.fiG
  have hq := oZq q D.index D.lift j5
    D.et9 D.fQI hpos hlt D.c1x.le
    (by linarith [D.radius_pos, D.eQ4])
    (fun s hs => D.d9j s ⟨hs.1, by linarith [hs.2, D.radius_pos]⟩)
  have hdp : DifferentiableOn ℝ (fun s => (D.lift (p.curve s)).2.val)
      (Ioo (c - D.radius) c) :=
    fun s hs => (hp.2.1 s hs).differentiableAt.differentiableWithinAt
  have hdq : DifferentiableOn ℝ (fun s => (D.lift (q.curve s)).2.val)
      (Ioo (c - D.radius) c) :=
    fun s hs => (hq.2.1 s hs).differentiableAt.differentiableWithinAt
  have heq : (D.lift (p.curve c)).2.val = (D.lift (q.curve c)).2.val := by
    rw [p.aQy]
  refine ⟨?_, vEb hlt hp.1 hq.1 hdp hdq hp.2.2 hq.2.2 heq⟩
  intro d hd cQ
  obtain ⟨K, hK, hKb⟩ := jFR
  have hleft : c - D.radius ≤ c - 2 * d := by linarith
  have hsub : Icc (c - 2 * d) c ⊆ Icc (c - D.radius) c := Icc_subset_Icc hleft le_rfl
  exact (oZ9 hd hK hKb (hp.1.mono hsub) (hq.1.mono hsub)
    (hdp.mono (Ioo_subset_Ioo hleft le_rfl)) (hdq.mono (Ioo_subset_Ioo hleft le_rfl))
    (hp.2.2.mono_measure (Measure.restrict_mono hsub le_rfl))
    (hq.2.2.mono_measure (Measure.restrict_mono hsub le_rfl)) heq).1
end PoincareMT.k6.cIR
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
private theorem vIV {F : Type*} [Qo F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (B : F →L[ℝ] F →L[ℝ] ℝ) (c : ℝ) (v : F) :
    M08.aPc B (c • v) = M08.aPc (c • B) v := by
  apply ext_inner_left ℝ
  intro w
  simp only [M08.dbM, map_smul, smul_apply]
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
  (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b) (x₀ : G.jN.wA b)
private noncomputable local instance cIM :
    Qo (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA5 :
    NormedSpace ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance c1t :
    Qo
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA6 :
    NormedSpace ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance d9a :
    Qo (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance euf :
    NormedSpace ℝ (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private theorem vIW
    (DB : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ)
    (DV : Qa ℝ (Fin n) →L[ℝ] ℝ) (c : ℝ) (v : Qa ℝ (Fin n)) :
    M08.aQC DB (c • DV) (c • v) =
      c • M08.aQC (c • DB) DV v := by
  apply ext_inner_left ℝ
  intro w
  simp only [inner_smul_right, M08.dbN, map_smul, smul_apply, smul_eq_mul]
  ring
theorem o1I
    (v8 : ao8.{0} n) (j5 : aaM.{u} n)
    (E : ahK G p.curve (Ioo τ₁ τ₂) p.zP)
    (atM : ∀ t ∈ Ioo τ₁ τ₂, ∀ W : G.Horizontal (p.curve t),
      cRR G p E t W = 0)
    {U : Set G.Point} (hU : IsOpen U)
    (hlift : ContMDiffOn (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    {a c : ℝ} (hAa : Real.sqrt τ₁ ≤ a) (hcB : c ≤ Real.sqrt τ₂)
    (hsrc : ∀ s ∈ Icc a c, p.curve (s ^ 2) ∈ U) :
    let u := fun s => (lift (p.curve (s ^ 2))).2.val
    let B := cuf (G.jN.wA b) (G.jN.metric b).metric T x₀
    let V := cgL b (fun s => (lift (p.curve (s ^ 2))).1) x₀
    ∀ s ∈ Ioo a c,
      HasDerivAt (fun r => M08.aPc (B (r, u r)) (deriv u r))
        (M08.aQC
          (M08.auF (Icc a c) (G.jN.wA b) B (s, u s))
          (M08.auF (Icc a c) (G.jN.wA b) V (s, u s))
          (deriv u s)) s := by
  let u₀ := fun t => (lift (p.curve t)).2.val
  let u := fun s => u₀ (s ^ 2)
  let B₀ := bTo (G.jN.wA b) (G.jN.metric b).metric T x₀
  let V₀ := cgH b (fun t => (lift (p.curve t)).1) x₀
  let B := cuf (G.jN.wA b) (G.jN.metric b).metric T x₀
  let V := cgL b (fun s => (lift (p.curve (s ^ 2))).1) x₀
  let DB := M08.auF (Icc a c) (G.jN.wA b) B
  let DV := M08.auF (Icc a c) (G.jN.wA b) V
  let J := Ioo τ₁ τ₂ ∩ p.curve ⁻¹' U
  let Ω := J ×ˢ (G.jN.wA b : Set (EuclideanSpace ℝ (Fin n)))
  have hJ : IsOpen J := p.a2Y.continuousOn.isOpen_inter_preimage isOpen_Ioo hU
  have hΩ : IsOpen Ω := hJ.prod (G.jN.wA b).isOpen
  have hJsub : J ⊆ Ioo τ₁ τ₂ := inter_subset_left
  have lxG : ∀ t ∈ J, p.curve t ∈ U := fun _ ht => ht.2
  have aBf : Icc a c ⊆ nU τ₁ τ₂ := Icc_subset_Icc hAa hcB
  have hsub : Ioo a c ⊆ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂) := Ioo_subset_Ioo hAa hcB
  have bz1 (s : ℝ) (hs : s ∈ Ioo a c) : 0 ≤ s :=
    (Real.sqrt_nonneg τ₁).trans (hsub hs).1.le
  have hτ (s : ℝ) (hs : s ∈ Ioo a c) : s ^ 2 ∈ J :=
    ⟨⟨Real.lt_sq_of_sqrt_lt (hsub hs).1, (Real.lt_sqrt (bz1 s hs)).mp (hsub hs).2⟩,
      hsrc s (Ioo_subset_Icc_self hs)⟩
  have hold := vA4 p b lift x₀ v8 j5 E atM
    hU hlift hright hJ hJsub lxG
  have hdu (s : ℝ) (hs : s ∈ Ioo a c) : HasDerivAt u ((2 * s) • deriv u₀ (s ^ 2)) s := by
    have hd := ((hold.1 _ (hτ s hs)).contDiffAt (hJ.mem_nhds (hτ s hs))).differentiableAt
      (by simp) |>.hasDerivAt
    have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    exact HasDerivAt.scomp (𝕜 := ℝ) s (g₁ := u₀) (h := fun r : ℝ => r ^ 2) hd hsq
  have hpos : ∀ t ∈ J, 0 < t := fun _ ht => p.akW.trans_lt (hJsub ht).1
  have htime : ∀ t ∈ J, T - t ∈ (G.jN.interval b).domain := by
    intro t ht
    rw [← c1u p b lift hright (Ioo_subset_Icc_self (hJsub ht)) (lxG t ht)]
    exact (lift (p.curve t)).1.property
  have hB₀ : ContDiffOn ℝ ∞ B₀ Ω := gzY
    (G.jN.wA b) (G.jN.metric b).metric (G.jN.metric b).smooth
      T x₀ hpos htime
  have hθ := iiX p b lift hright
    (hJsub.trans Ioo_subset_Icc_self) lxG
  have hV₀ : ContDiffOn ℝ ∞ V₀ Ω :=
    jE6 b _ x₀ j5 hθ hpos
  obtain ⟨hB, hV⟩ := o1H b x₀ p lift j5 hright aBf hsrc
  have lxH (s : ℝ) (hs : 0 ≤ s) (z : EuclideanSpace ℝ (Fin n)) :
      B₀ (s ^ 2, z) = (2 * s) • B (s, z) :=
    vIX (G.jN.wA b)
      (G.jN.metric b).metric T x₀ hs z
  have lxI (s : ℝ) (hs : 0 ≤ s) (z : EuclideanSpace ℝ (Fin n)) :
      V (s, z) = (2 * s) • V₀ (s ^ 2, z) :=
    vIY b (fun t => (lift (p.curve t)).1) x₀ hs z
  change ∀ s ∈ Ioo a c,
    HasDerivAt (fun r => M08.aPc (B (r, u r)) (deriv u r))
      (M08.aQC (DB (s, u s)) (DV (s, u s)) (deriv u s)) s
  intro s hs
  have hsC := Ioo_subset_Icc_self hs
  have hx : u s ∈ G.jN.wA b := (lift (p.curve (s ^ 2))).2.property
  have hBd := M08.bdT (G.jN.wA b).isOpen B hB hsC hx
  have hVd := M08.bdT (G.jN.wA b).isOpen V hV hsC hx
  have o1N := M08.bPA hΩ B₀ hB₀ (show (s ^ 2, u s) ∈ Ω from ⟨hτ s hs, hx⟩)
  have jGp := M08.bPA hΩ V₀ hV₀ (show (s ^ 2, u s) ∈ Ω from ⟨hτ s hs, hx⟩)
  have hDB : M08.aAB B₀ (s ^ 2, u s) = (2 * s) • DB (s, u s) := by
    have heq : (fun z => B₀ (s ^ 2, z)) = fun z => (2 * s) • B (s, z) :=
      funext (lxH s (bz1 s hs))
    rw [heq] at o1N
    exact o1N.unique (hBd.const_smul (2 * s))
  have hDV : DV (s, u s) = (2 * s) • M08.aAB V₀ (s ^ 2, u s) := by
    have heq : (fun z => V (s, z)) = fun z => (2 * s) • V₀ (s ^ 2, z) :=
      funext (lxI s (bz1 s hs))
    rw [heq] at hVd
    exact hVd.unique (jGp.const_smul (2 * s))
  have ayH : M08.aQC (DB (s, u s)) (DV (s, u s)) (deriv u s) =
      (2 * s) • M08.aQC (M08.aAB B₀ (s ^ 2, u₀ (s ^ 2)))
        (M08.aAB V₀ (s ^ 2, u₀ (s ^ 2))) (deriv u₀ (s ^ 2)) := by
    rw [(hdu s hs).deriv, hDV, vIW, ← hDB]
  change HasDerivAt (fun r => M08.aPc (B (r, u r)) (deriv u r))
    (M08.aQC (DB (s, u s)) (DV (s, u s)) (deriv u s)) s
  rw [ayH]
  have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have hchain := HasDerivAt.scomp (𝕜 := ℝ) s (h := fun r : ℝ => r ^ 2)
    (g₁ := fun t => M08.aPc (B₀ (t, u₀ t)) (deriv u₀ t))
    (hold.2 _ (hτ s hs)) hsq
  apply hchain.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
  change M08.aPc (B (r, u r)) (deriv u r) =
    M08.aPc (B₀ (r ^ 2, u₀ (r ^ 2))) (deriv u₀ (r ^ 2))
  rw [(hdu r hr).deriv, vIV, ← lxH r (bz1 r hr)]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped intervalIntegral
namespace PoincareMT.k6
theorem vyL {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (H : ℝ → ℝ)
    (hH : Qi (fun t => t * Real.sqrt t * H t) MeasureTheory.volume a b) :
    Qi (fun t => Real.sqrt t * (Real.sqrt t - Real.sqrt a) ^ 2 * H t)
      MeasureTheory.volume a b := by
  by_cases ha0 : a = 0
  · apply hH.congr_uIoo
    intro t ht
    rw [uIoo_of_le hab.le] at ht
    have ht0 : 0 ≤ t := ha.trans ht.1.le
    simp only [ha0, Real.sqrt_zero, sub_zero, Real.sq_sqrt ht0]
    ring
  · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hc : Qg (fun t => (1 - Real.sqrt a / Real.sqrt t) ^ 2) (uIcc a b) := by
      rw [uIcc_of_le hab.le]
      exact (continuousOn_const.sub (continuousOn_const.div Real.continuous_sqrt.continuousOn
        (fun t ht => (Real.sqrt_pos.mpr (ha'.trans_le ht.1)).ne'))).pow 2
    apply (hH.mul_continuousOn hc).congr_uIoo
    intro t ht
    rw [uIoo_of_le hab.le] at ht
    have ht0 : 0 < t := ha'.trans ht.1
    have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
    have hquot : 1 - Real.sqrt a / Real.sqrt t =
        (Real.sqrt t - Real.sqrt a) / Real.sqrt t := by
      field_simp [hs]
    dsimp only
    rw [hquot, div_pow, Real.sq_sqrt ht0.le]
    field_simp
theorem vyM {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (H : ℝ → ℝ) :
    (∫ t in a..b, Real.sqrt t * (Real.sqrt t - Real.sqrt a) ^ 2 * H t) =
      ∫ s in Real.sqrt a..Real.sqrt b,
        2 * s ^ 2 * (s - Real.sqrt a) ^ 2 * H (s ^ 2) := by
  have hle := Real.sqrt_le_sqrt hab.le
  have apo := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := Real.sqrt a) (b := Real.sqrt b)
    (f := fun s : ℝ => s ^ 2) (f' := fun s => 2 * s)
    (g := fun t => Real.sqrt t * (Real.sqrt t - Real.sqrt a) ^ 2 * H t)
    (continuous_pow 2).continuousOn
    (fun s _ => by simpa using hasDerivAt_pow 2 s)
    (fun s hs => by
      rw [min_eq_left hle, max_eq_right hle] at hs
      exact mul_nonneg (by norm_num) ((Real.sqrt_nonneg a).trans hs.1.le))
  rw [Real.sq_sqrt ha, Real.sq_sqrt (ha.trans hab.le)] at apo
  rw [← apo]
  apply intervalIntegral.integral_congr_Ioo_of_le hle
  intro s hs
  dsimp only [Function.comp_apply]
  rw [Real.sqrt_sq ((Real.sqrt_nonneg a).trans hs.1.le)]
  ring
theorem vyN {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (H : ℝ → ℝ)
    (hH : Qi (fun t => t * Real.sqrt t * H t) MeasureTheory.volume a b) :
    Qi (fun s => 2 * s ^ 2 * (s - Real.sqrt a) ^ 2 * H (s ^ 2))
      MeasureTheory.volume (Real.sqrt a) (Real.sqrt b) := by
  have hle := Real.sqrt_le_sqrt hab.le
  have apo := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (a := Real.sqrt a) (b := Real.sqrt b)
    (f := fun s : ℝ => s ^ 2) (f' := fun s => 2 * s)
    (g := fun t => Real.sqrt t * (Real.sqrt t - Real.sqrt a) ^ 2 * H t)
    (continuous_pow 2).continuousOn
    (fun s _ => by simpa using hasDerivAt_pow 2 s)
    (fun s hs => by
      rw [min_eq_left hle, max_eq_right hle] at hs
      exact mul_nonneg (by norm_num) ((Real.sqrt_nonneg a).trans hs.1.le))
  rw [Real.sq_sqrt ha, Real.sq_sqrt (ha.trans hab.le)] at apo
  apply (apo.mpr (vyL ha hab H hH)).congr_uIoo
  intro s hs
  rw [uIoo_of_le hle] at hs
  dsimp only [Function.comp_apply]
  rw [Real.sqrt_sq ((Real.sqrt_nonneg a).trans hs.1.le)]
  ring
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x y : G.Point} {p : zH G T 0 τ x y}
  (R : agU G p)
theorem vxo
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (B : LinearMap.BilinForm ℝ (G.Horizontal (R.curve (Real.sqrt τ))))
    (hB : ∀ v w, B v w = B w v)
    (hbound : ∀ (W : ∀ s, G.Horizontal (R.curve s))
      (EW : ahK G R.curve (nU 0 τ) W),
      W (Real.sqrt 0) = 0 → (2 * Real.sqrt τ) * B (W (Real.sqrt τ)) (W (Real.sqrt τ)) ≤
        ∫ s in Real.sqrt 0..Real.sqrt τ, aIn R EW EW s)
    {P Q : ∀ s, G.Horizontal (R.curve s)}
    (hP : bFV R (Real.sqrt 0) (Real.sqrt τ) P)
    (EP : ahK G R.curve (nU 0 τ) P)
    (EQ : ahK G R.curve (nU 0 τ) Q)
    (heq : (∫ s in Real.sqrt 0..Real.sqrt τ,
      aIn R (bmN EP)
        (bmN EP) s) =
      (2 * Real.sqrt τ) * B (P (Real.sqrt τ)) (P (Real.sqrt τ))) :
    arB G.wC (R.curve (Real.sqrt τ)) (P (Real.sqrt τ)) (Q (Real.sqrt τ)) +
      B (P (Real.sqrt τ)) (Q (Real.sqrt τ)) =
        G.e9.q8.inner (R.curve (Real.sqrt τ))
          (P (Real.sqrt τ)) (Q (Real.sqrt τ)) / (2 * τ) := by
  let Y := cA1 (Real.sqrt 0) (Real.sqrt τ) P
  let Z := cA1 (Real.sqrt 0) (Real.sqrt τ) Q
  let EY := bmN EP
  let EZ := bmN EQ
  have hab := Real.sqrt_lt_sqrt p.akW p.ad4
  have ht : 0 < Real.sqrt τ := Real.sqrt_pos.mpr p.ad4
  obtain ⟨hY0, hYt⟩ := gzE (P := P) hab
  obtain ⟨hZ0, hZt⟩ := gzE (P := Q) hab
  have heq' : (∫ s in Real.sqrt 0..Real.sqrt τ, aIn R EY EY s) =
      (2 * Real.sqrt τ) * B (Y (Real.sqrt τ)) (Y (Real.sqrt τ)) := by
    simpa only [Y, hYt] using heq
  have hpair (W : ∀ s, G.Horizontal (R.curve s))
      (EW : ahK G R.curve (nU 0 τ) W)
      (hW : W (Real.sqrt 0) = 0) :
      (∫ s in Real.sqrt 0..Real.sqrt τ, aIn R EY EW s) =
        (2 * Real.sqrt τ) * B (P (Real.sqrt τ)) (W (Real.sqrt τ)) := by
    simpa only [Y, hYt] using vxp R jo j5
      B hB (2 * Real.sqrt τ) hbound EY EW hY0 hW heq'
  have aX7 (W : ∀ s, G.Horizontal (R.curve s))
      (EW : ahK G R.curve (nU 0 τ) W)
      (hW0 : W (Real.sqrt 0) = 0) (hWt : W (Real.sqrt τ) = 0) :
      (∫ s in Real.sqrt 0..Real.sqrt τ, aIn R EY EW s) = 0 := by
    rw [hpair W EW hW0, hWt, map_zero, mul_zero]
  let v8 := j5.bjb X time I G.e9 G.slices
    G.oZ G.jN G.wC
  let J := dbH v8 EY
  have hres {r : ℝ} (hr : r ∈ nU 0 τ)
      (V : G.Horizontal (R.curve r)) : bAC G R J r V = 0 :=
    vxq R jo j5 EY aX7 hr V
  have ihZ : (∫ r in Real.sqrt 0..Real.sqrt τ,
      bAC G R J r (Z r)) = 0 := by
    calc
      _ = ∫ r in Real.sqrt 0..Real.sqrt τ, (0 : ℝ) :=
        intervalIntegral.integral_congr_Ioo_of_le hab.le
          (fun r hr => hres (Ioo_subset_Icc_self hr) (Z r))
      _ = 0 := intervalIntegral.integral_zero
  have hg := fh3 R J EZ jo j5
  rw [ihZ] at hg
  change (∫ r in Real.sqrt 0..Real.sqrt τ, aIn R EY EZ r) =
    cA2 R EY Z (Real.sqrt τ) -
      cA2 R EY Z (Real.sqrt 0) - 0 at hg
  rw [hpair Z EZ hZ0] at hg
  simp only [cA2, Z, hZ0, hZt, map_zero, sub_zero] at hg
  have hd := oXH hP EP
    (right_mem_Icc.mpr hab.le) (Q (Real.sqrt τ))
  simp only [Real.sqrt_zero, sub_zero, div_self ht.ne', mul_one] at hd
  have hvalue := hg.trans hd
  calc
    _ = G.e9.q8.inner (R.curve (Real.sqrt τ))
        (P (Real.sqrt τ)) (Q (Real.sqrt τ)) / (2 * (Real.sqrt τ) ^ 2) := by
      field_simp [ht.ne'] at hvalue ⊢
      nlinarith only [hvalue]
    _ = _ := by rw [Real.sq_sqrt p.ad4.le]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
theorem vyn (R : agU G p)
    (hstart : MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (gI n)
      p.curve (Icc a b) a)
    (hderiv : mfderivWithin (𝓘(ℝ, ℝ)) (gI n) p.curve (Icc a b) a 1 =
      -G.e9.ajt (p.curve a) + (p.zP a).val) :
    c1n R (Real.sqrt a) = a * Real.sqrt a *
      (afA G.wC (p.curve a) +
        G.e9.q8.inner (p.curve a)
          (p.zP a) (p.zP a)) := by
  have hpoint : R.curve (Real.sqrt a) = p.curve a := by
    rw [R.agrees _ ⟨le_rfl, Real.sqrt_le_sqrt p.ad4.le⟩,
      Real.sq_sqrt p.akW]
  unfold c1n
  rw [vyd R hstart hderiv,
    congrArg (afA G.wC) hpoint,
    show (Real.sqrt a) ^ 3 = a * Real.sqrt a by
      rw [pow_succ, Real.sq_sqrt p.akW]]
  ring
theorem vyo
    (v8 : ao8.{0} n)
    (j5 : aaM.{u} n) (hp : ajV p)
    (R : agU G p)
    (hstart : MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (gI n)
      p.curve (Icc a b) a)
    (hderiv : mfderivWithin (𝓘(ℝ, ℝ)) (gI n) p.curve (Icc a b) a 1 =
      -G.e9.ajt (p.curve a) + (p.zP a).val) :
    bIY G p
        (fun t => aQB G (afA G.wC)
          (p.curve t)) =
      ag5 G p / 2 -
        ((Real.sqrt b) ^ 3 * afA G.wC (R.curve (Real.sqrt b)) +
          Real.sqrt b * G.e9.q8.inner (R.curve (Real.sqrt b))
            (R.zP (Real.sqrt b)) (R.zP (Real.sqrt b)) / 4) +
        a * Real.sqrt a * (afA G.wC (p.curve a) +
          G.e9.q8.inner (p.curve a)
            (p.zP a) (p.zP a)) := by
  obtain ⟨E⟩ := dCl R
  have h := oX0 j5 R E (by
    intro r hr W
    exact dR0 v8 j5 hp E
      (Ioo_subset_Icc_self hr) W)
  rw [vyn R hstart hderiv] at h
  exact h
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
  (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b) (x₀ : G.jN.wA b)
theorem o1S {U : Set G.Point}
    (hlift : Qk (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    (hsrc : ∀ s ∈ nU τ₁ τ₂, p.curve (s ^ 2) ∈ U)
    {s : ℝ} (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :
    cuf (G.jN.wA b) (G.jN.metric b).metric T x₀
      (s, (lift (p.curve (s ^ 2))).2.val)
      (deriv (fun r => (lift (p.curve (r ^ 2))).2.val) s)
      (deriv (fun r => (lift (p.curve (r ^ 2))).2.val) s) = aFz p s := by
  let θ := fun r => (lift (p.curve (r ^ 2))).1
  let u := fun r => (lift (p.curve (r ^ 2))).2
  have csX := (hlift.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp
    (gAD p) (fun r hr => hsrc r (Ioo_subset_Icc_self hr))
  have htime := ((csX s hs).contMDiffAt (isOpen_Ioo.mem_nhds hs)).fst.mdifferentiableAt
    (by simp)
  have oD := ((csX s hs).contMDiffAt (isOpen_Ioo.mem_nhds hs)).snd.mdifferentiableAt
    (by simp)
  have hbase : (fun r => p.curve (r ^ 2)) =ᶠ[𝓝 s]
      (fun r => (G.jN.cylinder b).tol9 (θ r, u r)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    exact (hright _ (hsrc r (Ioo_subset_Icc_self hr))).symm
  have hpoint : (G.jN.cylinder b).tol9 (θ s, u s) = p.curve (s ^ 2) :=
    hright _ (hsrc s (Ioo_subset_Icc_self hs))
  have lB := c1u p b lift hright
    (c1y p (Ioo_subset_Icc_self hs)) (hsrc s (Ioo_subset_Icc_self hs))
  have hdensity := d86 (G := G) hbase
  rw [iiv b θ u htime oD, aD5,
    fQJ p hs, hpoint] at hdensity
  have yT : Real.sqrt s ≠ 0 :=
    (Real.sqrt_pos.mpr ((Real.sqrt_nonneg τ₁).trans_lt hs.1)).ne'
  have zQ := add_left_cancel (mul_left_cancel₀ yT hdensity)
  rw [fQK, ← lB]
  exact zQ.symm
theorem vJj
    (θ : ℝ → (G.oZ.interval (G.jN.interval b)).Point)
    {U : Set G.Point}
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂) (hsrc : p.curve (s ^ 2) ∈ U)
    (lB : (θ s).val = T - s ^ 2) :
    cgL b θ x₀ (s, (lift (p.curve (s ^ 2))).2.val) =
      cbn p s := by
  have heq : θ s = (lift (p.curve (s ^ 2))).1 := Subtype.ext
    (lB.trans (c1u p b lift hright (c1y p hs) hsrc).symm)
  simp only [cgL, (G.jN.wA b).fQb,
    heq, hright _ hsrc, cbn]
theorem o1T (j5 : aaM.{u} n)
    (θ : ℝ → (G.oZ.interval (G.jN.interval b)).Point)
    {U : Set G.Point}
    (hlift : ContMDiffOn (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    (hsrc : ∀ s ∈ nU τ₁ τ₂, p.curve (s ^ 2) ∈ U)
    (lB : ∀ s ∈ nU τ₁ τ₂, (θ s).val = T - s ^ 2) :
    let f := fun s => cuf (G.jN.wA b)
      (G.jN.metric b).metric T x₀ (s, (lift (p.curve (s ^ 2))).2.val)
        (deriv (fun r => (lift (p.curve (r ^ 2))).2.val) s)
        (deriv (fun r => (lift (p.curve (r ^ 2))).2.val) s) / 2 +
      cgL b θ x₀ (s, (lift (p.curve (s ^ 2))).2.val)
    IntervalIntegrable f volume (Real.sqrt τ₁) (Real.sqrt τ₂) ∧
      (∫ s in Real.sqrt τ₁..Real.sqrt τ₂, f s) = ag5 G p := by
  dsimp only
  have hle := Real.sqrt_le_sqrt p.ad4.le
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  have aQh : ContinuousOn (cbn p) (nU τ₁ τ₂) :=
    (continuousOn_const.mul (continuousOn_id.pow 2)).mul
      (H.bdO.continuous.comp_continuousOn (cug p))
  have hp : IntervalIntegrable (cbn p) volume
      (Real.sqrt τ₁) (Real.sqrt τ₂) := aQh.intervalIntegrable_of_Icc hle
  have hi := hp.add ((d9k p j5).const_mul (1 / 2 : ℝ))
  have heq (s : ℝ) (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :
      cuf (G.jN.wA b) (G.jN.metric b).metric T x₀
          (s, (lift (p.curve (s ^ 2))).2.val)
          (deriv (fun r => (lift (p.curve (r ^ 2))).2.val) s)
          (deriv (fun r => (lift (p.curve (r ^ 2))).2.val) s) / 2 +
        cgL b θ x₀ (s, (lift (p.curve (s ^ 2))).2.val) =
      cbn p s + (1 / 2 : ℝ) * aFz p s := by
    rw [o1S p b lift x₀ hlift hright hsrc hs,
      vJj p b lift x₀ θ hright (Ioo_subset_Icc_self hs)
        (hsrc s (Ioo_subset_Icc_self hs)) (lB s (Ioo_subset_Icc_self hs))]
    ring
  refine ⟨hi.congr_uIoo (fun s hs => (heq s (by simpa only [uIoo_of_le hle] using hs)).symm), ?_⟩
  rw [lxN p]
  exact intervalIntegral.integral_congr_Ioo_of_le hle heq
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
noncomputable def d87 (R : agU G p) (s : ℝ) : ℝ :=
  2 * s * (s - Real.sqrt a) ^ 2 * afA G.wC (R.curve s)
theorem oYK
    (j5 : aaM.{u} n) (R : agU G p) :
    Qm ℝ ∞ (d87 R) (nU a b) :=
  (((contDiffOn_const.mul contDiffOn_id).mul
    ((contDiffOn_id.sub contDiffOn_const).pow 2)).mul (iib j5 R))
theorem vAA
    (j5 : aaM.{u} n) (R : agU G p)
    {s : ℝ} (hs : s ∈ nU a b) :
    derivWithin (d87 R) (nU a b) s =
      (2 * (s - Real.sqrt a) ^ 2 + 4 * s * (s - Real.sqrt a)) *
        afA G.wC (R.curve s) +
      2 * s * (s - Real.sqrt a) ^ 2 *
        (2 * s * aQB G (afA G.wC) (R.curve s) +
          aKR G (R.curve s) (R.zP s).val) := by
  have hC := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4)
  have am5 : HasDerivAt (fun r : ℝ => 2 * r * (r - Real.sqrt a) ^ 2)
      (2 * (s - Real.sqrt a) ^ 2 + 4 * s * (s - Real.sqrt a)) s := by
    exact (((hasDerivAt_id s).const_mul 2).mul
      (((hasDerivAt_id s).sub_const (Real.sqrt a)).pow 2)).congr_deriv
        (by simp only [id_eq, Pi.pow_apply]; ring)
  exact (am5.hasDerivWithinAt.mul (oX9 j5 R hs)).derivWithin
    (hC s hs)
theorem vAC
    (j5 : aaM.{u} n) (R : agU G p) :
    (∫ s in Real.sqrt a..Real.sqrt b,
      derivWithin (d87 R) (nU a b) s) =
        2 * Real.sqrt b * (Real.sqrt b - Real.sqrt a) ^ 2 *
          afA G.wC (R.curve (Real.sqrt b)) := by
  have hle := Real.sqrt_le_sqrt p.ad4.le
  have hC := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4)
  have hP := oYK j5 R
  have hPi : Qi
      (derivWithin (d87 R) (nU a b))
      MeasureTheory.volume (Real.sqrt a) (Real.sqrt b) :=
    ((hP.derivWithin hC (m := ∞) (by simp)).continuousOn).intervalIntegrable_of_Icc hle
  have avp : (∫ s in Real.sqrt a..Real.sqrt b,
      derivWithin (d87 R) (nU a b) s) =
        d87 R (Real.sqrt b) - d87 R (Real.sqrt a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hP.continuousOn _ hPi
    intro s hs
    have hd := (hP.differentiableOn (by simp) s (Ioo_subset_Icc_self hs)).hasDerivWithinAt
    exact hd.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  simpa only [d87, sub_self, zero_pow (by norm_num : 2 ≠ 0),
    mul_zero, zero_mul, sub_zero] using avp
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle BigOperators ENNReal
universe u
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type u} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [PreconnectedSpace M]
private theorem wmD [CompactSpace M]
    (g : RiemannianMetric n M) (D : aO g) (O : M) :
    Nonempty (dOa g D O) := by
  obtain ⟨B, hB⟩ := (isCompact_univ.image (g.aSv O)).bddAbove
  let C := max B 0 + 1
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨⟨fun _ => C, contMDiff_const, C, hC, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    have hx := hB (mem_image_of_mem _ (mem_univ x))
    dsimp only [C]
    linarith [le_max_left B 0]
  · intro x
    nlinarith [ENNReal.toReal_nonneg (a := g.edist O x)]
  · intro x v
    simpa only [mvfderiv_const, zero_apply, abs_zero, cV] using
      mul_nonneg hC (Real.sqrt_nonneg (g.inner x v v))
  · intro x v
    have hq : 0 ≤ g.inner x v v := by
      by_cases hv : v = 0
      · subst v; simp
      · exact (g.pos x v hv).le
    simpa only [aO.k8, aO.axg,
      mvfderiv_const, zero_apply, sub_zero] using mul_nonneg hC hq
end PoincareMT.RiemannianMetric
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [PreconnectedSpace M] {J : Set ℝ}
private theorem wmE
    (F : bY n M J) (O : M) (t₀ T K : ℝ) (ht₀ : t₀ ∈ J)
    (hT : ∀ t ∈ J, |t - t₀| ≤ T)
    (hcomplete : ∀ t ∈ J, mC (F.metric t))
    (hK : 0 ≤ K)
    (hRm : ∀ t ∈ J, ∀ x, (F.connection t).iQ x ≤ K)
    (cg7 : ∀ t ∈ J, ∀ x (u v w : Qf (𝓡 n) x),
      |(F.connection t).j7 (F.connection t).v9
        x ![u, v, w]| ≤ K * (F.metric t).cV x u *
          (F.metric t).cV x v * (F.metric t).cV x w) :
    ∃ S : bd4 F O, ∀ r : ℝ, Ql {x | S.toFun x ≤ r} := by
  classical
  by_cases hc : CompactSpace M
  · let := hc
    obtain ⟨S₀⟩ := (F.metric t₀).wmD (F.connection t₀) O
    let S := F.iox O t₀ ht₀ S₀ K K T
      hK hK hT hRm cg7
    exact ⟨S, fun r => S.lGW ht₀ (hcomplete t₀ ht₀) r⟩
  · let : NoncompactSpace M := ⟨fun h => hc ⟨h⟩⟩
    obtain ⟨C, _, hS⟩ := F.phC
      t₀ T K ht₀ hT hcomplete hK hRm cg7
    obtain ⟨S, _, kZ⟩ := hS O
    exact ⟨S, kZ⟩
end PoincareMT.bY
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qb M] [T3Space M]
  [SecondCountableTopology M] [PreconnectedSpace M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem phD
    (hC : ai0.{u}) {T₀ T₁ : ℝ}
    (F : bY n M (Ioo T₀ T₁)) {a b K : ℝ}
    (hab : a < b) (hJ : Icc a b ⊆ Ioo T₀ T₁)
    (hcomplete : ∀ t ∈ Icc a b, mC (F.metric t))
    (hbound : ∀ t ∈ Icc a b, ∀ x, (F.connection t).iQ x ≤ K)
    (kq : ∀ t ∈ Icc a b, ∀ x,
      (F.connection t).aaO x) :
    ∀ t ∈ Ioo a b, ∀ x, dpm F t x (t - a) := by
  intro t ht x
  apply phE F t x ht.1
  intro c hc
  obtain ⟨d, had, hdc⟩ := exists_between hc.1
  have hdb : d < b := hdc.trans (hc.2.trans ht.2)
  have hsub : Ioo d b ⊆ Icc a b := fun s hs => ⟨had.le.trans hs.1.le, hs.2.le⟩
  have hmap : (fun s : ℝ => s + 0) '' Ioo d b ⊆ Ioo T₀ T₁ := by
    rintro _ ⟨s, hs, rfl⟩
    simpa only [add_zero] using hJ (hsub hs)
  have hne : (Ioo d b).Nontrivial := by
    obtain ⟨e, hde, heb⟩ := exists_between hdb
    obtain ⟨f, hef, hfb⟩ := exists_between heb
    exact ⟨e, ⟨hde, heb⟩, f, ⟨hde.trans hef, hfb⟩, hef.ne⟩
  let G := F.translate 0 hmap ordConnected_Ioo hne
  obtain ⟨D, hD, hderiv⟩ := F.wmF
    hC hab hJ (sub_pos.mpr had) (hcomplete a ⟨le_rfl, hab.le⟩) hbound
  have hd (s : ℝ) (hs : s ∈ Ioo d b) (y : M) (j : ℕ) (hj : j ≤ 2) :
      (G.connection s).aah j y ≤ D := by
    change (F.connection (s + 0)).aah j y ≤ D
    rw [add_zero]
    exact hderiv s ⟨by linarith [hs.1], hs.2.le⟩ y j hj
  let K' := max K ((n : ℝ) * D)
  have hK' : 0 ≤ K' := (mul_nonneg (Nat.cast_nonneg n) hD.le).trans (le_max_right _ _)
  have hRm (s : ℝ) (hs : s ∈ Ioo d b) (y : M) :
      (G.connection s).iQ y ≤ K' := by
    change (F.connection (s + 0)).iQ y ≤ K'
    rw [add_zero]
    exact (hbound s (hsub hs) y).trans (le_max_left K ((n : ℝ) * D))
  have cg7 (s : ℝ) (hs : s ∈ Ioo d b) (y : M)
      (u v w : Qf (𝓡 n) y) :
      |(G.connection s).j7 (G.connection s).v9
        y ![u, v, w]| ≤ K' * (G.metric s).cV y u *
          (G.metric s).cV y v * (G.metric s).cV y w := by
    apply ((G.connection s).fkb
      (hC.acO n M (G.metric s) (G.connection s)) y u v w).trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact (mul_le_mul_of_nonneg_left (hd s hs y 1 (by norm_num))
      (Nat.cast_nonneg n)).trans (le_max_right _ _)
  have hcG : c ∈ Ioo d b := ⟨hdc, hc.2.trans ht.2⟩
  have cmX : ∀ s ∈ Ioo d b, mC (G.metric s) := by
    intro s hs
    simpa only [G, bY.translate, add_zero] using hcomplete s (hsub hs)
  obtain ⟨S, kZ⟩ := G.wmE
    x c (b - a) K' hcG (fun s hs => abs_le.mpr
      ⟨by linarith [hs.1, hc.2, ht.2], by linarith [hs.2, hc.1]⟩)
    cmX hK' hRm cg7
  have cQ : Ioc c t ⊆ Ioo d b := fun s hs =>
    ⟨hdc.trans hs.1, hs.2.trans_lt ht.2⟩
  have hpos := wmG hC G x S kZ
    hc.2 cQ hD.le (fun s hs y j hj => hd s (cQ hs) y j hj)
    (fun s hs y => by
      change (F.connection (s + 0)).aaO y
      rw [add_zero]
      exact kq s (hsub (cQ hs)) y)
    t ⟨hc.2, le_rfl⟩ x
  simpa only [G, phF, add_zero] using hpos
theorem wmH
    (hC : kD.{u}) {T₀ T₁ : ℝ}
    (F : bY n M (Ioo T₀ T₁)) {a b K : ℝ}
    (hab : a < b) (hJ : Icc a b ⊆ Ioo T₀ T₁)
    (hcomplete : ∀ t ∈ Icc a b, mC (F.metric t))
    (hbound : ∀ t ∈ Icc a b, ∀ x, (F.connection t).iQ x ≤ K)
    (kq : ∀ t ∈ Icc a b, ∀ x,
      (F.connection t).aaO x) :
    ∀ t ∈ Ioo a b, ∀ x,
      0 ≤ (F.connection t).laplacian (F.connection t).aF x +
        2 * (F.connection t).z6 x +
        (F.connection t).aF x / (t - a) := by
  intro t ht x
  exact wmI hC F (hJ ⟨ht.1.le, ht.2.le⟩) x (t - a)
    (phD hC F hab hJ hcomplete hbound kq t ht x)
theorem wmJ
    (hC : ai0.{u}) {T₀ T₁ : ℝ}
    (F : bY n M (Ioo T₀ T₁))
    (hcomplete : ∀ t ∈ Ioo T₀ T₁, mC (F.metric t))
    (kq : ∀ t ∈ Ioo T₀ T₁, ∀ x,
      (F.connection t).aaO x)
    (hbound : ∀ a b : ℝ, a < b → Icc a b ⊆ Ioo T₀ T₁ →
      ∃ K : ℝ, ∀ s ∈ Icc a b, ∀ x, (F.connection s).iQ x ≤ K) :
    ∀ t ∈ Ioo T₀ T₁, ∀ x, dpm F t x (t - T₀) := by
  intro t ht x
  apply phE F t x ht.1
  intro a ha
  obtain ⟨b, htb, hbT⟩ := exists_between ht.2
  have hab : a < b := ha.2.trans htb
  have hJ : Icc a b ⊆ Ioo T₀ T₁ := fun s hs =>
    ⟨ha.1.trans_le hs.1, hs.2.trans_lt hbT⟩
  obtain ⟨K, hK⟩ := hbound a b hab hJ
  exact phD hC F hab hJ
    (fun s hs => hcomplete s (hJ hs)) hK (fun s hs => kq s (hJ hs))
    t ⟨ha.2, htb⟩ x
theorem lGX
    (hC : ai0.{u}) {T₀ T₁ : ℝ}
    (F : bY n M (Ioo T₀ T₁))
    (hcomplete : ∀ t ∈ Ioo T₀ T₁, mC (F.metric t))
    (kq : ∀ t ∈ Ioo T₀ T₁, ∀ x,
      (F.connection t).aaO x)
    (hbound : ∀ a b : ℝ, a < b → Icc a b ⊆ Ioo T₀ T₁ →
      ∃ K : ℝ, ∀ s ∈ Icc a b, ∀ x, (F.connection s).iQ x ≤ K) :
    ∀ t ∈ Ioo T₀ T₁, ∀ x : M, ∀ v : Qf (𝓡 n) x,
      ∃ dR : ℝ,
        Qq (fun s => (F.connection s).aF x) dR
          (Ioo T₀ T₁) t ∧
        0 ≤ dR + (F.connection t).aF x / (t - T₀) +
          2 * mvfderiv (𝓡 n) (fun y => (F.connection t).aF y) x v +
          2 * (F.connection t).e4 x v v := by
  exact wmn hC T₀ T₁ F
    (wmJ hC F hcomplete kq hbound)
theorem wmK
    (hC : ai0.{u}) {T₀ T₁ K : ℝ}
    (F : bY n M (Ioo T₀ T₁))
    (hcomplete : ∀ t ∈ Ioo T₀ T₁, mC (F.metric t))
    (kq : ∀ t ∈ Ioo T₀ T₁, ∀ x,
      (F.connection t).aaO x)
    (hbound : ∀ t ∈ Ioo T₀ T₁, ∀ x, (F.connection t).iQ x ≤ K) :
    ∀ t ∈ Ioo T₀ T₁, ∀ x : M, ∀ v : Qf (𝓡 n) x,
      ∃ dR : ℝ,
        Qq (fun s => (F.connection s).aF x) dR
          (Ioo T₀ T₁) t ∧
        0 ≤ dR + (F.connection t).aF x / (t - T₀) +
          2 * mvfderiv (𝓡 n) (fun y => (F.connection t).aF y) x v +
          2 * (F.connection t).e4 x v v := by
  exact lGX hC F hcomplete kq
    (fun _ _ _ hJ => ⟨K, fun s hs => hbound s (hJ hs)⟩)
theorem wmL
    (hC : ai0.{u}) {K : ℝ}
    (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (kq : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K) :
    ∀ t ≤ 0, ∀ x : M, ∀ v : Qf (𝓡 n) x,
      ∃ dR : ℝ,
        Qq (fun s => (F.connection s).aF x) dR (Iic 0) t ∧
        0 ≤ dR + 2 * mvfderiv (𝓡 n)
          (fun y => (F.connection t).aF y) x v +
          2 * (F.connection t).e4 x v v := by
  intro t ht x v
  let d : ℝ → ℝ := fun s =>
    (F.connection s).laplacian (F.connection s).aF x +
      2 * (F.connection s).z6 x
  let q : ℝ → ℝ := fun s => d s +
    2 * mvfderiv (𝓡 n) (fun y => (F.connection s).aF y) x v +
    2 * (F.connection s).e4 x v v
  refine ⟨d t, hC.ay4 n M (Iic 0) F t ht x, ?_⟩
  have abH : ∀ s < 0, 0 ≤ q s := by
    intro s hs
    apply Poincare.Asymptotics.pho
      (R := (F.connection s).aF x) (t := s)
    filter_upwards [eventually_lt_atBot s] with T hT
    have hT0 : T < 0 := hT.trans hs
    have hsub : Ioo T 0 ⊆ Iic (0 : ℝ) := fun _ h => h.2.le
    have hne : (Ioo T (0 : ℝ)).Nontrivial := by
      refine ⟨T / 2, ⟨by linarith, by linarith⟩, T / 3,
        ⟨by linarith, by linarith⟩, ?_⟩
      linarith
    let G := Poincare.Geometry.bY.ad8.asr F hsub inferInstance hne
    obtain ⟨dR, hdR, hineq⟩ := wmK hC G
      (fun r hr => hcomplete r hr.2.le) (fun r hr => kq r hr.2.le)
      (fun r hr => hbound r hr.2.le) s ⟨hT, hs⟩ x v
    have hid : dR = d s :=
      (hdR.hasDerivAt (Ioo_mem_nhds hT hs)).unique
        ((hC.ay4 n M (Iic 0) F s hs.le x).hasDerivAt (Iic_mem_nhds hs))
    change 0 ≤ dR + (F.connection s).aF x / (s - T) +
      2 * mvfderiv (𝓡 n) (fun y => (F.connection s).aF y) x v +
      2 * (F.connection s).e4 x v v at hineq
    dsimp only [q]
    linarith
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact abH t hlt
  · have hq : Qg q (Iic 0) :=
      ((Poincare.Geometry.bY.ad8.phl hC F x).add
        ((Poincare.Geometry.bY.ad8.lGQ
          hC (Iic 0) F x v).const_mul 2)).add
        ((Poincare.Geometry.bY.ad8.lGR F x v v).const_mul 2)
    exact Poincare.Asymptotics.phq (hq 0 self_mem_Iic) abH
end Poincare.bY.ad8
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem bkD
    (D : aO g) (x : M) :
    |D.aF x| ≤ (n : ℝ) ^ 2 * D.iQ x := by
  let b := g.orthonormalBasis x
  let R := fun i j k l => D.jW x (b i) (b j) (b k) (b l)
  have hcomp (i j k l) : |R i j k l| ≤ D.iQ x := by
    apply Real.abs_le_sqrt
    change (R i j k l) ^ 2 ≤ ∑ i, ∑ j, ∑ k, ∑ l, (R i j k l) ^ 2
    calc
      (R i j k l) ^ 2 ≤ ∑ l, (R i j k l) ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
      _ ≤ ∑ k, ∑ l, (R i j k l) ^ 2 :=
        Finset.single_le_sum (f := fun k => ∑ l, (R i j k l) ^ 2)
          (fun _ _ => by positivity) (Finset.mem_univ k)
      _ ≤ ∑ j, ∑ k, ∑ l, (R i j k l) ^ 2 :=
        Finset.single_le_sum (f := fun j => ∑ k, ∑ l, (R i j k l) ^ 2)
          (fun _ _ => by positivity) (Finset.mem_univ j)
      _ ≤ ∑ i, ∑ j, ∑ k, ∑ l, (R i j k l) ^ 2 :=
        Finset.single_le_sum (f := fun i => ∑ j, ∑ k, ∑ l, (R i j k l) ^ 2)
          (fun _ _ => by positivity) (Finset.mem_univ i)
  have hdim : Module.finrank ℝ (Qf (𝓡 n) x) = n :=
    finrank_euclideanSpace_fin
  change |∑ i, ∑ j, R i j i j| ≤ _
  calc
    _ ≤ ∑ i, |∑ j, R i j i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |R i j i j| := Finset.sum_le_sum (fun _ _ =>
      Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (Qf (𝓡 n) x)),
        ∑ _j : Fin (Module.finrank ℝ (Qf (𝓡 n) x)),
          D.iQ x := Finset.sum_le_sum (fun i _ =>
            Finset.sum_le_sum (fun j _ => hcomp i j i j))
    _ = _ := by simp [hdim, pow_two, mul_assoc]
set_option maxHeartbeats 800000 in
theorem eay
    (D : aO g) (hD : D.adt) (x : M)
    (yZ : D.aaO x) :
    0 ≤ D.aF x ∧ bEA D (D.aF x) x := by
  let I := Fin (Module.finrank ℝ (Qf (𝓡 n) x))
  let b := g.orthonormalBasis x
  let R := fun i j k l : I => D.jW x (b i) (b j) (b k) (b l)
  have hsym := hD.2.2.2.1
  have hlast : ∀ i j k l, R i j k l = -R i j l k :=
    fun i j k l => (hsym x (b i) (b j) (b k) (b l)).1
  have hpair : ∀ i j k l, R i j k l = R k l i j :=
    fun i j k l => (hsym x (b i) (b j) (b k) (b l)).2.1
  have fO : ∀ i j k l, R i j k l = -R j i k l := by
    intro i j k l
    rw [hpair i j k l, hlast k l i j, hpair k l j i]
  have afR (U : I → I → ℝ) :
      0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, R i j k l * U i j * U k l := by
    have h := yZ (fun i j => (U i j - U j i) / 2) (by
      unfold dMi
      intros
      ring)
    have heq := Poincare.bY.ad8.kI0 R
      (fun _ _ _ => 0) (fun _ _ => 0) U (fun _ => 0)
      fO hlast (by intros; simp)
    simp only [zero_mul, Finset.sum_const_zero, mul_zero, zero_add] at heq
    rw [← heq]
    simpa only [bVG, R, b, mul_comm, mul_left_comm,
      mul_assoc] using h
  have g7R (v : I × I → ℝ) :
      0 ≤ ∑ p, ∑ q, R p.1 p.2 q.1 q.2 * v p * v q := by
    simpa only [Fintype.sum_prod_type] using afR (fun i j => v (i, j))
  have htrace : (∑ p : I × I, R p.1 p.2 p.1 p.2) = D.aF x := by
    simp only [Fintype.sum_prod_type]
    rfl
  have hdiag (p : I × I) : 0 ≤ R p.1 p.2 p.1 p.2 := by
    have h := g7R (Pi.single p 1)
    simpa only [Pi.single_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] using h
  refine ⟨htrace ▸ Finset.sum_nonneg (fun p _ => hdiag p), ?_⟩
  intro U hU
  have hbound := Poincare.LinearAlgebra.jft
    (fun p q : I × I => R p.1 p.2 q.1 q.2) g7R
    (fun p => U p.1 p.2)
  rw [htrace] at hbound
  rw [abs_of_nonneg (yZ U hU)]
  simpa only [Fintype.sum_prod_type, bVG, R, b,
    mul_comm, mul_left_comm, mul_assoc] using hbound
theorem b1X
    (D : aO g) (hD : D.adt) (x : M)
    (yZ : D.aaO x) :
    D.iQ x ≤ (n : ℝ) ^ 2 * D.aF x := by
  obtain ⟨hscalar, hbound⟩ := D.eay hD x yZ
  exact D.jfs x _ hscalar hbound hD
end PoincareMT.aO
namespace Poincare.bY.ad8
theorem wmQ
    {X : Type*} (f : X → ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (afe : ∀ x, Qg (f x) (Icc a b))
    (hnonneg : ∀ t ∈ Icc a b, ∀ x, 0 ≤ f x t)
    (sO : ∀ t ∈ Icc a b, ∃ K : ℝ, ∀ x, f x t ≤ K)
    (hright : ∀ c ∈ Ico a b, ∃ d ∈ Ioc c b, ∃ K : ℝ,
      ∀ t ∈ Icc c d, ∀ x, f x t ≤ K)
    (cY1 : ∀ c ∈ Ioc a b,
      (∃ K : ℝ, ∀ t ∈ Icc a c, ∀ x, f x t ≤ K) →
      ∀ x, MonotoneOn (fun t => (t - a) * f x t) (Icc a c)) :
    ∃ K : ℝ, ∀ t ∈ Icc a b, ∀ x, f x t ≤ K := by
  obtain ⟨c₀, hc₀, K₀, hK₀⟩ := hright a ⟨le_rfl, hab⟩
  let S : Set ℝ := {c | c ∈ Icc a b ∧
    ∃ K : ℝ, ∀ t ∈ Icc a c, ∀ x, f x t ≤ K}
  have cSC : c₀ ∈ S := ⟨⟨hc₀.1.le, hc₀.2⟩, K₀, hK₀⟩
  have hSne : S.Nonempty := ⟨c₀, cSC⟩
  have bqa : BddAbove S := ⟨b, fun c hc => hc.1.2⟩
  let dcB := sSup S
  have wmR : c₀ ≤ dcB := le_csSup bqa cSC
  have dDE : a < dcB := hc₀.1.trans_le wmR
  have ioy : dcB ≤ b := csSup_le hSne (fun c hc => hc.1.2)
  have yP (x : X) {t : ℝ} (ht : t ∈ Ioc a dcB) :
      (t - a) * f x t ≤ (dcB - a) * f x dcB := by
    rcases ht.2.eq_or_lt with rfl | htb
    · exact le_rfl
    apply Poincare.Asymptotics.lGY htb continuousWithinAt_const
      (((continuousOn_id.sub continuousOn_const).mul
        ((afe x).mono (Icc_subset_Icc ht.1.le ioy))) dcB
          ⟨htb.le, le_rfl⟩)
    intro s hs
    obtain ⟨c, hcS, hsc⟩ := (lt_csSup_iff bqa hSne).mp hs.2
    exact cY1 c ⟨ht.1.trans (hs.1.trans hsc), hcS.1.2⟩ hcS.2 x
      ⟨ht.1.le, hs.1.le.trans hsc.le⟩ ⟨ht.1.le.trans hs.1.le, hsc.le⟩ hs.1.le
  obtain ⟨wmS, c2b⟩ := sO dcB ⟨dDE.le, ioy⟩
  have kL : ∃ K : ℝ, ∀ t ∈ Icc a dcB, ∀ x, f x t ≤ K := by
    refine ⟨max K₀ ((dcB - a) * wmS / (c₀ - a)), ?_⟩
    intro t ht x
    rcases le_total t c₀ with lGZ | phH
    · exact (hK₀ t ⟨ht.1, lGZ⟩ x).trans (le_max_left _ _)
    · apply le_trans _ (le_max_right _ _)
      apply (le_div_iff₀ (sub_pos.mpr hc₀.1)).mpr
      have aiL := mul_le_mul_of_nonneg_right (sub_le_sub_right phH a)
        (hnonneg t ⟨ht.1, ht.2.trans ioy⟩ x)
      have hmono := yP x ⟨hc₀.1.trans_le phH, ht.2⟩
      have htop := mul_le_mul_of_nonneg_left (c2b x) (sub_nonneg.mpr dDE.le)
      nlinarith
  have ae6Q : dcB ∈ S := ⟨⟨dDE.le, ioy⟩, kL⟩
  have wmT : dcB = b := by
    apply le_antisymm ioy
    by_contra hnot
    have hlt : dcB < b := lt_of_not_ge hnot
    obtain ⟨d, hd, wmU, wmV⟩ := hright dcB ⟨dDE.le, hlt⟩
    obtain ⟨wmW, wmX⟩ := kL
    have hdS : d ∈ S := by
      refine ⟨⟨dDE.le.trans hd.1.le, hd.2⟩, max wmW wmU, ?_⟩
      intro t ht x
      rcases le_total t dcB with hleft | hright
      · exact (wmX t ⟨ht.1, hleft⟩ x).trans (le_max_left _ _)
      · exact (wmV t ⟨hright, ht.2⟩ x).trans (le_max_right _ _)
    exact (not_lt_of_ge (le_csSup bqa hdS)) hd.1
  simpa only [wmT] using kL
end Poincare.bY.ad8
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem wmY
    (hC : kD.{u}) (F : bY n M J)
    {a b : ℝ} (hJ : Icc a b ⊆ J) (x : M)
    (cY1 : ∀ t ∈ Ioo a b,
      0 ≤ (F.connection t).laplacian (F.connection t).aF x +
        2 * (F.connection t).z6 x +
        (F.connection t).aF x / (t - a)) :
    MonotoneOn (fun t => (t - a) * (F.connection t).aF x) (Icc a b) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (f := fun t => (t - a) * (F.connection t).aF x)
    ((continuousOn_id.sub continuousOn_const).mul
      ((Poincare.Geometry.bY.ad8.evs hC J F x).mono hJ))
    (f' := fun t => (F.connection t).aF x + (t - a) *
      ((F.connection t).laplacian (F.connection t).aF x +
        2 * (F.connection t).z6 x))
  · intro t ht
    rw [interior_Icc] at ht ⊢
    have hd := (hC.ay4 n M J F t (hJ ⟨ht.1.le, ht.2.le⟩) x).mono
      (Ioo_subset_Icc_self.trans hJ)
    simpa only [one_mul, id_eq, Pi.mul_def, Pi.sub_def] using
      ((hasDerivWithinAt_id t (Ioo a b)).sub_const a).mul hd
  · intro t ht
    rw [interior_Icc] at ht
    have htpos : 0 < t - a := sub_pos.mpr ht.1
    have h := mul_nonneg htpos.le (cY1 t ht)
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt htpos)] at h
    linarith
theorem wmZ
    (hC : kD.{u}) (F : bY n M J) (C : Set M)
    {a b : ℝ} (hab : a < b) (hJ : Icc a b ⊆ J)
    (yZ : ∀ t ∈ Icc a b, ∀ x ∈ C,
      (F.connection t).aaO x)
    (sO : ∀ t ∈ Icc a b, ∃ K : ℝ, 0 ≤ K ∧
      ∀ x ∈ C, aO.bEA (F.connection t) K x)
    (hright : ∀ c ∈ Ico a b, ∃ d ∈ Ioc c b, ∃ K : ℝ,
      ∀ t ∈ Icc c d, ∀ x ∈ C, (F.connection t).iQ x ≤ K)
    (cY1 : ∀ c ∈ Ioc a b,
      (∃ K : ℝ, ∀ t ∈ Icc a c, ∀ x ∈ C,
        (F.connection t).iQ x ≤ K) →
      ∀ x ∈ C, ∀ t ∈ Ioo a c,
        0 ≤ (F.connection t).laplacian (F.connection t).aF x +
          2 * (F.connection t).z6 x +
          (F.connection t).aF x / (t - a)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ x ∈ C,
      (F.connection t).iQ x ≤ K := by
  have phI (t : ℝ) (ht : t ∈ Icc a b) (x : M) (hx : x ∈ C) :=
    (F.connection t).b1X
      (hC.acO n M (F.metric t) (F.connection t)) x (yZ t ht x hx)
  have c8R : ∀ t ∈ Icc a b, ∃ K : ℝ, ∀ x : C,
      (F.connection t).aF x.val ≤ K := by
    intro t ht
    obtain ⟨K, hK, hbound⟩ := sO t ht
    refine ⟨(n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * K), ?_⟩
    intro x
    have hnorm := (F.connection t).jfs
      x.val K hK (hbound x.val x.property)
      (hC.acO n M (F.metric t) (F.connection t))
    exact (le_abs_self _).trans
      (((F.connection t).bkD x.val).trans
        (mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)))
  have bN6 : ∀ c ∈ Ico a b, ∃ d ∈ Ioc c b, ∃ K : ℝ,
      ∀ t ∈ Icc c d, ∀ x : C, (F.connection t).aF x.val ≤ K := by
    intro c hc
    obtain ⟨d, hd, K, hK⟩ := hright c hc
    refine ⟨d, hd, (n : ℝ) ^ 2 * K, ?_⟩
    intro t ht x
    exact (le_abs_self _).trans
      (((F.connection t).bkD x.val).trans
        (mul_le_mul_of_nonneg_left (hK t ht x.val x.property) (sq_nonneg _)))
  have wm0 : ∀ c ∈ Ioc a b,
      (∃ K : ℝ, ∀ t ∈ Icc a c, ∀ x : C, (F.connection t).aF x.val ≤ K) →
      ∀ x : C, MonotoneOn (fun t => (t - a) * (F.connection t).aF x.val)
        (Icc a c) := by
    intro c hc hbounded x
    have hJc : Icc a c ⊆ J := (Icc_subset_Icc_right hc.2).trans hJ
    apply wmY hC F hJc x.val
    apply cY1 c hc _ x.val x.property
    obtain ⟨K, hK⟩ := hbounded
    refine ⟨(n : ℝ) ^ 2 * K, ?_⟩
    intro t ht x hx
    exact (phI t ⟨ht.1, ht.2.trans hc.2⟩ x hx).trans
      (mul_le_mul_of_nonneg_left (hK t ht ⟨x, hx⟩) (sq_nonneg _))
  obtain ⟨S, hS⟩ := Poincare.bY.ad8.wmQ
    (fun (x : C) t => (F.connection t).aF x.val) hab
    (fun x => (Poincare.Geometry.bY.ad8.evs
      hC J F x.val).mono hJ)
    (fun t ht x => ((F.connection t).eay
      (hC.acO n M (F.metric t) (F.connection t)) x.val
        (yZ t ht x.val x.property)).1)
    c8R bN6 wm0
  refine ⟨max 0 ((n : ℝ) ^ 2 * S), le_max_left _ _, ?_⟩
  intro t ht x hx
  exact (phI t ht x hx).trans
    ((mul_le_mul_of_nonneg_left (hS t ht ⟨x, hx⟩) (sq_nonneg _)).trans (le_max_right _ _))
end Poincare.bY.ad8
end
section
open scoped Manifold ContDiff Bundle intervalIntegral BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem pvJ
    {J : Set ℝ} [ConnectedSpace M] [T3Space M] [SecondCountableTopology M]
    (F : bY n M J) (T iE : ℝ) (hT : T ∈ J) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T))
    (jo : kD.{u})
    (hL : an6 F T iE) :
    Nonempty (aKl F T iE) := by
  classical
  let A (p : M) : apa F T iE p :=
    Classical.choice (xT.y4B F jo T iE
      aaJ ko acn p)
  let G (p : M) : alj F T iE p :=
    Classical.choice (xT.y4C F jo T iE
      aaJ ko acn hL p (A p))
  refine ⟨{
    mcL := fun p τ hτ hmax ↦
      xT.y4D F jo T iE aaJ ko
        acn hL p (G p) τ hτ hmax
    dFZ := fun p _ _ r ↦
      xT.y4E jo hL aaJ ko (A p) r
    mjH := fun p q τ hτ hmax ε hε ↦
      xT.y4F jo hL aaJ ko
        (A p) q τ hτ hmax ε hε
    euq := fun p ↦ ⟨G p⟩
    j2v := fun p z hz ↦
      xT.y4G F jo T iE
        aaJ ko acn hL p (A p) z hz
    qeu := ?_
  }⟩
  intro p H z hz
  exact xT.y4H jo hL aaJ ko
    H.toapa (H.cBc z hz)
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {S : Type*} [Qb S] [Qh S] [Qj S]
  [T3Space S] [Qd (Qa ℝ (Fin 2)) S]
  [Qe (𝓡 2) ∞ S] [CompactSpace S]
theorem zfl
    {g h : RiemannianMetric 2 S} (D : aO g) (D' : aO h) :
    (∫ x, D.aF x ∂g.e6) =
      ∫ x, D'.aF x ∂h.e6 := by
  obtain ⟨T⟩ := Topology.Surface.jhQ
    (M := S)
  exact (T.g88 D T.length_lt_one).trans
    (T.g88 D' T.length_lt_one).symm
end PoincareMT.aO
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.je
open Proofs.je M36 rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilinear" => E →L[ℝ] E →L[ℝ] ℝ
theorem xCj {k : ℝ} (hk : k ≠ 0)
    (u c : ℝ) (B : abl) (theta : aZ) (r : ℝ)
    (hB : Qp ℝ ∞ (amj B theta (r + c)) (0 : E))
    (j : ℕ) :
    iteratedFDeriv ℝ j (amj
        (fun z v w => k * awJ 1 c B z v w) theta r) (0 : E) -
      iteratedFDeriv ℝ j (apG u) (0 : E) =
        k • (iteratedFDeriv ℝ j (amj B theta (r + c)) (0 : E) -
          iteratedFDeriv ℝ j (apG (u / k)) (0 : E)) +
        (k - 1) • iteratedFDeriv ℝ j asv (0 : E) := by
  have hM := (b2f (u / k)).contDiffAt (x := (0 : E))
  have hU := (b2f u).contDiffAt (x := (0 : E))
  have hS := cmW.contDiffAt (x := (0 : E))
  have oq := congrArg (fun f : E → Bilinear => iteratedFDeriv ℝ j f (0 : E))
    (xCk hk u)
  rw [fun_iteratedFDeriv_sub_apply
      ((hM.const_smul k).of_le (by exact_mod_cast le_top))
      (hU.of_le (by exact_mod_cast le_top)),
    iteratedFDeriv_const_smul_apply' (hM.of_le (by exact_mod_cast le_top)),
    iteratedFDeriv_const_smul_apply' (hS.of_le (by exact_mod_cast le_top))] at oq
  rw [pJW,
    iteratedFDeriv_const_smul_apply' (hB.of_le (by exact_mod_cast le_top)), ← oq]
  module
theorem xzI (m : ℕ) :
    ∃ Z K : ℝ, 0 ≤ Z ∧ 0 ≤ K ∧
      ∀ {k : ℝ}, 0 < k → k ≤ 2 → ∀ {u : ℝ}, u ≤ 0 →
      ∀ (c : ℝ) (B : abl) (theta : aZ) (r : ℝ),
      Qp ℝ ∞ (amj B theta (r + c)) (0 : E) →
      ∀ A sigma : ℝ, 0 ≤ A → 0 ≤ sigma → |k - 1| ≤ sigma →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j (amj B theta (r + c)) (0 : E) -
        iteratedFDeriv ℝ j (apG (u / k)) (0 : E)‖ ≤ A) →
      ah1 u
        (fun z v w => k * awJ 1 c B z v w) m (theta, r) ≤
          K * (2 * A + Z * sigma) ^ 2 := by
  classical
  let Z : ℝ := ∑ j ∈ Finset.range (m + 1),
    ‖iteratedFDeriv ℝ j asv (0 : E)‖
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hZj (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j asv (0 : E)‖ ≤ Z :=
    Finset.single_le_sum
      (fun j _ => norm_nonneg (iteratedFDeriv ℝ j asv (0 : E)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  obtain ⟨K, hK, zQ⟩ := xCa m
  refine ⟨Z, K, hZ, hK, ?_⟩
  intro k hk hk2 u hu c B theta r hB A sigma hA oO xCm qO
  have hnew : Qp ℝ ∞ (amj
      (fun z v w => k * awJ 1 c B z v w) theta r) (0 : E) := by
    rw [pJW]
    exact hB.const_smul k
  apply zQ hu _ theta r hnew (2 * A + Z * sigma)
    (add_nonneg (mul_nonneg (by norm_num) hA) (mul_nonneg hZ oO))
  intro j hj
  rw [xCj hk.ne' u c B theta r hB j]
  calc
    _ ≤ ‖k • (iteratedFDeriv ℝ j (amj B theta (r + c)) (0 : E) -
          iteratedFDeriv ℝ j (apG (u / k)) (0 : E))‖ +
        ‖(k - 1) • iteratedFDeriv ℝ j asv (0 : E)‖ := norm_add_le _ _
    _ = k * ‖iteratedFDeriv ℝ j (amj B theta (r + c)) (0 : E) -
          iteratedFDeriv ℝ j (apG (u / k)) (0 : E)‖ +
        |k - 1| * ‖iteratedFDeriv ℝ j asv (0 : E)‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hk]
    _ ≤ 2 * A + sigma * Z := add_le_add
      (mul_le_mul hk2 (qO j hj) (norm_nonneg _) (by norm_num))
      (mul_le_mul xCm (hZj j hj) (norm_nonneg _) oO)
    _ = _ := by ring
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace PoincareMT.je
open Proofs.je M36
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "V" => n6
theorem xHY (k c : ℝ) (B : abl)
    (theta : aZ) (a b : Fin 3) (p : V) :
    vh
        (fun z v w => k * awJ 1 c B z v w)
        (chartAt E₂ theta) p a b =
      k * vh B (chartAt E₂ theta) (p.1, p.2 + c) a b := by
  simp only [vh, awJ,
    ayO, bDr]
  congr 2 <;> simp
theorem xzQ
    {epsilon R c : ℝ} (k : ℝ) (B : abl)
    (hB : ∀ (theta : aZ) (a b : Fin 3), Qm ℝ ∞
      (fun p : V => vh B (chartAt E₂ theta) p a b)
      ((chartAt E₂ theta).target ×ˢ Ioo (-R) R))
    (sW : ∀ r ∈ Ioo (-epsilon⁻¹) epsilon⁻¹, r + c ∈ Ioo (-R) R) :
    akJ epsilon
      (fun z v w => k * awJ 1 c B z v w) := by
  intro theta a b
  have hshift : ContDiff ℝ ∞ (fun p : V => (p.1, p.2 + c)) :=
    contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  have hmap : MapsTo (fun p : V => (p.1, p.2 + c))
      ((chartAt E₂ theta).target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹)
      ((chartAt E₂ theta).target ×ˢ Ioo (-R) R) :=
    fun p hp => ⟨hp.1, sW p.2 hp.2⟩
  simpa only [xHY] using
    (contDiffOn_const.mul ((hB theta a b).comp hshift.contDiffOn hmap) :
      Qm ℝ ∞ (fun p : V => k * vh B
        (chartAt E₂ theta) (p.1, p.2 + c) a b)
        ((chartAt E₂ theta).target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹))
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
  {T tau : ℝ} {x y : G.Point}
theorem yiH (p : zH G T 0 tau x y) (s : ℝ) :
    0 ≤ k6.aFz p s := by
  dsimp only [k6.aFz]
  by_cases hv : (2 * s) • p.zP (s ^ 2) = 0
  · simp only [hv, map_zero, le_refl]
  · exact (G.e9.q8.pos _ _ hv).le
theorem l0q
    (j5 : aaM.{u} 3)
    (p : zH G T 0 tau x y) :
    (∫ s in 0..Real.sqrt tau, k6.aFz p s) ≤
      2 * ∫ t in 0..tau, Real.sqrt t * bwk p t := by
  let density := fun t => Real.sqrt t * bwk p t
  have yT : 0 ≤ Real.sqrt tau := Real.sqrt_nonneg tau
  have hderiv : ∀ s ∈ uIoo 0 (Real.sqrt tau), 0 ≤ 2 * s := by
    intro s hs
    rw [uIoo_of_le yT] at hs
    exact mul_nonneg (by norm_num) hs.1.le
  have adx : Qi (fun s => density (s ^ 2) * (2 * s))
      volume 0 (Real.sqrt tau) := by
    apply (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      (f := fun s : ℝ => s ^ 2) (f' := fun s => 2 * s) (g := density)
      (continuous_id.pow 2).continuousOn
      (fun s _ => by simpa using hasDerivAt_pow 2 s) hderiv).mpr
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), Real.sq_sqrt p.ad4.le, density] using
      ixI                     j5 p
  have apo := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := Real.sqrt tau)
    (f := fun s : ℝ => s ^ 2) (f' := fun s => 2 * s) (g := density)
    (continuous_id.pow 2).continuousOn
    (fun s _ => by simpa using hasDerivAt_pow 2 s) hderiv
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), Real.sq_sqrt p.ad4.le,
    Function.comp_def] at apo
  have hk : Qi (k6.aFz p) volume 0 (Real.sqrt tau) := by
    change IntervalIntegrable (fun s => G.e9.q8.inner (p.curve (s ^ 2))
      ((2 * s) • p.zP (s ^ 2)) ((2 * s) • p.zP (s ^ 2)))
      volume 0 (Real.sqrt tau)
    simpa only [Real.sqrt_zero] using k6.d9k p j5
  have hpoint : ∀ s ∈ Icc 0 (Real.sqrt tau),
      (1 / 2 : ℝ) * k6.aFz p s ≤ density (s ^ 2) * (2 * s) := by
    intro s hs
    dsimp only [density, bwk, k6.aFz]
    simp only [Real.sqrt_sq hs.1, map_smul, smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg (sq_nonneg s)
      (le_max_right (afA G.wC (p.curve (s ^ 2))) 0)]
  have hbound := intervalIntegral.integral_mono_on yT (hk.const_mul (1 / 2)) adx hpoint
  rw [intervalIntegral.integral_const_mul, apo] at hbound
  dsimp only [density] at hbound
  linarith
theorem yiI
    (j5 : aaM.{u} 3)
    (p : zH G T 0 tau x y) {b : ℝ}
    (hb : 0 ≤ b) (a8a : b ≤ Real.sqrt tau) :
    (∫ s in 0..b, k6.aFz p s) ≤
      2 * ∫ t in 0..tau, Real.sqrt t * bwk p t := by
  have hk : Qi (k6.aFz p) volume 0 (Real.sqrt tau) := by
    change IntervalIntegrable (fun s => G.e9.q8.inner (p.curve (s ^ 2))
      ((2 * s) • p.zP (s ^ 2)) ((2 * s) • p.zP (s ^ 2)))
      volume 0 (Real.sqrt tau)
    simpa only [Real.sqrt_zero] using k6.d9k p j5
  exact (intervalIntegral.integral_mono_interval le_rfl hb a8a
    (Filter.Eventually.of_forall (yiH p)) hk).trans
      (l0q j5 p)
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
theorem yiX
    {F : kW.{u}} {origin top scale : ℝ} {I : Set ℝ}
    {U : Set (F.slice origin).carrier}
    (e : rJ F (F.slice origin) origin scale I U)
    (hzero : (0 : ℝ) ∈ I) (hbase : ∀ h x, x ∈ U → HEq (e.forward 0 h x) x)
    (htop : origin < top) (hJ : Icc origin top ⊆ F.vO)
    (hNo : Disjoint F.lG (Ioc origin top))
    {s : ℝ} (hs : s ∈ I) (hs0 : 0 ≤ s)
    (aar : origin + s / scale ∈ Icc origin top)
    {x : (F.slice origin).carrier} (hx : x ∈ U) :
    e.forward s hs x = (F.am3 origin top htop hJ hNo).identify
      ⟨origin + s / scale, aar⟩ x := by
  have htime : ∀ r ∈ Icc 0 s, origin + r / scale ∈ Icc origin top := by
    intro r hr
    refine ⟨by linarith [div_nonneg hr.1 e.iO.le], ?_⟩
    exact (add_le_add_right ((div_le_div_iff_of_pos_right e.iO).mpr hr.2)
      origin).trans aar.2
  let ordinary := F.lKS htop hJ hNo e.iO ordConnected_Icc htime U
  have oC : e.forward 0 hzero x = ordinary.forward 0 ⟨le_rfl, hs0⟩ x :=
    eq_of_heq ((hbase hzero x hx).trans
      (F.poj htop hJ hNo e.iO ordConnected_Icc htime U
        ⟨le_rfl, hs0⟩ x).symm)
  have pYH : origin + 0 / scale ∈ Icc origin top := by simpa using htime 0 ⟨le_rfl, hs0⟩
  have h1 := e.aNd origin top htop hJ hNo 0 hzero s hs
    pYH aar x hx
  have h2 := ordinary.aNd origin top htop hJ hNo
    0 ⟨le_rfl, hs0⟩ s ⟨hs0, le_rfl⟩ pYH aar x hx
  rw [oC] at h1
  exact h1.symm.trans h2
theorem ddF.yiY
    {F : kW.{u}} {W : al9 F}
    (H : apc W) {G : boH H.generalized}
    {origin T A h c mu theta : ℝ} {center : (F.slice origin).carrier}
    (Q : cvd G (F.slice origin) (F.metric origin) center
      origin T A h c mu theta)
    (D : ddF H Q) (hh : 0 < h)
    {top : ℝ} (htop : origin < top) (hJ : Icc origin top ⊆ F.vO)
    (hNo : Disjoint F.lG (Ioc origin top))
    {s : ℝ} (hs : s ∈ Q.interval.domain)
    (aar : origin + s / (h⁻¹ ^ 2) ∈ Icc origin top)
    {x : (F.slice origin).carrier} (hx : x ∈ Q.source) :
    H.history.forward (origin + s / (h⁻¹ ^ 2)) (D.agF s hs)
      (Q.cylinder.forward s hs x) =
        (F.am3 origin top htop hJ hNo).identify
          ⟨origin + s / (h⁻¹ ^ 2), aar⟩ x := by
  rw [D.forward s hs x hx]
  have hzero : (0 : ℝ) ∈ Ico 0 ((D.originalTop - origin) / h ^ 2) :=
    ⟨le_rfl, div_pos (sub_pos.mpr (Q.ixn.trans_le D.jUN)) (sq_pos_of_pos hh)⟩
  exact yiX D.original hzero D.based htop hJ hNo
    (D.adn hs) (D.adn hs).1 aar hx
theorem ddF.yiZ
    {F : kW.{u}} {W : al9 F}
    (H : apc W) {G : boH H.generalized}
    {origin T A h c mu theta : ℝ} {center : (F.slice origin).carrier}
    (Q : cvd G (F.slice origin) (F.metric origin) center
      origin T A h c mu theta)
    (D : ddF H Q) (hA : 0 < A) (hh : 0 < h)
    {top : ℝ} (htop : origin < top) (hJ : Icc origin top ⊆ F.vO)
    (hNo : Disjoint F.lG (Ioc origin top))
    {s : ℝ} (hs : s ∈ Q.interval.domain) (aBW : s ≤ 1 / 2)
    (aar : origin + s / (h⁻¹ ^ 2) ∈ Icc origin top)
    (y : (H.generalized.slice (origin + s / (h⁻¹ ^ 2))).carrier)
    (hout : (⟨origin + s / (h⁻¹ ^ 2), y⟩ : H.generalized.point) ∉ Q.gIj) :
    ((F.am3 origin top htop hJ hNo).identify
      ⟨origin + s / (h⁻¹ ^ 2), aar⟩).symm
        (H.history.forward (origin + s / (h⁻¹ ^ 2)) (D.agF s hs) y) ∉
      (F.metric origin).ball center (A * h / 2) := by
  intro hinner
  let S := F.am3 origin top htop hJ hNo
  let x := (S.identify ⟨origin + s / (h⁻¹ ^ 2), aar⟩).symm
    (H.history.forward (origin + s / (h⁻¹ ^ 2)) (D.agF s hs) y)
  have hx : x ∈ Q.source := by
    change x ∈ (Q.source : Set (F.slice origin).carrier)
    rw [Q.source_eq]
    exact hinner.trans_le (ENNReal.ofReal_le_ofReal (by nlinarith [mul_pos hA hh]))
  have heq : Q.cylinder.forward s hs x = y := by
    apply (H.history.az5 _ (D.agF s hs)).injective
    rw [D.yiY H Q hh htop hJ hNo hs aar hx]
    exact (S.identify ⟨origin + s / (h⁻¹ ^ 2), aar⟩).apply_symm_apply _
  let w : (G.realization.oZ.interval
      (ap5 origin (h⁻¹ ^ 2) Q.cylinder.iO Q.interval)).Point ×
        Q.source :=
    ((bCH origin (h⁻¹ ^ 2) Q.cylinder.iO Q.interval).symm
      ⟨s, hs⟩, ⟨x, hx⟩)
  apply hout
  refine ⟨w, hinner, ?_, ?_⟩
  · have lB : (w.1.val - origin) / h ^ 2 = s := by
      change (am6 (h⁻¹ ^ 2) origin s - origin) / h ^ 2 = s
      simp only [am6, inv_pow, div_inv_eq_mul, add_sub_cancel_left]
      exact mul_div_cancel_right₀ s (sq_pos_of_pos hh).ne'
    exact lB ▸ aBW
  · rw [dUR]
    exact congrArg (fun z => (⟨origin + s / (h⁻¹ ^ 2), z⟩ : H.generalized.point)) heq
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
  {T start : ℝ} {x y : G.Point}
theorem jYt {a b : ℝ}
    (p : zH G T a b x y) (s : ℝ) : 0 ≤ k6.aFz p s := by
  let v := (2 * s) • p.zP (s ^ 2)
  change 0 ≤ G.e9.q8.inner (p.curve (s ^ 2)) v v
  by_cases hv : v = 0
  · simp only [hv, map_zero, le_refl]
  · exact (G.e9.q8.pos (p.curve (s ^ 2)) v hv).le
theorem yis
    (j5 : aaM.{u} 3)
    (C : blj G T start x) {tau : ℝ}
    (kB : 0 < tau) (exq : tau ≤ T - start)
    (p₀ : zH G T 0 tau x y)
    (hp₀ : ag5 G p₀ < C.barrier) :
    btD G T 0 tau x y ∧
      ∃ (p : ℕ → zH G T 0 tau x y) (D : ℝ), 0 ≤ D ∧
        (∀ k, ag5 G (p k) < C.barrier ∧
          MapsTo (p k).curve (Icc 0 tau) C.cage) ∧
        Antitone (fun k => ag5 G (p k)) ∧
        Tendsto (fun k => ag5 G (p k)) atTop
          (𝓝 (aMx G T 0 tau x y)) ∧
        ∀ k, Qi (k6.aFz (p k)) volume 0 (Real.sqrt tau) ∧
          (∫ s in 0..Real.sqrt tau, k6.aFz (p k) s) ≤ D := by
  classical
  have H := (j5.a1E X time I G.e9 G.slices
    G.oZ G.jN).2 G.wC
  obtain ⟨m, hm⟩ := (C.fny.image H.bdO.continuous).bddBelow
  let R := max 0 (-m)
  have hR : 0 ≤ R := le_max_left _ _
  have hscalar (q : G.Point) (hq : q ∈ C.cage) :
      -R ≤ afA G.wC q := by
    have hm' := hm (mem_image_of_mem (afA G.wC) hq)
    have hmR : -m ≤ R := le_max_right _ _
    linarith
  have dCI (p : zH G T 0 tau x y)
      (hp : ag5 G p < C.barrier) :
      (∫ s in 0..Real.sqrt tau, k6.aFz p s) ≤
        2 * ag5 G p + 4 * tau * R * Real.sqrt tau := by
    have h := k6.o10 p j5 hR (fun s hs =>
      hscalar _ (C.fYd tau kB exq y p hp (k6.c1y p hs)))
    simpa only [Real.sqrt_zero, sub_zero] using h
  have jG (p : zH G T 0 tau x y)
      (hp : ag5 G p < C.barrier) :
      -(2 * tau * R * Real.sqrt tau) ≤ ag5 G p := by
    have hn : 0 ≤ ∫ s in 0..Real.sqrt tau, k6.aFz p s :=
      intervalIntegral.integral_nonneg (Real.sqrt_nonneg tau)
        (fun s _ => jYt p s)
    linarith [dCI p hp]
  have hbounded : BddBelow (c0P G T 0 tau x y) := by
    refine ⟨min C.barrier (-(2 * tau * R * Real.sqrt tau)), ?_⟩
    rintro a ⟨p, rfl⟩
    by_cases hp : ag5 G p < C.barrier
    · exact (min_le_right _ _).trans (jG p hp)
    · exact (min_le_left _ _).trans (le_of_not_gt hp)
  have hnonempty : (c0P G T 0 tau x y).Nonempty :=
    ⟨ag5 G p₀, p₀, rfl⟩
  refine ⟨⟨hnonempty, hbounded⟩, ?_⟩
  obtain ⟨a, ha, abE, cJu⟩ := exists_seq_tendsto_sInf hnonempty hbounded
  choose p hp using cJu
  have nW : aMx G T 0 tau x y < C.barrier :=
    (csInf_le hbounded ⟨p₀, rfl⟩).trans_lt hp₀
  have fTc : Tendsto (fun k => ag5 G (p k)) atTop
      (𝓝 (aMx G T 0 tau x y)) := by
    simpa only [hp, aMx] using abE
  obtain ⟨N, hN⟩ := eventually_atTop.mp (fTc.eventually (Iio_mem_nhds nW))
  let q : ℕ → zH G T 0 tau x y := fun k => p (k + N)
  have hq (k : ℕ) : ag5 G (q k) < C.barrier := hN _ (Nat.le_add_left _ _)
  let D := 2 * C.barrier + 4 * tau * R * Real.sqrt tau
  have hD : 0 ≤ D := by
    have hn : 0 ≤ ∫ s in 0..Real.sqrt tau, k6.aFz (q 0) s :=
      intervalIntegral.integral_nonneg (Real.sqrt_nonneg tau)
        (fun s _ => jYt (q 0) s)
    have hk := dCI (q 0) (hq 0)
    dsimp only [D]
    linarith [hq 0]
  refine ⟨q, D, hD, fun k =>
    ⟨hq k, C.fYd tau kB exq y (q k) (hq k)⟩, ?_, ?_, ?_⟩
  · intro j k hjk
    simpa only [q, hp] using ha (Nat.add_le_add_right hjk N)
  · exact fTc.comp (tendsto_add_atTop_nat N)
  · intro k
    refine ⟨?_, ?_⟩
    · have hk : Qi (k6.aFz (q k)) volume
          (Real.sqrt 0) (Real.sqrt tau) :=
        k6.d9k (q k) j5
      simpa only [Real.sqrt_zero] using hk
    · have h := dCI (q k) (hq k)
      dsimp only [D]
      linarith [hq k]
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology Manifold ContDiff
namespace PoincareMT.M08
export PoincareMT.acL (aSd)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (eQW)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {E : Type*} [Qo E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem yh5
    {a b : ℝ} (hab : a < b) (t₀ : Icc a b)
    {U : Set E} (hU : IsOpen U) (f : ℝ × E → E)
    (hf : Qm ℝ ∞ f (Icc a b ×ˢ U)) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ c d : ℝ, c < d ∧ a ≤ c ∧ d ≤ b ∧ Icc c d ∈ 𝓝[Icc a b] t₀.val ∧
      ∃ R : ℝ, 0 < R ∧ ∀ᶠ r in 𝓝[Icc a b] t₀.val,
        r ∈ Icc c d ∧ ∀ y ∈ ball x₀ R, ∃ gamma : ℝ → E,
          gamma r = y ∧ Qm ℝ ∞ gamma (Icc c d) ∧
          ∀ s ∈ Icc c d, gamma s ∈ U ∧
            Qq gamma (f (s, gamma s)) (Icc c d) s := by
  obtain ⟨c, d, t₁, hcd, hac, hdb, hi, iJ, rho, jD, alpha, aal, z4⟩ :=
    k6.lwc hab t₀ hU f hf hx₀
  have hx : x₀ ∈ ball x₀ rho := mem_ball_self jD
  have ht : t₀.val ∈ Icc c d := hi ▸ t₁.property
  have oC (x : E) (hx' : x ∈ ball x₀ rho) : alpha (x, t₀.val) = x :=
    hi ▸ (z4 x hx').1
  obtain ⟨R, hR, hsurj⟩ := yh6
    (uniqueDiffOn_Icc hcd) isOpen_ball alpha aal hx ht oC
  have hfilter : 𝓝[Icc a b] t₀.val ≤ 𝓝[Icc c d] t₀.val :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr iJ)
  refine ⟨c, d, hcd, hac, hdb, iJ, R, hR, ?_⟩
  filter_upwards [hsurj.filter_mono hfilter, iJ] with r hr hrC
  refine ⟨hrC, ?_⟩
  intro y hy
  obtain ⟨z, hz, heq⟩ := hr hy
  refine ⟨fun s => alpha (z, s), heq, ?_, (z4 z hz).2⟩
  exact aal.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hs => ⟨hz, hs⟩)
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem yh7
    {J : Set ℝ} (F : bY n M J) (jo : kD.{u})
    (T : ℝ) (x₀ : M) {a b : ℝ} (hab : a < b)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J) (s₀ : Icc a b)
    {z₀ : Qa ℝ (Fin n) × Qa ℝ (Fin n)}
    (hcenter : z₀.1 ∈ (extChartAt (𝓡 n) x₀).target) :
    ∃ c d : ℝ, c < d ∧ a ≤ c ∧ d ≤ b ∧ Icc c d ∈ 𝓝[Icc a b] s₀.val ∧
      ∃ R : ℝ, 0 < R ∧ ∀ᶠ r in 𝓝[Icc a b] s₀.val,
        r ∈ Icc c d ∧ ∀ z ∈ ball z₀ R,
          ∃ gamma : ℝ → Qa ℝ (Fin n) × Qa ℝ (Fin n),
            gamma r = z ∧ Qm ℝ ∞ gamma (Icc c d) ∧
            ∀ s ∈ Icc c d,
              (gamma s).1 ∈ (extChartAt (𝓡 n) x₀).target ∧
                Qq gamma
                  (M08.aSd F T x₀ (Icc c d) s (gamma s))
                  (Icc c d) s := by
  obtain ⟨c, d, hcd, hac, hdb, iJ, R, hR, bql⟩ :=
    yh5 hab s₀
      ((isOpen_extChartAt_target (I := 𝓡 n) x₀).prod isOpen_univ)
      (Function.uncurry (M08.aSd F T x₀ (Icc a b)))
      (M08.eQW F jo T x₀ (uniqueDiffOn_Icc hab) htime)
      ⟨hcenter, mem_univ _⟩
  refine ⟨c, d, hcd, hac, hdb, iJ, R, hR, ?_⟩
  filter_upwards [bql] with r hr
  refine ⟨hr.1, ?_⟩
  intro z hz
  obtain ⟨gamma, kN, hsmooth, z4⟩ := hr.2 z hz
  refine ⟨gamma, kN, hsmooth, ?_⟩
  intro s hs
  obtain ⟨hmap, hd⟩ := z4 s hs
  refine ⟨hmap.1, ?_⟩
  rw [k6.gAl F jo T x₀ htime
    (Icc_subset_Icc hac hdb) hs hmap.1]
  exact hd
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
namespace PoincareMT.nD
theorem wNm
    (P : byI) {g0 : k5}
    (F : anL g0) (bMt : 1 ≤ F.base.lifetime) :
    Nonempty (agj g0) := by
  obtain ⟨E0⟩ := jO0 g0
  obtain ⟨A⟩ := wNn
  exact ⟨{
    atlas := A
    flow := F
    aNY := le_antisymm
      (prE P.curvature E0 F.base) bMt
    complete := fun _ ht => eTQ F.base P.curvature ht
    bPk := wNo P.curvature E0 F.base
    bk5 := fU0 P.curvature E0 F.base
    apb := fun _ ht =>
      wNp P.curvature E0 F.base g0.s9 ht
    bf0 := E0
    asymptotic := fun _ ht _ he => wNq P.curvature E0 F A he ht
    cSE := prF F P
  }⟩
theorem wNr
    (P : byI)
    (bMt : ∀ (g0 : k5) (F : anL g0),
      1 ≤ F.base.lifetime) : esx where
  aPW := wNs
  existence := by
    intro g0
    obtain ⟨F, _⟩ := wNt P g0
    exact wNm P F (bMt g0 F)
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
theorem wNw (P : byI)
    {g0 : k5} (F : anL g0) :
    1 ≤ F.base.lifetime := by
  obtain ⟨epsilon, hepsilon, cQ, long⟩ := P.iqg
  obtain ⟨c, hc, lMR⟩ := wNI
    P.lKH hepsilon (cQ.trans (by norm_num))
  obtain ⟨A, hA, ap3⟩ := wNJ P
  obtain ⟨R, _⟩ := P.dno (Qa ℝ (Fin 3))
    (aST F.base) F.base.flow
  obtain ⟨E0⟩ := jO0 g0
  obtain ⟨H⟩ := prF F P
  have hcomplete : ∀ t ∈ (aST F.base).domain,
      mC (F.base.flow.metric t) :=
    fun _ ht => eTQ F.base P.curvature ht
  have aSc := lMR (I := aST F.base)
    F.base.flow R hcomplete
  obtain ⟨Q, _hQ, adX⟩ := ap3 F R E0 H
    (oB := epsilon) (epsilon := epsilon) (c := c) long hepsilon le_rfl hc
    (fun p hp hd Conv K => aSc p hp hd Conv K)
  exact wNB F P R E0 H
    long hepsilon le_rfl hc hA (dpV := Q) adX
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.lN
private theorem lRX (u : ℝ) (hu : u < 1)
    (q : aZ) (s : ℝ) :
    Matrix.of (fun i j : Fin 3 => (ayN u hu).inner
      (wP.symm (0, s))
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)) =
      ab6 u (chartAt (Qa ℝ (Fin 2)) q)
        (chartAt (Qa ℝ (Fin 2)) q q, s) := by
  ext i j
  have h := eUr u hu q
    (wP.symm (0, s)) i j
  simp only [ContinuousLinearEquiv.apply_symm_apply] at h
  simp only [aLa]
  exact h
theorem fmi (u : ℝ) (hu : u < 1)
    (D : aO (ayN u hu)) (q : aZ)
    (s : ℝ) (i j : Fin 3) :
    D.e4 (wP.symm (0, s))
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      inner ℝ (oK i).1 (oK j).1 := by
  let p := wP.symm ((0, s) : n6)
  obtain ⟨A, hA⟩ := D.bRY p
  have hr := D.fmf p (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis A hA
    (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)
  refine Eq.trans (by exact hr) ?_
  change (∑ a : Fin 3, ∑ b : Fin 3,
    (Matrix.of (fun a b : Fin 3 => (ayN u hu).inner
      (wP.symm (0, s))
      (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)))⁻¹ a b *
    D.jW (wP.symm (0, s))
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ a)
      (EuclideanSpace.basisFun (Fin 3) ℝ j) (EuclideanSpace.basisFun (Fin 3) ℝ b)) = _
  rw [lRX u hu q s, jRf hu]
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  simp_rw [pyN u hu D q]
  have ht : 1 - u ≠ 0 := by linarith
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, oK,
      EuclideanSpace.inner_single_left] <;> field_simp [ht]
theorem jQ8 (u : ℝ) (hu : u < 1)
    (D : aO (ayN u hu)) (q : aZ)
    (s : ℝ) :
    D.aF (wP.symm (0, s)) = 1 / (1 - u) := by
  let p := wP.symm ((0, s) : n6)
  let : Bundle.RiemannianBundle
      (Qf (𝓡 3) : Qa ℝ (Fin 3) → Type _) :=
    ⟨(ayN u hu).toRiemannianMetric⟩
  have h := cew (M13.a9V D p)
    (show Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) p) from
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
    ((ayN u hu).orthonormalBasis p)
  change D.aF p = ∑ i : Fin 3, ∑ j : Fin 3,
    (Matrix.of (fun i j : Fin 3 => (ayN u hu).inner p
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)))⁻¹ i j *
      D.e4 p (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) at h
  refine Eq.trans (by exact h) ?_
  change (∑ i : Fin 3, ∑ j : Fin 3,
    (Matrix.of (fun i j : Fin 3 => (ayN u hu).inner
      (wP.symm (0, s))
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)))⁻¹ i j *
      D.e4 (wP.symm (0, s)) (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j)) = _
  rw [lRX u hu q s, jRf hu]
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  simp_rw [fmi u hu D q]
  norm_num [Fin.sum_univ_succ, oK,
    EuclideanSpace.inner_single_left]
  ring
private theorem e9g {r : ℕ} (f : (Fin (r + 1) → Fin 3) → ℝ) :
    (∑ a : Fin (r + 1) → Fin 3, f a) =
      ∑ i : Fin 3, ∑ a : Fin r → Fin 3, f (Fin.cons i a) := by
  classical
  simpa only [Fintype.sum_prod_type] using
    (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (r + 1) => Fin 3))
      (fun p => f (Fin.cons p.1 p.2)) f (fun _ => rfl)).symm
private theorem w5s (f : (Fin 4 → Fin 3) → ℝ) :
    (∑ a : Fin 4 → Fin 3, f a) = ∑ i : Fin 3, ∑ j : Fin 3,
      ∑ k : Fin 3, ∑ l : Fin 3, f ![i, j, k, l] := by
  simp_rw [e9g]
  simp only [Fintype.sum_unique]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  congr 1
theorem lRi (u : ℝ) (hu : u < 1)
    (D : aO (ayN u hu)) (q : aZ)
    (s : ℝ) :
    D.iQ (wP.symm (0, s)) = 1 / (1 - u) := by
  let p := wP.symm ((0, s) : n6)
  let T : (Fin 4 → Fin 3) → ℝ := fun a => D.jW p
    (EuclideanSpace.basisFun (Fin 3) ℝ (a 0)) (EuclideanSpace.basisFun (Fin 3) ℝ (a 1))
    (EuclideanSpace.basisFun (Fin 3) ℝ (a 2)) (EuclideanSpace.basisFun (Fin 3) ℝ (a 3))
  obtain ⟨A, hA⟩ := D.bRY p
  have hn := D.eHI p
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis A hA
  have hc : D.iQ p = Real.sqrt
      (akP u (chartAt (Qa ℝ (Fin 2)) q)
        (chartAt (Qa ℝ (Fin 2)) q q, s) T) := by
    refine Eq.trans hn ?_
    change cqX (Matrix.of (fun i j : Fin 3 =>
      (ayN u hu).inner (wP.symm (0, s))
        (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j))) T = _
    rw [lRX u hu q s]
    simp only [cqX, akP, mul_assoc]
  refine Eq.trans (by exact hc) ?_
  rw [cuO hu]
  have hs : (∑ a : Fin 4 → Fin 3,
      (∏ i, ![(2 * (1 - u))⁻¹, (2 * (1 - u))⁻¹, 1] (a i)) * (T a) ^ 2) =
        (1 / (1 - u)) ^ 2 := by
    rw [w5s]
    simp only [T, p, pyN u hu D q]
    norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, oK,
      Matrix.cons_val_two, Matrix.cons_val_three, EuclideanSpace.inner_single_left]
    have ht : 1 - u ≠ 0 := by linarith
    field_simp [ht]
    ring
  rw [hs, Real.sqrt_sq (le_of_lt (one_div_pos.mpr (sub_pos.mpr hu)))]
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
theorem w5u {J : Set ℝ} (F : bY 3 cZ J)
    {a Q : ℝ} {I : Set ℝ} {U : Set (slice J a).carrier}
    (e : abI (aNe F) (slice J a) a Q I U)
    (hI : IsPreconnected I) (hU : IsOpen U) (h₀ : 0 ∈ I)
    (hzero : ∀ y ∈ U, e.aaF 0 h₀ y = (⟨a, y⟩ : (aNe F).point))
    {s : ℝ} (hs : s ∈ I) {x : (slice J a).carrier} (hx : x ∈ U)
    (v w : Qf (𝓡 3) x) :
    e.abL s hs x v w = Q * (F.metric (a + s / Q)).inner x.val
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : (slice J a).carrier → cZ) x v)
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : (slice J a).carrier → cZ) x w) := by
  have htime : a + s / Q ∈ J := (e.forward s hs x).property
  let d := ase htime
  have heq : EqOn (d ∘ e.forward s hs)
      (Subtype.val : (slice J a).carrier → cZ) U := by
    intro y hy
    exact (lRY F e hI hy hs h₀).trans
      (congrArg (fun p : (aNe F).point => p.2.val) (hzero y hy))
  have ae3 : d ∘ e.forward s hs =ᶠ[𝓝 x]
      (Subtype.val : (slice J a).carrier → cZ) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hx) heq
  have hf := (e.aa6 s hs).contMDiffAt (hU.mem_nhds hx)
  have hderiv : mfderiv (𝓡 3) (𝓡 3) (d ∘ e.forward s hs) x =
      mfderiv (𝓡 3) (𝓡 3)
        (Subtype.val : (slice J a).carrier → cZ) x := ae3.mfderiv_eq
  have hd (v : Qf (𝓡 3) x) :
      mfderiv (𝓡 3) (𝓡 3) d (e.forward s hs x)
          (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v) =
        mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : (slice J a).carrier → cZ) x v := by
    exact (mfderiv_comp_apply x (d.contMDiff.mdifferentiable (by simp) _)
      (hf.mdifferentiableAt (by simp)) v).symm.trans
        (congrArg (fun L => L v) hderiv)
  change Q * (F.metric (a + s / Q)).inner (d (e.forward s hs x))
    (mfderiv (𝓡 3) (𝓡 3) d (e.forward s hs x)
      (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v))
    (mfderiv (𝓡 3) (𝓡 3) d (e.forward s hs x)
      (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x w)) = _
  have hpoint : d (e.forward s hs x) = x.val := heq hx
  rw [hd v, hd w, hpoint]
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.lN
theorem w5P {u : ℝ} (hlo : -1 ≤ u) (hu : u < 1)
    (a : Fin 3) :
    (1 / 4 : ℝ) ≤ ![(2 * (1 - u))⁻¹, (2 * (1 - u))⁻¹, 1] a := by
  have h : (1 / 4 : ℝ) ≤ (2 * (1 - u))⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le
      (a := 2 * (1 - u)) (b := 4) (by linarith) (by linarith)
  fin_cases a <;> first | exact h | norm_num
private theorem pyV (a b : Fin 3) :
    |inner ℝ (oK a).1 (oK b).1| ≤ 1 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [oK, EuclideanSpace.inner_single_left]
theorem w5Q {u : ℝ} (hu : u < 1)
    (q : aZ) (s : ℝ) (i a b d : Fin 3) :
    |fderiv ℝ (fun p : n6 =>
      akc u (chartAt (Qa ℝ (Fin 2)) q) p a b d)
      (0, s) (oK i)| ≤ 3 / 2 := by
  have hprod (a b c d : Fin 3) :
      |inner ℝ (oK a).1 (oK b).1 *
        inner ℝ (oK c).1 (oK d).1| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (pyV a b) (pyV c d)
      (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
  rw [pyM hu, abs_mul]
  have hsum := (abs_sub
    (inner ℝ (oK a).1 (oK d).1 *
        inner ℝ (oK i).1 (oK b).1 +
      inner ℝ (oK a).1 (oK b).1 *
        inner ℝ (oK i).1 (oK d).1)
    (inner ℝ (oK b).1 (oK d).1 *
      inner ℝ (oK i).1 (oK a).1)).trans
        (add_le_add (abs_add_le _ _) le_rfl)
  have h1 := hprod a d i b
  have h2 := hprod a b i d
  have h3 := hprod b d i a
  norm_num
  linarith
end PoincareMT.lN
namespace PoincareMT.acF
theorem ewK {epsilon u : ℝ} {B : abl}
    (h : acF epsilon u B) (he : 0 < epsilon)
    (hlo : -1 ≤ u) (hu : u < 1)
    {z : e8} (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    {k : ℕ} (hk : k ≤ ⌊epsilon⁻¹⌋₊) (a : Fin (2 + k) → Fin 3) :
    let c := chartAt (EuclideanSpace ℝ (Fin 2)) z.1
    |abt u c B k (c z.1, z.2) a| <
      (2 : ℝ) ^ (2 + k) * epsilon := by
  dsimp only
  let T := abt u (chartAt (EuclideanSpace ℝ (Fin 2)) z.1)
    B k (chartAt (EuclideanSpace ℝ (Fin 2)) z.1 z.1, z.2) a
  have hw : (1 / 4 : ℝ) ^ (2 + k) ≤
      ∏ i, ![(2 * (1 - u))⁻¹, (2 * (1 - u))⁻¹, 1] (a i) := by
    calc
      _ = ∏ _ : Fin (2 + k), (1 / 4 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by norm_num)
        (fun i _ => lN.w5P hlo hu (a i))
  have hb : (1 / 4 : ℝ) ^ (2 + k) * T ^ 2 < epsilon ^ 2 :=
    (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans_lt (h.lR3 hu hz hk a)
  have hp : (1 / 4 : ℝ) ^ (2 + k) * ((2 : ℝ) ^ (2 + k)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm (2 + k) 2, pow_mul, ← mul_pow]
    norm_num
  have hp' : (1 / 4 : ℝ) ^ (2 + k) * ((2 : ℝ) ^ (2 + k) * epsilon) ^ 2 =
      epsilon ^ 2 := by rw [mul_pow, ← mul_assoc, hp, one_mul]
  apply abs_lt_of_sq_lt_sq _ (by positivity)
  have hpos := pow_pos (by norm_num : (0 : ℝ) < 1 / 4) (2 + k)
  nlinarith
theorem w5R {epsilon u : ℝ} {B : abl}
    (h : acF epsilon u B) (he : 0 < epsilon)
    (hlo : -1 ≤ u) (hu : u < 1)
    (q : aZ) (s : ℝ) (hs : s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (hk : 1 ≤ ⌊epsilon⁻¹⌋₊) (a : Fin 3 → Fin 3) :
    |fderiv ℝ (fun p : n6 => vh B
      (chartAt (Qa ℝ (Fin 2)) q) p (a 1) (a 2)) (0, s)
        (oK (a 0))| < 8 * epsilon := by
  have nQ := h.ewK he hlo hu (z := (q, s)) hs hk a
  dsimp only at nQ
  rw [lN.aLa] at nQ
  rw [lN.w5o u q s B a
    ((h.cGb q (0, s) hs (a 1) (a 2)).differentiableAt (by simp))]
    at nQ
  norm_num at nQ
  exact nQ
theorem w5S {epsilon u : ℝ} {B : abl}
    (h : acF epsilon u B) (he : 0 < epsilon)
    (hlo : -1 ≤ u) (hu : u < 1)
    (q : aZ) (s : ℝ) (hs : s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (hk : 2 ≤ ⌊epsilon⁻¹⌋₊) (a : Fin 4 → Fin 3) :
    let c := chartAt (EuclideanSpace ℝ (Fin 2)) q
    |fderiv ℝ (fun p => fderiv ℝ (fun x : n6 =>
      vh B c x (a 2) (a 3) - ab6 u c x (a 2) (a 3))
        p (oK (a 1))) (0, s)
          (oK (a 0))| < 52 * epsilon := by
  dsimp only
  let c := chartAt (EuclideanSpace ℝ (Fin 2)) q
  let E0 := abt u c B 0 (0, s)
  let term (i : Fin 2) (j : Fin 3) : ℝ :=
    fderiv ℝ (fun p => akc u c p j (a 1) (a i.succ.succ))
      (0, s) (oK (a 0)) *
        E0 (Function.update (fun k : Fin 2 => a k.succ.succ) i j)
  have hzero (b : Fin 2 → Fin 3) : |E0 b| ≤ 4 * epsilon := by
    have hb := h.ewK he hlo hu (z := (q, s)) hs (Nat.zero_le _) b
    dsimp only at hb
    rw [lN.aLa] at hb
    norm_num at hb
    exact hb.le
  have htwo : |abt u c B 2 (0, s) a| < 16 * epsilon := by
    have hb := h.ewK he hlo hu (z := (q, s)) hs hk a
    dsimp only at hb
    rw [lN.aLa] at hb
    norm_num at hb
    exact hb
  have hterm (i : Fin 2) (j : Fin 3) : |term i j| ≤ 6 * epsilon := by
    dsimp only [term]
    rw [abs_mul]
    calc
      _ ≤ (3 / 2) * (4 * epsilon) := mul_le_mul
        (lN.w5Q hu q s (a 0) j (a 1)
          (a i.succ.succ)) (hzero _) (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hsum : |∑ i : Fin 2, ∑ j : Fin 3, term i j| ≤ 36 * epsilon := by
    calc
      _ ≤ ∑ i : Fin 2, |∑ j : Fin 3, term i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin 2, ∑ _ : Fin 3, 6 * epsilon := Finset.sum_le_sum (fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => hterm i j)))
      _ = _ := by norm_num; ring
  let D := fderiv ℝ (fun p => fderiv ℝ (fun x : n6 =>
    vh B c x (a 2) (a 3) - ab6 u c x (a 2) (a 3))
      p (oK (a 1))) (0, s) (oK (a 0))
  have hid : abt u c B 2 (0, s) a =
      D - ∑ i : Fin 2, ∑ j : Fin 3, term i j :=
    lN.w5T hu q s B
      (fun a b => h.cGb q (0, s) hs a b) a
  change |D| < 52 * epsilon
  have hD : D = abt u c B 2 (0, s) a +
      ∑ i : Fin 2, ∑ j : Fin 3, term i j := by linarith
  rw [hD]
  exact (abs_add_le _ _).trans_lt (by linarith)
end PoincareMT.acF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.a6W
open lN.aiF
private theorem lSs {Q : ℝ} (hQ : 0 < Q) :
    (Q ^ (-1 / 2 : ℝ))⁻¹ ^ 2 = Q := by
  rw [← Real.rpow_neg hQ.le, ← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
  norm_num
noncomputable def tozS (P : aov)
    {atlas : a4w} {g₀ : k5}
    {F : anL g₀} {t epsilon : ℝ} {x : cZ} {I : Set ℝ}
    (N : a6W atlas F t epsilon x I) (ana : Ioc (-1 : ℝ) 0 ⊆ I) :
    zS (aNe F.base.flow) t epsilon := by
  let e := ase N.agF
  let U : Set (slice (Ico 0 F.base.lifetime) t).carrier := e ⁻¹' N.patch.carrier
  let Q := (F.connection t).aF x
  let r := Q ^ (-1 / 2 : ℝ)
  have hQ : 0 < Q := N.ahx
  have hr : 0 < r := Real.rpow_pos_of_pos hQ _
  have hsq : r⁻¹ ^ 2 = Q := lSs hQ
  have hscalar : (connection F.base.flow t).aF (e.symm x) = Q :=
    scalar_eq P F.base.flow N.agF x
  let c : axX epsilon ≃ₜ U := N.patch.pzG.trans
    (e.symm.toHomeomorph.subtype (p := fun y => y ∈ N.patch.carrier)
      (q := fun y => y ∈ U) (fun y => Iff.rfl))
  let f : amy → (slice (Ico 0 F.base.lifetime) t).carrier :=
    fun z => e.symm (N.patch.coordinate z)
  have htime (s : ℝ) (hs : s ∈ Ioc (-1 : ℝ) 0) : t + s / r⁻¹ ^ 2 ∈
      Ico 0 F.base.lifetime := by
    rw [hsq]
    exact N.eTu s (ana hs)
  let cyl := gGA F.base.flow N.agF (r⁻¹ ^ 2)
    (by rw [hsq]; exact hQ) (Ioc (-1 : ℝ) 0) U htime
  have hpull (s : ℝ) (hs : s ∈ Ioc (-1 : ℝ) 0) :
      avJ cyl f s =
        fun z v w => Q * oP (F.metric (t + s / Q))
          N.patch.coordinate z v w := by
    have h := w66 F.base.flow N.agF (r⁻¹ ^ 2)
      (by rw [hsq]; exact hQ) (Ioc (-1 : ℝ) 0) U htime N.patch.coordinate s hs
    exact h.trans (by rw [hsq]; rfl)
  refine {
    epsilon_pos := N.epsilon_pos
    center := e.symm x
    aiy := hscalar.symm ▸ hQ
    scale := r
    iO := hr
    bII := congrArg (fun R : ℝ => R ^ (-1 / 2 : ℝ)) hscalar.symm
    carrier := U
    rO := N.patch.rO.preimage e.continuous
    coordinate := c
    cO := f
    cO_eq := fun _ => rfl
    acz := e.symm.contMDiff.comp_contMDiffOn N.patch.av5
    dD := N.patch.inverse ∘ e
    aa3 := fun y hy => N.patch.inverse_domain (e y) hy
    dD_left := ?_
    dD_right := ?_
    afX := N.patch.yF.comp e.contMDiff.contMDiffOn
      (fun _ hy => hy)
    lK := f '' (univ ×ˢ ({0} : Set ℝ))
    amF := rfl
    aay := ?_
    abQ := ?_
    alC := cyl
    bWY := ?_
    aj0 := ?_
  }
  · intro z
    change N.patch.inverse (N.patch.coordinate (z.1, z.2.val)) = (z.1, z.2.val)
    exact N.patch.aZ1 ⟨mem_univ _, z.2.property⟩
  · intro y hy
    change e.symm (N.patch.coordinate (N.patch.inverse (e y))) = y
    exact (congrArg e.symm (N.patch.aZ2 hy)).trans
      (e.symm_apply_apply y)
  · obtain ⟨q, hq⟩ := N.patch.brd
    refine ⟨(q, 0), ⟨mem_univ _, rfl⟩, ?_⟩
    exact congrArg e.symm hq
  · rintro y ⟨z, hz, rfl⟩
    change N.patch.coordinate z ∈ N.patch.carrier
    rw [← N.patch.baW]
    refine ⟨z, ⟨mem_univ _, ?_⟩, rfl⟩
    have hz0 : z.2 = 0 := hz.2
    rw [hz0]
    exact ⟨neg_lt_zero.mpr N.patch.length_pos, N.patch.length_pos⟩
  · intro h y _hy
    exact lSl F.base.flow N.agF (r⁻¹ ^ 2) _
      (Ioc (-1 : ℝ) 0) U htime h y
  · obtain ⟨hsmooth, b, hb, nQ⟩ := N.close
    refine ⟨?_, b, hb, ?_⟩
    · intro s hs
      exact (congrArg (akJ epsilon) (hpull s hs)).mpr
        (hsmooth s (ana hs))
    · intro s hs z hz
      exact (congrArg (fun B => ah1 s B ⌊epsilon⁻¹⌋₊ z ≤ b)
        (hpull s hs)).mpr (nQ s (ana hs) z hz)
theorem lSt (P : aov)
    {atlas : a4w} {g₀ : k5}
    {F : anL g₀} {t epsilon C : ℝ} {x : cZ} {I : Set ℝ}
    (N : a6W atlas F t epsilon x I) (ana : Ioc (-1 : ℝ) 0 ⊆ I) :
    aRg (F := aNe F.base.flow) t
      ((ase N.agF).symm x) epsilon C :=
  .b9 (N.tozS P ana) rfl
end PoincareMT.a6W
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.lN.aiF
theorem asd (P : aov) {g₀ : k5}
    (F : anL g₀) (N : cSS F)
    {a : ℝ} (ha : a ∈ Ico 0 F.base.lifetime) (p : (slice (Ico 0 F.base.lifetime) a).carrier) :
    chx (aNe F.base.flow) ⟨a, p⟩ N.kappa N.radius := by
  intro r hr aao ko e hzero kq
  have hstart : r ^ 2 ≤ a := by
    by_contra h
    have hmid : (a - r ^ 2) / 2 ∈ Ioc (a - r ^ 2) a :=
      ⟨by linarith, by linarith [ha.1]⟩
    have hnonneg := (ko hmid).1
    linarith
  have h₀ : 0 ∈ Ioc (-(r ^ 2)) 0 := ⟨neg_neg_of_pos (sq_pos_of_pos hr), le_rfl⟩
  refine (N.bound a ha p.val r hr aao hstart ?_).trans_eq
    (volume_ball P F.base.flow ha p.val r).symm
  intro s hs q hq
  have hnorm : s - a ∈ Ioc (-(r ^ 2)) 0 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let q' : (slice (Ico 0 F.base.lifetime) a).carrier := ⟨q, ha⟩
  have hq' : q' ∈ (metric F.base.flow a).ball p r :=
    (ceW P F.base.flow ha p.val r).subset ⟨q, hq, rfl⟩
  have hc := w5J P F.base.flow e isPreconnected_Ioc h₀ (hzero h₀) hnorm hq'
  have htime : a + (s - a) / 1 = s := by ring
  have heq : (aNe F.base.flow).aPX (e.aaF (s - a) hnorm q') =
      (F.connection s).iQ q :=
    hc.trans (congrArg (fun u => (F.base.flow.connection u).iQ q) htime)
  have hb := kq (s - a) hnorm q' hq'
  exact (congrArg abs heq).symm.le.trans hb
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 5
open Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.lN
local notation:max "E" n:max => EuclideanSpace ℝ (Fin n)
local notation:max "G" n:max => E n →L[ℝ] E n →L[ℝ] ℝ
theorem w6G {n : ℕ}
    {aa1 : ℕ → RiemannianMetric n (E n)} {g : RiemannianMetric n (E n)}
    (aiq : ∀ k, aO (aa1 k)) (D : aO g)
    (adQ : ℕ → E n) (p : E n)
    (nQ : ∀ m ≤ 4, Tendsto
      (fun k => iteratedFDeriv ℝ m (aa1 k).jd (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ m g.jd p))) :
    Tendsto (fun k => fderiv ℝ (fderiv ℝ (aiq k).aF) (adQ k)) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ D.aF) p)) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  apply Poincare.Analysis.ceV b
  intro i
  apply Poincare.Analysis.ceV b
  intro j
  have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E n) ℝ
    (fun a => if a = 0 then b i else b j)).continuous.continuousAt.tendsto.comp
      (py2 aiq D adQ p 2 nQ)
  simpa [Function.comp_def, iteratedFDeriv_two_apply] using h
private theorem w6H {n : ℕ}
    {aa1 : ℕ → RiemannianMetric n (E n)} {g : RiemannianMetric n (E n)}
    (aiq : ∀ k, aO (aa1 k)) (D : aO g)
    (adQ : ℕ → E n) (p u : E n) {ckj : ℕ → E n} {v : E n}
    (hzero : Tendsto (fun k => (aa1 k).jd (adQ k)) atTop
      (𝓝 (g.jd p)))
    (hone : Tendsto (fun k => fderiv ℝ (aa1 k).jd (adQ k)) atTop
      (𝓝 (fderiv ℝ g.jd p)))
    (hv : Tendsto ckj atTop (𝓝 v)) :
    Tendsto (fun k => (aiq k).aeZ u (ckj k) (adQ k)) atTop
      (𝓝 (D.aeZ u v p)) := by
  have hi : (g.jd p).IsInvertible := by convert! g.akx p
  have hinv := (hi.contDiffAt_map_inverse (n := 0)).continuousAt.tendsto.comp hzero
  have hK : Qn (fun z : (E n →L[ℝ] G n) × E n =>
      asL z.1 u z.2) := by
    have hf : Qn (fun C : G n => C.flip) :=
      (ContinuousLinearMap.flipₗᵢ ℝ (E n) (E n) ℝ).continuous
    have hf' : Qn (fun C : E n →L[ℝ] G n => C.flip) :=
      (ContinuousLinearMap.flipₗᵢ ℝ (E n) (E n) (E n →L[ℝ] ℝ)).continuous
    unfold asL
    fun_prop
  have hcov := hK.continuousAt.tendsto.comp (hone.prodMk_nhds hv)
  simp_rw [aO.aeZ, aO.bbL]
  exact (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
    (hinv.prodMk_nhds hcov)
theorem w6v {n : ℕ}
    {aa1 : ℕ → RiemannianMetric n (E n)} {g : RiemannianMetric n (E n)}
    (aiq : ∀ k, aO (aa1 k)) (D : aO g)
    (adQ : ℕ → E n) (p : E n)
    (nQ : ∀ m ≤ 4, Tendsto
      (fun k => iteratedFDeriv ℝ m (aa1 k).jd (adQ k)) atTop
      (𝓝 (iteratedFDeriv ℝ m g.jd p))) :
    Tendsto (fun k => (aiq k).laplacian (aiq k).aF (adQ k)) atTop
      (𝓝 (D.laplacian D.aF p)) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hzero : Tendsto (fun k => (aa1 k).jd (adQ k)) atTop
      (𝓝 (g.jd p)) := by
    have h := ((continuousMultilinearCurryFin0 ℝ (E n) (G n)).continuous.tendsto _).comp
      (nQ 0 (by omega))
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply] using h
  have hone : Tendsto (fun k => fderiv ℝ (aa1 k).jd (adQ k)) atTop
      (𝓝 (fderiv ℝ g.jd p)) := by
    let C := continuousMultilinearCurryFin1 ℝ (E n) (G n)
    have heq (f : E n → G n) (y : E n) :
        C (iteratedFDeriv ℝ 1 f y) = fderiv ℝ f y := by
      ext v
      simp [C, continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    have h := (C.continuous.tendsto _).comp (nQ 1 (by omega))
    simpa only [Function.comp_def, heq] using h
  have hdf := py1 aiq D adQ p
    (fun m hm => nQ m (by omega))
  have hdd := w6G aiq D adQ p nQ
  have hi : (g.jd p).IsInvertible := by convert! g.akx p
  have hinv := (hi.contDiffAt_map_inverse (n := 0)).continuousAt.tendsto.comp hzero
  have ays (i : Fin n) :=
    ((ContinuousLinearMap.apply ℝ (E n) (EuclideanSpace.proj (𝕜 := ℝ) i)).continuous.tendsto
      ((g.jd p).inverse)).comp hinv
  have w6I (i : Fin n) :=
    ((ContinuousLinearMap.apply ℝ (E n →L[ℝ] ℝ) (b i)).continuous.tendsto _).comp hdd
  have hterm (i : Fin n) :=
    (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
      ((w6I i).prodMk_nhds (ays i))
  have hconn (i : Fin n) := w6H aiq D adQ p (b i)
    hzero hone (ays i)
  have heq (g' : RiemannianMetric n (E n)) (D' : aO g') (x : E n) :
      D'.laplacian D'.aF x =
        (∑ i, fderiv ℝ (fderiv ℝ D'.aF) x (b i)
          ((g'.jd x).inverse (EuclideanSpace.proj i))) -
        fderiv ℝ D'.aF x (∑ i, D'.aeZ (b i)
          ((g'.jd x).inverse (EuclideanSpace.proj i)) x) := by
    rw [D'.ens (lR6 D' x)]
    simp only [b, aO.aeZ, aO.bbL]
    rfl
  simp_rw [heq]
  exact (tendsto_finsetSum Finset.univ (fun i _ => hterm i)).sub
    ((continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
      (hdf.prodMk_nhds (tendsto_finsetSum Finset.univ (fun i _ => hconn i))))
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
variable (P : aov) {g₀ : k5}
  (E : agj g₀)
  (t : ℕ → ℝ) (x : ℕ → cZ)
  (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
  (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
noncomputable def afJ : aew where
  flow _ := aNe E.flow.base.flow
  base k := ⟨t k, ⟨x k, ht k⟩⟩
  aez k := (E.ahx (ht k) (x k)).trans_eq
    (scalar_eq P E.flow.base.flow (ht k) (x k)).symm
  bts := hR.congr' (Eventually.of_forall
    (fun k => (scalar_eq P E.flow.base.flow (ht k) (x k)).symm))
theorem cCa (k : ℕ) :
    (afJ P E t x ht hR).scale k =
      (E.flow.connection (t k)).aF (x k) :=
  scalar_eq P E.flow.base.flow (ht k) (x k)
theorem pzp :
    Tendsto (fun k => (afJ P E t x ht hR).scale k * t k) atTop atTop := by
  have heq : (fun k => (afJ P E t x ht hR).scale k * t k) =
      (fun k => (E.flow.base.flow.connection (t k)).aF (x k) * t k) := by
    funext k
    exact congrArg (fun R : ℝ => R * t k) (cCa P E t x ht hR k)
  rw [heq]
  exact E.flow.base.w4t t x ht hR
theorem w7b (S : aew) (k : ℕ)
    (y : ((S.flow k).slice (S.base k).1).carrier) {mu : ℝ} (hmu : 0 ≤ mu) :
    irA S k y mu ≤ mu := by
  have hQ : 0 < S.scale k := S.aez k
  have hmax : 0 < max (S.scale k) ((S.flow k).scalar ⟨(S.base k).1, y⟩) :=
    hQ.trans_le (le_max_left _ _)
  exact (div_le_iff₀ hmax).2 (mul_le_mul_of_nonneg_left (le_max_left _ _) hmu)
theorem w6c {mu : ℝ} (hmu : 0 ≤ mu) :
    irz (afJ P E t x ht hR) mu := by
  intro A _
  filter_upwards [(pzp P E t x ht hR).eventually_ge_atTop mu]
    with k hk
  intro y _
  exact ⟨w68 E.flow.base.flow (ht k) y _
    ((afJ P E t x ht hR).aez k) _
    ((w7b _ k y hmu).trans hk)⟩
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.lN
theorem w8P
    (B : ℝ → abl)
    (axC : ∀ u ≤ 0, ∀ z v w,
      B u z v w = (1 + 2 * u) * B 0 z v w - 2 * u * B (-1 / 2) z v w)
    (epsilon : ℝ) (hs0 : akJ epsilon (B 0))
    (lSK : akJ epsilon (B (-1 / 2)))
    (order : ℕ) (u : ℝ) (hu : u ∈ Icc (-2 : ℝ) 0)
    (z : e8) (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (b : ℝ) (hb : 0 ≤ b)
    (h0 : ah1 0 (B 0) order z ≤ b)
    (kF : ah1 (-1 / 2) (B (-1 / 2)) order z ≤ b) :
    ah1 u (B u) order z ≤
      ((order + 1 : ℕ) : ℝ) * (18 + 32 * 2 ^ (order + 2)) * b := by
  let c := chartAt (Qa ℝ (Fin 2)) z.1
  let p : n6 := (c z.1, z.2)
  have hp : p ∈ c.target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ :=
    ⟨c.map_source (mem_chart_source _ _), hz⟩
  have hu1 : u < 1 := hu.2.trans_lt zero_lt_one
  have hA : (1 + 2 * u) ^ 2 ≤ 9 := by
    have h := mul_nonneg (show 0 ≤ 1 + 2 * u + 3 by linarith [hu.1])
      (show 0 ≤ 3 - (1 + 2 * u) by linarith [hu.2])
    nlinarith only [h]
  have hB : (-2 * u) ^ 2 ≤ 16 := by
    have h := mul_nonneg (show 0 ≤ -2 * u + 4 by linarith [hu.2])
      (show 0 ≤ 4 - (-2 * u) by linarith [hu.1])
    nlinarith only [h]
  have hterm (k : ℕ) (hk : k ≤ order) :
      akP u c p (abt u c (B u) k p) ≤
        (18 + 32 * 2 ^ (order + 2)) * b := by
    let T := abt 0 c (B 0) k p
    let S := abt (-1 / 2) c (B (-1 / 2)) k p
    have hEq : abt u c (B u) k p =
        fun a => (1 + 2 * u) * T a + (-2 * u) * S a := by
      funext a
      rw [w8Q B axC epsilon hs0 lSK
        u hu.2 z.1 k p hp a]
      dsimp only [T, S]
      ring
    have hT : akP u c p T ≤ b :=
      (lSL hu.2 zero_lt_one z.1 z.2 T).trans
        ((fWi zero_lt_one (B 0) z hk).trans h0)
    have hS : akP u c p S ≤ 2 ^ (2 + k) * b :=
      (lSL hu.2 zero_lt_one z.1 z.2 S).trans
        ((w8R z.1 z.2 S).trans
          (mul_le_mul_of_nonneg_left
            ((fWi (by norm_num : (-1 / 2 : ℝ) < 1)
              (B (-1 / 2)) z hk).trans kF) (by positivity)))
    have hpw : (2 : ℝ) ^ (2 + k) ≤ 2 ^ (order + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [hEq]
    calc
      _ ≤ 2 * (1 + 2 * u) ^ 2 * akP u c p T +
          2 * (-2 * u) ^ 2 * akP u c p S :=
        w8S hu1 z.1 z.2 _ _ T S
      _ ≤ 2 * (1 + 2 * u) ^ 2 * b + 2 * (-2 * u) ^ 2 * (2 ^ (2 + k) * b) :=
        add_le_add (mul_le_mul_of_nonneg_left hT (by positivity))
          (mul_le_mul_of_nonneg_left hS (by positivity))
      _ ≤ 18 * b + 32 * (2 ^ (2 + k) * b) :=
        add_le_add (mul_le_mul_of_nonneg_right (by nlinarith only [hA]) hb)
          (mul_le_mul_of_nonneg_right (by nlinarith only [hB])
            (mul_nonneg (by positivity) hb))
      _ ≤ 18 * b + 32 * (2 ^ (order + 2) * b) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpw hb) (show (0 : ℝ) ≤ 32 by norm_num))
      _ = _ := by ring
  unfold ah1
  calc
    _ ≤ ∑ _k ∈ Finset.range (order + 1), (18 + 32 * 2 ^ (order + 2)) * b :=
      Finset.sum_le_sum fun k hk => hterm k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
theorem w9h
    (g : RiemannianMetric 3 cZ) {length : ℝ} {x : cZ}
    (N : ah5 length x) (c l : ℝ) (hc : 0 < c) (hl : 0 < l)
    (hcl : c * l ≤ length) (q : aZ) (p : n6)
    (hp : p.2 ∈ Ioo (-l) l) (i j : Fin 3) :
    vh
      (oP g (N.dqm c l hc hl hcl).coordinate)
      (chartAt (Qa ℝ (Fin 2)) q) p i j =
      (if i = 2 then c else 1) * (if j = 2 then c else 1) *
        vh (oP g N.coordinate)
          (chartAt (Qa ℝ (Fin 2)) q) (p.1, c * p.2) i j := by
  let ch := chartAt (Qa ℝ (Fin 2)) q
  let d := mfderiv (𝓡 2) (𝓡 2) ch.symm p.1
  let w (a : Fin 3) : n6 :=
    (d (oK a).1, (oK a).2)
  have hw (a : Fin 3) : (d (oK a).1,
      c * (oK a).2) =
        (if a = 2 then c else 1) • w a := by
    fin_cases a <;> simp [w, oK]
  have hh := xbX g N c l hc hl hcl (ch.symm p.1, p.2) hp
    (w i) (w j)
  change oP g (N.dqm c l hc hl hcl).coordinate
    (ch.symm p.1, p.2) (w i) (w j) = _
  rw [hh]
  change oP g N.coordinate (ch.symm p.1, c * p.2)
    (d (oK i).1, c * (oK i).2)
    (d (oK j).1, c * (oK j).2) = _
  rw [hw i, hw j]
  change g.inner (N.coordinate (ch.symm p.1, c * p.2))
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.coordinate
      (ch.symm p.1, c * p.2) ((if i = 2 then c else 1) • w i))
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.coordinate
      (ch.symm p.1, c * p.2) ((if j = 2 then c else 1) • w j)) = _
  rw [map_smul, map_smul, map_smul, smul_apply, map_smul]
  simp only [smul_eq_mul]
  dsimp only [vh, oP, ch, w, d]
  ring
theorem w9i (Q c u v : ℝ) (hunit : Q * c ^ 2 = 1)
    (q : aZ) (p : n6) (i j : Fin 3) :
    Q * (if i = 2 then c else 1) * (if j = 2 then c else 1) *
        ab6 v (chartAt (Qa ℝ (Fin 2)) q) (p.1, c * p.2) i j -
      ab6 u (chartAt (Qa ℝ (Fin 2)) q) p i j =
      (Q * (1 - v) - (1 - u)) *
        ((ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p i j) -
          (oK i).2 * (oK j).2) := by
  rw [dUl, dUl, dUl]
  fin_cases i <;> fin_cases j <;> simp [oK, pow_two]
  all_goals ring_nf at hunit ⊢
  all_goals nlinarith only [hunit]
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
variable {M : Type} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem lSG
    {g : RiemannianMetric 3 M} (D : aO g) (x : M) :
    aje g D x = Real.sqrt (M04.aOX g D.aF x) := by
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [fWj, RiemannianMetric.cV]
  congr 1
  simp only [M04.aOX, ← D.aha]
  change inner ℝ (D.gradient D.aF x) (D.gradient D.aF x) =
    ∑ i, (inner ℝ (D.gradient D.aF x) (g.orthonormalBasis x i)) ^ 2
  rw [real_inner_self_eq_norm_sq, OrthonormalBasis.sum_sq_inner_left]
theorem w8t {J : Set ℝ} (F : bY 3 M J) :
    Qg (fun p : ℝ × M => aje (F.metric p.1)
      (F.connection p.1) p.2) (J ×ˢ univ) := by
  classical
  let q := fun p : ℝ × M => (F.connection p.1).aF p.2
  let T : (p : ℝ × M) → MultilinearMap ℝ (fun _ : Fin 2 => Qf (𝓡 3) p.2) ℝ :=
    fun p => MultilinearMap.mk' (R := ℝ)
      (fun v => mvfderiv (𝓡 3) (fun y => q (p.1, y)) p.2 (v 0) *
        mvfderiv (𝓡 3) (fun y => q (p.1, y)) p.2 (v 1))
      (by
        intro v i a b
        fin_cases i <;> simp [Function.update, map_add, add_mul, mul_add])
      (by
        intro v i c a
        fin_cases i <;> simp [Function.update, map_smul, smul_eq_mul, mul_assoc, mul_left_comm])
  have htrace := M04.gwr F isOpen_univ T (by
    intro V hV hVU X Y hX hY
    have hq := F.bAa.mono (prod_mono Subset.rfl hVU)
    exact ((M04.cf2 hV hq hX).mul
      (M04.cf2 hV hq hY)).continuousOn)
  have aek : Qg (fun p : ℝ × M =>
      M04.aOX (F.metric p.1) (F.connection p.1).aF p.2)
      (J ×ˢ univ) := by
    simpa only [M04.aOX, T, q, MultilinearMap.mk'_apply, pow_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using htrace
  convert! aek.sqrt using 1
  ext p
  exact lSG (F.connection p.1) p.2
theorem w8u [T2Space M]
    {J : Set ℝ} (F : bY 3 M J) :
    Qg (fun p : ℝ × M =>
      (F.connection p.1).laplacian (F.connection p.1).aF p.2 +
        2 * (F.connection p.1).z6 p.2) (J ×ˢ univ) :=
  (M04.eOj F F.bAa).add
    (continuousOn_const.mul (M04.dMY F))
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation "V" => n6
theorem pAe
    (A : ℕ → ℝ → ℝ) (b s : ℕ → ℝ) (s₀ : ℝ) (q : ℕ → aZ)
    (order : ℕ) (hs : Tendsto s atTop (𝓝 s₀)) (hb : Tendsto b atTop (𝓝 1))
    (hA : ∀ k, Qp ℝ ∞ (A k) (s k))
    (nQ : ∀ r ≤ order, Tendsto
      (fun k => iteratedFDeriv ℝ r (fun y => A k y - 2) (s k)) atTop (𝓝 0)) :
    Tendsto (fun k => ah1 0 (bDn (A k) (b k))
      order (q k, s k)) atTop (𝓝 0) := by
  let p (k : ℕ) : V := (0, s k)
  let p₀ : V := (0, s₀)
  have hp : Tendsto p atTop (𝓝 p₀) := tendsto_const_nhds.prodMk_nhds hs
  have nT (h : V → ℝ) (hh : ContDiff ℝ ∞ h) (r : ℕ) :
      akd r (fun _ : ℕ => h) p := by
    intro j _hj
    have hc := (hh.contDiffAt.continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top (a := (j : ℕ∞)))).tendsto.comp hp
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hc).exists_norm_le
    exact ⟨C, fun k => hC _ (mem_range_self k)⟩
  let angular (i j : Fin 3) (y : V) :=
    (ab6 0 (chartAt (Qa ℝ (Fin 2)) (q 0)) y i j -
      (oK i).2 * (oK j).2) / 2
  have hang (i j : Fin 3) : ContDiff ℝ ∞ (angular i j) :=
    ((a22 0 (q 0) i j).sub contDiff_const).div_const 2
  let F k (y : V) := A k y.2 - 2
  have hF (k : ℕ) : Qp ℝ ∞ (F k) (p k) :=
    ((hA k).comp (p k) contDiffAt_snd).sub contDiffAt_const
  have cBT (r : ℕ) (hr : r ≤ order) : Tendsto
      (fun k => iteratedFDeriv ℝ r (F k) (p k)) atTop (𝓝 0) := by
    change Tendsto (fun k => iteratedFDeriv ℝ r
      ((fun y => A k y - 2) ∘ (Prod.snd : V → ℝ)) (p k)) atTop (𝓝 0)
    apply lSO (nT (Prod.snd : V → ℝ) contDiff_snd r)
      (Eventually.of_forall fun _ => contDiffAt_snd)
      (Eventually.of_forall fun k => (hA k).sub contDiffAt_const)
    exact fun j hj => nQ j (hj.trans hr)
  have aDA : Tendsto (fun k => b k ^ 2 - 1) atTop (𝓝 0) := by
    simpa only [one_pow, sub_self] using (hb.pow 2).sub_const 1
  have fVT (r : ℕ) : Tendsto
      (fun k => iteratedFDeriv ℝ r (fun _ : V => b k ^ 2 - 1) (p k)) atTop (𝓝 0) := by
    cases r with
    | zero =>
      have h := ((continuousMultilinearCurryFin0 ℝ V ℝ).symm.continuous.tendsto 0).comp
        aDA
      simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def, map_zero] using h
    | succ r =>
      simpa only [iteratedFDeriv_succ_const, Pi.zero_apply] using tendsto_const_nhds
  have zL (r : ℕ) (hr : r ≤ order) (i j : Fin 3) : Tendsto
      (fun k => iteratedFDeriv ℝ r (fun y =>
        vh (bDn (A k) (b k))
          (chartAt (Qa ℝ (Fin 2)) (q k)) y i j -
        ab6 0 (chartAt (Qa ℝ (Fin 2)) (q k)) y i j) (p k))
      atTop (𝓝 0) := by
    let c := (oK i).2 * (oK j).2
    have h1 := it7 (ContinuousLinearMap.mul ℝ ℝ)
      (fun l hl => cBT l (hl.trans hr)) (nT (angular i j) (hang i j) r)
      (Eventually.of_forall hF) (Eventually.of_forall fun _ => (hang i j).contDiffAt)
    have h2 := it7 (ContinuousLinearMap.mul ℝ ℝ)
      (fun l _ => fVT l) (nT (fun _ : V => c) contDiff_const r)
      (Eventually.of_forall fun _ => contDiffAt_const)
      (Eventually.of_forall fun _ => contDiffAt_const)
    have hsum := h1.add h2
    simp only [add_zero] at hsum
    apply hsum.congr'
    filter_upwards [] with k
    have heq : (fun y : V =>
        vh (bDn (A k) (b k))
          (chartAt (Qa ℝ (Fin 2)) (q k)) y i j -
        ab6 0 (chartAt (Qa ℝ (Fin 2)) (q k)) y i j) =
      (fun y => F k y * angular i j y + (b k ^ 2 - 1) * c) := by
      funext y
      have h := w97 (A k) (b k) (q k) (q 0) y i j
      simpa only [F, angular, c, mul_assoc] using h
    rw [heq]
    have horder : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
    exact (fun_iteratedFDeriv_add_apply
      (((hF k).mul (hang i j).contDiffAt).of_le horder)
      ((contDiffAt_const (c := (b k ^ 2 - 1) * c)).of_le horder)).symm
  have h := jRj order
    (fun _ => 0) (fun _ => zero_lt_one) 0 zero_lt_one tendsto_const_nhds q
    (fun k => bDn (A k) (b k)) (fun _ => a1I)
    s s₀ hs (fun k i j => lSF (b k) (q k) (hA k) i j)
    (fun k i j => (a22 0 (q k) i j).contDiffAt) zL
  simpa only [a1I, pzX] using h
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Ip" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem pAF (q : aZ)
    (Y : (p : aZ × ℝ) → Qf Ip p) (x : V) :
    (wP (mpullback (𝓡 3) Ip (ak1 q) Y x)).2 =
      (Y (ak1 q x)).2 := by
  have h := (fWg q x).self_apply_inverse (Y (ak1 q x))
  have hs := congrArg (fun v : Qf Ip (ak1 q x) => v.2) h
  simpa only [dEI, mpullback] using! hs
variable {M : Type*} [Qb M] [Qd V M]
  [Qe (𝓡 3) ∞ M] [Qh M] [Qj M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
  {K : oz 3 M}
noncomputable def eb2 (N : ais K)
    (q : aZ) (Z : (p : M) → Qf (𝓡 3) p) : V → V :=
  mpullback (𝓡 3) Ip (ak1 q) (mpullback Ip (𝓡 3) N.cover Z)
theorem xbY (N : ais K)
    (q : aZ) (Z : (p : M) → Qf (𝓡 3) p) {x y : V}
    (aAW : ak1 q y = a0N (ak1 q x)) :
    (wP (eb2 N q Z y)).2 =
      -(wP (eb2 N q Z x)).2 := by
  let Y := mpullback Ip (𝓡 3) N.cover Z
  calc
    _ = (Y (ak1 q y)).2 := pAF q Y y
    _ = (Y (a0N (ak1 q x))).2 :=
      congrArg (fun p : aZ × ℝ => (Y p).2) aAW
    _ = -(Y (ak1 q x)).2 := xbZ N Z _
    _ = _ := congrArg (fun r : ℝ => -r) (pAF q Y x).symm
theorem xb0 (N : ais K)
    (q : aZ) (bA0 : ℕ → (p : M) → Qf (𝓡 3) p)
    {Z : V → V} {x y : V}
    (aAW : ak1 q y = a0N (ak1 q x))
    (hx : Tendsto (fun k => eb2 N q (bA0 k) x) atTop (𝓝 (Z x)))
    (hy : Tendsto (fun k => eb2 N q (bA0 k) y) atTop (𝓝 (Z y))) :
    (wP (Z y)).2 = -(wP (Z x)).2 := by
  have hc : Qn (fun v : V => (wP v).2) :=
    continuous_snd.comp wP.continuous
  have hxx := (hc.tendsto _).comp hx
  have hyy := (hc.tendsto _).comp hy
  have he : (fun k => -(wP (eb2 N q (bA0 k) x)).2)
      =ᶠ[atTop] (fun k => (wP (eb2 N q (bA0 k) y)).2) :=
    Eventually.of_forall fun k => (xbY N q (bA0 k) aAW).symm
  exact tendsto_nhds_unique hyy (hxx.neg.congr' he)
theorem xb1
    (N : ais K) (q : aZ)
    (bA0 : ℕ → (p : M) → Qf (𝓡 3) p)
    {Ω : Set V} (hΩ : IsOpen Ω) (hconnected : IsPreconnected Ω)
    {Z : V → V} (hZ : Qm ℝ ∞ Z Ω)
    (aum : ∀ x ∈ Ω, ∀ v : V, (lTm N 0 q).connection Z x v = 0)
    {x y : V} (hxΩ : x ∈ Ω) (hyΩ : y ∈ Ω)
    (hunit : (iug N 0 q).inner x (Z x) (Z x) = 1)
    (aAW : ak1 q y = a0N (ak1 q x))
    (hx : Tendsto (fun k => eb2 N q (bA0 k) x) atTop (𝓝 (Z x)))
    (hy : Tendsto (fun k => eb2 N q (bA0 k) y) atTop (𝓝 (Z y))) : False := by
  obtain ⟨c, hc, aeV⟩ := pAG N.sphere 0 le_rfl q
  exact xb2 (lTm N 0 q)
    (fmz N.sphere 0 q) hΩ hconnected
    (fun x _ => xb3 N 0 le_rfl q x) hZ aum hxΩ hyΩ hunit
    (fun u v hu hv huv => (aeV _ u v hu hv huv).symm ▸ hc)
    (xb0 N q bA0 aAW hx hy)
end PoincareMT.lN
end
