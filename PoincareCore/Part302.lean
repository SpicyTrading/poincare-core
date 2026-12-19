/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part295
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => ContMDiffOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
open ahp
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qa E2 S2}
theorem mu9
    (data : ayn M P p e) (i : Fin 3) :
    ∃ q ∈ data.toalJ.a8e i,
      inner Real (M.v : E3) (data.toalJ.aa7 q) ∉
        data.toalJ.I ∧
      mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun y : S2 => inner Real (M.v : E3)
          (data.toalJ.aa7 y)) q = 0 := by
  let : LocallyConnectedSpace S2 := ChartedSpace.locallyConnectedSpace E2 S2
  let h : S2 → Real := fun q =>
    inner Real (M.v : E3) (data.toalJ.aa7 q)
  let O : Set S2 := {q | h q ∉ data.toalJ.I}
  let K := data.toalJ.a8e i
  have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h :=
    (innerSL Real (M.v : E3)).contMDiff.comp
      (data.toalJ.aa7.contMDiff.comp contMDiff_coe_sphere)
  have hO : IsOpen O :=
    (isClosed_Icc.preimage hh.continuous).isOpen_compl
  have hK : IsCompact K := by
    have hc : IsCompact (data.am9 i '' closedBall (0 : E2) 1) :=
      (isCompact_closedBall (0 : E2) 1).image_of_continuousOn
        ((data.am9 i).continuousOn.mono (data.cvS i))
    rw [data.cir] at hc
    exact hc
  have aqD : data.aZa i ∈ O := data.dGP i
  have j7Y : data.aZa i ∈ K :=
    subset_closure (mem_connectedComponentIn aqD)
  have hnhds (q : S2) (hq : q ∈ K) (hqO : q ∈ O) : K ∈ 𝓝 q := by
    have hV := hO.connectedComponentIn (x := q)
    have hqV := mem_connectedComponentIn hqO
    obtain ⟨z, hzV, hzC⟩ := mem_closure_iff.mp hq _ hV hqV
    have hzq := connectedComponentIn_eq hzV
    have hzs := connectedComponentIn_eq hzC
    have hqC : q ∈ connectedComponentIn O (data.aZa i) := by
      rw [hzs, ← hzq]
      exact hqV
    exact mem_of_superset (hO.connectedComponentIn.mem_nhds hqC) subset_closure
  have hsplit : h (data.aZa i) < data.ends.adT ∨
      data.ends.adM < h (data.aZa i) := by
    change ¬ (_ ≤ _ ∧ _ ≤ _) at aqD
    simpa only [not_and_or, not_le] using aqD
  rcases hsplit with hbelow | habove
  · obtain ⟨q, hqK, hmin⟩ := hK.exists_isMinOn ⟨data.aZa i, j7Y⟩
      hh.continuous.continuousOn
    have hqO : q ∈ O := by
      exact fun hc => (not_le_of_gt ((hmin j7Y).trans_lt hbelow)) hc.1
    refine ⟨q, hqK, hqO, ?_⟩
    exact Poincare.Geometry.Manifold.b8N hh
      (hmin.isLocalMin (hnhds q hqK hqO))
  · obtain ⟨q, hqK, hmax⟩ := hK.exists_isMaxOn ⟨data.aZa i, j7Y⟩
      hh.continuous.continuousOn
    have hqO : q ∈ O := by
      exact fun hc => (not_le_of_gt (habove.trans_le (hmax j7Y))) hc.2
    refine ⟨q, hqK, hqO, ?_⟩
    have hn := Poincare.Geometry.Manifold.b8N hh.neg
      (hmax.isLocalMax (hnhds q hqK hqO)).neg
    change mfderiv (𝓡 2) 𝓘(Real, Real) (-h) q = 0 at hn
    simpa only [mfderiv_neg, neg_eq_zero] using hn
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp.a8d
private abbrev E3 := EuclideanSpace Real (Fin 3)
def Rz : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ where
  toFun y := WithLp.toLp 2 ![y 0, y 1, -y 2]
  invFun y := WithLp.toLp 2 ![y 0, y 1, -y 2]
  left_inv y := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp
  contMDiff_toFun := by
    apply ContDiff.contMDiff
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 3)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 3)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := Real) (2 : Fin 3)).contDiff.neg
  contMDiff_invFun := by
    apply ContDiff.contMDiff
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 3)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 3)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := Real) (2 : Fin 3)).contDiff.neg
@[simp] theorem afvy (y : E3) : Rz y 0 = y 0 := rfl
@[simp] theorem afvz (y : E3) : Rz y 1 = y 1 := rfl
@[simp] theorem j7J (y : E3) : Rz y 2 = -y 2 := rfl
@[simp] theorem cvY (y : E3) : Rz (Rz y) = y := Rz.symm_apply_apply y
end Poincare.Manifold.kG.ahp.a8d
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Terminal
open ahp adw Poincare.Geometry.Euclidean
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
private theorem qq8
    {v : E3} {g : S2 → E3} {B : Set Real}
    {D : adw v g B} {C : Set S2} {h : S2 → Real} {a b : Real}
    (A : aUX D C h a b) (haD : a ≤ D.center) (hDb : D.center < b)
    (p : S2) (hp : b < inner Real v (g p)) :
    ∃ m : Qa E2 S2,
      closedBall 0 1 ⊆ m.source ∧
      Qb (𝓡 2) (𝓡 2) ∞ m m.source ∧
      Qb (𝓡 2) (𝓡 2) ∞ m.symm m.target ∧
      m '' closedBall 0 1 = A.bGK b ∧
      m '' sphere (0 : E2) 1 = range (fun q : S1 => A.chart (q, b)) := by
  obtain ⟨hf, hi, hd⟩ := A.zB1 haD ⟨hDb.le, le_rfl⟩
  have kZ : A.bGK b ≠ univ := by
    intro heq
    have hh := A.mrf hDb.le le_rfl
      (heq.symm ▸ mem_univ p)
    exact (not_le_of_gt hp) hh
  have hne : (_root_.interior (A.bGK b) \
      range (fun q : S1 => A.chart (q, b))).Nonempty := by
    have hpD : D.chart 0 ∈ D.chart '' closedBall (0 : E2) 1 :=
      mem_image_of_mem _ (mem_closedBall_self zero_le_one)
    refine ⟨D.chart 0, A.qq9 haD hDb le_rfl hpD, ?_⟩
    rintro ⟨q, hq⟩
    have hh := A.fq1 hpD
    rw [← hq, A.by4 q b ⟨hDb.le, le_rfl⟩] at hh
    exact (not_le_of_gt hDb) hh
  exact iHI hf hi hd
    (A.mrg haD le_rfl).isClosed kZ
    (A.zB2 haD hDb le_rfl) hne
private theorem zB3
    {v : E3} {g : S2 → E3} {B : Set Real}
    {D : adw v g B} {C : Set S2} {h : S2 → Real} {a b : Real}
    (A : blD D C h a b) (hDb : D.center ≤ b) (haD : a < D.center)
    (p : S2) (hp : inner Real v (g p) < a) :
    ∃ m : Qa E2 S2,
      closedBall 0 1 ⊆ m.source ∧
      Qb (𝓡 2) (𝓡 2) ∞ m m.source ∧
      Qb (𝓡 2) (𝓡 2) ∞ m.symm m.target ∧
      m '' closedBall 0 1 = A.bGK a ∧
      m '' sphere (0 : E2) 1 = range (fun q : S1 => A.chart (q, a)) := by
  have hp' : -a < inner Real v (arS D.avY (g p)) := by
    rw [aWU]
    exact neg_lt_neg hp
  obtain ⟨m, hms, hm, hmi, hmc, hmb⟩ := qq8 A.reflected
    (neg_le_neg hDb) (neg_lt_neg haD) p hp'
  refine ⟨m, hms, hm, hmi, hmc.trans (A.mrh a).symm, ?_⟩
  simpa only [blD.f2F] using hmb
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qa E2 S2}
set_option maxHeartbeats 400000 in
theorem zB4
    (d : alJ M P p e) (i : d.ends.a67) :
    ∃ m : Qa E2 S2,
      closedBall 0 1 ⊆ m.source ∧
      Qb (𝓡 2) (𝓡 2) ∞ m m.source ∧
      Qb (𝓡 2) (𝓡 2) ∞ m.symm m.target ∧
      m '' closedBall 0 1 = aQL d.ends i ∧
      m '' sphere (0 : E2) 1 =
        match i with
        | .inl j => range (d.ends.bhT j)
        | .inr j => range (d.ends.bt5 j) := by
  rcases i with i | i
  · let A := d.ends.lower i.1.1 i.1.2 i.2
    have hp : d.ends.adT < inner Real (M.v : E3) (g p) := by
      rw [d.bYi]
      linarith [d.aIP]
    obtain ⟨m, hms, hm, hmi, hmc, hmb⟩ := qq8 A
      (d.ends.fq5 i.1.1 i.1.2).1.le i.2 p hp
    refine ⟨m, hms, hm, hmi, ?_, hmb⟩
    change m '' closedBall (0 : E2) 1 = A.region ∪ i.1.1.chart '' closedBall (0 : E2) 1
    exact hmc.trans (union_comm (i.1.1.chart '' closedBall (0 : E2) 1) A.region)
  · let A := d.ends.upper i.1.1 i.1.2 i.2
    have hp : inner Real (M.v : E3) (g p) < d.ends.adM := by
      rw [d.bYj]
      linarith [d.aIP]
    obtain ⟨m, hms, hm, hmi, hmc, hmb⟩ := zB3
      (v := (M.v : E3)) (g := g) (D := i.1.1) (C := P.core)
      (h := d.ends.height) (a := d.ends.adM) (b := d.ends.upperBound) A
      (d.ends.fq5 i.1.1 i.1.2).2.le i.2 p hp
    refine ⟨m, hms, hm, hmi, ?_, hmb⟩
    change m '' closedBall (0 : E2) 1 = A.region ∪ i.1.1.chart '' closedBall (0 : E2) 1
    rw [A.cnr]
    exact hmc.trans (union_comm (i.1.1.chart '' closedBall (0 : E2) 1)
      (A.chart '' (univ ×ˢ Icc d.ends.adM i.1.1.center)))
theorem zAp
    (d : alJ M P p e) :
    ∃ m : Fin 3 → Qa E2 S2, ∀ i,
      closedBall 0 1 ⊆ (m i).source ∧
      Qb (𝓡 2) (𝓡 2) ∞ (m i) (m i).source ∧
      Qb (𝓡 2) (𝓡 2) ∞ (m i).symm (m i).target ∧
      m i '' closedBall 0 1 = aQL d.ends (d.labels i) ∧
      m i '' sphere (0 : E2) 1 =
        match d.labels i with
        | .inl j => range (d.ends.bhT j)
        | .inr j => range (d.ends.bt5 j) := by
  choose m hm using fun i => zB4 d (d.labels i)
  exact ⟨m, hm⟩
end Poincare.Manifold.kG.akl.Terminal
end
end
