/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Order.GroupWithZero.OrderIso
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Dist
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.IntermediateValue
import PoincareCore.Part096
import PoincareCore.Part095
import PoincareCore.Part097
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => OpenPartialHomeomorph
local notation:max "Qe" => TangentSpace
local notation:max "Qf" => NormedSpace
local notation:max "Qg" => ChartedSpace
local notation:max "Qh" => IsManifold
local notation:max "Qi" => ContMDiffOn
local notation:max "Qj" => MeasurableSpace
local notation:max "Qk" => IsCompact
local notation:max "Ql" => HasCompactSupport
local notation:max "Qm" => ContDiff
local notation:max "Qn" => ContMDiff
local notation:max "Qo" => BorelSpace
local notation:max "Qp" => Continuous
local notation:max "Qq" => ContinuousOn
local notation:max "Qr" => HasDerivAt
local notation:max "Qs" => IntervalIntegrable
local notation:max "Qt" => MDifferentiableAt
local notation:max "Qu" => InnerProductSpace
local notation:max "Qv" => PreconnectedSpace
local notation:max "Qw" => DecidableEq
local notation:max "Qx" => ContMDiffAt
local notation:max "Qy" => LocallyCompactSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
open Poincare.Analysis.Calculus
theorem RiemannianMetric.pYd
    {n : ℕ} {Y : Type*} [Qc Y]
    [Qg (Qa ℝ (Fin n)) Y] [Qh (𝓡 n) ∞ Y]
    (g : RiemannianMetric n Y)
    {p q : Qa ℝ (Fin n) → Y}
    {a : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin n)}
    (hq : Qt (𝓡 n) (𝓡 n) q (a x))
    (ha : DifferentiableAt ℝ a x) (heq : q ∘ a =ᶠ[𝓝 x] p) :
    (g.c7 q (a x)).bilinearComp (fderiv ℝ a x) (fderiv ℝ a x) =
      g.c7 p x := by
  ext v w
  exact g.c7r hq ha heq v w
variable {M X : Type u} [Qc M]
  [Qg (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  [Qc X]
  [Qg (Qa ℝ (Fin 3)) X] [Qh (𝓡 3) ∞ X]
theorem ecP.ygH
    {G : uO.{u}} {T : ℝ}
    {R : a5T G T M} {gT : RiemannianMetric 3 X} {i : X → M}
    (h : ecP R gT i) (hi : Qn (𝓡 3) (𝓡 3) ∞ i)
    {V : Set (Qa ℝ (Fin 3))} (hV : IsOpen V)
    {f : Qa ℝ (Fin 3) → X} (hf : Qi (𝓡 3) (𝓡 3) ∞ f V)
    (k : ℕ) (K : Set (Qa ℝ (Fin 3))) (hK : Qk K) (hKV : K ⊆ V) :
    TendstoUniformlyOn
      (fun t => iteratedFDeriv ℝ k ((R.flow.metric t).c7 (i ∘ f)))
      (iteratedFDeriv ℝ k (gT.c7 f)) (𝓝[<] T) K := by
  have hlocal : TendstoLocallyUniformlyOn
      (fun t => iteratedFDeriv ℝ k ((R.flow.metric t).c7 (i ∘ f)))
      (iteratedFDeriv ℝ k (gT.c7 f)) (𝓝[<] T) V := by
    apply hV.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
    intro x hx
    let c := extChartAt (𝓡 3) (f x)
    let W : Set (Qa ℝ (Fin 3)) := V ∩ f ⁻¹' c.source
    have hW : IsOpen W := hf.continuousOn.isOpen_inter_preimage hV
      (isOpen_extChartAt_source (f x))
    have hxW : x ∈ W := ⟨hx, mem_extChartAt_source (f x)⟩
    let a : Qa ℝ (Fin 3) → Qa ℝ (Fin 3) := c ∘ f
    have hfa (z : Qa ℝ (Fin 3)) (hz : z ∈ W) :
        Qx (𝓡 3) (𝓡 3) ∞ f z :=
      (hf z hz.1).contMDiffAt (hV.mem_nhds hz.1)
    have ha (z : Qa ℝ (Fin 3)) (hz : z ∈ W) :
        ContDiffAt ℝ ∞ a z := by
      apply contMDiffAt_iff_contDiffAt.mp
      exact ((contMDiffOn_extChartAt (n := ∞)).contMDiffAt
        (by simpa only [extChartAt_source] using
          (isOpen_extChartAt_source (f x)).mem_nhds hz.2)).comp z (hfa z hz)
    have haW : ContDiffOn ℝ ∞ a W := fun z hz => (ha z hz).contDiffWithinAt
    have hmap : MapsTo a W c.target := fun _ hz => c.map_source hz.2
    have a6y (z : Qa ℝ (Fin 3)) (hz : z ∈ c.target) :
        Qx (𝓡 3) (𝓡 3) ∞ c.symm z :=
      (contMDiffOn_extChartAt_symm (n := ∞) (f x)).contMDiffAt
        ((isOpen_extChartAt_target (f x)).mem_nhds hz)
    have iJ (z : Qa ℝ (Fin 3)) (hz : z ∈ W) :
        c.symm ∘ a =ᶠ[𝓝 z] f := by
      filter_upwards [hW.mem_nhds hz] with y hy
      exact c.left_inv hy.2
    have yha (z : Qa ℝ (Fin 3)) (hz : z ∈ W) :
        (i ∘ c.symm) ∘ a =ᶠ[𝓝 z] i ∘ f :=
      (iJ z hz).fun_comp i
    have hsource (t : ℝ) : EqOn
        (fun z => ((R.flow.metric t).c7 (i ∘ c.symm) (a z)).bilinearComp
          (fderiv ℝ a z) (fderiv ℝ a z))
        ((R.flow.metric t).c7 (i ∘ f)) W := by
      intro z hz
      exact (R.flow.metric t).pYd
        (((hi _).comp (a z) (a6y _ (hmap hz))).mdifferentiableAt (by simp))
        ((ha z hz).differentiableAt (by simp)) (yha z hz)
    have htarget : EqOn
        (fun z => (gT.c7 c.symm (a z)).bilinearComp
          (fderiv ℝ a z) (fderiv ℝ a z)) (gT.c7 f) W := by
      intro z hz
      exact gT.pYd
        ((a6y _ (hmap hz)).mdifferentiableAt (by simp))
        ((ha z hz).differentiableAt (by simp)) (iJ z hz)
    have hcompact (C : Set (Qa ℝ (Fin 3))) (hC : Qk C) (hCW : C ⊆ W) :
        TendstoUniformlyOn
          (fun t => iteratedFDeriv ℝ k ((R.flow.metric t).c7 (i ∘ f)))
          (iteratedFDeriv ℝ k (gT.c7 f)) (𝓝[<] T) C := by
      have hc := ygW
        (isOpen_extChartAt_target (f x)) hW
        (gT.apf (f x)) haW hmap
        (fun t z hz => ((R.flow.metric t).aii
          ((hi _).comp z (a6y z hz))).contDiffWithinAt)
        (fun m D hD hDt => h.yg1 hi (f x) m D hD hDt)
        k C hC hCW
      apply (hc.congr (Eventually.of_forall fun t z hz => ?_)).congr_right
      · intro z hz
        exact ((Filter.eventuallyEq_of_mem (hW.mem_nhds (hCW hz))
          htarget).iteratedFDeriv ℝ k).self_of_nhds
      · exact ((Filter.eventuallyEq_of_mem (hW.mem_nhds (hCW hz))
          (hsource t)).iteratedFDeriv ℝ k).self_of_nhds
    have l8V := (tendstoLocallyUniformlyOn_iff_forall_isCompact hW).mpr
      (fun C hCW hC => hcompact C hC hCW)
    exact hW.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp l8V x hxW
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    (hlocal.mono hKV)
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.bPT
variable (F : kW.{u}) {a : ℝ} (ha : a ∈ F.vO)
    [IsEmpty (F.slice a).carrier]
noncomputable def bAT (p q : ℝ) (hpq : p < q)
    (hJ : Icc p q ⊆ Ici 0) (hfree : Disjoint F.lG (Ioc p q)) :
    az4 (slice F a) (metric F a) p q := by
  classical
  by_cases hqa : q ≤ a
  · have aFd : Icc p q ⊆ F.vO := fun t ht =>
      F.aJc.out F.zero_mem ha ⟨hJ ht, ht.2.trans hqa⟩
    exact (F.am3 p q hpq aFd hfree).lJV
      (fun t => min t a) (fun t ht => min_eq_left (ht.trans hqa))
  · have hp : 0 ≤ p := hJ ⟨le_rfl, hpq.le⟩
    letI := pmZ F a ha hp (lt_of_not_ge hqa) hfree
    refine {
      ordered := hpq
      flow := bcB (slice F a p) (metric F a p) (connection F a p) hpq
      identify := fun t => ?_
      bqI := fun x => isEmptyElim x
      amg := fun _ x => isEmptyElim x }
    letI := lJP F a ha hp t.2.1 inferInstance
    exact Diffeomorph.empty
theorem ipI (p q : ℝ) (hpq : p < q)
    (hJ : Icc p q ⊆ Ici 0) (hfree : Disjoint F.lG (Ioc p q))
    (hqa : q ≤ a) (aFd : Icc p q ⊆ F.vO) (s t : Icc p q)
    {x : (F.slice s.1).carrier} {y : (slice F a s.1).carrier} (hy : HEq y x) :
    HEq ((bAT F ha p q hpq hJ hfree).transport s t y)
      ((F.am3 p q hpq aFd hfree).transport s t x) := by
  classical
  simpa only [bAT, dif_pos hqa] using
    (F.am3 p q hpq aFd hfree).wB4
      (fun t => min t a) (fun t ht => min_eq_left (ht.trans hqa)) s t hy
include ha in
theorem ipJ (p q : ℝ) (hpq : p < q)
    (hJ : Icc p q ⊆ Ici 0) (hfree : Disjoint F.lG (Ioc p q))
    {s : ℝ} (hs : s ∈ Icc p q) (x : (slice F a s).carrier) : q ≤ a := by
  by_contra hqa
  have hp : 0 ≤ p := hJ ⟨le_rfl, hpq.le⟩
  let := lJP F a ha hp hs.1
    (pmZ F a ha hp (lt_of_not_ge hqa) hfree)
  exact isEmptyElim x
theorem wBT (p q r w : ℝ) (hpq : p < q)
    (hJ : Icc p q ⊆ Ici 0) (hfree : Disjoint F.lG (Ioc p q))
    (hrw : r < w) (hK : Icc r w ⊆ Ici 0)
    (aGM : Disjoint F.lG (Ioc r w))
    (s t : ℝ) (hs : s ∈ Icc p q) (ht : t ∈ Icc p q)
    (hs' : s ∈ Icc r w) (ht' : t ∈ Icc r w) (x : (slice F a s).carrier) :
    (bAT F ha p q hpq hJ hfree).transport ⟨s, hs⟩ ⟨t, ht⟩ x =
      (bAT F ha r w hrw hK aGM).transport ⟨s, hs'⟩ ⟨t, ht'⟩ x := by
  have hqa := ipJ F ha p q hpq hJ hfree hs x
  have hwa := ipJ F ha r w hrw hK aGM hs' x
  have pm0 : Icc p q ⊆ F.vO := fun z hz =>
    F.aJc.out F.zero_mem ha ⟨hJ hz, hz.2.trans hqa⟩
  have cbP : Icc r w ⊆ F.vO := fun z hz =>
    F.aJc.out F.zero_mem ha ⟨hK hz, hz.2.trans hwa⟩
  let c := aIO.identify F.slice (fun z => min z a) s
    (min_eq_left (hs.2.trans hqa))
  let y := c.symm x
  have hy : HEq x y := (aIO.lJR F.slice
    (fun z => min z a) s (min_eq_left (hs.2.trans hqa)) x).symm
  have fO := ipI F ha p q hpq hJ hfree hqa pm0
    ⟨s, hs⟩ ⟨t, ht⟩ hy
  have kJ := ipI F ha r w hrw hK aGM hwa cbP
    ⟨s, hs'⟩ ⟨t, ht'⟩ hy
  have agG := F.clT p q r w hpq pm0 hfree
    hrw cbP aGM s t hs ht hs' ht' y
  exact eq_of_heq ((fO.trans (heq_of_eq agG)).trans kJ.symm)
end PoincareMT.bPT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qg (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  [Qj M] [Qo M] [T2Space M] [T3Space M]
  [SecondCountableTopology M]
  {g : RiemannianMetric 3 M} {D : aO g}
noncomputable def aBD.bkZ {C C' : ℝ}
    (N : aBD g D C) (hCC' : C ≤ C') :
    aBD g D C' := by
  have hC' : 0 < C' := N.an2.trans_le hCC'
  have hinv : C'⁻¹ ≤ C⁻¹ := (inv_le_inv₀ hC' N.an2).2 hCC'
  refine { N with
    an2 := hC'
    a6h := ?_
    bIJ := ?_
    bvH := ?_ }
  · intro x hx v w hvw
    by_cases hsup : 0 ≤ aem g D N.carrier
    · exact (mul_le_mul_of_nonneg_right hinv hsup).trans_lt
        (N.a6h x hx v w hvw)
    · exact (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hC'.le)
        (le_of_not_ge hsup)).trans_lt (N.bPk x hx v w hvw)
  · apply lt_of_le_of_lt _ N.bIJ
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hC'.le),
      ENNReal.ofReal_mul (inv_nonneg.mpr N.an2.le)]
    gcongr
  · apply lt_of_lt_of_le N.bvH
    rw [ENNReal.ofReal_mul N.an2.le, ENNReal.ofReal_mul hC'.le]
    gcongr
omit [T2Space M] [SecondCountableTopology M] in
theorem nJ.ysI (N : nJ g) (x : M)
    (hx : x ∈ N.core) :
    bhI g N.connection x N.aan := by
  have hc : x ∈ N.vQ := by
    rw [N.ar6] at hx
    exact interior_subset hx
  rw [N.al8] at hc
  have hpos := N.ahx x hc.1
  obtain ⟨G, hG, hg⟩ := N.aND
  obtain ⟨L, hL, hl⟩ := N.aUC
  exact ⟨hpos,
    (hg x hc.1).trans (mul_le_mul_of_nonneg_right hG.le (Real.rpow_nonneg hpos.le _)),
    (hl x hc.1).trans (mul_le_mul_of_nonneg_right hL.le (sq_nonneg _))⟩
end PoincareMT
end
section
universe u
namespace PoincareMT
theorem bMu.ipX
    {K : agd} {p : afC K}
    {Q : cbO.{u} p}
    (R : bMu p Q)
    (F : kW.{u}) (O : adG F)
    (hnext : bMw p O)
    (hprefix : apF p F O)
    (aGd : ayj F)
    (aLl : ai7 F)
    (a6U : aIo F (abg O))
    (scales : aJk p F O R.nO R.bo1)
    (overlap : ∀ t ∈ abg O ∩
      Set.Ico (wO (p.i - 1)) O.H,
      F.parameters.delta t ≤ R.bo1) :
    apl F (abg O) R.nO ∧
      cBJ F (abg O) Q.bv7 := by
  have yr4 : aJk p F O R.nO (Q.cutoff R.nO) := {
    r_eq := scales.r_eq
    bcC := fun t ht =>
      (scales.bcC t ht).trans R.jTT
    h_eq := scales.h_eq
  }
  have canonical := R.canonical F O hnext hprefix aGd aLl
    a6U scales overlap
  have yr5 : ∀ t ∈ abg O ∩ aOG p,
      F.parameters.delta t ≤ Q.cutoff R.nO := by
    intro t ht
    have hsource : t ∈ abg O ∩
        Set.Ico (wO (p.i - 1)) O.H :=
      ⟨ht.1, ⟨ht.2.1, ht.1.2⟩⟩
    exact (overlap t hsource).trans R.jTT
  have asd := Q.asd R.nO R.r_pos R.evT F O
    hnext hprefix aGd aLl a6U yr4 canonical yr5
  exact ⟨canonical, asd⟩
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.M04
end PoincareMT.M04
open PoincareMT.aaH
namespace PoincareMT.Proofs.wI
open PoincareMT.M04
variable {n : ℕ} {M : Type u} [Qc M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
theorem ykR
    (D : aO g) (m : ℝ) {U : Set M} (hU : IsOpen U)
    (hmin : ∀ y ∈ U, ∀ a b : Qe (𝓡 n) y,
      m * aj1 g y a b ≤ D.jW y a b a b)
    (x : M) (hx : x ∈ U) (u v : Qe (𝓡 n) x)
    (aag : D.jW x u v u v = m * aj1 g x u v) :
    0 ≤ D.agS D.wX x ![u, v, u, v] := by
  classical
  let G := b5P g
  have hG : vX G := eso g
  have hR : vX D.wX :=
    isSmoothCovariantTensor_riemannEvaluation D
  let S : r6 n M 4 := fun y w => D.wX y w - m * G y w
  have hS : vX S := by
    constructor
    · intro y
      obtain ⟨A, hA⟩ := hR.1 y
      obtain ⟨B, hB⟩ := hG.1 y
      refine ⟨A - m • B, ?_⟩
      intro w
      simp only [S, hA, hB, sub_apply, smul_apply, smul_eq_mul]
    · intro W hW X hX
      exact (hR.2 W hW X hX).sub (contMDiffOn_const.mul (hG.2 W hW X hX))
  have w8 (y : M) (w : Fin 5 → Qe (𝓡 n) y) :
      D.j7 S y w =
        D.j7 D.wX y w -
          m * D.j7 G y w := by
    let E := Qa ℝ (Fin n)
    let e := trivializationAt E (Qe (𝓡 n) : M → Type _) y
    have hy : y ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' y
    let X : Fin 4 → (z : M) → Qe (𝓡 n) z :=
      fun i => FiberBundle.extend E (w i.succ)
    have hX (i : Fin 4) : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
        (T% (X i)) e.baseSet := avC (w i.succ)
    let f : M → ℝ := fun z => D.wX z (fun i => X i z)
    let k : M → ℝ := fun z => G z (fun i => X i z)
    have hf : Qt (𝓡 n) 𝓘(ℝ, ℝ) f y :=
      ((hR.2 e.baseSet e.open_baseSet X hX).contMDiffAt
        (e.open_baseSet.mem_nhds hy)).mdifferentiableAt (by simp)
    have hk : Qt (𝓡 n) 𝓘(ℝ, ℝ) k y :=
      ((hG.2 e.baseSet e.open_baseSet X hX).contMDiffAt
        (e.open_baseSet.mem_nhds hy)).mdifferentiableAt (by simp)
    have hmk : mvfderiv (𝓡 n) (fun z => m * k z) y = m • mvfderiv (𝓡 n) k y := by
      rw [mvfderiv_fun_mul mdifferentiableAt_const hk]
      simp only [mvfderiv_const, smul_zero, add_zero]
    have hsub : mvfderiv (𝓡 n) (fun z => f z - m * k z) y =
        mvfderiv (𝓡 n) f y - m • mvfderiv (𝓡 n) k y := by
      have h := mvfderiv_fun_sub hf ((mdifferentiableAt_const (c := m)).mul hk)
      simpa only [Pi.mul_def, hmk] using! h
    let C (i : Fin 4) := Function.update (fun j => w j.succ) i (D.connection (X i) y (w 0))
    change mvfderiv (𝓡 n) (fun z => f z - m * k z) y (w 0) -
        (∑ i, (D.wX y (C i) - m * G y (C i))) =
      (mvfderiv (𝓡 n) f y (w 0) - ∑ i, D.wX y (C i)) -
        m * (mvfderiv (𝓡 n) k y (w 0) - ∑ i, G y (C i))
    rw [hsub]
    simp only [sub_apply, smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have fO : D.j7 S =
      D.j7 D.wX := by
    funext y w
    have hz : D.j7 G y w = 0 :=
      congrFun (congrFun (ffX D) y) w
    simpa only [hz, mul_zero, sub_zero] using w8 y w
  have kJ : D.aaC S 2 =
      D.aaC D.wX 2 := by
    simp only [aO.aaC, fO]
  have bgJ : D.agS S = D.agS D.wX := by
    funext y w
    simp only [aO.agS, kJ]
  have hpair (a b c d : Qe (𝓡 n) x) :
      S x ![a, b, c, d] = S x ![c, d, a, b] := by
    change D.jW x a b c d - m *
        (g.inner x a c * g.inner x b d - g.inner x a d * g.inner x b c) =
      D.jW x c d a b - m *
        (g.inner x c a * g.inner x d b - g.inner x c b * g.inner x d a)
    rw [cf3 D x a b c d,
      g.symm x c a, g.symm x d b, g.symm x c b, g.symm x d a]
    ring
  have hdiag (y : M) (a b : Qe (𝓡 n) y) :
      S y ![a, b, a, b] = D.jW y a b a b - m * aj1 g y a b := by
    change D.jW y a b a b - m *
        (g.inner y a a * g.inner y b b - g.inner y a b * g.inner y b a) = _
    rw [g.symm y b a]
    simp only [aj1, pow_two]
  rw [← bgJ]
  apply ica D hS hU hx hpair
    (fun y hy a b => by rw [hdiag]; exact sub_nonneg.mpr (hmin y hy a b)) u v
  rw [hdiag]
  exact sub_eq_zero.mpr aag
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped intervalIntegral
universe u
namespace PoincareMT.Proofs.wI
theorem yjD {c offset q a b : ℝ} (hq : q ≠ 0) :
    (∫ t in a..b, c / (2 * (1 - (offset - t) / q) * q)) =
      ∫ s in (offset - b) / q..(offset - a) / q, c / (2 * (1 - s)) := by
  have zF : (fun t : ℝ => c / (2 * (1 - (offset - t) / q) * q)) =
      fun t => (c / (2 * (1 - (offset / q - t / q)))) / q := by
    funext t
    rw [sub_div, div_mul_eq_div_div]
  rw [zF, intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_div (fun s : ℝ => c / (2 * (1 - s))) hq]
  simp only [smul_eq_mul, ← sub_div]
  exact mul_div_cancel_left₀ _ hq
theorem yjE {c ell theta offset q a b : ℝ}
    (hc : 0 < c) (chP : theta < 1)
    (aed : ell < -(c / 2) * (Real.log (1 - theta) + Real.log 2))
    (hq : 0 < q) (hab : a ≤ b) (htop : (offset - a) / q = theta)
    (hinner : (offset - b) / q ≤ 1 / 2)
    (density : ℝ → ℝ) (hint : Qs density volume a b)
    (hscalar : ∀ t ∈ Ioo a b,
      c / (2 * (1 - (offset - t) / q) * q) ≤ density t) :
    ell < ∫ t in a..b, density t := by
  have avZ : Qs
      (fun t : ℝ => c / (2 * (1 - (offset - t) / q) * q)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    apply continuousOn_const.div
      ((continuousOn_const.mul
        (continuousOn_const.sub
          ((continuousOn_const.sub continuousOn_id).div_const q))).mul continuousOn_const)
    intro t ht
    have lB : (offset - t) / q ≤ theta := by
      rw [← htop]
      exact div_le_div_of_nonneg_right (by linarith [ht.1]) hq.le
    have : 0 < 2 * (1 - (offset - t) / q) * q := by
      exact mul_pos (mul_pos (by norm_num) (by linarith)) hq
    exact this.ne'
  have aiA := yjC hc.le hinner chP
  have aar : ell <
      ∫ t in a..b, c / (2 * (1 - (offset - t) / q) * q) := by
    rw [yjD hq.ne', htop]
    exact aed.trans_le aiA
  exact aar.trans_le
    (intervalIntegral.integral_mono_on_of_le_Ioo hab avZ hint hscalar)
theorem yji
    {X : Type u} [Qc X] {time : X → ℝ}
    {I : mO} {G : wN 3 X time I}
    (j5 : aaM.{u} 3)
    {T tau a b c ell theta offset h : ℝ} {x y : G.Point}
    (p : zH G T 0 tau x y)
    (hc : 0 < c) (chP : theta < 1)
    (aed : ell < -(c / 2) * (Real.log (1 - theta) + Real.log 2))
    (hh : 0 < h) (ha : 0 < a) (hab : a ≤ b) (a8a : b ≤ tau)
    (htop : (offset - a) / h ^ 2 = theta)
    (hinner : (offset - b) / h ^ 2 ≤ 1 / 2)
    (hscalar : ∀ t ∈ Ioo a b,
      c / (2 * (1 - (offset - t) / h ^ 2) * h ^ 2) ≤
        afA G.wC (p.curve t)) :
    ell < ∫ t in a..b, bwk p t := by
  apply yjE hc chP aed (sq_pos_of_pos hh) hab htop hinner
    (bwk p) (ixJ j5 p ha hab a8a)
  intro t ht
  apply (hscalar t ht).trans
  dsimp only [bwk]
  apply (le_max_left _ _).trans (le_add_of_nonneg_right ?_)
  by_cases hv : p.zP t = 0
  · simp only [hv, map_zero, le_refl]
  · exact (G.e9.q8.pos (p.curve t) (p.zP t) hv).le
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.wI
theorem yiU
    {F : kW.{u}} {W : al9 F}
    (H : apc W) {T t : ℝ}
    (ko : Icc 0 T ⊆ H.generalized.interval) (ht : t ∈ Ico 0 T)
    (hnot : t ∉ F.lG) :
    ∃ N : Set H.generalized.point, IsCompact N ∧ ∃ delta : ℝ, 0 < delta ∧
      ∀ v : H.generalized.point, v.1 ∈ Icc 0 T → |v.1 - t| < delta → v ∈ N := by
  have aar : Icc 0 T ⊆ F.vO := by
    intro s hs
    exact W.afN (H.aPg ▸ ko hs)
  rcases ht.1.eq_or_lt with ht0 | ht0
  · have aBR : t = 0 := ht0.symm
    subst t
    obtain ⟨b, hb, hbT, hNo⟩ := rH.dpK F F.zero_mem ht.2
    have hJ : Icc 0 b ⊆ F.vO :=
      fun _ hs => aar ⟨hs.1, hs.2.trans hbT.le⟩
    have hwin : Icc 0 b ⊆ H.generalized.interval :=
      fun _ hs => ko ⟨hs.1, hs.2.trans hbT.le⟩
    have hreg : (univ : Set (F.slice 0).carrier) ⊆ aUP F 0 := by
      intro x _ hT
      exact (F.cAv hT).elim
    obtain ⟨N, hN, hcover⟩ := l9e H hb hJ hNo hwin
      (F.aLV 0 F.zero_mem) hreg
    refine ⟨N, hN, b, hb, ?_⟩
    intro v hv iJ
    have hvb : v.1 ∈ Icc 0 b := ⟨hv.1, by simpa only [sub_zero, abs_of_nonneg hv.1] using
      (show                                |v.1 - 0| ≤ b from iJ.le)⟩
    exact hcover v.1 hvb v.2 (mem_univ _)
  · obtain ⟨a, b, ha, hat, htb, hbT, hNo⟩ :=
      rH.gEE F (aar ⟨ht.1, ht.2.le⟩)
        ht0 ht.2 hnot
    have hab : a < b := hat.trans htb
    have hJ : Icc a b ⊆ F.vO :=
      fun _ hs => aar ⟨ha.le.trans hs.1, hs.2.trans hbT.le⟩
    have hwin : Icc a b ⊆ H.generalized.interval :=
      fun _ hs => ko ⟨ha.le.trans hs.1, hs.2.trans hbT.le⟩
    have hfree : Disjoint F.lG (Ioc a b) := hNo.mono_right Ioc_subset_Icc_self
    have hreg : (univ : Set (F.slice a).carrier) ⊆ aUP F a := by
      intro x _ hT
      exact (Set.disjoint_left.mp hNo hT ⟨le_rfl, hab.le⟩).elim
    obtain ⟨N, hN, hcover⟩ := l9e H hab hJ hfree hwin
      (F.aLV a (hJ ⟨le_rfl, hab.le⟩)) hreg
    refine ⟨N, hN, min (t - a) (b - t), lt_min (sub_pos.mpr hat) (sub_pos.mpr htb), ?_⟩
    intro v _ iJ
    have hleft := (abs_lt.mp iJ).1
    have hright := (abs_lt.mp iJ).2
    have hv : v.1 ∈ Icc a b := by
      constructor
      · linarith [min_le_left (t - a) (b - t)]
      · linarith [min_le_right (t - a) (b - t)]
    exact hcover v.1 hv v.2 (mem_univ _)
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open scoped ContDiff Topology BigOperators
namespace PoincareMT.adY
section Families
variable {E F : Type*} [Qb E] [Qf ℝ E]
  [Qb F] [Qf ℝ F]
theorem pD8 {f : ℝ → E → F}
    (hf : Qm ℝ ∞ (Function.uncurry f)) (k : ℕ) :
    Qm ℝ ∞ (fun p : ℝ × E => iteratedFDeriv ℝ k (f p.1) p.2) := by
  induction k with
  | zero =>
      exact hf.continuousLinearMap_comp
        ((continuousMultilinearCurryFin0 ℝ E F).symm :
          F →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) F)
  | succ k ih =>
      have hpartial : Qm ℝ ∞
          (fun p : ℝ × E => fderiv ℝ (iteratedFDeriv ℝ k (f p.1)) p.2) :=
        (ih.comp ((contDiff_fst.fst).prodMk contDiff_snd)).fderiv
          contDiff_snd (by simp)
      exact hpartial.continuousLinearMap_comp
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F).symm :
          (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F) →L[ℝ]
            ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => E) F)
theorem pD9 {f : ℝ → E → F}
    (hf : Qm ℝ ∞ (Function.uncurry f)) {t₀ : ℝ}
    (hzero : f t₀ = fun _ => 0) {K : Set E} (hK : Qk K)
    (m : ℕ) {eta : ℝ} (jh : 0 < eta) :
    ∀ᶠ t in nhds t₀, ∀ k : ℕ, k ≤ m → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ k (f t) x‖ < eta := by
  have hj (i : Fin (m + 1)) : ∀ᶠ t in nhds t₀, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ (i : ℕ) (f t) x‖ < eta := by
    apply hK.eventually_forall_of_forall_eventually
    intro x _
    have hcont := ((pD8 hf (i : ℕ)).continuous.continuousAt
      (x := (t₀, x))).norm
    have hbase : ‖iteratedFDeriv ℝ (i : ℕ) (f t₀) x‖ < eta := by
      simpa [hzero] using jh
    exact hcont.eventually (gt_mem_nhds hbase)
  filter_upwards [Filter.eventually_all.mpr hj] with t ht k hk x hx
  exact ht ⟨k, Nat.lt_succ_of_le hk⟩ x hx
theorem xk6 {f : ℝ → E → F}
    (hf : Qm ℝ ∞ (Function.uncurry f))
    {T : Set ℝ} (hT : Qk T) {K : Set E} (hK : Qk K) (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t ∈ T, ∀ k : ℕ, k ≤ m → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ k (f t) x‖ ≤ B := by
  classical
  choose C hC using fun i : Fin (m + 1) =>
    (hT.prod hK).exists_bound_of_continuousOn
      (pD8 hf (i : ℕ)).continuous.continuousOn
  let B := 1 + ∑ i : Fin (m + 1), max (C i) 0
  have hsum : 0 ≤ ∑ i : Fin (m + 1), max (C i) 0 :=
    Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  refine ⟨B, by dsimp [B]; linarith only [hsum], ?_⟩
  intro t ht k hk x hx
  let i : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  calc
    _ ≤ C i := hC i (t, x) ⟨ht, hx⟩
    _ ≤ max (C i) 0 := le_max_left _ _
    _ ≤ ∑ j : Fin (m + 1), max (C j) 0 :=
      Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ i)
    _ ≤ B := by dsimp [B]; linarith
end Families
theorem xk7 (C q : ℝ) :
    Qm ℝ ∞ (fun p : ℝ × ℝ => aPf C q p.1 p.2) :=
  (contDiff_const.mul contDiff_fst).mul
    (expNegInvGlue.contDiff.comp (contDiff_snd.div_const q))
theorem pEa (C q : ℝ) :
    Qm ℝ ∞ (fun p : ℝ × ℝ => aAf C q p.1 p.2) :=
  (contDiff_const.mul (xk7 C q)).exp
theorem pEb (g₀ : k5)
    (C q : ℝ) {r : ℝ} (hr : 0 < r) :
    Qm ℝ ∞
      (fun p : ℝ × cZ => bcH g₀ C q p.1 r p.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  have htip : ContDiffAt ℝ ∞
      (fun z : ℝ × cZ =>
        aAf C q z.1 (g₀.s9.radius + 4)) p :=
    (pEa C q).contDiffAt.comp p
      (contDiffAt_fst.prodMk contDiffAt_const)
  by_cases hp : p.2 = 0
  · apply htip.congr_of_eventuallyEq
    have hzero : ∀ᶠ z in nhds p, ewR g₀ r z.2 = 0 := by
      have h := (continuous_snd.continuousAt (x := p)).tendsto.eventually
        (hp ▸ lUW g₀ hr)
      exact h
    filter_upwards [hzero] with z hz
    simp [bcH, hz]
  · have aiL := (lUY g₀ hr).contDiffAt.comp p contDiffAt_snd
    have ju := (eb6 g₀ hp).comp p contDiffAt_snd
    exact (aiL.mul ((pEa C q).contDiffAt.comp p
      (contDiffAt_fst.prodMk ju))).add
      ((contDiffAt_const.sub aiL).mul htip)
theorem xk8 (g₀ : k5) (C q r : ℝ)
    (x : cZ) : bcH g₀ C q 0 r x = 1 := by
  simp [bcH, aAf, aPf]
noncomputable def eUJ (g₀ : k5) (a : ℝ)
    (x : cZ) :=
  a ^ 2 • g₀.metric.jd (a • x) - g₀.metric.jd x
theorem pD0 (g₀ : k5) :
    Qm ℝ ∞ (Function.uncurry (eUJ g₀)) := by
  have hg : Qm ℝ ∞ g₀.metric.jd :=
    contDiff_iff_contDiffAt.mpr g₀.metric.afL
  exact ((contDiff_fst.pow 2).smul (hg.comp (contDiff_fst.smul contDiff_snd))).sub
    (hg.comp contDiff_snd)
theorem xk9 (g₀ : k5) :
    eUJ g₀ 1 = fun _ => 0 := by
  funext x
  simp [eUJ]
theorem xkF (g₀ : k5)
    {K : Set cZ} (hK : Qk K) (m : ℕ) {eta : ℝ} (jh : 0 < eta) :
    ∀ᶠ a in nhds (1 : ℝ), ∀ k : ℕ, k ≤ m → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ k (eUJ g₀ a) x‖ < eta :=
  pD9 (pD0 g₀)
    (xk9 g₀) hK m jh
noncomputable def fWR (g₀ : k5) (C q r epsilon : ℝ)
    (x : cZ) :=
  (bcH g₀ C q epsilon r x *
    (1 - 6 * epsilon * (1 - cb0 g₀ x)) - 1) •
      g₀.metric.jd x
theorem pDY (g₀ : k5)
    (C q : ℝ) {r : ℝ} (hr : 0 < r) :
    Qm ℝ ∞ (Function.uncurry (fWR g₀ C q r)) := by
  have hg : Qm ℝ ∞ g₀.metric.jd :=
    contDiff_iff_contDiffAt.mpr g₀.metric.afL
  have ha := (lUX g₀).comp
    (contDiff_snd : Qm ℝ ∞ (Prod.snd : ℝ × cZ → cZ))
  exact (((pEb g₀ C q hr).mul
    (contDiff_const.sub ((contDiff_const.mul contDiff_fst).mul
      (contDiff_const.sub ha)))).sub contDiff_const).smul (hg.comp contDiff_snd)
theorem xla (g₀ : k5) (C q r : ℝ) :
    fWR g₀ C q r 0 = fun _ => 0 := by
  funext x
  simp [fWR, xk8]
theorem xkk (g₀ : k5)
    (C q : ℝ) {r : ℝ} (hr : 0 < r) {K : Set cZ} (hK : Qk K)
    (m : ℕ) {eta : ℝ} (jh : 0 < eta) :
    ∀ᶠ epsilon in nhds (0 : ℝ), ∀ k : ℕ, k ≤ m → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ k (fWR g₀ C q r epsilon) x‖ < eta :=
  pD9 (pDY g₀ C q hr)
    (xla g₀ C q r) hK m jh
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
open Filter Set Topology
namespace PoincareMT.adY
private noncomputable def gG2 (g₀ : k5)
    (C q epsilon r t : ℝ) : ℝ :=
  let A := g₀.s9.radius + 4
  ddk A r (A - t) * aAf C q epsilon (A - t) +
    (1 - ddk A r (A - t)) * aAf C q epsilon A
noncomputable def bwe (g₀ : k5)
    (C q epsilon r t : ℝ) : ℝ :=
  -Real.log (gG2 g₀ C q epsilon r t) / 2
noncomputable def dEN (g₀ : k5)
    (C q epsilon r : ℝ) (x : cZ) : ℝ :=
  -Real.log (bcH g₀ C q epsilon r x) / 2
private theorem xiC (g₀ : k5)
    (C q epsilon r t : ℝ) : 0 < gG2 g₀ C q epsilon r t := by
  let A := g₀.s9.radius + 4
  have hb0 := pCl A r (A - t)
  have hb1 := pCm A r (A - t)
  have hE := jSm C q epsilon (A - t)
  have hE0 := jSm C q epsilon A
  change 0 < ddk A r (A - t) * aAf C q epsilon (A - t) +
    (1 - ddk A r (A - t)) * aAf C q epsilon A
  rcases hb0.lt_or_eq with hb | hb
  · exact add_pos_of_pos_of_nonneg (mul_pos hb hE)
      (mul_nonneg (sub_nonneg.mpr hb1) hE0.le)
  · rw [← hb]
    simpa using hE0
private theorem xiD (g₀ : k5)
    (C q r : ℝ) :
    Qm ℝ ∞ (fun p : ℝ × ℝ => gG2 g₀ C q p.1 r p.2) := by
  let A := g₀.s9.radius + 4
  have hs : Qm ℝ ∞ (fun p : ℝ × ℝ => A - p.2) :=
    contDiff_const.sub contDiff_snd
  have hb : Qm ℝ ∞ (fun p : ℝ × ℝ => ddk A r (A - p.2)) :=
    (pCk A r).comp hs
  have hf : Qm ℝ ∞ (fun p : ℝ × ℝ => aPf C q p.1 (A - p.2)) :=
    (contDiff_const.mul contDiff_fst).mul (expNegInvGlue.contDiff.comp (hs.div_const q))
  have hf0 : Qm ℝ ∞ (fun p : ℝ × ℝ => aPf C q p.1 A) :=
    (contDiff_const.mul contDiff_fst).mul contDiff_const
  exact (hb.mul (contDiff_const.mul hf).exp).add
    ((contDiff_const.sub hb).mul (contDiff_const.mul hf0).exp)
theorem pDd (g₀ : k5)
    (C q r : ℝ) :
    Qm ℝ ∞ (fun p : ℝ × ℝ => bwe g₀ C q p.1 r p.2) :=
  ((xiD g₀ C q r).log
    (fun p => (xiC g₀ C q p.1 r p.2).ne')).neg.div_const 2
theorem xiE (g₀ : k5)
    (C q epsilon r : ℝ) : Qm ℝ ∞ (bwe g₀ C q epsilon r) := by
  have hs : Qm ℝ ∞ (fun t : ℝ => (epsilon, t)) :=
    contDiff_const.prodMk contDiff_id
  exact (pDd g₀ C q r).comp
    (f := fun t : ℝ => (epsilon, t)) hs
private theorem pDe {h : ℝ → ℝ → ℝ}
    (hh : Qm ℝ ∞ (Function.uncurry h)) :
    Qm ℝ ∞ (fun p : ℝ × ℝ => deriv (h p.1) p.2) := by
  have hh' : Qm ℝ ∞
      (Function.uncurry (fun p : ℝ × ℝ => h p.1)) :=
    hh.comp ((contDiff_fst.fst).prodMk contDiff_snd)
  exact hh'.fderiv_apply contDiff_snd contDiff_const (by simp)
theorem lUS (g₀ : k5)
    (C q r : ℝ) :
    Qm ℝ ∞ (fun p : ℝ × ℝ => deriv (bwe g₀ C q p.1 r) p.2) :=
  pDe (h := fun e t => bwe g₀ C q e r t)
    (pDd g₀ C q r)
theorem xiF (g₀ : k5)
    (C q r : ℝ) :
    Qm ℝ ∞ (fun p : ℝ × ℝ =>
      deriv (deriv (bwe g₀ C q p.1 r)) p.2) :=
  pDe
    (h := fun e t => deriv (bwe g₀ C q e r) t)
    (lUS g₀ C q r)
theorem jSh (g₀ : k5)
    (C q epsilon : ℝ) {r : ℝ} (hr : 0 < r) :
    Qm ℝ ∞ (dEN g₀ C q epsilon r) :=
  ((ddo g₀ C q epsilon hr).log
    (fun x => (cCg g₀ C q epsilon r x).ne')).neg.div_const 2
theorem pDf (g₀ : k5)
    (C q epsilon r : ℝ) (x : cZ) :
    dEN g₀ C q epsilon r x =
      bwe g₀ C q epsilon r (acJ g₀ ‖x‖) := rfl
theorem jSi (g₀ : k5)
    (C q epsilon r : ℝ) (x : cZ) :
    Real.exp (-2 * dEN g₀ C q epsilon r x) =
      bcH g₀ C q epsilon r x := by
  unfold dEN
  rw [show -2 * (-Real.log (bcH g₀ C q epsilon r x) / 2) =
    Real.log (bcH g₀ C q epsilon r x) by ring]
  exact Real.exp_log (cCg g₀ C q epsilon r x)
theorem pDg (g₀ : k5)
    (C q r : ℝ) : bwe g₀ C q 0 r = fun _ => 0 := by
  funext t
  simp [bwe, gG2, aAf, aPf]
theorem pDh (g₀ : k5)
    (C q r t : ℝ) : deriv (bwe g₀ C q 0 r) t = 0 := by
  rw [pDg]
  simp
theorem xiG (g₀ : k5)
    (C q r t : ℝ) : deriv (deriv (bwe g₀ C q 0 r)) t = 0 := by
  rw [pDg]
  simp
theorem xiH (g₀ : k5)
    (C q epsilon : ℝ) {r t : ℝ} (hr : 0 < r) (ht : t ≤ r / 2) :
    bwe g₀ C q epsilon r t =
      aPf C q epsilon (g₀.s9.radius + 4) := by
  have hb : ddk (g₀.s9.radius + 4) r
      (g₀.s9.radius + 4 - t) = 0 :=
    pCo hr (by linarith)
  simp only [bwe, gG2, hb,
    zero_mul, sub_zero, one_mul, zero_add, aAf, Real.log_exp]
  ring
theorem xiI (g₀ : k5)
    (C q epsilon : ℝ) {r t : ℝ} (hr : 0 < r) (ht : 3 * r / 4 ≤ t) :
    bwe g₀ C q epsilon r t =
      aPf C q epsilon (g₀.s9.radius + 4 - t) := by
  have hb : ddk (g₀.s9.radius + 4) r
      (g₀.s9.radius + 4 - t) = 1 :=
    pCn hr (by linarith)
  simp only [bwe, gG2, hb,
    one_mul, sub_self, zero_mul, add_zero, aAf, Real.log_exp]
  ring
theorem pDi (g₀ : k5)
    (C q epsilon : ℝ) {r t : ℝ} (hr : 0 < r) (ht : 3 * r / 4 < t) :
    bwe g₀ C q epsilon r =ᶠ[𝓝 t]
      fun u => aPf C q epsilon (g₀.s9.radius + 4 - u) := by
  filter_upwards [lt_mem_nhds ht] with u hu
  exact xiI g₀ C q epsilon hr hu.le
private theorem lUT {h : ℝ → ℝ} (hh : Qm ℝ ∞ h)
    (A t : ℝ) : deriv (fun u => h (A - u)) t = -deriv h (A - t) := by
  have hd := ((hh.differentiable (by simp) (A - t)).hasDerivAt.comp t
    ((hasDerivAt_const t A).sub (hasDerivAt_id t))).deriv
  simpa only [Function.comp_def, sub_self, zero_sub, mul_neg_one] using hd
private theorem xiJ {h : ℝ → ℝ} (hh : Qm ℝ ∞ h)
    (A t : ℝ) : deriv (deriv (fun u => h (A - u))) t =
      deriv (deriv h) (A - t) := by
  have hfun : deriv (fun u => h (A - u)) = fun u => -deriv h (A - u) :=
    funext (lUT hh A)
  rw [hfun, deriv.fun_neg, lUT (contDiff_infty_iff_deriv.mp hh).2]
  exact neg_neg _
theorem xiK (g₀ : k5)
    (C q epsilon : ℝ) {r t : ℝ} (hr : 0 < r) (ht : 3 * r / 4 < t) :
    deriv (bwe g₀ C q epsilon r) t =
      -deriv (aPf C q epsilon) (g₀.s9.radius + 4 - t) := by
  rw [(pDi g₀ C q epsilon hr ht).deriv_eq]
  exact lUT (gGS C q epsilon) _ t
theorem xiL (g₀ : k5)
    (C q epsilon : ℝ) {r t : ℝ} (hr : 0 < r) (ht : 3 * r / 4 < t) :
    deriv (deriv (bwe g₀ C q epsilon r)) t =
      deriv (deriv (aPf C q epsilon)) (g₀.s9.radius + 4 - t) := by
  rw [(pDi g₀ C q epsilon hr ht).deriv.deriv_eq]
  exact xiJ (gGS C q epsilon) _ t
theorem jSD {g : RiemannianMetric 3 cZ}
    (D : aO g) (x u v : cZ) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    D.oH x (a • u) (b • v) = D.oH x u v := by
  obtain ⟨T, hT⟩ := (aaH.isSmoothCovariantTensor_riemannEvaluation D).1 x
  have jg := T.map_smul_univ ![a, b, a, b] ![u, v, u, v]
  have he : (fun i : Fin 4 => ![a, b, a, b] i • ![u, v, u, v] i) =
      ![a • u, b • v, a • u, b • v] := by
    funext i
    fin_cases i <;> rfl
  rw [he] at jg
  simp only [← hT, aO.wX, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_succ,
    Fin.prod_univ_succ, Fin.prod_univ_zero, smul_eq_mul, mul_one] at jg
  have hnum : D.jW x (a • u) (b • v) (a • u) (b • v) =
      (a ^ 2 * b ^ 2) * D.jW x u v u v := by
    rw [jg]
    ring
  have hden : g.inner x (a • u) (a • u) * g.inner x (b • v) (b • v) -
      (g.inner x (a • u) (b • v)) ^ 2 =
      (a ^ 2 * b ^ 2) * (g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2) := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  unfold aO.oH
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hb))
theorem lUU (g : RiemannianMetric 3 cZ)
    (m : cZ → ℝ) (hm : Qn (𝓡 3) 𝓘(ℝ, ℝ) ∞ m)
    (hpos : ∀ x, 0 < m x) (x u v : cZ)
    (hpair : aO.afl (aHK g m hm hpos) x u v) :
    aO.afl g x
      (Real.sqrt (m x) • u) (Real.sqrt (m x) • v) := by
  have he (a b : cZ) :
      g.inner x (Real.sqrt (m x) • a) (Real.sqrt (m x) • b) =
        m x * g.inner x a b := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    calc
      Real.sqrt (m x) * (Real.sqrt (m x) * g.inner x a b) =
          (Real.sqrt (m x)) ^ 2 * g.inner x a b := by ring
      _ = m x * g.inner x a b := by rw [Real.sq_sqrt (hpos x).le]
  unfold aO.afl at hpair ⊢
  rw [he, he, he]
  exact hpair
theorem xiM (g₀ : k5)
    (C q epsilon : ℝ) {r : ℝ} (hr : 0 < r)
    (D : aO (aHK g₀.metric
      (bcH g₀ C q epsilon r)
      (ddo g₀ C q epsilon hr).contMDiff
      (cCg g₀ C q epsilon r)))
    {x : cZ} (hx : x ≠ 0)
    (hR : 0 < g₀.connection.oH (at7 ‖x‖)
      (ahs 0) (ahs 1) +
        deriv (deriv (bwe g₀ C q epsilon r))
          (acJ g₀ ‖x‖) +
        deriv (bwe g₀ C q epsilon r) (acJ g₀ ‖x‖) *
          (beb g₀ ‖x‖ / bf5 g₀ ‖x‖))
    (hT : 0 < g₀.connection.oH (at7 ‖x‖)
      (ahs 1) (ahs 2) +
        2 * deriv (bwe g₀ C q epsilon r) (acJ g₀ ‖x‖) *
          (beb g₀ ‖x‖ / bf5 g₀ ‖x‖) -
        (deriv (bwe g₀ C q epsilon r) (acJ g₀ ‖x‖)) ^ 2)
    (v w : cZ)
    (hpair : aO.afl (aHK g₀.metric
      (bcH g₀ C q epsilon r)
      (ddo g₀ C q epsilon hr).contMDiff
      (cCg g₀ C q epsilon r)) x v w) :
    0 < D.oH x v w := by
  let m := bcH g₀ C q epsilon r
  have hm := (ddo g₀ C q epsilon hr).contMDiff
  have hpos := cCg g₀ C q epsilon r
  have hbase := lUU g₀.metric m hm hpos x v w hpair
  have hk : 0 < D.oH x (Real.sqrt (m x) • v) (Real.sqrt (m x) • w) := by
    let F := dEN g₀ C q epsilon r
    have hFs : Qn (𝓡 3) 𝓘(ℝ, ℝ) ∞ F :=
      (jSh g₀ C q epsilon hr).contMDiff
    have d7 : aHK g₀.metric m hm hpos =
        aHK g₀.metric (fun y => Real.exp (-2 * F y))
          (be1 hFs) (fun _ => Real.exp_pos _) := by
      have he : (fun y => Real.exp (-2 * F y)) = m :=
        funext (jSi g₀ C q epsilon r)
      congr 1
      exact he.symm
    revert D
    rw [d7]
    intro D
    exact xid g₀ F hFs D hx
      (xiE g₀ C q epsilon r)
      (Filter.Eventually.of_forall (pDf g₀ C q epsilon r))
      hR hT _ _ hbase.1 hbase.2.1 hbase.2.2
  rw [jSD D x v w
    (Real.sqrt_pos.mpr (hpos x)).ne' (Real.sqrt_pos.mpr (hpos x)).ne'] at hk
  exact hk
private theorem gG3 {f : cZ → ℝ}
    {x : cZ} {c : ℝ} (hf : f =ᶠ[𝓝 x] fun _ => c)
    (v : cZ) : mvfderiv (𝓡 3) f x v = 0 := by
  simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    NormedSpace.fromTangentSpace]
  change fderiv ℝ f x v = 0
  rw [hf.fderiv_eq]
  simp
private theorem pDj {g : RiemannianMetric 3 cZ}
    (D : aO g) {f : cZ → ℝ}
    {x : cZ} {c : ℝ} (hf : f =ᶠ[𝓝 x] fun _ => c)
    (v w : cZ) : D.k8 f x v w = 0 := by
  let X := FiberBundle.extend (Qa ℝ (Fin 3))
    (E := (Qe (𝓡 3) : cZ → Type _)) (x := x) v
  let Y := FiberBundle.extend (Qa ℝ (Fin 3))
    (E := (Qe (𝓡 3) : cZ → Type _)) (x := x) w
  have hzero : (fun y => mvfderiv (𝓡 3) f y (Y y)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hf.eventually_nhds] with y hy
    exact gG3 hy (Y y)
  change mvfderiv (𝓡 3) (fun y => mvfderiv (𝓡 3) f y (Y y)) x (X x) -
    mvfderiv (𝓡 3) f x (D.connection Y x (X x)) = 0
  rw [gG3 hzero, gG3 hf, sub_self]
theorem pDk
    (g : RiemannianMetric 3 cZ) (D : aO g)
    (F : cZ → ℝ) (hFs : Qn (𝓡 3) 𝓘(ℝ, ℝ) ∞ F)
    (D' : aO (aHK g (fun y => Real.exp (-2 * F y))
      (be1 hFs) (fun _ => Real.exp_pos _)))
    {x : cZ} {c : ℝ} (hF : F =ᶠ[𝓝 x] fun _ => c)
    (v w : cZ)
    (hvv : g.inner x v v = 1) (hww : g.inner x w w = 1)
    (hvw : g.inner x v w = 0) :
    D'.oH x v w = Real.exp (2 * F x) * D.oH x v w := by
  rw [gm2 g D F hFs D' x v w hvv hww hvw,
    pDj D hF, pDj D hF,
    D.aha, gG3 hF,
    gG3 hF, gG3 hF]
  ring
theorem xix {g : RiemannianMetric 3 cZ}
    (D : aO g) {c : ℝ} (hc : 0 < c)
    (D' : aO (aHK g (fun _ => c) contMDiff_const (fun _ => hc)))
    (x : cZ)
    (hK : ∀ v w : cZ, aO.afl g x v w →
      0 < D.oH x v w)
    (v w : cZ)
    (hpair : aO.afl
      (aHK g (fun _ => c) contMDiff_const (fun _ => hc)) x v w) :
    0 < D'.oH x v w := by
  have hbase := lUU g (fun _ => c) contMDiff_const
    (fun _ => hc) x v w hpair
  let F : cZ → ℝ := fun _ => -Real.log c / 2
  have hFs : Qn (𝓡 3) 𝓘(ℝ, ℝ) ∞ F := contMDiff_const
  have d7 : aHK g (fun _ => c) contMDiff_const (fun _ => hc) =
      aHK g (fun y => Real.exp (-2 * F y))
        (be1 hFs) (fun _ => Real.exp_pos _) := by
    have he : (fun y => Real.exp (-2 * F y)) = fun _ => c := by
      funext y
      change Real.exp (-2 * (-Real.log c / 2)) = c
      rw [show -2 * (-Real.log c / 2) = Real.log c by ring, Real.exp_log hc]
    congr 1
    exact he.symm
  have hpos : 0 < D'.oH x (Real.sqrt c • v) (Real.sqrt c • w) := by
    revert D'
    rw [d7]
    intro D'
    rw [pDk g D F hFs D'
      (Filter.Eventually.of_forall (fun _ => rfl)) _ _ hbase.1 hbase.2.1 hbase.2.2]
    exact mul_pos (Real.exp_pos _) (hK _ _ hbase)
  rwa [jSD D' x v w (Real.sqrt_pos.mpr hc).ne'
    (Real.sqrt_pos.mpr hc).ne'] at hpos
theorem xiN (g₀ : k5)
    (C q epsilon : ℝ) {r : ℝ} (hr : 0 < r) {x : cZ}
    (hx : acJ g₀ ‖x‖ < r / 2) :
    dEN g₀ C q epsilon r =ᶠ[𝓝 x]
      fun _ => aPf C q epsilon (g₀.s9.radius + 4) := by
  have hcont : Qp (fun y : cZ => acJ g₀ ‖y‖) :=
    (bGb g₀).continuous.comp continuous_norm
  filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  rw [pDf]
  exact xiH g₀ C q epsilon hr hy.le
theorem xiO (g₀ : k5)
    (C q epsilon : ℝ) {r : ℝ} (hr : 0 < r)
    (D : aO (aHK g₀.metric
      (bcH g₀ C q epsilon r)
      (ddo g₀ C q epsilon hr).contMDiff
      (cCg g₀ C q epsilon r)))
    {x : cZ} (hx : acJ g₀ ‖x‖ < r / 2)
    (v w : cZ)
    (hvv : g₀.metric.inner x v v = 1) (hww : g₀.metric.inner x w w = 1)
    (hvw : g₀.metric.inner x v w = 0) :
    D.oH x v w =
      Real.exp (2 * aPf C q epsilon (g₀.s9.radius + 4)) *
        g₀.connection.oH x v w := by
  let F := dEN g₀ C q epsilon r
  have hFs : Qn (𝓡 3) 𝓘(ℝ, ℝ) ∞ F :=
    (jSh g₀ C q epsilon hr).contMDiff
  have d7 : aHK g₀.metric (bcH g₀ C q epsilon r)
      (ddo g₀ C q epsilon hr).contMDiff
      (cCg g₀ C q epsilon r) =
      aHK g₀.metric (fun y => Real.exp (-2 * F y))
        (be1 hFs) (fun _ => Real.exp_pos _) := by
    have he : (fun y => Real.exp (-2 * F y)) = bcH g₀ C q epsilon r :=
      funext (jSi g₀ C q epsilon r)
    congr 1
    exact he.symm
  revert D
  rw [d7]
  intro D
  have hF := xiN g₀ C q epsilon hr hx
  rw [pDk g₀.metric g₀.connection F hFs D
    hF v w hvv hww hvw]
  change Real.exp (2 * dEN g₀ C q epsilon r x) *
    g₀.connection.oH x v w = _
  rw [hF.eq_of_nhds]
theorem pDl (g₀ : k5)
    {u : ℝ} (hu : 0 < u) :
    ContinuousAt (fun v => beb g₀ v / bf5 g₀ v) u :=
  (jSB g₀).continuous.continuousAt.div
    (fWP g₀).continuous.continuousAt
    (eUG g₀ hu).ne'
theorem xiP (g₀ : k5)
    {a u : ℝ} (ha : 0 < a) (hau : a ≤ u) :
    beb g₀ u / bf5 g₀ u ≤
      1 / bf5 g₀ a := by
  have hu : 0 < u := ha.trans_le hau
  have hp := pCG g₀ ha.le hu.le hau
  exact (div_le_div_of_nonneg_right (pC9 g₀ hu).le
    (eUG g₀ hu).le).trans
    (div_le_div_of_nonneg_left (by norm_num) (eUG g₀ ha) hp)
theorem xiQ (g₀ : k5)
    {u : ℝ} (hu : 0 < u) :
    0 ≤ g₀.connection.oH (at7 u) (ahs 0) (ahs 1) := by
  rw [lUO g₀ hu]
  exact div_nonneg (neg_nonneg.mpr (pC6 g₀ hu))
    (mul_pos (bDh g₀ u) (eUG g₀ hu)).le
theorem xiR (g₀ : k5)
    {u : ℝ} (hu : 0 < u) :
    ContinuousAt (fun v => g₀.connection.oH (at7 v)
      (ahs 1) (ahs 2)) u := by
  have ha := (b2l g₀).continuous.continuousAt (x := u)
  have hc := (ddm g₀).continuous.continuousAt (x := u)
  have hc' := ((contDiff_infty_iff_deriv.mp
    (ddm g₀)).2).continuous.continuousAt (x := u)
  have ha0 := az8 g₀ u
  have hc0 := brm g₀ u
  have hf : ContinuousAt (fun v : ℝ =>
      (4 * ai8 g₀ v * anU g₀ v -
        (2 * anU g₀ v +
          v * deriv (anU g₀) v) ^ 2) /
      (4 * ai8 g₀ v * v ^ 2 * (anU g₀ v) ^ 2)) u :=
    (((continuousAt_const.mul ha).mul hc).sub
      (((continuousAt_const.mul hc).add (continuousAt_id.mul hc')).pow 2)).div
      (((continuousAt_const.mul ha).mul (continuousAt_id.pow 2)).mul (hc.pow 2))
      (by positivity)
  apply hf.congr
  filter_upwards [lt_mem_nhds hu] with v hv
  exact (lUD g₀ hv).symm
theorem xiS (g₀ : k5)
    {C q epsilon r u : ℝ} (hC : 0 < C) (hq : 0 < q) (hepsilon : 0 < epsilon)
    (hr : 0 < r) (hu : 0 < u) (ht : 3 * r / 4 < acJ g₀ u)
    (hs : 0 < g₀.s9.radius + 4 - acJ g₀ u)
    (hbound : (g₀.s9.radius + 4 - acJ g₀ u) ^ 2 *
      (beb g₀ u / bf5 g₀ u) +
      2 * (g₀.s9.radius + 4 - acJ g₀ u) < q) :
    0 < g₀.connection.oH (at7 u) (ahs 0) (ahs 1) +
      deriv (deriv (bwe g₀ C q epsilon r)) (acJ g₀ u) +
      deriv (bwe g₀ C q epsilon r) (acJ g₀ u) *
        (beb g₀ u / bf5 g₀ u) := by
  let s := g₀.s9.radius + 4 - acJ g₀ u
  let z := beb g₀ u / bf5 g₀ u
  have hs0 : 0 < s := hs
  have hqz : s ^ 2 * z + 2 * s < q := hbound
  have hd : 0 < deriv (aPf C q epsilon) s := by
    rw [gGR hq]
    exact mul_pos (div_pos hq (sq_pos_of_pos hs0)) (pBY hC hq hepsilon hs0)
  have hb : 0 < (q - (s ^ 2 * z + 2 * s)) / s ^ 2 :=
    div_pos (sub_pos.mpr hqz) (sq_pos_of_pos hs0)
  have hid : deriv (deriv (aPf C q epsilon)) s -
      deriv (aPf C q epsilon) s * z =
      deriv (aPf C q epsilon) s * ((q - (s ^ 2 * z + 2 * s)) / s ^ 2) := by
    rw [jR8 hq, gGR hq]
    field_simp [hs0.ne']
    ring
  rw [xiL g₀ C q epsilon hr ht,
    xiK g₀ C q epsilon hr ht]
  change 0 < g₀.connection.oH (at7 u) (ahs 0) (ahs 1) +
    deriv (deriv (aPf C q epsilon)) s + (-deriv (aPf C q epsilon) s) * z
  rw [neg_mul, ← sub_eq_add_neg, add_sub_assoc, hid]
  exact add_pos_of_nonneg_of_pos (xiQ g₀ hu) (mul_pos hd hb)
theorem xiT (g₀ : k5)
    (C q r : ℝ) {K : Set ℝ} (hK : Qk K) (hKpos : K ⊆ Ioi 0) :
    ∀ᶠ epsilon in 𝓝 (0 : ℝ), ∀ u ∈ K,
      0 < (1 / 4 : ℝ) +
        deriv (deriv (bwe g₀ C q epsilon r)) (acJ g₀ u) +
        deriv (bwe g₀ C q epsilon r) (acJ g₀ u) *
          (beb g₀ u / bf5 g₀ u) := by
  have ht : Qp (fun p : ℝ × ℝ => (p.1, acJ g₀ p.2)) :=
    continuous_fst.prodMk ((bGb g₀).continuous.comp continuous_snd)
  have hd : Qp (fun p : ℝ × ℝ =>
      deriv (bwe g₀ C q p.1 r) (acJ g₀ p.2)) :=
    (lUS g₀ C q r).continuous.comp ht
  have hdd : Qp (fun p : ℝ × ℝ =>
      deriv (deriv (bwe g₀ C q p.1 r)) (acJ g₀ p.2)) :=
    (xiF g₀ C q r).continuous.comp ht
  apply hK.eventually_forall_of_forall_eventually
  intro u hu
  have hz : ContinuousAt (fun p : ℝ × ℝ =>
      beb g₀ p.2 / bf5 g₀ p.2) (0, u) :=
    ContinuousAt.comp (f := fun p : ℝ × ℝ => p.2)
      (g := fun v : ℝ => beb g₀ v / bf5 g₀ v)
      (x := (0, u)) (pDl g₀ (u := u) (hKpos hu))
      continuousAt_snd
  have he := (hdd.continuousAt.const_add (1 / 4 : ℝ)).add (hd.continuousAt.mul hz)
  apply he.eventually
  apply lt_mem_nhds
  change 0 < (1 / 4 : ℝ) +
    deriv (deriv (bwe g₀ C q 0 r)) (acJ g₀ u) +
    deriv (bwe g₀ C q 0 r) (acJ g₀ u) *
      (beb g₀ u / bf5 g₀ u)
  simp only [xiG,
    pDh, zero_mul, add_zero]
  norm_num
theorem xiU (g₀ : k5)
    (C q r : ℝ) {K : Set ℝ} (hK : Qk K) (hKpos : K ⊆ Ioi 0) :
    ∀ᶠ epsilon in 𝓝 (0 : ℝ), ∀ u ∈ K,
      0 < g₀.connection.oH (at7 u) (ahs 1) (ahs 2) +
        2 * deriv (bwe g₀ C q epsilon r) (acJ g₀ u) *
          (beb g₀ u / bf5 g₀ u) -
        (deriv (bwe g₀ C q epsilon r) (acJ g₀ u)) ^ 2 := by
  have ht : Qp (fun p : ℝ × ℝ => (p.1, acJ g₀ p.2)) :=
    continuous_fst.prodMk ((bGb g₀).continuous.comp continuous_snd)
  have hd : Qp (fun p : ℝ × ℝ =>
      deriv (bwe g₀ C q p.1 r) (acJ g₀ p.2)) :=
    (lUS g₀ C q r).continuous.comp ht
  apply hK.eventually_forall_of_forall_eventually
  intro u hu
  have hz : ContinuousAt (fun p : ℝ × ℝ =>
      beb g₀ p.2 / bf5 g₀ p.2) (0, u) :=
    ContinuousAt.comp (f := fun p : ℝ × ℝ => p.2)
      (g := fun v : ℝ => beb g₀ v / bf5 g₀ v)
      (x := (0, u)) (pDl g₀ (u := u) (hKpos hu))
      continuousAt_snd
  have hk : ContinuousAt (fun p : ℝ × ℝ => g₀.connection.oH
      (at7 p.2) (ahs 1) (ahs 2)) (0, u) :=
    ContinuousAt.comp (f := fun p : ℝ × ℝ => p.2)
      (g := fun v : ℝ => g₀.connection.oH (at7 v)
        (ahs 1) (ahs 2)) (x := (0, u))
      (xiR g₀ (u := u) (hKpos hu)) continuousAt_snd
  have he := (hk.add ((hd.continuousAt.const_mul 2).mul hz)).sub
    (hd.continuousAt.pow 2)
  apply he.eventually
  apply lt_mem_nhds
  change 0 < g₀.connection.oH (at7 u) (ahs 1) (ahs 2) +
    2 * deriv (bwe g₀ C q 0 r) (acJ g₀ u) *
      (beb g₀ u / bf5 g₀ u) -
    (deriv (bwe g₀ C q 0 r) (acJ g₀ u)) ^ 2
  simpa only [pDh, mul_zero, zero_mul, zero_pow
    (by norm_num : 2 ≠ 0), add_zero, sub_zero] using
    xiu  g₀ (hKpos hu)
private theorem xiV (g₀ : k5) (u : ℝ) :
    aO.afl g₀.metric (at7 u)
      ((aEe g₀ u)⁻¹ • ahs 0)
      ((Real.sqrt (anU g₀ u))⁻¹ • ahs 1) := by
  have ha : (aEe g₀ u) ^ 2 = ai8 g₀ u :=
    Real.sq_sqrt (az8 g₀ u).le
  have hc := Real.sq_sqrt (brm g₀ u).le
  have ha0 := (bDh g₀ u).ne'
  have hc0 := (Real.sqrt_pos.mpr (brm g₀ u)).ne'
  unfold aO.afl
  simp only [map_smul, smul_apply, smul_eq_mul, gG1, mul_zero]
  change (aEe g₀ u)⁻¹ * ((aEe g₀ u)⁻¹ * ai8 g₀ u) = 1 ∧
    (Real.sqrt (anU g₀ u))⁻¹ *
      ((Real.sqrt (anU g₀ u))⁻¹ * anU g₀ u) = 1 ∧ True
  refine ⟨?_, ?_, trivial⟩
  · rw [← ha]
    field_simp
  · generalize hs : Real.sqrt (anU g₀ u) = s at *
    rw [← hc]
    field_simp
private theorem xiW (g₀ : k5)
    {R : ℝ} (hR : 0 < R)
    (htip : ∀ x ∈ g₀.metric.ball 0 R, ∀ v w : Qe (𝓡 3) x,
      aO.afl g₀.metric x v w →
        g₀.connection.oH x v w = (1 / 4 : ℝ))
    {u : ℝ} (hu : 0 < u) (huR : acJ g₀ u < R) :
    g₀.connection.oH (at7 u) (ahs 0) (ahs 1) =
      (1 / 4 : ℝ) := by
  have hnorm : ‖at7 u‖ = u := by
    rw [cTj]
    simp [ahs, norm_smul, abs_of_pos hu]
  have hin : at7 u ∈ g₀.metric.ball 0 R := by
    change g₀.metric.edist 0 (at7 u) < ENNReal.ofReal R
    rw [cht, hnorm]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr huR
  have hk := htip (at7 u) hin _ _ (xiV g₀ u)
  rw [jSD g₀.connection _ _ _
    (inv_ne_zero (bDh g₀ u).ne')
    (inv_ne_zero (Real.sqrt_pos.mpr (brm g₀ u)).ne')] at hk
  exact hk
theorem xiz (g₀ : k5) :
    ∃ (r : ℝ) (hr : 0 < r), r ≤ g₀.s9.radius ∧
      ∃ q0 : ℝ, 100 * (g₀.s9.radius + 4) ^ 2 < q0 ∧
        ∀ q : ℝ, q0 ≤ q → ∀ C : ℝ, 0 < C → ∃ delta : ℝ, 0 < delta ∧
          ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ delta →
          ∀ (D : aO (aHK g₀.metric
            (bcH g₀ C q epsilon r)
            (ddo g₀ C q epsilon hr).contMDiff
            (cCg g₀ C q epsilon r))) (x : cZ),
          acJ g₀ ‖x‖ ≤ g₀.s9.radius + 3 →
          ∀ v w : cZ,
          aO.afl (aHK g₀.metric
            (bcH g₀ C q epsilon r)
            (ddo g₀ C q epsilon hr).contMDiff
            (cCg g₀ C q epsilon r)) x v w →
          0 < D.oH x v w := by
  obtain ⟨bhH, jSE, htip⟩ := g₀.gEB
  let r := min g₀.s9.radius bhH / 2
  have hr : 0 < r := half_pos (lt_min g₀.s9.radius_pos jSE)
  have hrA : r ≤ g₀.s9.radius := by
    dsimp only [r]
    linarith only [min_le_left g₀.s9.radius bhH,
      g₀.s9.radius_pos]
  have hrR : r < bhH := by
    dsimp only [r]
    linarith only [min_le_right g₀.s9.radius bhH, jSE]
  let A := g₀.s9.radius + 4
  let uL := auy g₀ (r / 2)
  let uT := auy g₀ r
  let uU := auy g₀ (g₀.s9.radius + 3)
  have huL : 0 < uL := (bPU g₀ _).mpr (half_pos hr)
  have huT : 0 < uT := (bPU g₀ _).mpr hr
  let pT := bf5 g₀ uT
  have hpT : 0 < pT := eUG g₀ huT
  let q0 := max (100 * A ^ 2) (A ^ 2 / pT + 2 * A) + 1
  have hq0 : 100 * A ^ 2 < q0 := by
    dsimp only [q0]
    linarith only [le_max_left (100 * A ^ 2) (A ^ 2 / pT + 2 * A)]
  refine ⟨r, hr, hrA, q0, hq0, ?_⟩
  intro q hq C hC
  have hqpos : 0 < q := lt_of_le_of_lt (by positivity) (hq0.trans_le hq)
  have xiX : A ^ 2 / pT + 2 * A < q := by
    have h := le_max_right (100 * A ^ 2) (A ^ 2 / pT + 2 * A)
    dsimp only [q0] at hq
    linarith only [h, hq]
  have hKpos (b : ℝ) : Icc uL b ⊆ Ioi 0 := fun _ hu => huL.trans_le hu.1
  have hrad := xiT g₀ C q r
    (K := Icc uL uT) isCompact_Icc (hKpos uT)
  have aks := xiU g₀ C q r
    (K := Icc uL uU) isCompact_Icc (hKpos uU)
  obtain ⟨d, hd, cQ⟩ := Metric.eventually_nhds_iff.mp (hrad.and aks)
  refine ⟨d / 2, half_pos hd, ?_⟩
  intro epsilon hepsilon oQ D x hx v w hpair
  have faF : dist epsilon 0 < d := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hepsilon]
    linarith only [oQ, hd]
  obtain ⟨hR, hT⟩ := cQ faF
  by_cases hinner : acJ g₀ ‖x‖ < r / 2
  · have hin : x ∈ g₀.metric.ball 0 bhH := by
      change g₀.metric.edist 0 x < ENNReal.ofReal bhH
      rw [cht]
      exact (ENNReal.ofReal_lt_ofReal_iff jSE).mpr (by linarith only [hinner, hrR, hr])
    let m := bcH g₀ C q epsilon r
    have hbase := lUU g₀.metric m
      (ddo g₀ C q epsilon hr).contMDiff
      (cCg g₀ C q epsilon r) x v w hpair
    have hk := htip x hin _ _ hbase
    have hhom := xiO g₀ C q epsilon hr D hinner
      (Real.sqrt (m x) • v) (Real.sqrt (m x) • w) hbase.1 hbase.2.1 hbase.2.2
    have hms : Real.sqrt (m x) ≠ 0 :=
      (Real.sqrt_pos.mpr (cCg g₀ C q epsilon r x)).ne'
    rw [jSD D x v w hms hms, hk] at hhom
    rw [hhom]
    exact mul_pos (Real.exp_pos _) (by norm_num)
  have nW : uL ≤ ‖x‖ := by
    simpa only [uL, dTW] using
      (fmG g₀).monotone (le_of_not_gt hinner)
  have j4 : ‖x‖ ≤ uU := by
    simpa only [uU, dTW] using
      (fmG g₀).monotone hx
  have hu : 0 < ‖x‖ := huL.trans_le nW
  apply xiM g₀ C q epsilon hr D (norm_pos_iff.mp hu)
    ?_ (hT ‖x‖ ⟨nW, j4⟩) v w hpair
  by_cases lUV : acJ g₀ ‖x‖ ≤ r
  · rw [xiW g₀ jSE htip hu (lUV.trans_lt hrR)]
    apply hR ‖x‖
    refine ⟨nW, ?_⟩
    simpa only [uT, dTW] using
      (fmG g₀).monotone lUV
  have o9 : r < acJ g₀ ‖x‖ := lt_of_not_ge lUV
  have xiY : uT ≤ ‖x‖ := by
    simpa only [uT, dTW] using
      (fmG g₀).monotone o9.le
  let s := A - acJ g₀ ‖x‖
  have hs : 0 < s := by dsimp only [s, A]; linarith only [hx]
  have hsA : s ≤ A := sub_le_self _ (eTG g₀ hu).le
  have aek : s ^ 2 ≤ A ^ 2 := sq_le_sq₀ hs.le (hs.le.trans hsA) |>.mpr hsA
  have hz := xiP g₀ huT xiY
  have ad5 : s ^ 2 * (beb g₀ ‖x‖ / bf5 g₀ ‖x‖) +
      2 * s < q := by
    calc
      _ ≤ s ^ 2 * (1 / pT) + 2 * s :=
        add_le_add (mul_le_mul_of_nonneg_left hz (sq_nonneg s)) le_rfl
      _ ≤ A ^ 2 / pT + 2 * A := by
        rw [mul_one_div]
        exact add_le_add (div_le_div_of_nonneg_right aek hpT.le)
          (mul_le_mul_of_nonneg_left hsA (by norm_num))
      _ < q := xiX
  exact xiS g₀ hC hqpos hepsilon hr hu
    (by linarith only [hr, o9]) hs ad5
end PoincareMT.adY
end
section
open scoped Manifold ContDiff ENNReal Topology
namespace PoincareMT.adY
theorem xjz (g₀ : k5)
    {u : cZ} (hu : ‖u‖ = 1) {q : ℝ}
    (hq : g₀.s9.radius < acJ g₀ ‖q • u‖) :
    ‖deriv (fun s : ℝ => (g₀.s9.inverse (s • u)).2) q‖ ≤
      aEe g₀ q := by
  have ju : DifferentiableAt ℝ
      (fun x : cZ => (g₀.s9.inverse x).2) (q • u) :=
    (jSH g₀ hq).snd.contDiffAt.differentiableAt (by simp)
  have kN : Qr (fun s : ℝ => s • u) u q := by
    convert! (hasDerivAt_id q).smul_const u using 1
    simp
  have hderiv := ju.hasFDerivAt.comp_hasDerivAt q kN
  simp only [Function.comp_def] at hderiv
  rw [hderiv.deriv, Real.norm_eq_abs]
  apply (xjy g₀ hq u).trans_eq
  unfold RiemannianMetric.cV
  rw [pDx g₀ u hu]
  rfl
theorem xjA (g₀ : k5)
    (theta : aZ) {t : ℝ} (ht : 0 ≤ t) :
    g₀.s9.radius + t ≤
      acJ g₀ ‖g₀.s9.coordinate (theta, t)‖ := by
  let x := g₀.s9.coordinate (theta, t)
  let a := auy g₀ g₀.s9.radius
  let b := ‖x‖
  let u := ‖x‖⁻¹ • x
  let H : ℝ → ℝ := fun q => (g₀.s9.inverse (q • u)).2
  have hx : x ≠ 0 := ewS g₀ (theta, t) ht
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hx]
  have ha : 0 < a :=
    (bPU g₀ _).mpr g₀.s9.radius_pos
  have hFa : acJ g₀ a = g₀.s9.radius :=
    cS0 g₀ _
  have hab : a ≤ b := (aRr g₀).le_iff_le.mp (by
    rw [hFa]
    exact iuM g₀ (theta, t) ht)
  have hnorm : ∀ q, a ≤ q → ‖q • u‖ = q := by
    intro q hq
    simp [norm_smul, hu, abs_of_nonneg (ha.le.trans hq)]
  have o7 : ∀ q, a ≤ q → q • u ∈ g₀.s9.carrier := by
    intro q hq
    rw [ewT, Set.mem_ofPred_eq, hnorm q hq, ← hFa]
    exact (aRr g₀).monotone hq
  have hstrict : ∀ q, a < q →
      g₀.s9.radius < acJ g₀ ‖q • u‖ := by
    intro q hq
    rw [hnorm q hq.le, ← hFa]
    exact aRr g₀ hq
  have hstart : H a = 0 := pDG g₀ (by
    rw [hnorm a le_rfl, hFa])
  have j6 : H b = t := by
    have hbu : b • u = x := by simp [b, u, smul_smul, norm_ne_zero_iff.mpr hx]
    change (g₀.s9.inverse (b • u)).2 = t
    rw [hbu]
    exact congrArg Prod.snd
      (g₀.s9.aZ1 (x := (theta, t)) ⟨Set.mem_univ _, ht⟩)
  have hcont : Qq H (Set.Icc a b) :=
    g₀.s9.yF.continuousOn.snd.comp
      (continuous_id.smul continuous_const).continuousOn
      (fun q hq => o7 q hq.1)
  have hdiff : DifferentiableOn ℝ H (Set.Ioo a b) := by
    intro q hq
    exact (((jSH g₀ (hstrict q hq.1)).comp q
      (contDiff_id.smul contDiff_const).contMDiff.contMDiffAt).snd.contDiffAt
        |>.differentiableAt (by simp)).differentiableWithinAt
  have hbound := norm_sub_le_integral_of_norm_deriv_le_of_le hab hcont hdiff
    (Filter.Eventually.of_forall fun q hq =>
      xjz g₀ hu (hstrict q hq.1))
    ((ewQ g₀).continuous.intervalIntegrable a b)
  have bED : (∫ q in a..b, aEe g₀ q) =
      acJ g₀ b - acJ g₀ a := by
    exact (intervalIntegral.integral_interval_sub_left
      ((ewQ g₀).continuous.intervalIntegrable 0 b)
      ((ewQ g₀).continuous.intervalIntegrable 0 a)).symm
  rw [j6, hstart, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht,
    bED, hFa] at hbound
  linarith
theorem pDB (g₀ : k5)
    (z : amy) (hz : 0 ≤ z.2) :
    acJ g₀ ‖g₀.s9.coordinate z‖ =
      g₀.s9.radius + z.2 :=
  le_antisymm (xjv g₀ z.1 hz)
    (xjA g₀ z.1 hz)
theorem pDD (g₀ : k5)
    (z : amy) (hz : 0 ≤ z.2) :
    ‖g₀.s9.coordinate z‖ =
      auy g₀ (g₀.s9.radius + z.2) := by
  apply (aRr g₀).injective
  rw [pDB g₀ z hz, cS0]
end PoincareMT.adY
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M32
variable {F : uO.{u}} {T : ℝ}
  {M : Type u} [Qc M]
  [Qg (Qa ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qj M] [Qo M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
theorem iyu
    (H : zX F T M) (E : awo F T)
    (b : E.extended.alS) (hT : T ∈ (E.extended.box b).interval) :
    ∀ᶠ t in 𝓝[<] T, t ∈ F.interval ∧ t ∈ (E.extended.box b).interval := by
  obtain ⟨U, hU, heq⟩ := (E.extended.box b).bi9
  have hTU : T ∈ U := (heq ▸ hT).2
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioi_mem_nhds (fY5 H)),
    nhdsWithin_le_nhds (hU.mem_nhds hTU)] with t ht ht0 htU
  have htF : t ∈ F.interval := H.dFq ⟨ht0.le, ht⟩
  exact ⟨htF, heq ▸ ⟨E.bhC htF, htU⟩⟩
theorem cTA (G : uO.{u})
    (b : G.alS) (t : ℝ) (ht : t ∈ (G.box b).interval)
    (x : (G.box b).carrier.carrier) :
    (G.connection t).aF ((G.box b).forward t ht x) =
      ((G.box b).flow.connection t).aF x := by
  exact (((G.box b).flow.connection t).av9
    (G.connection t) isOpen_univ ((G.box b).aa6 t ht).contMDiffOn
    (fun y _ v w => ((G.box b).amg t ht y v w).symm) (mem_univ x)).symm
theorem iyv (G : uO.{u})
    (b : G.alS) (t : ℝ) (ht : t ∈ (G.box b).interval)
    (x : (G.box b).carrier.carrier) :
    (G.connection t).agn ((G.box b).forward t ht x) =
      ((G.box b).flow.connection t).agn x := by
  exact (ddj ((G.box b).flow.connection t)
    (G.connection t) isOpen_univ ((G.box b).aa6 t ht).contMDiffOn
    (fun y _ v w => ((G.box b).amg t ht y v w).symm) (mem_univ x)).symm
theorem iyw
    (jo : kD.{u})
    (H : zX F T M) (E : awo F T)
    (b : E.extended.alS) (hT : T ∈ (E.extended.box b).interval)
    (x : (E.extended.box b).carrier.carrier) :
    -6 / (1 + 4 * T) ≤ ((E.extended.box b).flow.connection T).aF x ∧
      (0 < ((E.extended.box b).flow.connection T).agn x →
        2 * ((E.extended.box b).flow.connection T).agn x *
          (Real.log (((E.extended.box b).flow.connection T).agn x) +
            Real.log (1 + T) - 3) ≤
          ((E.extended.box b).flow.connection T).aF x) := by
  have hpos := fY5 H
  have ae3 := iyu H E b hT
  have hfilter : 𝓝[<] T ≤ 𝓝[(E.extended.box b).interval] T :=
    nhdsWithin_le_iff.mpr (ae3.mono fun _ ht => ht.2)
  have hscalar := (Poincare.Geometry.bY.ad8.evs
    jo _ (E.extended.box b).flow x T hT).tendsto.mono_left hfilter
  have abH := (l2O
    (E.extended.box b).flow x T hT).tendsto.mono_left hfilter
  have htime : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  constructor
  · have avZ : Tendsto (fun t : ℝ => -6 / (1 + 4 * t)) (𝓝[<] T)
        (𝓝 (-6 / (1 + 4 * T))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (htime.const_mul 4)) (by linarith)
    apply le_of_tendsto_of_tendsto avZ hscalar
    filter_upwards [ae3] with t ht
    have h := (gIS H E t ht.1).2.2.1
      ((E.extended.box b).forward t ht.2 x)
    simpa only [uO.scalar, cTA] using h
  · intro hn
    have fnP : Tendsto (fun t : ℝ => Real.log (1 + t)) (𝓝[<] T)
        (𝓝 (Real.log (1 + T))) :=
      (tendsto_const_nhds.add htime).log (by linarith)
    have oq := (abH.const_mul 2).mul
      (((abH.log hn.ne').add fnP).sub (tendsto_const_nhds (x := (3 : ℝ))))
    apply le_of_tendsto_of_tendsto oq hscalar
    filter_upwards [ae3, abH.eventually (Ioi_mem_nhds hn)] with t ht hnt
    have h := (gIS H E t ht.1).2.2.2
      ((E.extended.box b).forward t ht.2 x)
    simp only [uO.scalar, cTA,
      iyv] at h
    exact h hnt
theorem l2P
    (jo : kD.{u})
    (H : zX F T M) (E : awo F T)
    (hT : T ∈ E.extended.interval) : icZ E.extended T := by
  refine ⟨hT, (fY5 H).le, ?_, ?_⟩
  · intro x
    obtain ⟨b, hb, y, rfl⟩ := E.extended.bIK T x
    change -6 / (1 + 4 * T) ≤ (E.extended.connection T).aF _
    rw [cTA]
    exact (iyw jo H E b hb y).1
  · intro x
    obtain ⟨b, hb, y, rfl⟩ := E.extended.bIK T x
    change 0 < (E.extended.connection T).agn _ → _
    rw [iyv]
    change 0 < ((E.extended.box b).flow.connection T).agn y →
      _ ≤ (E.extended.connection T).aF _
    rw [cTA]
    exact (iyw jo H E b hb y).2
theorem xX0
    (jo : kD.{u})
    (H : zX F T M) (E : awo F T) :
    eOJ E.extended := by
  intro t ht
  rcases E.eVy ht with aR4 | htT
  · exact gIS H E t aR4
  · have pRg : t = T := mem_singleton_iff.mp htT
    subst t
    exact l2P jo H E ht
theorem l3I
    (jo : kD.{u})
    (H : zX F T M) (E : awo F T) :
    da2 E.extended := by
  have hp := xX0 jo H E
  exact Or.inl ⟨fun t ht => (hp t ht).2.1, hp⟩
end PoincareMT.M32
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qc M]
  [Qg (Qa ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qj M] [Qo M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem pRI (H : zX F T M)
    {x : M} {s B : ℝ} (hs : H.reference.kQ ≤ s) (hsT : s < T)
    (hbound : ∀ t ∈ Ico s T, H.reference.scalar t x ≤ B) :
    x ∈ H.reference.anV := by
  refine ⟨B, fun a ha => ?_⟩
  obtain ⟨t, bya, bPg⟩ := exists_between (max_lt ha hsT)
  have hst : s < t := (le_max_right a s).trans_lt bya
  exact ⟨t, (le_max_left a s).trans_lt bya, ⟨hs.trans hst.le, bPg⟩,
    hbound t ⟨hst.le, bPg⟩⟩
theorem gI5 (H : zX F T M)
    (g9 : kD.{u}) {x : M} (hx : x ∈ H.reference.anV) :
    ∃ (s B : ℝ) (U : Set M), H.reference.kQ < s ∧ s < T ∧ 0 < B ∧
      IsOpen U ∧ x ∈ U ∧ U ⊆ H.reference.anV ∧
        ∀ t ∈ Ico s T, ∀ y ∈ U, H.reference.scalar t y ≤ B := by
  obtain ⟨L, hL⟩ := hx
  let K := max (H.r₀⁻¹ ^ 2) L + 1
  have jD : 0 < H.r₀⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr H.cnQ)
  have bS6 : H.r₀⁻¹ ^ 2 ≤ K := by dsimp [K]; linarith [le_max_left (H.r₀⁻¹ ^ 2) L]
  have hLK : L < K := by dsimp [K]; linarith [le_max_right (H.r₀⁻¹ ^ 2) L]
  have hK : 0 < K := jD.trans_le bS6
  let delta := 1 / (4 * (H.awW + 1) * K)
  have hdelta : 0 < delta := by dsimp [delta]; positivity [H.bGd]
  obtain ⟨s, cHl, hs, hsL⟩ := hL (max H.reference.kQ (T - delta))
    (max_lt H.reference.ag9 (sub_lt_self T hdelta))
  have bcL : H.reference.kQ < s := (le_max_left _ _).trans_lt cHl
  have aby : T - s < 1 / (4 * (H.awW + 1) * K) := by
    have := (le_max_right H.reference.kQ (T - delta)).trans_lt cHl
    change T - s < delta
    linarith
  let U : Set M := {y | H.reference.scalar s y < K}
  have hbound : ∀ t ∈ Ico s T, ∀ y ∈ U, H.reference.scalar t y ≤ 2 * K := by
    intro t ht y hy
    exact (aho.l4A H.bGd.le
      jD bS6 ((H.iy9 g9 y).mono
        (Ico_subset_Ico_left bcL.le)) hy
      (fun z hz => H.izc y z ⟨bcL.trans hz.1, hz.2⟩)
      aby t ht).le
  refine ⟨s, 2 * K, U, bcL, hs.2, by positivity,
    isOpen_lt (H.pRJ g9 s hs) continuous_const,
    hsL.trans_lt hLK, ?_, hbound⟩
  intro y hy
  exact H.pRI bcL.le hs.2 (fun t ht => hbound t ht y hy)
theorem l4B (H : zX F T M)
    (g9 : kD.{u}) : IsOpen H.reference.anV := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨s, B, U, _, _, _, hU, hxU, hsub, _⟩ := H.gI5 g9 hx
  exact mem_of_superset (hU.mem_nhds hxU) hsub
theorem xZL (H : zX F T M)
    (g9 : kD.{u}) :
    ∀ x ∈ H.reference.anV,
      ∃ B : ℝ, ∃ s : ℝ, H.reference.kQ ≤ s ∧ s < T ∧
        ∀ t, s < t → t < T → |H.reference.scalar t x| ≤ B := by
  intro x hx
  obtain ⟨s, B, U, bcL, hsT, _, _, hxU, _, hbound⟩ :=
    H.gI5 g9 hx
  obtain ⟨L, hL⟩ := H.pRK
  refine ⟨max B (-L), s, bcL.le, hsT, ?_⟩
  intro t hst htT
  apply abs_le.mpr
  constructor
  · have := hL t ⟨bcL.le.trans hst.le, htT⟩ x
    linarith [le_max_right B (-L)]
  · exact (hbound t ⟨hst.le, htT⟩ x hxU).trans (le_max_left _ _)
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set Filter Bundle VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nD
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} (U : Set (Qa ℝ (Fin n))) (hU : IsOpen U) [Nonempty U]
theorem wTO :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (D : aO g)
      (gE : RiemannianMetric n (Qa ℝ (Fin n))) (DE : aO gE)
      (p : U) (x : Qa ℝ (Fin n)), x ∈ U →
        (gE.jd =ᶠ[𝓝 x]
          g.c7 (extChartAt (𝓡 n) p).symm) →
        ∀ u v : Qa ℝ (Fin n),
          DE.aeZ u v x =
            D.connection (fun _ : U => v) ((extChartAt (𝓡 n) p).symm x) u := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D gE DE p x hx d7 u v
  let r := (extChartAt (𝓡 n) p).symm
  have hr : Qx (𝓡 n) (𝓡 n) ∞ r x := ise hU p x hx
  have hd : mfderiv (𝓡 n) (𝓡 n) r x =
      ContinuousLinearMap.id ℝ (Qa ℝ (Fin n)) :=
    fVH hU p x hx
  have hi : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) r y).IsInvertible := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [show mfderiv (𝓡 n) (𝓡 n) r y =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) from
        fVH hU p y hy]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have hg : ∀ᶠ y in 𝓝 x, ∀ a b : Qa ℝ (Fin n),
      gE.inner y a b = g.inner (r y) (mfderiv (𝓡 n) (𝓡 n) r y a)
        (mfderiv (𝓡 n) (𝓡 n) r y b) := by
    filter_upwards [d7] with y hy a b
    exact congrArg (fun B => B a b) hy
  have hY := gFK (𝓡 n) (cBV hU) v
  have hP := (hY (r x)).mpullback_vectorField_preimage hr hi.self_of_nhds (by simp)
  have ht := DE.bZP D hr hi hg
    ((hY (r x)).mdifferentiableAt (by simp)) u
  erw [hd, ContinuousLinearMap.inverse_id] at ht
  have hc := DE.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hP.mdifferentiableAt (by simp))
    ((gFK (𝓡 n)
      (fun _ _ : EuclideanSpace ℝ (Fin n) => rfl) v x).mdifferentiableAt (by simp))
    (by simp) (show mpullback (𝓡 n) (𝓡 n) r (fun _ : U => v) =ᶠ[𝓝 x]
      (fun _ : Qa ℝ (Fin n) => v) from by
        filter_upwards [hU.mem_nhds hx] with y hy
        simp only [mpullback_apply]
        erw [show mfderiv (𝓡 n) (𝓡 n) r y =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) from
            fVH hU p y hy, ContinuousLinearMap.inverse_id]
        rfl)
  exact (congrArg (fun A => A u) hc).symm.trans ht
theorem wTP :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (D : aO g)
      (gE : RiemannianMetric n (Qa ℝ (Fin n))) (DE : aO gE)
      (p : U) (x : Qa ℝ (Fin n)), x ∈ U →
        (gE.jd =ᶠ[𝓝 x]
          g.c7 (extChartAt (𝓡 n) p).symm) →
        ∀ u v w : Qa ℝ (Fin n),
          DE.curvature x u v w = D.curvature ((extChartAt (𝓡 n) p).symm x) u v w := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D gE DE p x hx d7 u v w
  let r := (extChartAt (𝓡 n) p).symm
  have hr : Qx (𝓡 n) (𝓡 n) ∞ r x := ise hU p x hx
  have hd : mfderiv (𝓡 n) (𝓡 n) r x =
      ContinuousLinearMap.id ℝ (Qa ℝ (Fin n)) :=
    fVH hU p x hx
  have hi : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) r y).IsInvertible := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [show mfderiv (𝓡 n) (𝓡 n) r y =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) from
        fVH hU p y hy]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have hg : ∀ᶠ y in 𝓝 x, ∀ a b : Qa ℝ (Fin n),
      gE.inner y a b = g.inner (r y) (mfderiv (𝓡 n) (𝓡 n) r y a)
        (mfderiv (𝓡 n) (𝓡 n) r y b) := by
    filter_upwards [d7] with y hy a b
    exact congrArg (fun B => B a b) hy
  have ht := DE.jf4 D hr hi hg u v w
  erw [hd, ContinuousLinearMap.inverse_id] at ht
  exact ht
theorem ps8 :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (D : aO g) (p : U)
      (x : Qa ℝ (Fin n)), x ∈ U →
      ∃ (gE : RiemannianMetric n (Qa ℝ (Fin n))) (DE : aO gE)
        (W : Set (Qa ℝ (Fin n))),
        IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
        (∀ y ∈ W, gE.jd y =
          g.c7 (extChartAt (𝓡 n) p).symm y) ∧
        (∀ y ∈ W, ∀ u v, DE.aeZ u v y =
          D.connection (fun _ : U => v) ((extChartAt (𝓡 n) p).symm y) u) ∧
        (∀ y ∈ W, ∀ u v w, DE.curvature y u v w =
          D.curvature ((extChartAt (𝓡 n) p).symm y) u v w) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D p x hx
  let B := g.c7 (extChartAt (𝓡 n) p).symm
  have hB : ContDiffOn ℝ ∞ B U := by
    have hh := g.apf p
    rwa [gFO hU] at hh
  have yA (y : Qa ℝ (Fin n)) (hy : y ∈ U) : B y = g.inner (⟨y, hy⟩ : U) :=
    RiemannianMetric.dx3 U hU g p ⟨y, hy⟩
  obtain ⟨gE, DE, W, hW, hxW, hWU, hcoeff⟩ := RiemannianMetric.aIZ
    hU hx B hB (fun y hy u v => by rw [yA y hy]; exact g.symm _ u v)
      (fun y hy v hv => by rw [yA y hy]; exact g.pos _ v hv)
  refine ⟨gE, DE, W, hW, hxW, hWU, hcoeff, ?_, ?_⟩
  · intro y hy u v
    apply wTO U hU g D gE DE p y (hWU hy)
    filter_upwards [hW.mem_nhds hy] with z hz
    exact hcoeff z hz
  · intro y hy u v w
    apply wTP U hU g D gE DE p y (hWU hy)
    filter_upwards [hW.mem_nhds hy] with z hz
    exact hcoeff z hz
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
variable {M X : Type u} [Qc M] [Qc X]
  [Qg (Qa ℝ (Fin 3)) M]
  [Qg (Qa ℝ (Fin 3)) X]
  [Qh (𝓡 3) ∞ M]
  [Qj M] [Qo M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
theorem wTx
    (e : Qd M X)
    (hf : Qi (𝓡 3) (𝓡 3) ∞ e e.source)
    (hi : Qi (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    {b : ℝ} (hb : -N.epsilon⁻¹ < b) (hb' : b < N.epsilon⁻¹)
    (hsource : N.awn b ⊆ e.source) :
    Nonempty (aRl N.aqJ N.puncture (e '' N.awn b)) := by
  let d : PartialDiffeomorph (𝓡 3) (𝓡 3) M X ∞ := {
    toFun := e
    invFun := e.symm
    source := N.awn b
    target := e '' N.awn b
    open_source := N.cuR hb hb'
    open_target := e.isOpen_image_of_subset_source (N.cuR hb hb') hsource
    map_source' := fun x hx => ⟨x, hx, rfl⟩
    map_target' := by
      rintro _ ⟨x, hx, rfl⟩
      simpa only [e.left_inv (hsource hx)] using hx
    left_inv' := fun x hx => e.left_inv (hsource hx)
    right_inv' := by
      rintro _ ⟨x, hx, rfl⟩
      exact e.right_inv (e.map_source (hsource hx))
    contMDiffOn_toFun := hf.mono hsource
    contMDiffOn_invFun := hi.mono (by
      rintro _ ⟨x, hx, rfl⟩
      exact e.map_source (hsource hx))
  }
  obtain ⟨model⟩ := N.wPJ hb hb'
  exact ⟨aRl.transport d model⟩
end PoincareMT.nJ
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.nJ
variable {M X : Type*} [Qc M] [Qc X]
  [Qg (Qa ℝ (Fin 3)) M]
  [Qg (Qa ℝ (Fin 3)) X]
  [Qh (𝓡 3) ∞ M]
  [Qj M] [Qo M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
namespace brh
theorem inN
    (e : Qd M X)
    (hf : Qi (𝓡 3) (𝓡 3) ∞ e e.source)
    (hi : Qi (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    {b : ℝ} (hb : -N.epsilon⁻¹ < b) (hb' : b < N.epsilon⁻¹)
    (hsource : N.awn b ⊆ e.source) :
    ∀ x ∈ e '' N.aa4, ∃ U : Set X, ∃ f : X → ℝ,
      IsOpen U ∧ x ∈ U ∧ U ⊆ e '' N.awn b ∧
        (∀ y ∈ U, y ∈ e '' N.vQ ↔ f y ≤ 0) ∧ f x = 0 ∧
        Qi (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U ∧
        ∃ d : Qe (𝓡 3) x, d ≠ 0 ∧ mvfderiv (𝓡 3) f x d ≠ 0 := by
  rintro _ ⟨x, hx, rfl⟩
  apply e.lOw (by simp) hf hi
    (fun _ hy => hsource (Or.inl hy)) (N.cuR hb hb') hsource
    (Or.inl ((PoincareMT.nJ.brh.boX N) hx))
  obtain ⟨U, f, hU, hxU, _, fVD, hzero, hsmooth, d, _, hd⟩ :=
    N.bdR x hx
  exact ⟨U, f, hU, hxU, fVD, hzero, hsmooth, d, hd⟩
end brh
export brh (inN)
end PoincareMT.nJ
end
section
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem wO6 {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (bSG : epsilon < 1 / 2) :
    ∃ tau : ℝ, 0 < tau ∧ ∃ eta : ℝ, 0 < eta ∧
      ∀ {M : Type u} {X : Type v} [Qc M] [Qc X]
        [Qg (Qa ℝ (Fin 3)) M]
        [Qg (Qa ℝ (Fin 3)) X]
        [Qh (𝓡 3) ∞ M] [Qh (𝓡 3) ∞ X]
        {g : RiemannianMetric 3 M} (h : RiemannianMetric 3 X) (N : d9 g),
        N.epsilon ≤ epsilon → ∀ (D : aO h) (e : Qd M X),
        Qi (𝓡 3) (𝓡 3) ∞ e e.source →
        Qi (𝓡 3) (𝓡 3) ∞ e.symm e.target → N.carrier ⊆ e.source →
        let B : abl := fun z v w =>
          N.scale⁻¹ ^ 2 * oP h (e ∘ N.cO) z v w
        akJ N.epsilon B →
        (∀ (q : aZ) (s : ℝ), s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
          ∀ j ≤ Nat.floor epsilon⁻¹, ∀ a b : Fin 3,
            ‖iteratedFDeriv ℝ j (fun y =>
              vh B (chartAt E₂ q) y a b -
                ab6 0 (chartAt E₂ q) y a b) (0, s)‖ ≤ tau) →
        (∀ q₀ : aZ,
          let c := epsilon⁻¹ - N.epsilon⁻¹
          let R := D.aF (e (N.cO (q₀, c)))
          |N.scale ^ 2 * R - 1| ≤ eta →
          ∃ E : d9 h,
            E.epsilon = epsilon ∧ E.connection = D ∧
            E.center = e (N.cO (q₀, c)) ∧ E.scale = R ^ (-1 / 2 : ℝ) ∧
            E.carrier = e '' N.region (-N.epsilon⁻¹) (2 / epsilon - N.epsilon⁻¹) ∧
            E.region (-epsilon⁻¹) (-epsilon⁻¹ / 2) =
              e '' N.region (-N.epsilon⁻¹) (1 / (2 * epsilon) - N.epsilon⁻¹)) ∧
        (∀ q₀ : aZ,
          let R := D.aF (e (N.cO (q₀, 0)))
          |N.scale ^ 2 * R - 1| ≤ eta →
          ∃ E : d9 h,
            E.epsilon = epsilon ∧ E.connection = D ∧
            E.center = e (N.cO (q₀, 0)) ∧ E.scale = R ^ (-1 / 2 : ℝ) ∧
            E.carrier = e '' N.region (-epsilon⁻¹) epsilon⁻¹ ∧
            E.lK = e '' N.lK) := by
  obtain ⟨tau, kB, eta, jh, d3t⟩ :=
    wSG hepsilon bSG
  refine ⟨tau, kB, eta, jh, ?_⟩
  intro M X _ _ _ _ _ _ g h N hN D e hf hi hsource
  dsimp only
  intro hB yJ
  constructor
  · intro q₀ hscalar
    obtain ⟨E, he, hs, hc, hD, o7, _, wD⟩ :=
      d3t N.epsilon N.epsilon_pos hN h N le_rfl D e hf hi hsource q₀
        hB yJ hscalar
    refine ⟨E, he, hD, hc, hs, ?_, ?_⟩
    · rw [o7]
      congr 2
      all_goals
        try simp only [div_eq_mul_inv]
        ring
    · rw [wD (-epsilon⁻¹) (-epsilon⁻¹ / 2) le_rfl
        (by linarith [inv_pos.mpr hepsilon])]
      congr 2
      all_goals
        try simp only [div_eq_mul_inv, mul_inv_rev]
        ring
  · intro q₀ hscalar
    have ahM : Ioo (-epsilon⁻¹) epsilon⁻¹ ⊆
        Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      intro s hs
      have hinv := inv_anti₀ N.epsilon_pos hN
      constructor <;> linarith [hs.1, hs.2]
    have hsmooth : akJ epsilon (fun z v w =>
        N.scale⁻¹ ^ 2 * oP h (e ∘ N.cO) z v w) := by
      intro q a b
      exact (hB q a b).mono (Set.prod_mono (Subset.refl _) ahM)
    obtain ⟨E, he, hs, hc, hD, o7, aaW, _⟩ :=
      d3t epsilon hepsilon le_rfl h N hN D e hf hi hsource q₀ hsmooth
        (fun q s hs j hj a b => yJ q s (ahM hs) j hj a b)
        (by simpa only [sub_self] using hscalar)
    refine ⟨E, he, hD, ?_, ?_, ?_, ?_⟩
    · simpa only [sub_self] using hc
    · simpa only [sub_self] using hs
    · simpa only [sub_self, add_zero] using o7
    · rw [N.amF]
      simpa only [sub_self] using aaW
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.nJ
variable {M X : Type*} [Qc M] [Qc X]
  [Qg (Qa ℝ (Fin 3)) M]
  [Qg (Qa ℝ (Fin 3)) X]
  [Qh (𝓡 3) ∞ M] [Qh (𝓡 3) ∞ X]
  [Qj M] [Qo M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
theorem wST
    {C : ℝ} (hC : N.aan ≤ C)
    {o : M} (ho : o ∈ N.carrier) (hnormal : N.connection.aF o = 1) :
    aog g N.carrier < ENNReal.ofReal C := by
  have hs := (N.lNl ho hnormal hC).1
  have hp := Real.rpow_le_one_of_one_le_of_nonpos hs (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  refine N.aPT.trans_le (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ N.aan * 1 := mul_le_mul_of_nonneg_left hp N.axN.le
    _ ≤ C := by simpa only [mul_one] using hC
theorem wSU
    {C : ℝ} (hC : N.aan ≤ C)
    {o : M} (ho : o ∈ N.carrier) (hnormal : N.connection.aF o = 1) :
    m7 g N.carrier < ENNReal.ofReal C := by
  have hs := (N.lNl ho hnormal hC).1
  have hp := Real.rpow_le_one_of_one_le_of_nonpos hs (by norm_num : (-3 / 2 : ℝ) ≤ 0)
  refine N.aUB.trans_le ?_
  calc
    _ ≤ ENNReal.ofReal N.aan * ENNReal.ofReal 1 :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal hp) _
    _ ≤ ENNReal.ofReal C := by simpa using ENNReal.ofReal_le_ofReal hC
theorem wSV
    {C : ℝ} (hC : N.aan ≤ C)
    {o : M} (ho : o ∈ N.carrier) (hnormal : N.connection.aF o = 1)
    (h : RiemannianMetric 3 X) (f : M → X) {b : ℝ}
    (hb : -N.epsilon⁻¹ < b) (hb' : b < N.epsilon⁻¹)
    (hf : Qi (𝓡 3) (𝓡 3) 1 f (N.awn b))
    (hbound : ∀ x ∈ N.awn b, ∀ v : Qe (𝓡 3) x,
      h.cV (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) ≤ 2 * g.cV x v) :
    aog h (f '' N.awn b) < ENNReal.ofReal (4 * C) := by
  have hmap := g.gFR h f
    (N.cuR hb hb') hf (by norm_num : (0 : ℝ) < 2) hbound
  have b1e := N.wSW hb hb'
  have hdiam := N.wST hC ho hnormal
  calc
    _ ≤ ENNReal.ofReal 2 * aog g (N.awn b) := hmap
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal 2 * aog g N.carrier) :=
      mul_le_mul_right b1e _
    _ = 4 * aog g N.carrier := by norm_num; ring
    _ < 4 * ENNReal.ofReal C :=
      (ENNReal.mul_right_strictMono (by norm_num) (by norm_num)) hdiam
    _ = ENNReal.ofReal (4 * C) := by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
theorem wSX
    [Qj X] [Qo X] [T3Space X] [SecondCountableTopology M]
    {C : ℝ} (hC : N.aan ≤ C)
    {o : M} (ho : o ∈ N.carrier) (hnormal : N.connection.aF o = 1)
    (h : RiemannianMetric 3 X) (e : Qd M X) {b : ℝ}
    (hb : -N.epsilon⁻¹ < b) (hb' : b < N.epsilon⁻¹)
    (hsource : N.awn b ⊆ e.source)
    (hf : Qi (𝓡 3) (𝓡 3) 1 e e.source)
    (hbound : ∀ x ∈ e.source, ∀ v : Qe (𝓡 3) x,
      h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) ≤ 2 * g.cV x v) :
    m7 h (e '' N.awn b) < ENNReal.ofReal (8 * C) := by
  have hmap := nD.dEt
    g h e hf (by norm_num : (0 : ℝ) < 2) hbound
    (N.cuR hb hb').measurableSet hsource
  have hsub := (m7 g).mono (N.dpX b)
  have z9 := N.wSU hC ho hnormal
  calc
    _ ≤ ENNReal.ofReal 2 ^ 3 * m7 g (N.awn b) := hmap
    _ ≤ ENNReal.ofReal 2 ^ 3 * m7 g N.carrier :=
      mul_le_mul_right hsub _
    _ = 8 * m7 g N.carrier := by norm_num
    _ < 8 * ENNReal.ofReal C :=
      (ENNReal.mul_right_strictMono (by norm_num) (by norm_num)) z9
    _ = ENNReal.ofReal (8 * C) := by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
end PoincareMT.nJ
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.nJ
variable {M : Type*} [Qc M]
  [Qg (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  [Qj M] [Qo M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
theorem puy
    {A : ℝ} (hA : 0 ≤ A)
    (oM : ∀ x ∈ N.j9.carrier, ∀ v : Qe (𝓡 3) x,
      |(mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.j9.dD x v).2| ≤
        A * g.cV x v)
    {c d b : ℝ} (hc : -N.epsilon⁻¹ < c) (hcd : c < d) (hdb : d < b)
    (hb : b < N.epsilon⁻¹) {γ : ℝ → M} {s t : ℝ} (hst : s ≤ t)
    (hγ : Qi 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc s t))
    (hmem : MapsTo γ (Icc s t) N.carrier)
    (hstart : γ s ∈ N.vQ)
    (ax8 : γ t ∈ frontier (N.awn b)) :
    ENNReal.ofReal (b - d) ≤
      ENNReal.ofReal A * g.pathELength γ s t := by
  have hcont : Qq (N.a9h c ∘ γ) (Icc s t) :=
    (N.jPL hc (hcd.trans (hdb.trans hb))).comp hγ.continuousOn hmem
  have fVF : N.a9h c (γ s) = c :=
    N.ir6 (Or.inl hstart)
  have dcZ : N.a9h c (γ t) = b :=
    N.jPM (hc.trans (hcd.trans hdb)) hb (hcd.trans hdb).le ax8
  obtain ⟨u, hu, ebC, aw7⟩ := hcont.jPN hst
    (by simpa only [Function.comp_apply, fVF] using hcd.le)
    (by simpa only [Function.comp_apply, dcZ] using hdb)
  change N.a9h c (γ u) = d at ebC
  have j6 : MapsTo γ (Icc u t) N.j9.carrier := by
    intro v hv
    have j8 : c < N.a9h c (γ v) := by
      rcases hv.1.eq_or_lt with h | h
      · subst v
        exact ebC.symm ▸ hcd
      · exact hcd.trans (aw7 v ⟨h, hv.2⟩)
    exact (N.dUe j8).1
  have huH : (N.j9.dD (γ u)).2 = d := by
    have j8 : c < N.a9h c (γ u) := by
      exact ebC.symm ▸ hcd
    exact (N.dUe j8).2.symm.trans ebC
  have htH : (N.j9.dD (γ t)).2 = b := by
    have j8 : c < N.a9h c (γ t) := dcZ.symm ▸ hcd.trans hdb
    exact (N.dUe j8).2.symm.trans dcZ
  have uj := N.j9.jPK hA oM hu.2.le
    (hγ.mono (Icc_subset_Icc_left hu.1)) j6
  rw [htH, huH, abs_of_pos (sub_pos.mpr hdb)] at uj
  have hmono : g.pathELength γ u t ≤ g.pathELength γ s t := by
    let : Bundle.RiemannianBundle (Qe (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    exact Manifold.pathELength_mono hu.1 le_rfl
  exact uj.trans (mul_le_mul' le_rfl hmono)
theorem pul
    {c d b : ℝ} (hc : -N.epsilon⁻¹ < c) (hcd : c < d) (hdb : d < b)
    (hb : b < N.epsilon⁻¹) {γ : ℝ → M} {s t : ℝ} (hst : s ≤ t)
    (hγ : Qi 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc s t))
    (hmem : MapsTo γ (Icc s t) N.carrier)
    (hstart : γ s ∈ N.vQ)
    (ax8 : γ t ∈ frontier (N.awn b)) :
    ENNReal.ofReal (b - d) ≤
      ENNReal.ofReal (2 / N.j9.scale) * g.pathELength γ s t := by
  exact N.puy
    (div_nonneg (by norm_num) N.j9.iO.le)
    (fun _ hx v => N.j9.ir5 hx v)
    hc hcd hdb hb hst hγ hmem hstart ax8
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
variable {n : ℕ} {N : Type*} [Qc N]
  [Qg (Qa ℝ (Fin n)) N] [Qh (𝓡 n) ∞ N]
  (U : Set (Qa ℝ (Fin n))) (hU : IsOpen U) [Nonempty U]
  (f : U → N)
  (hf : letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ f)
include hf
omit [Qh (𝓡 n) ∞ N] in
theorem ptK :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ x : U, (mfderiv (𝓡 n) (𝓡 n) f x).IsInvertible := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro x
  exact ⟨(hf x).mfderivToContinuousLinearEquiv (by simp), rfl⟩
theorem ptL :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ {J J' : Set ℝ} (F : bY n N J) (F' : bY n N J')
      (t : ℝ) (x : U) (u v : Qe (𝓡 n) x),
      CovariantDerivative.difference
        ((F.cQ6 U hU f hf).connection t).connection
        ((F'.cQ6 U hU f hf).connection t).connection x u v =
        (mfderiv (𝓡 n) (𝓡 n) f x).inverse
          (CovariantDerivative.difference (F.connection t).connection (F'.connection t).connection
            (f x) (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x v)) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro J J' F F' t x u v
  exact aO.ptM
    ((F.cQ6 U hU f hf).connection t)
    ((F'.cQ6 U hU f hf).connection t)
    (F.connection t) (F'.connection t) (hf.contMDiff x)
    (Eventually.of_forall (ptK U hU f hf))
    (Eventually.of_forall (fun _ _ _ => rfl)) (Eventually.of_forall (fun _ _ _ => rfl)) u v
theorem ptN :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ {J : Set ℝ} (F : bY n N J) (t : ℝ) (x : U)
      (u v w : Qe (𝓡 n) x),
      ((F.cQ6 U hU f hf).connection t).curvature x u v w =
        (mfderiv (𝓡 n) (𝓡 n) f x).inverse
          ((F.connection t).curvature (f x) (mfderiv (𝓡 n) (𝓡 n) f x u)
            (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w)) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro J F t x u v w
  exact aO.lN9
    ((F.cQ6 U hU f hf).connection t) (F.connection t)
    isOpen_univ hf.contMDiff.contMDiffOn (fun _ _ _ _ => rfl) (mem_univ x)
    (ptK U hU f hf x) u v w
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abI
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
set_option backward.isDefEq.respectTransparency false in
theorem lMX
    {J : Set ℝ} {L : akC.{u} J} {F : uO.{u}}
    {origin scale : ℝ} {K : Set ℝ} {U : Set L.rS.carrier}
    (e : abI F L.rS origin scale K U)
    (hU : IsOpen U) (q : L.rS.carrier)
    {s : ℝ} (hs : s ∈ K) (p : Qa ℝ (Fin 3))
    (hp : p ∈ (extChartAt (𝓡 3) q).target ∧ (extChartAt (𝓡 3) q).symm p ∈ U)
    (gE : RiemannianMetric 3 (Qa ℝ (Fin 3))) (DE : aO gE)
    (h : ∀ᶠ x in 𝓝 p, ∀ a b : Fin 3,
      gE.jd x (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b) = azQ e q a b (s, x)) :
    DE.aF p = F.scalar (e.aaF s hs ((extChartAt (𝓡 3) q).symm p)) / scale ∧
    DE.iQ p =
      F.aPX (e.aaF s hs ((extChartAt (𝓡 3) q).symm p)) / scale := by
  let c := extChartAt (𝓡 3) q
  let f := e.forward s hs
  let W := c.target ∩ c.symm ⁻¹' U
  have hW : IsOpen W := (continuousOn_extChartAt_symm q).isOpen_inter_preimage
    (isOpen_extChartAt_target q) hU
  have hc (x : Qa ℝ (Fin 3)) (hx : x ∈ W) :
      Qx (𝓡 3) (𝓡 3) ∞ c.symm x :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hx.1).contMDiffAt
      (extChartAt_target_mem_nhds' hx.1)
  have hf (x : Qa ℝ (Fin 3)) (hx : x ∈ W) :
      Qx (𝓡 3) (𝓡 3) ∞ f (c.symm x) :=
    (e.aa6 s hs _ hx.2).contMDiffAt (hU.mem_nhds hx.2)
  have hd (x : Qa ℝ (Fin 3)) (hx : x ∈ W) :
      mfderiv (𝓡 3) (𝓡 3) (f ∘ c.symm) x =
        (mfderiv (𝓡 3) (𝓡 3) f (c.symm x)).comp
          (mfderiv (𝓡 3) (𝓡 3) c.symm x) :=
    mfderiv_comp x ((hf x hx).mdifferentiableAt (by simp))
      ((hc x hx).mdifferentiableAt (by simp))
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp (inter_mem (hW.mem_nhds hp) h)
  have hφ : Qi (𝓡 3) (𝓡 3) ∞ (f ∘ c.symm) V :=
    fun x hx => ((hf x (hV hx).1).comp x (hc x (hV hx).1)).contMDiffWithinAt
  have d7 (x : Qa ℝ (Fin 3)) (hx : x ∈ V)
      (v w : Qe (𝓡 3) x) :
      gE.inner x v w = scale * (F.metric (origin + s / scale)).inner (f (c.symm x))
        (mfderiv (𝓡 3) (𝓡 3) (f ∘ c.symm) x v)
        (mfderiv (𝓡 3) (𝓡 3) (f ∘ c.symm) x w) := by
    have hB : gE.jd x =
        scale • (F.metric (origin + s / scale)).c7 (f ∘ c.symm) x := by
      apply ContinuousLinearMap.coe_injective
      apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
      intro a
      apply ContinuousLinearMap.coe_injective
      apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
      intro b
      change gE.jd x (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b) = _
      rw [(hV hx).2 a b]
      simp only [azQ, dif_pos hs]
      change _ = scale * (F.metric (origin + s / scale)).inner (f (c.symm x))
        (mfderiv (𝓡 3) (𝓡 3) (f ∘ c.symm) x (EuclideanSpace.basisFun (Fin 3) ℝ a))
        (mfderiv (𝓡 3) (𝓡 3) (f ∘ c.symm) x (EuclideanSpace.basisFun (Fin 3) ℝ b))
      rw [hd x (hV hx).1]
      rfl
    exact congrArg (fun B => B v w) hB
  exact ⟨DE.dEn (F.connection (origin + s / scale))
    e.iO hVo hφ d7 hpV,
    DE.gFa (F.connection (origin + s / scale))
      e.iO hVo hφ d7 hpV⟩
end PoincareMT.abI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.aO
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qg (Qa ℝ (Fin n)) M]
  [Qg (Qa ℝ (Fin n)) N]
  [Qh (𝓡 n) ∞ M] [Qh (𝓡 n) ∞ N] [T2Space N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
theorem ptX
    (D : aO g) (D' : aO h) {Q : ℝ} (hQ : 0 < Q)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qi (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ u v : Qe (𝓡 n) y,
      g.inner y u v = Q * h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    {x : M} (hx : x ∈ U) (u v : Qe (𝓡 n) x) :
    D.e4 x u v = D'.e4 (f x)
      (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x v) := by
  have hlocal := D.bgB
    (M13.aol D' Q hQ) hU hf d7 hx u v
  have hs := M13.cGE h (M13.ado h Q hQ)
    (Diffeomorph.refl (𝓡 n) N ∞) Q hQ (M13.aNS h Q hQ)
    D' (M13.aol D' Q hQ) (f x)
    (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x v)
  simp only [Diffeomorph.coe_refl, mfderiv_id, id_eq] at hs
  exact hlocal.trans hs
theorem wRS
    (D : aO g) (D' : aO h) {Q : ℝ} (hQ : 0 < Q)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qi (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ u v : Qe (𝓡 n) y,
      g.inner y u v = Q * h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    {x : M} (hx : x ∈ U) :
    D.z6 x = D'.z6 (f x) / Q ^ 2 := by
  let : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qe (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let L : Qe (𝓡 n) x ≃ₗ[ℝ] Qe (𝓡 n) (f x) :=
    LinearEquiv.ofBijective (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap
      (g.aXJ (M13.ado h Q hQ) x
        (fun a b => (d7 x hx a b).symm))
  let e := L.trans (LinearEquiv.smulOfNeZero ℝ (Qe (𝓡 n) (f x))
    (Real.sqrt Q) (Real.sqrt_pos.mpr hQ).ne')
  have he (u v : Qe (𝓡 n) x) : inner ℝ (e u) (e v) = inner ℝ u v := by
    change h.inner (f x) (Real.sqrt Q • mfderiv (𝓡 n) (𝓡 n) f x u)
      (Real.sqrt Q • mfderiv (𝓡 n) (𝓡 n) f x v) = g.inner x u v
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, Real.mul_self_sqrt hQ.le, ← d7 x hx]
  let e' := e.isometryOfInner he
  let : FiniteDimensional ℝ (Qe (𝓡 n) (f x)) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qe (𝓡 n) : N → Type _) (f x)
  have asQ (u v : Qe (𝓡 n) x) :
      D'.e4 (f x) (e' u) (e' v) = Q * D.e4 x u v := by
    change M13.a9V D' (f x)
      (Real.sqrt Q • mfderiv (𝓡 n) (𝓡 n) f x u)
      (Real.sqrt Q • mfderiv (𝓡 n) (𝓡 n) f x v) = _
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, M13.cGF]
    rw [← mul_assoc, Real.mul_self_sqrt hQ.le,
      ← D.ptX D' hQ hU hf d7 hx]
  have ht := M13.dkP (M13.a9V D' (f x))
    ((g.orthonormalBasis x).map e') (h.orthonormalBasis (f x))
  change (∑ i, ∑ j, (D'.e4 (f x) (e' (g.orthonormalBasis x i))
    (e' (g.orthonormalBasis x j))) ^ 2) = D'.z6 (f x) at ht
  simp only [asQ, mul_pow, ← Finset.mul_sum] at ht
  change Q ^ 2 * D.z6 x = D'.z6 (f x) at ht
  apply (eq_div_iff (pow_ne_zero 2 hQ.ne')).mpr
  exact (mul_comm _ _).trans ht
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.nD
open M04
variable {M : Type*} [Qc M]
  [Qg (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem wRi (D : aO g) (x : M) (k : ℝ)
    (hsec : ∀ u v : Qe (𝓡 3) x,
      k * aj1 g x u v ≤ D.jW x u v u v) :
    6 * k ≤ D.aF x := by
  classical
  let : Bundle.RiemannianBundle (Qe (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let d := Module.finrank ℝ (Qe (𝓡 3) x)
  have hdim : d = 3 := by
    change Module.finrank ℝ (Qa ℝ (Fin 3)) = 3
    exact finrank_euclideanSpace_fin
  have hinner (i j : Fin d) : g.inner x (b i) (b j) = if i = j then 1 else 0 :=
    b.inner_eq_ite i j
  have acN (i j : Fin d) : aj1 g x (b i) (b j) = if i = j then 0 else 1 := by
    simp only [aj1, hinner, ite_true, one_mul]
    split_ifs <;> norm_num
  have hsum : (∑ i : Fin d, ∑ j : Fin d, k * aj1 g x (b i) (b j)) = 6 * k := by
    calc
      _ = ∑ i : Fin d, ∑ j : Fin d, (k - if i = j then k else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [acN]
        split_ifs <;> ring
      _ = _ := by
        simp [Finset.sum_sub_distrib, hdim]
        ring
  rw [← hsum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsec (b i) (b j)
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.nD
open M04
variable {n : ℕ} {M : Type*} [Qc M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem lMO
    (D : aO g) (x : M)
    {E : Type*} [Qb E] [Qu ℝ E]
    (f : E →ₗ[ℝ] Qe (𝓡 n) x) (hf : Function.Surjective f) (m : ℝ)
    (hmin : ∀ p q : E, ‖p‖ = 1 → ‖q‖ = 1 → inner ℝ p q = 0 →
      m * aj1 g x (f p) (f q) ≤
        D.jW x (f p) (f q) (f p) (f q))
    (u v : Qe (𝓡 n) x) :
    m * aj1 g x u v ≤ D.jW x u v u v := by
  obtain ⟨R, hR⟩ := (isSmoothCovariantTensor_riemannEvaluation D).1 x
  obtain ⟨G, hG⟩ := (eso g).1 x
  let A : MultilinearMap ℝ (fun _ : Fin 4 => E) ℝ :=
    (R - m • G).compLinearMap (fun _ => f)
  have hA (a b c d : E) : A ![a, b, c, d] =
      D.jW x (f a) (f b) (f c) (f d) -
        m * (g.inner x (f a) (f c) * g.inner x (f b) (f d) -
          g.inner x (f a) (f d) * g.inner x (f b) (f c)) := by
    simp only [A, MultilinearMap.compLinearMap_apply, sub_apply, smul_apply,
      smul_eq_mul, ← hR, ← hG, aO.wX, b5P,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have fO (a b c d : E) : A ![a, b, c, d] = -A ![b, a, c, d] := by
    rw [hA, hA, awa D]
    ring
  have hlast (a b c d : E) : A ![a, b, c, d] = -A ![a, b, d, c] := by
    rw [hA, hA, ayW D]
    ring
  have hdiag (a b : E) : A ![a, b, a, b] =
      D.jW x (f a) (f b) (f a) (f b) - m * aj1 g x (f a) (f b) := by
    rw [hA, g.symm x (f b) (f a)]
    simp only [aj1, pow_two]
  obtain ⟨a, rfl⟩ := hf u
  obtain ⟨b, rfl⟩ := hf v
  have h := A.wRK fO hlast
    (fun p q hp hq hpq => by rw [hdiag]; exact sub_nonneg.mpr (hmin p q hp hq hpq)) a b
  rw [hdiag] at h
  exact sub_nonneg.mp h
theorem gFj
    {p : Qa ℝ (Fin n) × Qa ℝ (Fin n)}
    (hp : p ∈ a7S n) : LinearIndependent ℝ ![p.1, p.2] := by
  have horth : Orthonormal ℝ (![p.1, p.2] : Fin 2 → Qa ℝ (Fin n)) := by
    constructor
    · intro i
      fin_cases i
      · exact hp.1
      · exact hp.2.1
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hp.2.2
      · change inner ℝ p.2 p.1 = 0
        rw [real_inner_comm]
        exact hp.2.2
      · exact (hij rfl).elim
  exact horth.linearIndependent
end PoincareMT.nD
end
section
open Set
open scoped ContDiff
namespace PoincareMT.nD
theorem w10 (g₀ : k5)
    {r : ℝ} (hr : 0 < r) : deriv (bMB g₀) r ≤ 0 := by
  have h := g₀.bk5 (EuclideanSpace.single (0 : Fin 3) r)
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  rw [w11 g₀ hr] at h
  have hp : 0 < bDl g₀ r * bjt g₀ r / r ^ 2 :=
    div_pos (mul_pos (dUi g₀ r) (ito g₀ hr))
      (sq_pos_of_pos hr)
  nlinarith
theorem pxn (g₀ : k5) :
    AntitoneOn (bMB g₀) (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (pxo g₀).continuous.continuousOn
    ((pxo g₀).differentiable (by simp)).differentiableOn
  intro r hr
  exact w10 g₀ (by simpa using hr)
theorem w12 (g₀ : k5) :
    StrictMono (cJM g₀) := by
  apply strictMono_of_deriv_pos
  intro r
  rw [(lQ0 g₀ r).deriv]
  exact dUi g₀ r
theorem w1V (g₀ : k5)
    {r₀ : ℝ} (hr₀ : 0 < r₀) : 0 ≤ bMB g₀ r₀ := by
  by_contra h
  have hq : bMB g₀ r₀ < 0 := lt_of_not_ge h
  have hf₀ := ito g₀ hr₀
  obtain ⟨r, _, abo⟩ := w13 g₀
    (cJM g₀ r₀ + (bjt g₀ r₀ + 1) /
      (-bMB g₀ r₀))
  have uj : cJM g₀ r₀ < cJM g₀ r := by
    have hp : 0 < (bjt g₀ r₀ + 1) / (-bMB g₀ r₀) :=
      div_pos (by linarith) (neg_pos.mpr hq)
    linarith
  have hrr : r₀ < r := (w12 g₀).lt_iff_lt.mp uj
  have hd (t : ℝ) : Qr
      (fun s => bjt g₀ s - bMB g₀ r₀ * cJM g₀ s)
      (deriv (bjt g₀) t - bMB g₀ r₀ * bDl g₀ t) t :=
    ((((gGg g₀).differentiable (by simp)) t).hasDerivAt).sub
      ((lQ0 g₀ t).const_mul (bMB g₀ r₀))
  have hm : AntitoneOn
      (fun s => bjt g₀ s - bMB g₀ r₀ * cJM g₀ s)
      (Ici r₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici r₀)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    have hrt : r₀ < t := by simpa using ht
    have hle := pxn g₀ hr₀ (hr₀.trans hrt) hrt.le
    have ha := dUi g₀ t
    change deriv (bjt g₀) t / bDl g₀ t ≤
      bMB g₀ r₀ at hle
    rw [(hd t).deriv]
    exact sub_nonpos.mpr ((div_le_iff₀ ha).mp hle)
  have w14 := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hrr.le) hrr.le
  have ad7 : bjt g₀ r₀ + 1 <
      (cJM g₀ r - cJM g₀ r₀) *
        (-bMB g₀ r₀) := by
    apply (div_lt_iff₀ (neg_pos.mpr hq)).mp
    linarith
  have hf := ito g₀ (hr₀.trans hrr)
  dsimp only at w14
  nlinarith
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
open nD
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {M : Type u} [Qc M] [Qg E₃ M]
  [Qh (𝓡 3) ∞ M] [T2Space M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem lMY (q : aZ) (s : ℝ)
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    ∃ (gE : RiemannianMetric 3 E₃) (DE : aO gE) (V : Set E₃),
      IsOpen V ∧ (0 : E₃) ∈ V ∧
      (∀ x ∈ V, x 2 + s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) ∧
      (∀ x ∈ V, gE.jd x =
        N.scale⁻¹ ^ 2 • g.c7 (N.bhF q s) x) ∧
      DE.aF 0 = N.scale ^ 2 *
        N.connection.aF (N.cO (q, s)) := by
  let U : Set E₃ := {x | x 2 + s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹}
  have hU : IsOpen U := isOpen_Ioo.preimage
    ((EuclideanSpace.proj 2 : E₃ →L[ℝ] ℝ).continuous.add continuous_const)
  have h0 : (0 : E₃) ∈ U := by simpa only [U, mem_ofPred_eq, PiLp.zero_apply, zero_add]
    using hs
  let f := N.bhF q s
  let B := fun x : E₃ => N.scale⁻¹ ^ 2 • g.c7 f x
  have hf : Qi (𝓡 3) (𝓡 3) ∞ f U := fun x hx =>
    (N.cnp q s hx).contMDiffWithinAt
  have hB : ContDiffOn ℝ ∞ B U := by
    let gN : RiemannianMetric 3 M := M13.ado g (N.scale⁻¹ ^ 2)
      (sq_pos_of_pos (inv_pos.mpr N.iO))
    have heq : B = gN.c7 f := by
      funext x
      ext v w
      rfl
    rw [heq]
    intro x hx
    exact (gN.aii
      (N.cnp q s hx)).contDiffWithinAt
  have hsymm : ∀ x ∈ U, ∀ v w : E₃, B x v w = B x w v := by
    intro x _ v w
    change N.scale⁻¹ ^ 2 * g.inner _ _ _ = N.scale⁻¹ ^ 2 * g.inner _ _ _
    rw [g.symm]
  have hpos : ∀ x ∈ U, ∀ v : E₃, v ≠ 0 → 0 < B x v v := by
    intro x hx v hv
    have hc := (N.gFm (z := cJB q s x) hx
      (mfderiv (𝓡 3) Ic (cJB q s) x v)).1
    rw [prZ] at hc
    have hp := lMZ (by norm_num : (0 : ℝ) < 2) x v hv
    apply lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hp)
    change (1 / 2 : ℝ) * btP 2 x v v ≤
      N.scale⁻¹ ^ 2 * g.inner _ (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x v)
    rw [N.gFk q s hx]
    exact hc
  obtain ⟨gE, DE, V, hV, h0V, hVU, hcoeff⟩ :=
    RiemannianMetric.aIZ hU h0 B hB hsymm hpos
  refine ⟨gE, DE, V, hV, h0V, hVU, hcoeff, ?_⟩
  have d7 : ∀ x ∈ V, ∀ v w : Qe (𝓡 3) x,
      gE.inner x v w = N.scale⁻¹ ^ 2 *
        g.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
          (mfderiv (𝓡 3) (𝓡 3) f x w) := by
    intro x hx v w
    exact congrArg (fun A : E₃ →L[ℝ] E₃ →L[ℝ] ℝ => A v w) (hcoeff x hx)
  have hscalar := DE.dEn N.connection
    (sq_pos_of_pos (inv_pos.mpr N.iO)) hV (hf.mono hVU) d7 h0V
  have hf0 : f 0 = N.cO (q, s) :=
    congrArg N.cO (dT5 q s)
  rw [hf0] at hscalar
  simpa only [div_eq_mul_inv, inv_pow, inv_inv, mul_comm] using hscalar
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ} (e : ahQ g)
theorem dcW {s : ℝ} (hs : -3 < s) :
    Qi (𝓡 3) (𝓡 3) ∞ (amH e s) (aoG e) := by
  rintro _ ⟨z, hz, rfl⟩
  have hh : 3 < z.2 := hz.2.1
  exact (flZ e s (by linarith)
    (by linarith)).contMDiffWithinAt
theorem jP8 {s : ℝ} (hs : -3 < s)
    {x : cZ} (hx : x ∈ aoG e)
    (u v : Qe (𝓡 3) x) :
    g.inner x u v = g.inner (amH e s x)
      (mfderiv (𝓡 3) (𝓡 3) (amH e s) x u)
      (mfderiv (𝓡 3) (𝓡 3) (amH e s) x v) := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hh : 3 < z.2 := hz.2.1
  exact jP1 e s (by linarith) (by linarith) u v
theorem fU6 {s : ℝ} (hs : -3 < s)
    {x : cZ} (hx : x ∈ aoG e) :
    (mfderiv (𝓡 3) (𝓡 3) (amH e s) x).IsInvertible := by
  have hbij := g.aXJ g x
    (fun u v => (jP8 e hs hx u v).symm)
  let L : cZ →L[ℝ] cZ :=
    mfderiv (𝓡 3) (𝓡 3) (amH e s) x
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hbij.1)
    (LinearMap.range_eq_top.mpr hbij.2), rfl⟩
noncomputable def bhG {J : Set ℝ} (F : bY 3 cZ J)
    (s : ℝ) (hs : -3 < s) :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    bY 3 (aoG e) J :=
  F.cQ6 (aoG e) (aj6 e)
    (fun x => amH e s x) (isP e hs)
theorem ewv {J : Set ℝ} (F : bY 3 cZ J)
    (s : ℝ) (hs : -3 < s) :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    ∀ (t : ℝ) (x : aoG e),
      ((bhG e F s hs).metric t).inner x =
        (F.metric t).c7 (amH e s) x :=
  wUR (aoG e) (aj6 e)
    (amH e s) (dcW e hs)
    (isP e hs) F
theorem pwG {J : Set ℝ} (F : bY 3 cZ J)
    (s : ℝ) (hs : -3 < s) :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    ∀ (t : ℝ) (p : aoG e) (x : cZ), x ∈ aoG e →
      ((bhG e F s hs).metric t).c7
        (extChartAt (𝓡 3) p).symm x =
          (F.metric t).c7 (amH e s) x := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  intro t p x hx
  exact wUQ (aoG e)
    (aj6 e) (amH e s)
    (dcW e hs)
    (isP e hs) (F.metric t) p ⟨x, hx⟩
theorem pvk {J : Set ℝ} (F : bY 3 cZ J)
    (s : ℝ) (hs : -3 < s) :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    ∀ (t : ℝ) (p : aoG e) (j : ℕ) (x : cZ),
      x ∈ aoG e →
      iteratedFDeriv ℝ j (((bhG e F s hs).metric t).c7
        (extChartAt (𝓡 3) p).symm) x =
          iteratedFDeriv ℝ j ((F.metric t).c7 (amH e s)) x := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  intro t p j x hx
  have heq : ((bhG e F s hs).metric t).c7
      (extChartAt (𝓡 3) p).symm =ᶠ[𝓝 x]
        (F.metric t).c7 (amH e s) := by
    filter_upwards [(aj6 e).mem_nhds hx] with y hy
    exact pwG e F s hs t p y hy
  exact (heq.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology Bundle
universe u
namespace PoincareMT.rH
theorem wKm
    (P : aqZ.{u}) (n m : ℕ)
    {K H r : ℝ} (hK : 0 < K) (hH : 0 < H) (hr : 0 < r) :
    ∃ B : ℝ, 0 < B ∧ ∀ (M : Type u) [Qc M]
      [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
      [T2Space M] [SecondCountableTopology M],
      ∀ {T : ℝ}, 0 < T → T ≤ H → ∀ (F : bY n M (Icc 0 T)),
      (∀ t ∈ Icc 0 T, ∀ x : M, (F.connection t).iQ x ≤ K) →
      (∀ j ≤ m, ∀ x : M, (F.connection 0).aah j x ≤ K) →
      ∀ p : M, Qk (closure ((F.metric 0).ball p r)) →
      ∀ j ≤ m, ∀ t ∈ Icc 0 T, (F.connection t).aah j p ≤ B := by
  choose C hC hbound using fun j : Fin (m + 1) =>
    P.curvature.gwj n j.1 m K (K * H) r hK (mul_pos hK hH) hr
  let B := ∑ j : Fin (m + 1), C j
  have hB : 0 < B := Finset.sum_pos (fun j _ => hC j) Finset.univ_nonempty
  refine ⟨B, hB, ?_⟩
  intro M _ _ _ _ _ T hT hTH F kq z5 p hcompact j hj t ht
  have htime : T ≤ (K * H) / K := by simpa only [mul_div_cancel_left₀ _ hK.ne'] using hTH
  have hp : p ∈ (F.metric 0).ball p (r / 2) := by
    change (F.metric 0).edist p p < ENNReal.ofReal (r / 2)
    have hself : (F.metric 0).edist p p = 0 := by
      let : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
        ⟨(F.metric 0).toRiemannianMetric⟩
      exact Manifold.riemannianEDist_self
    rw [hself]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hh := hbound ⟨j, by omega⟩ M T hT htime F p hcompact kq z5
    t ht (Or.inr hj) p hp
  have hsum : C ⟨j, by omega⟩ ≤ B :=
    Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ _)
  apply le_trans _ hsum
  simpa only [Nat.sub_eq_zero_of_le hj, Nat.cast_zero, zero_div,
    Real.rpow_zero, div_one] using hh
theorem pqH
    (P : aqZ.{u}) {n : ℕ} {M : Type u} [Qc M]
    [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    {T H K a b : ℝ} (hTH : T ≤ H) (hK : 0 ≤ K) (ha : 0 < a)
    (F : bY n M (Icc 0 T))
    (kq : ∀ t ∈ Icc 0 T, ∀ x : M, (F.connection t).iQ x ≤ K)
    (e : Qa ℝ (Fin n) → M) {x : Qa ℝ (Fin n)}
    (jG : ∀ v, a * ‖v‖ ^ 2 ≤ (F.metric 0).c7 e x v v)
    (j4 : ∀ v, (F.metric 0).c7 e x v v ≤ b * ‖v‖ ^ 2)
    {t : ℝ} (ht : t ∈ Icc 0 T) (v : Qa ℝ (Fin n)) :
    (a * Real.exp (-2 * (n : ℝ) * K * H)) * ‖v‖ ^ 2 ≤
        (F.metric t).c7 e x v v ∧
      (F.metric t).c7 e x v v ≤
        (b * Real.exp (2 * (n : ℝ) * K * H)) * ‖v‖ ^ 2 := by
  have htime : 0 ≤ T := ht.1.trans ht.2
  have hc := P.curvature.aj0 n M (Icc 0 T) F 0 t K
    ⟨le_rfl, htime⟩ ht ht.1 hK
    (fun s hs => kq s ⟨hs.1, hs.2.trans ht.2⟩)
    (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
  change Real.exp (-2 * (n : ℝ) * K * (t - 0)) *
      (F.metric 0).c7 e x v v ≤
        (F.metric t).c7 e x v v ∧
    (F.metric t).c7 e x v v ≤
      Real.exp (2 * (n : ℝ) * K * (t - 0)) *
        (F.metric 0).c7 e x v v at hc
  have hnonneg : 0 ≤ (F.metric 0).c7 e x v v :=
    (mul_nonneg ha.le (sq_nonneg _)).trans (jG v)
  have hexp : Real.exp (2 * (n : ℝ) * K * t) ≤ Real.exp (2 * (n : ℝ) * K * H) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hTH) (by positivity))
  have eHj : Real.exp (-2 * (n : ℝ) * K * H) ≤ Real.exp (-2 * (n : ℝ) * K * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (ht.2.trans hTH)
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg n)) hK))
  simp only [sub_zero] at hc
  constructor
  · calc
      _ = Real.exp (-2 * (n : ℝ) * K * H) * (a * ‖v‖ ^ 2) := by ring
      _ ≤ Real.exp (-2 * (n : ℝ) * K * t) *
          (F.metric 0).c7 e x v v :=
        mul_le_mul eHj (jG v) (mul_nonneg ha.le (sq_nonneg _)) (Real.exp_pos _).le
      _ ≤ _ := hc.1
  · calc
      _ ≤ Real.exp (2 * (n : ℝ) * K * t) *
          (F.metric 0).c7 e x v v := hc.2
      _ ≤ Real.exp (2 * (n : ℝ) * K * H) * (b * ‖v‖ ^ 2) :=
        mul_le_mul hexp (j4 v) hnonneg (Real.exp_pos _).le
      _ = _ := by ring
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qg (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
theorem aBD.fke {g : RiemannianMetric 3 M}
    {D : aO g} {C : ℝ} (N : aBD g D C)
    (hscalar : Qq D.aF N.carrier)
    {x : M} (hx : x ∈ N.carrier) :
    D.aF x ≤ aem g D N.carrier := by
  have hb : BddAbove (range (fun y : N.carrier => D.aF y.1)) := by
    apply (N.compact.bddAbove_image hscalar).mono
    rintro _ ⟨y, rfl⟩
    exact mem_image_of_mem _ y.2
  exact le_csSup hb (mem_range.mpr ⟨⟨x, hx⟩, rfl⟩)
theorem aBD.wKn {g : RiemannianMetric 3 M}
    {D : aO g} {C : ℝ} (N : aBD g D C)
    {W : Set M} (hW : IsPreconnected W) {x : M}
    (hx : x ∈ W) (hNx : x ∈ N.carrier) : W ⊆ N.carrier := by
  rw [N.arX] at hNx ⊢
  rw [connectedComponent_eq hNx]
  exact hW.subset_connectedComponent hx
theorem wKa {g : RiemannianMetric 3 M}
    {D : aO g} {C : ℝ} {W : Set M} (hW : IsPreconnected W)
    (hscalar : Qp D.aF) {p : M} (hp : p ∈ W)
    (v w : Qe (𝓡 3) p)
    (horth : aO.afl g p v w)
    (adH : D.oH p v w ≤ C⁻¹ * D.aF p)
    {x : M} (hx : x ∈ W) :
    ¬ ∃ N : aBD g D C, x ∈ N.carrier := by
  rintro ⟨N, hNx⟩
  have hNp := N.wKn hW hx hNx hp
  have hsup := N.fke hscalar.continuousOn hNp
  have jG := N.a6h p hNp v w horth
  have jg := mul_le_mul_of_nonneg_left hsup (inv_nonneg.mpr N.an2.le)
  exact (not_lt_of_ge (adH.trans jg)) jG
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qg (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
theorem dpS.goM
    (P : aqZ.{u}) {g : RiemannianMetric 3 M}
    {D : aO g} {t : ℝ} {U : Set M}
    (ab5 : dpS D t U) {x : M} (hx : x ∈ U) :
    D.iQ x ≤ 13 * max (D.aF x) (Real.exp 4) := by
  obtain ⟨k1, k2, k3, h12, h23, asM, hscalar, hnorm⟩ :=
    D.eHK (P.curvature.acO 3 M g D) x
  have hlog : 0 < max (-k3) 0 →
      2 * max (-k3) 0 * (Real.log (max (-k3) 0) + Real.log (1 + t) - 3) ≤
        D.aF x := by
    intro hX
    have hX' : 0 < D.agn x := by
      simpa only [aO.agn, asM] using hX
    simpa only [aO.agn, asM] using ab5.2.2 x hx hX'
  exact Poincare.jOH ab5.1 h12 h23 hscalar hnorm le_rfl hlog
theorem dpS.jOA
    (P : aqZ.{u}) {g : RiemannianMetric 3 M}
    {D : aO g} {t : ℝ} {U : Set M}
    (ab5 : dpS D t U) {x : M} (hx : x ∈ U)
    {scale B : ℝ} (jg : 0 ≤ scale) (cQ : scale ≤ 1)
    (hscalar : scale * D.aF x ≤ B) :
    scale * D.iQ x ≤ 13 * max B (Real.exp 4) := by
  calc
    scale * D.iQ x ≤
        scale * (13 * max (D.aF x) (Real.exp 4)) :=
      mul_le_mul_of_nonneg_left (ab5.goM P hx) jg
    _ = 13 * max (scale * D.aF x) (scale * Real.exp 4) := by
      rw [← mul_max_of_nonneg _ _ jg]
      ring
    _ ≤ 13 * max B (Real.exp 4) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact max_le_max hscalar (by nlinarith [Real.exp_pos (4 : ℝ)])
theorem ai7.wKk
    {F : kW.{u}} (ab5 : ai7 F)
    (P : aqZ.{u}) {t h B : ℝ}
    (ht : t ∈ F.vO) (hh : h ^ 2 ≤ 1)
    (x : (F.slice t).carrier)
    (hscalar : h ^ 2 * (F.connection t).aF x ≤ B) :
    h ^ 2 * (F.connection t).iQ x ≤ 13 * max B (Real.exp 4) :=
  (ab5 t ht).jOA P (Set.mem_univ x) (sq_nonneg h) hh hscalar
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.rH
theorem wEV
    {F : kW.{u}} {C : l5.{u}}
    {origin scale b : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : rJ F C origin scale I U)
    (r : ℝ) (hr : r ∈ I)
    (hJ : Ico (origin + r / scale) b ⊆ F.vO)
    (hNo : Disjoint F.lG (Ioo (origin + r / scale) b))
    (s : ℝ) (hs : s ∈ I) (hs' : origin + s / scale ∈ Ico (origin + r / scale) b)
    (x : C.carrier) (hx : x ∈ U) :
    F.c2v hJ hNo ⟨origin + s / scale, hs'⟩ (e.forward r hr x) =
      e.forward s hs x := by
  let z := (origin + s / scale + b) / 2
  have haz : origin + r / scale < z := by dsimp [z]; linarith [hs'.1, hs'.2]
  have hsz : origin + s / scale ≤ z := by dsimp [z]; linarith [hs'.2]
  have hzb : z < b := by dsimp [z]; linarith [hs'.2]
  have hK : Icc (origin + r / scale) z ⊆ F.vO :=
    fun _ ht => hJ ⟨ht.1, ht.2.trans_lt hzb⟩
  have hfree : Disjoint F.lG (Ioc (origin + r / scale) z) :=
    Set.disjoint_left.mpr fun _ ht hu => Set.disjoint_left.mp hNo ht ⟨hu.1, hu.2.trans_lt hzb⟩
  rw [F.lKM hJ hNo ⟨origin + s / scale, hs'⟩ haz hK hfree ⟨hs'.1, hsz⟩]
  have h := e.aNd (origin + r / scale) z haz hK hfree
    r hr s hs ⟨le_rfl, haz.le⟩ ⟨hs'.1, hsz⟩ x hx
  simpa only [az4.poc] using h
end PoincareMT.rH
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.rH
theorem pof
    (F : kW.{u}) {origin scale B : ℝ}
    (jg : 0 < scale) (hB : 0 < B)
    (htime : ∀ s ∈ Ico 0 B, origin + s / scale ∈ F.vO)
    (U : Set (F.slice origin).carrier) :
    ∃ c : ℝ, 0 < c ∧ c < B ∧
      ∃ e : rJ F (F.slice origin) origin scale (Ico 0 c) U,
        ∀ h x, x ∈ U → HEq (e.forward 0 h x) x := by
  let clock : ℝ ≃o ℝ :=
    (OrderIso.divRight₀ scale jg).trans (OrderIso.addLeft origin)
  have hzero : clock 0 = origin := by change origin + 0 / scale = origin; simp
  have horigin : origin ∈ F.vO := by simpa using htime 0 ⟨le_rfl, hB⟩
  have lKN : origin < clock B := hzero ▸ clock.strictMono hB
  obtain ⟨b, h0b, hbB, hfree⟩ := dpK F horigin lKN
  let c := clock.symm b
  have hc : 0 < c := by
    apply clock.strictMono.lt_iff_lt.mp
    simpa only [c, hzero, OrderIso.apply_symm_apply] using h0b
  have hcB : c < B := by
    apply clock.strictMono.lt_iff_lt.mp
    simpa only [c, OrderIso.apply_symm_apply] using hbB
  have fUA : b ∈ F.vO := by
    have h := htime c ⟨hc.le, hcB⟩
    change clock c ∈ F.vO at h
    simpa only [c, OrderIso.apply_symm_apply] using h
  have hJ : Ico origin b ⊆ F.vO :=
    Ico_subset_Icc_self.trans (F.aJc.out horigin fUA)
  have hNo := hfree.mono_right Ioo_subset_Ioc_self
  have pog (s : ℝ) (hs : s ∈ Ico 0 c) :
      origin + s / scale ∈ Ico origin b := by
    change clock s ∈ Ico origin b
    refine ⟨hzero ▸ clock.monotone hs.1, ?_⟩
    simpa only [c, OrderIso.apply_symm_apply] using clock.strictMono hs.2
  let e := F.pod hJ hNo jg ordConnected_Ico pog U
  refine ⟨c, hc, hcB, e, ?_⟩
  intro h x _
  exact F.wES hJ hNo jg ordConnected_Ico pog U h x
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.ahq
theorem yJR
    {g₀ : k5} {K : agd} {P : aEX}
    {slice : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
    (E : amG g₀ K P slice metric T) :
    m7 E.ani univ ≤
      liminf (fun t => m7 (E.aiO.metric t) univ) (𝓝[<] T) := by
  classical
  rcases isEmpty_or_nonempty E.terminal.carrier with bSz | hNonempty
  · let := bSz
    rw [univ_eq_empty_iff.mpr bSz, measure_empty]
    exact bot_le
  let := hNonempty
  let p := p7g E.aaA E.aBF_open isOpen_univ
  let e0 (y : E.terminal.carrier) :=
    (chartAt (Qa ℝ (Fin 3)) (p.symm y)).symm
  let e1 (y : E.terminal.carrier) := (e0 y).trans p
  have hp (y : E.terminal.carrier) : p.symm y ∈ E.aBF :=
    p.map_target (mem_univ y)
  have h0 (y : E.terminal.carrier) :
      Qi (𝓡 3) (𝓡 3) 1 (e0 y) (e0 y).source := contMDiffOn_chart_symm
  have h0i (y : E.terminal.carrier) :
      Qi (𝓡 3) (𝓡 3) 1 (e0 y).symm (e0 y).target := contMDiffOn_chart
  have h1 (y : E.terminal.carrier) :
      Qi (𝓡 3) (𝓡 3) 1 (e1 y) (e1 y).source :=
    (E.aaA.agA.of_le (by simp)).comp' (h0 y)
  have h1i (y : E.terminal.carrier) :
      Qi (𝓡 3) (𝓡 3) 1 (e1 y).symm (e1 y).target :=
    (h0i y).comp' (E.aaA.yF.of_le (by simp))
  have hy (y : E.terminal.carrier) : y ∈ (e1 y).target :=
    ⟨mem_univ y, mem_chart_source _ _⟩
  obtain ⟨s, hs⟩ := (HereditarilyLindelofSpace.isLindelof
      (univ : Set E.terminal.carrier)).indexed_countable_subcover
    (fun y => (e1 y).target) (fun y => (e1 y).open_target)
    (fun y _ => mem_iUnion.mpr ⟨y, hy y⟩)
  let W : ℕ → Set E.terminal.carrier := fun k => (e1 (s k)).target
  let D := disjointed W
  let C : ℕ → Set (Qa ℝ (Fin 3)) :=
    fun k => e1 (s k) ⁻¹' D k ∩ (e1 (s k)).source
  have hDm (k : ℕ) : MeasurableSet (D k) :=
    MeasurableSet.disjointed (fun j => (e1 (s j)).open_target.measurableSet) k
  have hC (k : ℕ) : MeasurableSet (C k) :=
    (e1 (s k)).p62 (hDm k)
  have hC1 (k : ℕ) : C k ⊆ (e1 (s k)).source := inter_subset_right
  have hC0 (k : ℕ) : C k ⊆ (e0 (s k)).source :=
    fun _ hx => hx.2.1
  have himage (k : ℕ) : e1 (s k) '' C k = D k := by
    dsimp only [C]
    rw [image_preimage_inter, OpenPartialHomeomorph.image_source_eq_target,
      inter_eq_left.mpr (disjointed_subset W k)]
  have eWS : Pairwise (fun i j =>
      Disjoint (e1 (s i) '' C i) (e1 (s j) '' C j)) := by
    simpa only [himage] using disjoint_disjointed W
  have iCW : Pairwise (fun i j =>
      Disjoint (e0 (s i) '' C i) (e0 (s j) '' C j)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have hi : p (e0 (s i) x) ∈ D i := hx.1
    have hj : p (e0 (s i) x) ∈ D j := by
      rw [← heq]
      exact hy.1
    exact disjoint_left.mp (disjoint_disjointed W hij) hi hj
  have hcover : ⋃ k, e1 (s k) '' C k = univ := by
    simp_rw [himage]
    rw [iUnion_disjointed]
    exact eq_univ_of_univ_subset hs
  apply yKo E.aiO.metric E.ani
    (fun k => e0 (s k)) (fun k => e1 (s k))
    (fun k => h0 (s k)) (fun k => h0i (s k))
    (fun k => h1 (s k)) (fun k => h1i (s k)) C hC hC0 hC1 iCW eWS hcover
  intro k x hx
  have hext : extChartAt (𝓡 3) (p.symm (s k)) =
      (chartAt (Qa ℝ (Fin 3)) (p.symm (s k))).toPartialEquiv := by
    ext z <;> simp
  have d9t : x ∈ (extChartAt (𝓡 3) (p.symm (s k))).target := by
    rw [hext]
    exact hC0 k hx
  have hxU : (extChartAt (𝓡 3) (p.symm (s k))).symm x ∈ E.aBF := by
    rw [hext]
    exact hx.2.2
  have hlim := yKg E.cm7
    (hp (s k)) d9t hxU
  rw [hext] at hlim
  exact hlim
end PoincareMT.ahq
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u v
namespace PoincareMT.ahq
theorem meC {n : ℕ}
    {M : Type u} {N : Type v} [Qc M]
    [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    [T3Space M] [Qj M] [Qo M] [SecondCountableTopology M]
    [Qc N] [Qg (Qa ℝ (Fin n)) N]
    [Qh (𝓡 n) ∞ N] [T3Space N] [Qj N] [Qo N]
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Diffeomorph (𝓡 n) (𝓡 n) M N ∞) (hf : ame g h f 1) :
    m7 h univ = m7 g univ := by
  have he := l67 g h
    (f := (f : M → N)) f.contMDiff f.injective
    (fun x a b => by simpa only [one_mul] using hf x a b) MeasurableSet.univ
  simpa only [image_univ_of_surjective (f := (f : M → N)) f.surjective] using he
theorem yJP
    {slice : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier}
    (connection : ∀ t, aO (metric t)) {a b : ℝ}
    (B : az4 slice metric a b)
    (aLl : ∀ t ∈ Icc a b, aUJ (connection t) t)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    m7 (metric t) univ ≤
      ENNReal.ofReal (Real.exp (6 * (t - s))) * m7 (metric s) univ := by
  have hiso (r : Icc a b) :
      ame (B.flow.metric r.1) (metric r.1) (B.identify r) 1 := by
    intro x a b
    simpa only [one_mul] using B.amg r x a b
  have hvol (r : Icc a b) := meC
    (B.flow.metric r.1) (metric r.1) (B.identify r) (hiso r)
  rw [hvol ⟨t, ht⟩, hvol ⟨s, hs⟩]
  apply p63 B.flow hst
    (fun r hr => ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩) _ MeasurableSet.univ
  intro r hr x
  let rt : Icc a b := ⟨r, ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩⟩
  have he := (B.flow.connection r).av9 (connection r)
    isOpen_univ (B.identify rt).contMDiff.contMDiffOn
    (fun y _ a b => (B.amg rt y a b).symm) (mem_univ x)
  rw [he]
  exact p64 (aLl r rt.2) _
theorem l8g
    (F : kW.{u}) {a b : ℝ} (hab : a ≤ b)
    (hJ : Icc a b ⊆ F.vO) (bi8 : Disjoint F.lG (Ioc a b))
    (aLl : ∀ t ∈ Icc a b, aUJ (F.connection t) t) :
    m7 (F.metric b) univ ≤
      ENNReal.ofReal (Real.exp (6 * (b - a))) * m7 (F.metric a) univ := by
  obtain hlt | rfl := hab.lt_or_eq
  · exact yJP F.connection
      (F.am3 a b hlt hJ bi8) aLl ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  · simp
theorem yJQ
    (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier]
    (aLl : ∀ t ∈ Ico (F.event T hT).kQ T, aUJ (F.connection t) t)
    {s t : ℝ} (hs : s ∈ Ico (F.event T hT).kQ T)
    (ht : t ∈ Ico (F.event T hT).kQ T) (hst : s ≤ t) :
    m7 (F.metric t) univ ≤
      ENNReal.ofReal (Real.exp (6 * (t - s))) * m7 (F.metric s) univ := by
  let E := F.event T hT
  have hiso (r : Ico E.kQ T) :
      ame (E.aiO.metric r.1) (F.metric r.1) (E.abr r) 1 := by
    intro x a b
    simpa only [one_mul] using E.bhk r x a b
  have hvol (r : Ico E.kQ T) := meC
    (E.aiO.metric r.1) (F.metric r.1) (E.abr r) (hiso r)
  rw [hvol ⟨t, ht⟩, hvol ⟨s, hs⟩]
  apply p63 E.aiO hst
    (fun r hr => ⟨hs.1.trans hr.1, hr.2.trans_lt ht.2⟩) _ MeasurableSet.univ
  intro r hr x
  let rt : Ico E.kQ T := ⟨r, ⟨hs.1.trans hr.1, hr.2.trans_lt ht.2⟩⟩
  have he := (E.aiO.connection r).av9 (F.connection r)
    isOpen_univ (E.abr rt).contMDiff.contMDiffOn
    (fun y _ a b => (E.bhk rt y a b).symm) (mem_univ x)
  rw [he]
  exact p64 (aLl r rt.2) _
end PoincareMT.ahq
end
section
universe u
namespace PoincareMT
theorem yJm : d7H.{u} := by
  refine ⟨?_⟩
  intro F C V
  have hlocal := gLi.yJn F C V
  refine ⟨⟨V, rfl, hlocal, ?_⟩⟩
  intro T
  refine ⟨1, zero_lt_one, ?_⟩
  exact (hlocal (Set.Icc (T - 1) (T + 1)) isCompact_Icc).subset
    (Set.inter_subset_inter_right _ Set.Ioo_subset_Icc_self)
end PoincareMT
end
section
set_option autoImplicit true
noncomputable section
namespace PoincareMT.abq
open Set Metric Filter
open scoped ContDiff _root_.Topology NNReal
variable {E : Type*} [Qb E] [Qf ℝ E]
structure cO1
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) (x : E) where
  radius : ℝ
  radius_pos : 0 < radius
  fE4 : ℝ
  nYs : 0 < fE4
  kOm : ball (x, (0 : E)) fE4 ⊆ U ×ˢ univ
  constant : ℝ≥0
  lipschitz : LipschitzOnWith constant (aMY B)
    (ball (x, 0) fE4)
  flow : E × ℝ → E × E
  smooth : ContDiffOn ℝ ∞ flow (ball 0 radius ×ˢ Ioo (-radius) radius)
  initial : ∀ v ∈ ball 0 radius, flow (v, 0) = (x, v)
  hasDerivAt : ∀ v ∈ ball 0 radius, ∀ t ∈ Ioo (-radius) radius,
    Qr (fun s => flow (v, s)) (aMY B (flow (v, t))) t
  stays : ∀ v ∈ ball 0 radius, ∀ t ∈ Ioo (-radius) radius,
    flow (v, t) ∈ ball (x, 0) fE4
theorem nYt [FiniteDimensional ℝ E]
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hU : IsOpen U)
    (hB : ContDiffOn ℝ ∞ B U) (hinv : ∀ x ∈ U, (B x).IsInvertible)
    (hsymm : ∀ x ∈ U, ∀ u v, B x u v = B x v u)
    {x : E} (hx : x ∈ U) : Nonempty (cO1 B U x) := by
  have aaL := eog
    (z := (x, (0 : E))) (hB.contDiffAt (hU.mem_nhds hx)) (hinv x hx)
  obtain ⟨K, Q, hQ, hK⟩ := (aaL.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  have hQU : Q ∩ (U ×ˢ univ) ∈ 𝓝 (x, (0 : E)) :=
    inter_mem hQ ((hU.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩)
  obtain ⟨R, hR, hRQ⟩ := Metric.mem_nhds_iff.mp hQU
  obtain ⟨V, δ, Φ, hV, hxV, _, hδ, hΦ, oC, hspec⟩ :=
    he9 hU hB hinv hsymm hx (0 : E)
  let W := (V ×ˢ Ioo (-δ) δ) ∩ Φ ⁻¹' ball (x, 0) R
  have amu : IsOpen W := hΦ.continuousOn.isOpen_inter_preimage
    (hV.prod isOpen_Ioo) isOpen_ball
  have bzG : ((x, (0 : E)), 0) ∈ W := by
    refine ⟨⟨hxV, ⟨by linarith, hδ⟩⟩, ?_⟩
    change Φ ((x, 0), 0) ∈ ball (x, 0) R
    rw [oC (x, 0) hxV]
    exact mem_ball_self hR
  obtain ⟨a, ha, haW⟩ := Metric.isOpen_iff.mp amu _ bzG
  have hsub : ∀ v ∈ ball (0 : E) a, ∀ t ∈ Ioo (-a) a, ((x, v), t) ∈ W := by
    intro v hv t ht
    apply haW
    simp only [mem_ball, Prod.dist_eq, dist_self, dist_zero_right, max_lt_iff]
    exact ⟨⟨ha, by simpa only [mem_ball, dist_zero_right] using hv⟩, abs_lt.mpr ht⟩
  refine ⟨{
    radius := a
    radius_pos := ha
    fE4 := R
    nYs := hR
    kOm := fun z hz => (hRQ hz).2
    constant := K
    lipschitz := hK.mono (fun z hz => (hRQ hz).1)
    flow := fun p => Φ ((x, p.1), p.2)
    smooth := ?_
    initial := ?_
    hasDerivAt := ?_
    stays := ?_ }⟩
  · exact hΦ.comp ((contDiffOn_const.prodMk contDiffOn_fst).prodMk contDiffOn_snd)
      (fun p hp => (hsub p.1 hp.1 p.2 hp.2).1)
  · intro v hv
    exact oC (x, v) (hsub v hv 0 ⟨by linarith, ha⟩).1.1
  · intro v hv t ht
    exact (hspec (x, v) (hsub v hv t ht).1.1 t (hsub v hv t ht).1.2).2.1
  · intro v hv t ht
    exact (hsub v hv t ht).2
namespace cO1
variable {B : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {x : E}
variable (D : cO1 B U x)
theorem smul_mem {c : ℝ} (hc : |c| ≤ 1) {v : E}
    (hv : v ∈ ball 0 D.radius) : c • v ∈ ball 0 D.radius := by
  rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_lt (by
    simpa only [one_mul, mem_ball, dist_zero_right] using hv)
theorem mul_mem {c t : ℝ} (hc : |c| ≤ 1)
    (ht : t ∈ Ioo (-D.radius) D.radius) : c * t ∈ Ioo (-D.radius) D.radius := by
  apply abs_lt.mp
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans_lt (by
    simpa only [one_mul] using abs_lt.mpr ht)
theorem scaling {c : ℝ} (hc : |c| ≤ 1) {v : E} (hv : v ∈ ball 0 D.radius)
    {t : ℝ} (ht : t ∈ Ioo (-D.radius) D.radius) :
    D.flow (c • v, t) = b9k c (D.flow (v, c * t)) := by
  have hcv := D.smul_mem hc hv
  apply ODE_solution_unique_of_mem_Ioo
    (v := fun _ => aMY B)
    (s := fun _ => ball (x, 0) D.fE4) (K := D.constant)
    (fun _ _ => D.lipschitz)
    (show (0 : ℝ) ∈ Ioo (-D.radius) D.radius by
      constructor <;> linarith [D.radius_pos])
    (fun s hs => ⟨D.hasDerivAt (c • v) hcv s hs, D.stays (c • v) hcv s hs⟩)
    (fun s hs => ⟨goa (D.hasDerivAt v hv (c * s) (D.mul_mem hc hs)),
      sXZ hc (D.stays v hv (c * s) (D.mul_mem hc hs))⟩)
    ?_ ht
  rw [mul_zero, D.initial (c • v) hcv, D.initial v hv]
  rfl
theorem zero {t : ℝ} (ht : t ∈ Ioo (-D.radius) D.radius) :
    D.flow (0, t) = (x, 0) := by
  have h := D.scaling (c := 0) (by norm_num) (mem_ball_self D.radius_pos) ht
  simp only [zero_smul, zero_mul, D.initial 0 (mem_ball_self D.radius_pos)] at h
  simpa [b9k] using h
end cO1
end PoincareMT.abq
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private lemma s3J :
    vX (fun x (v : Fin 2 → Qe (𝓡 n) x) =>
      g.inner x (v 0) (v 1)) := by
  constructor
  · intro x
    let A : MultilinearMap ℝ (fun _ : Fin 2 => Qe (𝓡 n) x) ℝ :=
      { toFun := fun v => g.inner x (v 0) (v 1)
        map_update_add' := by
          intro _ v i a b
          fin_cases i <;> simp [map_add]
        map_update_smul' := by
          intro _ v i c a
          fin_cases i <;> simp }
    exact ⟨A, fun _ => rfl⟩
  · intro U hU X hX
    have hi := (g.contMDiff.contMDiffOn.clm_bundle_apply (hX 0)).clm_bundle_apply (hX 1)
    intro x hx
    exact (Bundle.contMDiffAt_totalSpace.mp
      ((hi x hx).contMDiffAt (hU.mem_nhds hx))).2.contMDiffWithinAt
private lemma n1i
    {β : r6 n M 1} (hβ : vX β) :
    vX (k := 3)
      (fun x v => g.inner x (v 0) (v 1) * β x ![v 2]) := by
  have hp := bHX (s3J (g := g)) hβ
  convert hp using 1
  funext x v
  unfold tensorProduct
  congr 1
  congr 1
  ext i
  fin_cases i
  rfl
theorem n1j (D : aO g)
    {T : r6 n M 2} (hT : vX T) :
    vX (D.eou T) := by
  have hDT := D.a3P hT
  have hβ : vX (D.b9p T) := hDT.ak7
  have hC : vX (D.d4f T) := by
    unfold d4f
    exact hDT.sub (hDT.perm _)
  exact (n1i hβ).add hC
theorem n1f (D : aO g)
    {T : r6 n M 2} (hT : vX T) :
    vX (D.c8g T) := by
  have hL : vX (D.agS T) :=
    (D.a3P
      (D.a3P hT)).ak7
  have hF : vX (D.b9p (D.eou T)) :=
    (D.a3P (D.n1j hT)).ak7
  have heq : D.c8g T =
      (fun x v => D.agS T x v -
        D.b9p (D.eou T) x v) := by
    funext x v
    have hv : v = ![v 0, v 1] := by
      ext i
      fin_cases i <;> rfl
    rw [hv]
    have h := D.n1k hT x (v 0) (v 1)
    linarith
  rw [heq]
  exact hL.sub hF
theorem s3K
    (D : aO g) {f : M → ℝ}
    (hf : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    D.b9o f =
      (fun x v =>
        D.eou (fun y z => D.k8 f y (z 0) (z 1)) x v -
          g.inner x (v 0) (v 1) * mvfderiv (𝓡 n) (D.laplacian f) x (v 2)) := by
  funext x v
  have hdiv := D.kPl hf x (v 2)
  change D.b9p (fun y z => D.k8 f y (z 0) (z 1)) x ![v 2] =
    mvfderiv (𝓡 n) (D.laplacian f) x (v 2) + D.e4 x (D.gradient f x) (v 2) at hdiv
  have hc : D.d4f (fun y z => D.k8 f y (z 0) (z 1)) x v =
      -mvfderiv (𝓡 n) f x (D.curvature x (v 0) (v 1) (v 2)) := by
    have hv : v = ![v 0, v 1, v 2] := by
      ext i
      fin_cases i <;> rfl
    rw [hv]
    exact D.gmd hf x (v 0) (v 1) (v 2)
  unfold b9o eou
  rw [hdiv, hc]
  ring
theorem n1g (D : aO g) {f : M → ℝ}
    (hf : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    vX (D.b9o f) := by
  rw [D.s3K hf]
  have hβ := fFx (D.bBM hf)
  exact (D.n1j (D.dMK hf)).sub
    (n1i hβ)
end PoincareMT.aO
namespace PoincareMT.aO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
private lemma n1l (D : aO g)
    {A Z : r6 n (Qa ℝ (Fin n)) 2}
    (hA : vX A) (hZ : vX Z)
    (hc : Ql (fun x (v : Fin 2 → Qa ℝ (Fin n)) => Z x v)) :
    Integrable (g.aHk A Z) g.e6 := by
  apply (D.eJy hA hZ).continuous.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  by_contra hx'
  exact hx (by simp [RiemannianMetric.aHk,
    image_eq_zero_of_notMem_tsupport hx'])
theorem s3A (D : aO g)
    {f : Qa ℝ (Fin n) → ℝ}
    (hf : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {Z : r6 n (Qa ℝ (Fin n)) 2}
    (hZ : vX Z)
    (hc : Ql (fun x (v : Fin 2 → Qa ℝ (Fin n)) => Z x v))
    (ai3 : ∀ x ∈ tsupport (fun x (v : Fin 2 → Qa ℝ (Fin n)) => Z x v),
      D.laplacian f =ᶠ[𝓝 x] fun _ => 0) :
    (∫ x, g.aZr
      (D.j7 (fun y v => D.k8 f y (v 0) (v 1)))
      (D.j7 Z) x ∂g.e6) =
      (∫ x, g.aZr (D.b9o f)
        (D.j7 Z) x ∂g.e6) -
      (∫ x, g.aHk
        (D.c8g (fun y v => D.k8 f y (v 0) (v 1))) Z x
        ∂g.e6) := by
  let H : r6 n (Qa ℝ (Fin n)) 2 :=
    fun y v => D.k8 f y (v 0) (v 1)
  have hH : vX H := D.dMK hf
  have hB := D.n1g hf
  have hA := D.n1f hH
  have hpoint (x : Qa ℝ (Fin n)) :
      g.aHk (D.agS H) Z x =
        g.aHk (D.b9p (D.b9o f)) Z x +
          g.aHk (D.c8g H) Z x := by
    by_cases hx : x ∈ tsupport (fun x (v : Fin 2 → Qa ℝ (Fin n)) => Z x v)
    · simp only [RiemannianMetric.aHk, H,
        D.s3L hf x (ai3 x hx),
        add_mul, Finset.sum_add_distrib]
    · have hz := image_eq_zero_of_notMem_tsupport hx
      simp [RiemannianMetric.aHk, hz]
  have jkp := D.n1l
    ((D.a3P hB).ak7 (g := g)) hZ hc
  have hAI := D.n1l hA hZ hc
  have hI : (∫ x, g.aHk (D.agS H) Z x ∂g.e6) =
      (∫ x, g.aHk (D.b9p (D.b9o f)) Z x
        ∂g.e6) +
      (∫ x, g.aHk (D.c8g H) Z x ∂g.e6) := by
    simp_rw [hpoint]
    exact integral_add jkp hAI
  rw [D.s3M hH hZ hc,
    show (∫ x, g.aHk (D.b9p (D.b9o f)) Z x
      ∂g.e6) =
        -(∫ x, g.aZr (D.b9o f)
          (D.j7 Z) x ∂g.e6) from
      D.n1m hB hZ hc] at hI
  change (∫ x, g.aZr (D.j7 H)
    (D.j7 Z) x ∂g.e6) = _
  linarith
end PoincareMT.aO
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.aO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem s3Y (D : aO g)
    (f : Qa ℝ (Fin n) → ℝ) (x : Qa ℝ (Fin n))
    {K G : ℝ} (kq : D.iQ x ≤ K)
    (oR : g.cV x (D.gradient f x) ≤ G) :
    g.aZr (D.b9o f) (D.b9o f) x ≤
      (n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 2 * K ^ 2 * G ^ 2 := by
  have hK : 0 ≤ K := (Real.sqrt_nonneg _).trans kq
  have hG : 0 ≤ G := (Real.sqrt_nonneg _).trans oR
  have h := D.s3P f x
  have z8 : g.aZr (D.b9o f) (D.b9o f) x ≤
      (n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 2 * D.iQ x ^ 2 *
        g.cV x (D.gradient f x) ^ 2 := by
    simpa [RiemannianMetric.aZr, b9o, pow_two] using h
  calc
    _ ≤ (n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 2 * D.iQ x ^ 2 *
        g.cV x (D.gradient f x) ^ 2 := z8
    _ ≤ _ := by gcongr <;> exact Real.sqrt_nonneg _
theorem s3Z (D : aO g)
    {T : r6 n (Qa ℝ (Fin n)) 2}
    (hT : vX T) (x : Qa ℝ (Fin n)) {K : ℝ}
    (kq : D.iQ x ≤ K) :
    -(2 * (n : ℝ) ^ 2 * K) * g.aHk T T x ≤
      g.aHk (D.c8g T) T x := by
  let A := D.c8g T
  let Q := g.aHk T T x
  let κ := 2 * (n : ℝ) ^ 2 * K
  have hK : 0 ≤ K := (Real.sqrt_nonneg _).trans kq
  have hN : 0 ≤ D.iQ x := Real.sqrt_nonneg _
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hQ : 0 ≤ Q := g.hk7 T x
  have hA : g.aHk A A x ≤ κ ^ 2 * Q := by
    have h := D.s3R hT x
    have heq : g.aHk A A x =
        ∑ i, ∑ j, (-(∑ k,
          (T x ![D.curvature x (g.orthonormalBasis x k) (g.orthonormalBasis x i)
            (g.orthonormalBasis x k), g.orthonormalBasis x j] +
          T x ![g.orthonormalBasis x k, D.curvature x (g.orthonormalBasis x k)
            (g.orthonormalBasis x i) (g.orthonormalBasis x j)]))) ^ 2 := by
      simp only [A, c8g, RiemannianMetric.aHk,
        Matrix.cons_val_zero, Matrix.cons_val_one, pow_two]
    rw [heq]
    calc
      _ ≤ 4 * (n : ℝ) ^ 4 * D.iQ x ^ 2 * g.acp T x ^ 2 := h
      _ ≤ 4 * (n : ℝ) ^ 4 * K ^ 2 * g.acp T x ^ 2 := by
        gcongr
      _ = _ := by
        dsimp only [κ, Q]
        rw [g.n1p]
        ring
  have yT : Real.sqrt (g.aHk A A x) ≤ κ * Real.sqrt Q := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨mul_nonneg hκ (Real.sqrt_nonneg _), ?_⟩
    rw [mul_pow, Real.sq_sqrt hQ]
    exact hA
  have habs := (g.s30 A T x).trans
    (mul_le_mul_of_nonneg_right yT (Real.sqrt_nonneg Q))
  have hmul : (κ * Real.sqrt Q) * Real.sqrt Q = κ * Q := by
    rw [mul_assoc, Real.mul_self_sqrt hQ]
  rw [hmul] at habs
  simpa only [A, κ, Q, neg_mul] using (abs_le.mp habs).1
theorem s3C (D : aO g)
    {T : r6 n (Qa ℝ (Fin n)) 2}
    (hT : vX T) (x : Qa ℝ (Fin n)) {K ε : ℝ}
    (kq : D.iQ x ≤ K) (hε : 0 ≤ ε) :
    -(2 * (n : ℝ) ^ 2 * K) * (g.aHk T T x + ε) ≤
      g.aHk (D.c8g T) T x := by
  have hK : 0 ≤ K := (Real.sqrt_nonneg _).trans kq
  have h := D.s3Z hT x kq
  nlinarith only [h, mul_nonneg (show 0 ≤ 2 * (n : ℝ) ^ 2 * K by positivity) hε]
theorem s3D (D : aO g)
    (f : Qa ℝ (Fin n) → ℝ) (x : Qa ℝ (Fin n))
    {K G ε L : ℝ} (hL : 0 ≤ L)
    (kq : D.iQ x ≤ K)
    (oR : g.cV x (D.gradient f x) ≤ G)
    (jg : (n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 2 * K ^ 2 * G ^ 2 ≤ L * ε) :
    let T := fun y v => D.k8 f y (v 0) (v 1)
    g.aZr (D.b9o f) (D.b9o f) x ≤
      L * (g.aHk T T x + ε) := by
  refine (D.s3Y f x kq oR).trans (jg.trans ?_)
  exact mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (g.hk7 _ x)) hL
end PoincareMT.aO
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace PoincareMT.RiemannianMetric
theorem sXN
    {n : ℕ} {M : Type*} [Qc M]
    [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    (g : RiemannianMetric n M)
    {a t₁ b : ℝ} (hat : a < t₁) (htb : t₁ < b)
    {γ : ℝ → M} (hγ : g.og γ (Ioo a b))
    (p : M) {K : Set (Qa ℝ (Fin n))}
    (hK : Qk K) (hKU : K ⊆ (extChartAt (𝓡 n) p).target)
    {q w : ℝ → Qa ℝ (Fin n)}
    (gn9 : ∀ t ∈ Ioo t₁ b,
      γ t = (extChartAt (𝓡 n) p).symm (q t))
    (hqK : ∀ t ∈ Ioo t₁ b, q t ∈ K)
    (hq : ∀ t ∈ Ioo t₁ b, Qr q (w t) t)
    (hw : ∀ t ∈ Ioo t₁ b, Qr w
      (-ajp (g.c7 (extChartAt (𝓡 n) p).symm)
        (q t) (w t) (w t)) t) :
    ∃ δ > 0, ∃ η : ℝ → M,
      EqOn η γ (Ioo a b) ∧ g.og η (Ioo a (b + δ)) := by
  obtain ⟨δ, hδ, q', w', sXO, heqw, hq'b, hq'⟩ :=
    nYn g p hK hKU htb hqK hq hw
  let η : ℝ → M := fun t =>
    if t < b then γ t else (extChartAt (𝓡 n) p).symm (q' t)
  have b8W : EqOn η γ (Ioo a b) := by
    intro t ht
    simp [η, ht.2]
  refine ⟨δ, hδ, η, b8W, ?_⟩
  intro t ht
  by_cases htb' : t < b
  · obtain ⟨r, q₀, w₀, hq₀⟩ := hγ t ⟨ht.1, htb'⟩
    refine ⟨r, q₀, w₀, ?_⟩
    filter_upwards [hq₀, isOpen_Iio.mem_nhds htb'] with u hu sXP
    exact ⟨by simpa only [η, if_pos (show u < b from sXP)] using hu.1, hu.2⟩
  · refine ⟨p, q', w', ?_⟩
    have sXQ : t ∈ Ioo t₁ (b + δ) := ⟨lt_of_lt_of_le htb (le_of_not_gt htb'), ht.2⟩
    filter_upwards [isOpen_Ioo.mem_nhds sXQ] with u hu
    have kOl := hq' u hu
    have htarget := kOl.1
    have sXR := kOl.2.1
    have faV := kOl.2.2
    have heq : η u = (extChartAt (𝓡 n) p).symm (q' u) := by
      by_cases hul : u < b
      · have nYr : u ∈ Ioo t₁ b := ⟨by linarith [hu.1], hul⟩
        rw [show η u = γ u by simp [η, hul], gn9 u nYr]
        rw [sXO nYr]
      · simp [η, hul]
    exact ⟨heq, htarget, sXR, faV⟩
theorem sXS
    {n : ℕ} {M : Type*} [Qc M] [T2Space M]
    [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {a b : ℝ} (hab : a < b)
    {γ : ℝ → M} (hγ : g.og γ (Ioo a b))
    {S : Set M} (hS : Qk S) (hγS : MapsTo γ (Ioo a b) S)
    (C : ℝ≥0)
    (hC : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b,
      g.edist (γ s) (γ t) ≤ C * EDist.edist s t) :
    ∃ δ > 0, ∃ η : ℝ → M,
      EqOn η γ (Ioo a b) ∧ g.og η (Ioo a (b + δ)) := by
  obtain ⟨p, hpS, t₁, ht₁, K, hK, hKU, hterm⟩ :=
    sXT g hab hS hγS C hC
  let q : ℝ → Qa ℝ (Fin n) :=
    fun t => extChartAt (𝓡 n) p (γ t)
  let w : ℝ → Qa ℝ (Fin n) := deriv q
  have hsource : MapsTo γ (Ioo t₁ b) (extChartAt (𝓡 n) p).source :=
    fun t ht => (hterm t ht).1
  have sXU : g.og γ (Ioo t₁ b) :=
    fun t ht => hγ t ⟨lt_trans ht₁.1 ht.1, ht.2⟩
  have nT := sXU.c73 isOpen_Ioo p hsource
  have hq : ∀ t ∈ Ioo t₁ b, Qr q (w t) t := by
    intro t ht
    exact nT t ht |>.1
  have hw : ∀ t ∈ Ioo t₁ b,
      Qr w
        (-ajp (g.c7 (extChartAt (𝓡 n) p).symm)
          (q t) (w t) (w t)) t := by
    intro t ht
    exact nT t ht |>.2
  have hqK : ∀ t ∈ Ioo t₁ b, q t ∈ K := by
    intro t ht
    exact (hterm t ht).2
  have gn9 : ∀ t ∈ Ioo t₁ b,
      γ t = (extChartAt (𝓡 n) p).symm (q t) := by
    intro t ht
    exact ((extChartAt (𝓡 n) p).left_inv (hsource ht)).symm
  exact sXN g ht₁.1 ht₁.2 hγ p
    hK hKU gn9 hqK hq hw
theorem sXV
    {n : ℕ} {M : Type*} [Qc M] [T2Space M]
    [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {a b : ℝ} (hab : a < b)
    {γ : ℝ → M} (hγ : g.og γ (Ioo a b))
    {S : Set M} (hS : Qk S) (hγS : MapsTo γ (Ioo a b) S) :
    ∃ δ > 0, ∃ η : ℝ → M,
      EqOn η γ (Ioo a b) ∧ g.og η (Ioo a (b + δ)) := by
  obtain ⟨C, hC⟩ := hγ.sXW hab
  exact sXS g hab hγ hS hγS C hC
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qc M]
def c7D
    (e : Qd (Qa ℝ (Fin n)) M)
    (φ : Qa ℝ (Fin n) → ℝ) : M → ℝ :=
  e.target.indicator (φ ∘ e.symm)
theorem kKV
    (e : Qd (Qa ℝ (Fin n)) M)
    (φ : Qa ℝ (Fin n) → ℝ) {y : M} (hy : y ∈ e.target) :
    c7D e φ y = φ (e.symm y) := indicator_of_mem hy _
theorem gms
    (e : Qd (Qa ℝ (Fin n)) M)
    (φ : Qa ℝ (Fin n) → ℝ)
    {x : Qa ℝ (Fin n)} (hx : x ∈ e.source) :
    c7D e φ (e x) = φ x := by
  rw [kKV e φ (e.map_source hx), e.left_inv hx]
theorem sIO
    (e : Qd (Qa ℝ (Fin n)) M)
    (φ : Qa ℝ (Fin n) → ℝ) {y : M} (hy : y ∈ e.target) :
    c7D e φ =ᶠ[𝓝 y] φ ∘ e.symm := by
  filter_upwards [e.open_target.mem_nhds hy] with z hz
  exact kKV e φ hz
variable [T2Space M]
theorem dj8
    (e : Qd (Qa ℝ (Fin n)) M)
    {φ : Qa ℝ (Fin n) → ℝ} (hφc : Ql φ)
    (hφs : tsupport φ ⊆ e.source) :
    tsupport (c7D e φ) ⊆ e '' tsupport φ := by
  have hK : Qk (e '' tsupport φ) :=
    hφc.isCompact.image_of_continuousOn (e.continuousOn.mono hφs)
  apply closure_minimal _ hK.isClosed
  intro y hy
  have hyt : y ∈ e.target := by
    by_contra h
    exact hy (indicator_of_notMem h _)
  refine ⟨e.symm y, subset_tsupport φ ?_, e.right_inv hyt⟩
  simpa only [Function.mem_support, kKV e φ hyt] using hy
theorem jha
    (e : Qd (Qa ℝ (Fin n)) M)
    {φ : Qa ℝ (Fin n) → ℝ} (hφc : Ql φ)
    (hφs : tsupport φ ⊆ e.source) : Ql (c7D e φ) :=
  (hφc.isCompact.image_of_continuousOn (e.continuousOn.mono hφs)).of_isClosed_subset
    (isClosed_tsupport _) (dj8 e hφc hφs)
variable [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
omit [Qh (𝓡 n) ∞ M] in
theorem g8F
    (e : Qd (Qa ℝ (Fin n)) M)
    (hei : Qi (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {φ : Qa ℝ (Fin n) → ℝ} (hφ : Qm ℝ ∞ φ)
    (hφc : Ql φ) (hφs : tsupport φ ⊆ e.source) :
    Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (c7D e φ) := by
  apply contMDiff_of_tsupport
  intro y hy
  obtain ⟨x, hx, rfl⟩ := dj8 e hφc hφs hy
  have hyt := e.map_source (hφs hx)
  apply ContMDiffAt.congr_of_eventuallyEq _ (sIO e φ hyt)
  exact hφ.contMDiff.contMDiffAt.comp (e x) (hei.contMDiffAt (e.open_target.mem_nhds hyt))
def aep.dj7
    (e : Qd (Qa ℝ (Fin n)) M)
    (hei : Qi (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    (φ : Qa ℝ (Fin n) → ℝ) (hφ : Qm ℝ ∞ φ)
    (hφc : Ql φ) (hφs : tsupport φ ⊆ e.source ∩ e ⁻¹' Ω) :
    aep D Ω :=
  ⟨c7D e φ, g8F e hei hφ hφc
    (hφs.trans inter_subset_left), jha e hφc
    (hφs.trans inter_subset_left), by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := dj8 e hφc
        (hφs.trans inter_subset_left) hy
      exact (hφs hx).2⟩
theorem aep.jg9
    (e : Qd (Qa ℝ (Fin n)) M)
    (hei : Qi (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    (φ : Qa ℝ (Fin n) → ℝ) (hφ : Qm ℝ ∞ φ)
    (hφc : Ql φ) (hφs : tsupport φ ⊆ e.source ∩ e ⁻¹' Ω)
    {x : Qa ℝ (Fin n)} (hx : x ∈ e.source) :
    aep.dj7 (D := D) e hei φ hφ hφc hφs (e x) = φ x :=
  gms e φ hx
theorem aep.jg8
    (e : Qd (Qa ℝ (Fin n)) M)
    (hei : Qi (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    (φ : Qa ℝ (Fin n) → ℝ) (hφ : Qm ℝ ∞ φ)
    (hφc : Ql φ) (hφs : tsupport φ ⊆ e.source ∩ e ⁻¹' Ω)
    {x : Qa ℝ (Fin n)} (hx : x ∈ e.source) :
    (fun y => aep.dj7 (D := D) e hei φ hφ hφc hφs (e y)) =ᶠ[𝓝 x] φ := by
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact aep.jg9 e hei φ hφ hφc hφs hy
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set MeasureTheory UniformSpace
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qj M] [Qo M] [T3Space M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
theorem aep.memLp (f : aep D Ω) : MemLp (f : M → ℝ) 2 g.e6 :=
  f.smooth.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
def aEN (D : aO g) (Ω : Set M) :
    aep D Ω →ₗ[ℝ] Lp ℝ 2 g.e6 where
  toFun f := f.memLp.toLp f
  map_add' f h := by
    exact MemLp.toLp_add f.memLp h.memLp
  map_smul' c f := by
    exact MemLp.toLp_const_smul c f.memLp
@[simp] theorem d3v (f h : aep D Ω) :
    ⟪aEN D Ω f, aEN D Ω h⟫_ℝ = ∫ x, f x * h x ∂g.e6 := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.memLp.coeFn_toLp, h.memLp.coeFn_toLp] with x hfx hhx
  change inner ℝ ((aEN D Ω f) x) ((aEN D Ω h) x) = f x * h x
  rw [show (aEN D Ω f) x = f x from hfx,
    show (aEN D Ω h) x = h x from hhx]
  simp [mul_comm]
theorem n8G (f : aep D Ω) : ‖aEN D Ω f‖ ≤ ‖f‖ := by
  have hsq : ‖aEN D Ω f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, d3v, f.norm_sq]
    exact le_add_of_nonneg_right (kS6 f)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
def d4M (D : aO g) (Ω : Set M) :
    aep D Ω →L[ℝ] Lp ℝ 2 g.e6 :=
  (aEN D Ω).mkContinuous 1 (fun f => by simpa using n8G f)
def toL2 (D : aO g) (Ω : Set M) :
    aeI D Ω →L[ℝ] Lp ℝ 2 g.e6 :=
  Poincare.Analysis.Dirichlet.completionMap (d4M D Ω)
@[simp] theorem toL2_coe (f : aep D Ω) : toL2 D Ω f = aEN D Ω f :=
  Poincare.Analysis.Dirichlet.completionMap_coe _ _
theorem nZ3 (u : aeI D Ω) : ‖toL2 D Ω u‖ ≤ ‖u‖ := by
  exact (Poincare.Analysis.Dirichlet.tl8
    (d4M D Ω) (C := 1) (fun f => by simpa [d4M] using n8G f) u).trans_eq
      (one_mul _)
def resolvent (D : aO g) (Ω : Set M) :
    Lp ℝ 2 g.e6 →L[ℝ] aeI D Ω :=
  Poincare.Analysis.Dirichlet.resolvent (d4M D Ω)
theorem aep.e9U (f : aep D Ω) :
    MemLp (fun x => f x - D.laplacian f x) 2 g.e6 :=
  (f.smooth.continuous.sub (D.bir f.smooth)).memLp_of_hasCompactSupport
    (f.hasCompactSupport.sub (D.cGg f.hasCompactSupport))
def aep.bZT (f : aep D Ω) : Lp ℝ 2 g.e6 :=
  f.e9U.toLp _
theorem aep.tl9 [Qv M] (f h : aep D Ω) :
    ⟪(f : aeI D Ω), (h : aeI D Ω)⟫_ℝ =
      ⟪f.bZT, aEN D Ω h⟫_ℝ := by
  rw [Completion.inner_coe, aep.inner_eq, tlS,
    L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.e9U.coeFn_toLp, h.memLp.coeFn_toLp] with x hfx hhx
  change (f x - D.laplacian f x) * h x =
    inner ℝ (f.bZT x) ((aEN D Ω h) x)
  rw [show f.bZT x = f x - D.laplacian f x from hfx,
    show (aEN D Ω h) x = h x from hhx]
  simp [mul_comm]
theorem tlT [Qv M] (f : aep D Ω) :
    resolvent D Ω f.bZT = (f : aeI D Ω) := by
  symm
  exact Poincare.Analysis.Dirichlet.tma
    (d4M D Ω) f.bZT f f.tl9
end PoincareMT.aO.Dirichlet
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qj M] [Qo M] [T3Space M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M] [Qv M]
  {g : RiemannianMetric n M}
omit [Qj M] [Qo M] [T3Space M] [Qv M] in
private lemma g94 (D : aO g) (c : ℝ) (f : M → ℝ) (x : M) :
    D.gradient (fun y ↦ c * f y) x = c • D.gradient f x := by
  apply (g.akx x).injective
  ext v
  simp only [D.aha, bsq, map_smul, smul_apply, smul_eq_mul]
omit [Qj M] [Qo M] [T3Space M] [Qv M] in
private lemma thH (D : aO g)
    {η f ξ : M → ℝ} (hη : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ η)
    (hf : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hξ : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ ξ) (x : M) :
    -g.inner x (D.gradient (fun y ↦ 2 * (η y ^ 2 * Real.exp (ξ y) * f y)) x)
        (D.gradient f x) -
      η x ^ 2 * Real.exp (ξ x) * f x ^ 2 *
        g.inner x (D.gradient ξ x) (D.gradient ξ x) ≤
      4 * (Real.exp (ξ x) * f x ^ 2 *
        g.inner x (D.gradient η x) (D.gradient η x)) := by
  have hηd := (hη x).mdifferentiableAt (by simp)
  have hfd := (hf x).mdifferentiableAt (by simp)
  have hξd := (hξ x).mdifferentiableAt (by simp)
  have he : Qt (𝓡 n) 𝓘(ℝ, ℝ) (fun y ↦ Real.exp (ξ y)) x :=
    (Real.differentiable_exp (ξ x)).mdifferentiableAt.comp x hξd
  have hge : D.gradient (fun y ↦ Real.exp (ξ y)) x =
      Real.exp (ξ x) • D.gradient ξ x := by
    simpa only [Real.deriv_exp, Function.comp_def] using
      D.cx0 hξd (Real.differentiable_exp (ξ x))
  have hnonneg (v : Qe (𝓡 n) x) : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
  have h₁ := hnonneg (η x • D.gradient f x + (η x * f x) • D.gradient ξ x)
  have h₂ := hnonneg (η x • D.gradient f x + (2 * f x) • D.gradient η x)
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at h₁ h₂
  rw [g.symm x (D.gradient ξ x) (D.gradient f x)] at h₁
  rw [g.symm x (D.gradient η x) (D.gradient f x)] at h₂
  have hsq := mul_nonneg (Real.exp_nonneg (ξ x)) (add_nonneg h₁ h₂)
  rw [g94,
    D.biq (f := fun y ↦ η y ^ 2 * Real.exp (ξ y))
      (((hη.pow 2).mul (Real.contDiff_exp.contMDiff.comp hξ)) x |>.mdifferentiableAt (by simp)) hfd,
    D.biq (f := fun y ↦ η y ^ 2) (h := fun y ↦ Real.exp (ξ y))
      ((hη.pow 2) x |>.mdifferentiableAt (by simp)) he, hge]
  simp only [pow_two, D.biq hηd hηd]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [g.symm x (D.gradient η x) (D.gradient f x),
    g.symm x (D.gradient ξ x) (D.gradient f x)]
  nlinarith
theorem thf (D : aO g)
    {η f ξ d e : M → ℝ}
    (hη : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ η) (hηc : Ql η)
    (hf : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hξ : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ ξ)
    (hd : Qp d) (he : Qp e)
    (hf0 : ∀ x, 0 ≤ f x) (hsub : ∀ x, d x ≤ D.laplacian f x)
    (aiL : ∀ x, e x + g.inner x (D.gradient ξ x) (D.gradient ξ x) ≤ 0) :
    (∫ x, η x ^ 2 * Real.exp (ξ x) * (2 * f x * d x + f x ^ 2 * e x)
      ∂g.e6) ≤
      4 * ∫ x, Real.exp (ξ x) * f x ^ 2 *
        g.inner x (D.gradient η x) (D.gradient η x) ∂g.e6 := by
  let ψ : M → ℝ := fun x ↦ 2 * (η x ^ 2 * Real.exp (ξ x) * f x)
  let A : M → ℝ := fun x ↦ η x ^ 2 * Real.exp (ξ x) * f x ^ 2 *
    g.inner x (D.gradient ξ x) (D.gradient ξ x)
  let B : M → ℝ := fun x ↦ Real.exp (ξ x) * f x ^ 2 *
    g.inner x (D.gradient η x) (D.gradient η x)
  have boi : Ql (fun x ↦ η x ^ 2) := by
    rw [show (fun x ↦ η x ^ 2) = η * η by funext x; simp [pow_two]]
    exact hηc.mul_right (f := η)
  have hψ : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ :=
    contMDiff_const.mul (((hη.pow 2).mul (Real.contDiff_exp.contMDiff.comp hξ)).mul hf)
  have hψc : Ql ψ := ((boi.mul_right).mul_right).mul_left
  have hA : Integrable A g.e6 :=
    (((((hη.pow 2).continuous.mul (Real.continuous_exp.comp hξ.continuous)).mul (hf.pow 2).continuous).mul
      (D.bsj hξ hξ))).integrable_of_hasCompactSupport
        (((boi.mul_right).mul_right).mul_right)
  have hB : Integrable B g.e6 :=
    (((Real.continuous_exp.comp hξ.continuous).mul (hf.pow 2).continuous).mul
      (D.bsj hη hη)).integrable_of_hasCompactSupport
        (D.cXZ hηc η).mul_left
  have hL : Integrable (fun x ↦ η x ^ 2 * Real.exp (ξ x) *
      (2 * f x * d x + f x ^ 2 * e x)) g.e6 :=
    (((hη.pow 2).continuous.mul (Real.continuous_exp.comp hξ.continuous)).mul
      (((hf.continuous.const_mul 2).mul hd).add ((hf.pow 2).continuous.mul he))).integrable_of_hasCompactSupport
        ((boi.mul_right).mul_right)
  have hΔ := D.c67 hψ hf hψc
  have hG := D.c66 hψ hf hψc
  have fO := integral_mono hL (hΔ.sub hA) (fun x ↦ by
    have hu := mul_le_mul_of_nonneg_left (hsub x)
      (mul_nonneg (mul_nonneg (sq_nonneg (η x)) (Real.exp_nonneg (ξ x)))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hf0 x)))
    have hw := mul_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg (η x)) (Real.exp_nonneg (ξ x))) (sq_nonneg (f x)))
      (neg_nonneg.mpr (aiL x))
    dsimp only [ψ, A, Pi.sub_apply]
    nlinarith)
  have kJ := integral_mono (hG.neg.sub hA) (hB.const_mul 4) (fun x ↦ by
    exact D.thH hη hf hξ x)
  simp only [Pi.sub_apply, Pi.neg_apply] at fO kJ
  rw [integral_sub hΔ hA, D.dkE hψ hf hψc] at fO
  rw [integral_sub (show Integrable (fun x ↦ -g.inner x (D.gradient ψ x)
      (D.gradient f x)) g.e6 from hG.neg) hA,
    integral_neg, integral_const_mul] at kJ
  exact fO.trans kJ
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle Topology
universe u
lemma Poincare.acI.n7u
    {X : Type*} [Qc X] [T2Space X]
    [Qj X] [Qo X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ]
    {U : Set ℝ} (hU : IsOpen U) {F G : ℝ → X → ℝ}
    (hF : Qq F.uncurry (U ×ˢ univ))
    (hG : Qq G.uncurry (U ×ˢ univ))
    {K : Set X} (hK : Qk K)
    (hFK : ∀ t ∈ U, ∀ x ∉ K, F t x = 0)
    (hGK : ∀ t ∈ U, ∀ x ∉ K, G t x = 0)
    (hd : ∀ t ∈ U, ∀ x, Qr (fun s ↦ F s x) (G t x) t)
    {t : ℝ} (ht : t ∈ U) :
    Qr (fun s ↦ ∫ x, F s x ∂μ) (∫ x, G t x ∂μ) t := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU t ht
  have hcl : Metric.closedBall t (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hFc (s : ℝ) (hs : s ∈ U) : Qp (F s) := by
    rw [← continuousOn_univ]
    exact hF.comp (continuousOn_const.prodMk continuousOn_id) (fun x _ ↦ ⟨hs, mem_univ x⟩)
  have hGc (s : ℝ) (hs : s ∈ U) : Qp (G s) := by
    rw [← continuousOn_univ]
    exact hG.comp (continuousOn_const.prodMk continuousOn_id) (fun x _ ↦ ⟨hs, mem_univ x⟩)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t (r / 2)).prod hK).exists_bound_of_continuousOn
    (hG.mono (prod_mono hcl (subset_univ K)))
  have hb : Integrable (K.indicator (fun _ : X ↦ C)) μ :=
    (integrableOn_const hK.measure_ne_top).integrable_indicator hK.measurableSet
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds t (by positivity : 0 < r / 2))
    ?_ ?_ (hGc t ht).aestronglyMeasurable ?_ hb ?_).2
  · filter_upwards [hU.mem_nhds ht] with s hs
    exact (hFc s hs).aestronglyMeasurable
  · exact (hFc t ht).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK
        (by intro x hx; by_contra h; exact hx (hFK t ht x h)))
  · filter_upwards [] with x
    intro s hs
    by_cases hx : x ∈ K
    · simpa only [indicator_of_mem hx, Function.uncurry] using hC (s, x) ⟨hs, hx⟩
    · simp [indicator_of_notMem hx, hGK s (hcl hs) x hx]
  · exact ae_of_all _ (fun x s hs ↦ hd s (hcl hs) x)
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qj M] [Qo M] [T3Space M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M] [Qv M]
  {g : RiemannianMetric n M}
private lemma c8E {F : ℝ × M → ℝ}
    (hF : Qi (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (x : M) :
    Qx (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (t, x) :=
  hF.contMDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
theorem thy
    {F : ℝ × M → ℝ}
    (hF : Qi (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ))
    {η : M → ℝ} (hη : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ η)
    (hηc : Ql η) {t : ℝ} (ht : 0 < t) :
    Qr (fun s ↦ ∫ x, η x ^ 2 * F (s, x) ^ 2 ∂g.e6)
      (∫ x, η x ^ 2 * deriv (fun s ↦ F (s, x) ^ 2) t ∂g.e6) t := by
  have a6j : Qq
      (fun p : ℝ × M ↦ η p.2 ^ 2 * deriv (fun s ↦ F (s, p.2) ^ 2) p.1)
      (Ioi 0 ×ˢ univ) := by
    intro p hp
    have h := (((hη p.2).comp p contMDiffAt_snd).pow 2).mul
      (Poincare.Manifold.cNZ ((c8E hF hp.1 p.2).pow 2))
    exact h.continuousAt.continuousWithinAt
  refine Poincare.acI.n7u (μ := g.e6)
    (F := fun s x ↦ η x ^ 2 * F (s, x) ^ 2)
    (G := fun s x ↦ η x ^ 2 * deriv (fun r ↦ F (r, x) ^ 2) s) isOpen_Ioi
    (by
      convert (((hη.continuous.comp continuous_snd).pow 2).continuousOn.mul
        (hF.continuousOn.pow 2)) using 1
      funext p
      rfl)
    a6j hηc.isCompact ?_ ?_ ?_ ht
  · intro s _ x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  · intro s _ x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  · intro s hs x
    have h := ((c8E hF hs x).comp s
      (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt (by simp)
    simpa only [Function.comp_def, id_eq, Pi.pow_def] using
      (h.pow 2).hasDerivAt.const_mul (η x ^ 2)
theorem thz (D : aO g)
    {F : ℝ × M → ℝ}
    (hF : Qi (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ))
    (alz : ∀ t, 0 < t → ∀ x, Qr (fun s ↦ F (s, x))
      (D.laplacian (fun y ↦ F (t, y)) x) t)
    {η : M → ℝ} (hη : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ η)
    (hηc : Ql η) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    let Q := fun t ↦ ∫ x, η x ^ 2 * g.inner x
      (D.gradient (fun y ↦ F (t, y)) x) (D.gradient (fun y ↦ F (t, y)) x)
      ∂g.e6
    Qs Q volume a b ∧
      (∫ t in a..b, Q t) ≤ (∫ x, η x ^ 2 * F (a, x) ^ 2 ∂g.e6) +
        4 * ∫ t in a..b, ∫ x, F (t, x) ^ 2 *
          g.inner x (D.gradient η x) (D.gradient η x) ∂g.e6 := by
  dsimp only
  let E := fun t ↦ ∫ x, η x ^ 2 * F (t, x) ^ 2 ∂g.e6
  let E' := fun t ↦ ∫ x, η x ^ 2 * deriv (fun s ↦ F (s, x) ^ 2) t ∂g.e6
  let W := fun t ↦ ∫ x, F (t, x) ^ 2 *
    g.inner x (D.gradient η x) (D.gradient η x) ∂g.e6
  let Q := fun t ↦ ∫ x, η x ^ 2 * g.inner x
    (D.gradient (fun y ↦ F (t, y)) x) (D.gradient (fun y ↦ F (t, y)) x)
    ∂g.e6
  have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun _ ht ↦ ha.trans_le ht.1
  have hd (t : ℝ) (ht : 0 < t) : Qr E (E' t) t :=
    thy hF hη hηc ht
  have hEc : Qq E (Icc a b) :=
    fun t ht ↦ (hd t (hsub ht)).continuousAt.continuousWithinAt
  have thA : Qq E' (Ioi 0) := by
    apply continuousOn_integral_of_compact_support hηc.isCompact
    · intro p hp
      have h := (((hη p.2).comp p contMDiffAt_snd).pow 2).mul
        (Poincare.Manifold.cNZ ((c8E hF hp.1 p.2).pow 2))
      exact h.continuousAt.continuousWithinAt
    · intro t x _ hx
      simp [image_eq_zero_of_notMem_tsupport hx]
  have hWc : Qq W (Ioi 0) := by
    apply continuousOn_integral_of_compact_support hηc.isCompact
    · exact (hF.continuousOn.pow 2).mul
        ((D.bsj hη hη).comp continuous_snd).continuousOn
    · intro t x _ hx
      simp [D.bVB hx]
  have hQi (t : ℝ) (ht : 0 < t) : Q t ≤ 4 * W t - E' t := by
    have h := D.tgS (c8E hF ht)
      (alz t ht) hη hηc
    change E' t + Q t ≤ 4 * W t at h
    linarith
  have hQ0 (t : ℝ) : 0 ≤ Q t := by
    apply integral_nonneg
    intro x
    apply mul_nonneg (sq_nonneg _)
    by_cases hv : D.gradient (fun y ↦ F (t, y)) x = 0
    · simp [hv]
    · exact (g.pos x _ hv).le
  have hQm : StronglyMeasurable (fun t ↦ Q (max a t)) := by
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    apply measurable_uncurry_of_continuous_of_measurable
    · intro x
      apply continuous_const.mul
      apply continuous_iff_continuousAt.mpr
      intro t
      exact (D.enr
        (c8E hF (ha.trans_le (le_max_left _ _)) x)
        (alz (max a t) (ha.trans_le (le_max_left _ _)))).continuousAt.comp
          ((continuous_const.max continuous_id).continuousAt)
    · intro t
      have hs : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y ↦ F (max a t, y)) :=
        fun x ↦ (c8E hF (ha.trans_le (le_max_left _ _)) x).comp x
          (contMDiffAt_const.prodMk contMDiffAt_id)
      exact ((hη.continuous.pow 2).mul (D.bsj hs hs)).measurable
  have cPv : Qs W volume a b :=
    (hWc.mono hsub).intervalIntegrable_of_Icc hab
  have jmy : Qs E' volume a b :=
    (thA.mono hsub).intervalIntegrable_of_Icc hab
  have bCh : Qs Q volume a b := by
    apply ((cPv.const_mul 4).sub jmy).mono_fun' ?_ ?_
    · apply hQm.aestronglyMeasurable.congr
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [uIoc_of_le hab] at ht
      simp only [max_eq_right ht.1.le]
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [uIoc_of_le hab] at ht
      rw [Real.norm_eq_abs, abs_of_nonneg (hQ0 t)]
      exact hQi t (ha.trans ht.1)
  have hi := intervalIntegral.integral_mono_on hab bCh ((cPv.const_mul 4).sub jmy)
    (fun t ht ↦ hQi t (hsub ht))
  rw [intervalIntegral.integral_sub (cPv.const_mul 4) jmy,
    intervalIntegral.integral_const_mul] at hi
  have avp : (∫ t in a..b, E' t) = E b - E a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hd t (hsub (by simpa only [uIcc_of_le hab] using ht))) jmy
  rw [avp] at hi
  have hEb : 0 ≤ E b := integral_nonneg (fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  exact ⟨bCh, by change (∫ t in a..b, Q t) ≤ E a + 4 * ∫ t in a..b, W t; linarith⟩
theorem n7y (D : aO g)
    {F : ℝ × M → ℝ}
    (hF : Qi (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ))
    (hFc : Qq F (Ici 0 ×ˢ univ))
    (alz : ∀ t, 0 < t → ∀ x, Qr (fun s ↦ F (s, x))
      (D.laplacian (fun y ↦ F (t, y)) x) t)
    {η : M → ℝ} (hη : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ η)
    (hηc : Ql η) {b : ℝ} (hb : 0 < b) :
    let Q := fun t ↦ ∫ x, η x ^ 2 * g.inner x
      (D.gradient (fun y ↦ F (t, y)) x) (D.gradient (fun y ↦ F (t, y)) x)
      ∂g.e6
    Qs Q volume 0 b ∧
      (∫ t in 0..b, Q t) ≤ (∫ x, η x ^ 2 * F (0, x) ^ 2 ∂g.e6) +
        4 * ∫ t in 0..b, ∫ x, F (t, x) ^ 2 *
          g.inner x (D.gradient η x) (D.gradient η x) ∂g.e6 := by
  dsimp only
  let E := fun t ↦ ∫ x, η x ^ 2 * F (t, x) ^ 2 ∂g.e6
  let W := fun t ↦ ∫ x, F (t, x) ^ 2 *
    g.inner x (D.gradient η x) (D.gradient η x) ∂g.e6
  let Q := fun t ↦ ∫ x, η x ^ 2 * g.inner x
    (D.gradient (fun y ↦ F (t, y)) x) (D.gradient (fun y ↦ F (t, y)) x)
    ∂g.e6
  have hsub : Icc (0 : ℝ) b ⊆ Ici 0 := fun _ ht ↦ ht.1
  have hEc : Qq E (Icc 0 b) := by
    apply (continuousOn_integral_of_compact_support hηc.isCompact ?_ ?_).mono hsub
    · convert (((hη.continuous.comp continuous_snd).pow 2).continuousOn.mul
        (hFc.pow 2)) using 1
      funext p
      rfl
    · intro t x _ hx
      simp [image_eq_zero_of_notMem_tsupport hx]
  have hWc : Qq W (Icc 0 b) := by
    apply (continuousOn_integral_of_compact_support hηc.isCompact ?_ ?_).mono hsub
    · exact (hFc.pow 2).mul
        ((D.bsj hη hη).comp continuous_snd).continuousOn
    · intro t x _ hx
      simp [D.bVB hx]
  have ckR (x : M) (v : Qe (𝓡 n) x) : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
  have hQ0 (t : ℝ) : 0 ≤ Q t :=
    integral_nonneg (fun x ↦ mul_nonneg (sq_nonneg _) (ckR x _))
  have hW0 (t : ℝ) : 0 ≤ W t :=
    integral_nonneg (fun x ↦ mul_nonneg (sq_nonneg _) (ckR x _))
  have hWi : Qs W volume 0 b := hWc.intervalIntegrable_of_Icc hb.le
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hEc
  let a : ℕ → ℝ := fun j ↦ b / ((j : ℝ) + 1)
  have ha (j : ℕ) : 0 < a j := by dsimp [a]; positivity
  have hab (j : ℕ) : a j ≤ b := by
    dsimp [a]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have bEX : Tendsto a atTop (𝓝 0) := by
    simpa [a] using tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hi (j : ℕ) : Qs Q volume (a j) b ∧
      (∫ t in a j..b, Q t) ≤ E (a j) + 4 * ∫ t in a j..b, W t :=
    D.thz hF alz hη hηc (ha j) (hab j)
  have hQi : Qs Q volume 0 b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
    apply integrableOn_Ioc_of_intervalIntegral_norm_bounded_left
      (fun j ↦ (hi j).1.1) bEX
    apply Eventually.of_forall
    intro j
    have hnorm : (∫ t in Ioc (a j) b, ‖Q t‖) = ∫ t in a j..b, Q t := by
      rw [intervalIntegral.integral_of_le (hab j)]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t _
      exact Real.norm_of_nonneg (hQ0 t)
    rw [hnorm]
    have hWB := intervalIntegral.integral_mono_interval (ha j).le (hab j) le_rfl
      (ae_of_all _ hW0) hWi
    have hEB : E (a j) ≤ B := (le_abs_self _).trans (hB (a j) ⟨(ha j).le, hab j⟩)
    exact (hi j).2.trans (add_le_add hEB (mul_le_mul_of_nonneg_left hWB (by norm_num)))
  have haI (j : ℕ) : a j ∈ uIcc (0 : ℝ) b := by
    simpa only [uIcc_of_le hb.le, mem_Icc] using And.intro (ha j).le (hab j)
  have thB : Tendsto (fun j ↦ ∫ t in a j..b, Q t) atTop (𝓝 (∫ t in 0..b, Q t)) := by
    have hc := (intervalIntegral.continuousOn_primitive_interval' hQi right_mem_uIcc).neg
    simpa only [Function.comp_def, Pi.neg_apply, ← intervalIntegral.integral_symm] using
      (hc 0 left_mem_uIcc).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨bEX, Eventually.of_forall haI⟩)
  have gpW : Tendsto (fun j ↦ ∫ t in a j..b, W t) atTop (𝓝 (∫ t in 0..b, W t)) := by
    have hc := (intervalIntegral.continuousOn_primitive_interval' hWi right_mem_uIcc).neg
    simpa only [Function.comp_def, Pi.neg_apply, ← intervalIntegral.integral_symm] using
      (hc 0 left_mem_uIcc).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨bEX, Eventually.of_forall haI⟩)
  have thC : Tendsto (fun j ↦ E (a j)) atTop (𝓝 (E 0)) :=
    (hEc 0 ⟨le_rfl, hb.le⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨bEX, Eventually.of_forall (fun j ↦ ⟨(ha j).le, hab j⟩)⟩)
  exact ⟨hQi, le_of_tendsto_of_tendsto' thB (thC.add (gpW.const_mul 4))
    (fun j ↦ (hi j).2)⟩
end PoincareMT.aO
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qj M] [Qo M] [T3Space M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [Qv M] {g : RiemannianMetric n M}
omit [Qj M] [Qo M] in
private lemma tjF
    (g : RiemannianMetric n M)
    {F : ℝ × M → ℝ} {Ω K : Set M} (hΩ : IsOpen Ω) (hK : Qk K) (hKΩ : K ⊆ Ω)
    (hF : Qi (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ Ω)) :
    ∃ G : ℝ × M → ℝ,
      Qi (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ G (Ioi 0 ×ˢ univ) ∧
      (∀ t x, x ∈ K → G (t, x) = F (t, x)) ∧
      (∀ t x, x ∈ K → (fun y => G (t, y)) =ᶠ[𝓝 x] (fun y => F (t, y))) := by
  obtain ⟨E⟩ := g.fbY
  let : SigmaCompactSpace M :=
    SigmaCompactSpace_iff_exists_compact_covering.mpr ⟨E, E.isCompact, E.iUnion_eq⟩
  obtain ⟨χ, bsI, awy, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (n := ⊤) (𝓡 n) hΩ.isClosed_compl hK.isClosed (disjoint_compl_left_iff.mpr hKΩ)
  have hχK (x : M) (hx : x ∈ K) : (χ : M → ℝ) =ᶠ[𝓝 x] 1 :=
    awy.filter_mono (nhds_le_nhdsSet hx)
  have hχΩ : tsupport (χ : M → ℝ) ⊆ Ω := by
    intro x hx
    by_contra hxΩ
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      (bsI.filter_mono (nhds_le_nhdsSet hxΩ))) hx
  refine ⟨fun p => χ p.2 * F p, ?_, ?_, ?_⟩
  · intro p hp
    by_cases hx : p.2 ∈ Ω
    · exact (((χ.contMDiff p.2).comp p contMDiffAt_snd).mul
        (hF.contMDiffAt ((isOpen_Ioi.prod hΩ).mem_nhds ⟨hp.1, hx⟩))).contMDiffWithinAt
    · have hz := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hχΩ h))
      apply ContMDiffAt.contMDiffWithinAt
      apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [continuousAt_snd.eventually hz] with q hq
      simp [hq]
  · intro t x hx
    change χ x * F (t, x) = F (t, x)
    simp only [(hχK x hx).self_of_nhds, Pi.one_apply, one_mul]
  · intro t x hx
    filter_upwards [hχK x hx] with y hy
    simp [hy]
theorem tjB
    (D : aO g) {F : ℝ × M → ℝ} {Ω : Set M} (hΩ : IsOpen Ω)
    (hF : Qi (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ Ω))
    {φ : M → ℝ} (hφ : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hφc : Ql φ) (hφΩ : tsupport φ ⊆ Ω)
    {t : ℝ} (ht : 0 < t)
    (alz : ∀ x ∈ tsupport φ, Qr (fun s => F (s, x))
      (D.laplacian (fun y => F (t, y)) x) t) :
    Qr (fun s => ∫ x, φ x * F (s, x) ∂g.e6)
      (∫ x, F (t, x) * D.laplacian φ x ∂g.e6) t := by
  obtain ⟨G, hG, hGF, acP⟩ := tjF (g := g) hΩ
    hφc.isCompact hφΩ hF
  have tjG (x : M) (hx : x ∈ tsupport φ) :
      Qr (fun s => G (s, x)) (D.laplacian (fun y => G (t, y)) x) t := by
    rw [D.aUf (acP t x hx)]
    simpa only [hGF _ x hx] using alz x hx
  have h := D.tjH hG hφ hφc ht tjG
  have hpair (s : ℝ) : (∫ x, φ x * G (s, x) ∂g.e6) =
      ∫ x, φ x * F (s, x) ∂g.e6 := by
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ tsupport φ
    · rw [hGF _ x hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have ab7 : (∫ x, G (t, x) * D.laplacian φ x ∂g.e6) =
      ∫ x, F (t, x) * D.laplacian φ x ∂g.e6 := by
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ tsupport φ
    · rw [hGF _ x hx]
    · simp [D.dML hx]
  simpa only [hpair, ab7] using h
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qj M] [Qo M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M] [Qv M]
  {g : RiemannianMetric n M}
theorem kSw
    (D : aO g) {F : ℝ × M → ℝ}
    (hF : Qi (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ))
    {t : ℝ} (ht : 0 < t)
    (aaj : ∀ φ : M → ℝ, Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ →
      Ql φ → Qr
        (fun r => ∫ x, φ x * F (r, x) ∂g.e6)
        (∫ x, F (t, x) * D.laplacian φ x ∂g.e6) t) (x : M) :
    Qr (fun r => F (r, x)) (D.laplacian (fun z => F (t, z)) x) t := by
  have hFt (z : M) : Qx (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (t, z) :=
    hF.contMDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, mem_univ z⟩)
  have hs : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun z => F (t, z)) :=
    fun z => (hFt z).comp z (contMDiffAt_const.prodMk contMDiffAt_id)
  have hd : Qp (fun z => deriv (fun r => F (r, z)) t) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (Poincare.Manifold.cNZ (hFt z)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)
  have hl : Qp (D.laplacian (fun z => F (t, z))) := D.bir hs
  obtain ⟨K⟩ := g.fbY
  let : SigmaCompactSpace M :=
    SigmaCompactSpace_iff_exists_compact_covering.mpr ⟨K, K.isCompact, K.iUnion_eq⟩
  let : g.e6.IsOpenPosMeasure := g.b9a
  have hae : (fun z => deriv (fun r => F (r, z)) t) =ᵐ[g.e6]
      D.laplacian (fun z => F (t, z)) := by
    apply ae_eq_of_integral_contMDiff_smul_eq (𝓡 n) hd.locallyIntegrable hl.locallyIntegrable
    intro φ hφ hφc
    simp only [smul_eq_mul]
    have heq := (kSx (g := g) hF hφ.continuous hφc ht).unique
      (aaj φ hφ hφc)
    rw [D.g7U hφ hs hφc]
    exact heq
  have heq := congrFun (g.e6.eq_of_ae_eq hae hd hl) x
  have htime := ((hFt x).comp t (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt
    (by simp)
  exact heq ▸ htime.hasDerivAt
end PoincareMT.aO
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qj M] [Qo M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem tyc
    (g : RiemannianMetric n M)
    (e : Qd (Qa ℝ (Fin n)) M)
    (he : Qi (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qi (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {F : M → ℝ} (hF : IntegrableOn F e.target g.e6) :
    IntegrableOn (fun x => F (e x) * g.zR e x) e.source ∧
      (∫ x in e.target, F x ∂g.e6) =
        ∫ x in e.source, F (e x) * g.zR e x := by
  let μ := g.e6.restrict e.target
  let ν := (volume.restrict e.source).withDensity
    (fun x => ENNReal.ofReal (g.zR e x))
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hρ : Qq (g.zR e) e.source := by
    intro x hx
    exact (g.aFq
      (he.contMDiffAt (e.open_source.mem_nhds hx))
      (hD.mfderiv_injective hx)).1.continuousAt.continuousWithinAt
  have hd : AEMeasurable (fun x => ENNReal.ofReal (g.zR e x))
      (volume.restrict e.source) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hρ).aemeasurable e.open_source.measurableSet
  have hM5 : μ.map e.symm = ν := by
    dsimp [μ, ν]
    rw [g.dxu e he hei,
      restrict_withDensity e.open_source.measurableSet]
  have hmeas : AEMeasurable e ν :=
    (e.continuousOn.aemeasurable e.open_source.measurableSet).mono'
      (withDensity_absolutelyContinuous _ _)
  have hmap : ν.map e = μ := by
    rw [← hM5, AEMeasurable.map_map_of_aemeasurable]
    · calc
        μ.map (e ∘ e.symm) = μ.map id := Measure.map_congr (by
          filter_upwards [ae_restrict_mem e.open_target.measurableSet] with y hy
          exact e.right_inv hy)
        _ = μ := Measure.map_id
    · rw [hM5]
      exact hmeas
    · exact e.symm.continuousOn.aemeasurable e.open_target.measurableSet
  have cfj : Integrable F (ν.map e) := by
    rw [hmap]
    exact hF
  have hcomp : Integrable (fun x => F (e x)) ν := cfj.comp_aemeasurable hmeas
  have hnonneg (x) : 0 ≤ g.zR e x := Real.sqrt_nonneg _
  constructor
  · have hi := (integrable_withDensity_iff_integrable_smul₀' hd (by simp)).1 hcomp
    simpa only [IntegrableOn, ENNReal.toReal_ofReal (hnonneg _),
      smul_eq_mul, mul_comm] using hi
  · change (∫ x, F x ∂μ) = _
    rw [← hmap, integral_map hmeas cfj.aestronglyMeasurable]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hd (by simp)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      simp only [ENNReal.toReal_ofReal (hnonneg _), smul_eq_mul, mul_comm]
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qj M] [Qo M] [SecondCountableTopology M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem tyd
    (g : RiemannianMetric n M) {f : M → ℝ}
    (hlocal : ∀ a : M, ∃ O : Set (Qa ℝ (Fin n)),
      IsOpen O ∧ (chartAt (Qa ℝ (Fin n)) a) a ∈ O ∧
      O ⊆ (chartAt (Qa ℝ (Fin n)) a).target ∧
      ∃ C : ℝ≥0, LipschitzOnWith C
        (f ∘ (chartAt (Qa ℝ (Fin n)) a).symm) O) :
    ∀ᵐ x ∂g.e6, Qt (𝓡 n) 𝓘(ℝ, ℝ) f x := by
  classical
  choose O hO haO hOs C hC using hlocal
  let U : M → Set M := fun a =>
    (chartAt (Qa ℝ (Fin n)) a).source ∩
      (chartAt (Qa ℝ (Fin n)) a) ⁻¹' O a
  have hU (a) : IsOpen (U a) :=
    (chartAt (Qa ℝ (Fin n)) a).continuousOn.isOpen_inter_preimage
      (chartAt (Qa ℝ (Fin n)) a).open_source (hO a)
  have hcover : (univ : Set M) ⊆ ⋃ a, U a := by
    intro x _
    exact mem_iUnion.mpr ⟨x, mem_chart_source _ x, haO x⟩
  have hae (a : M) : ∀ᵐ y ∂g.e6,
      y ∈ U a → Qt (𝓡 n) 𝓘(ℝ, ℝ) f y := by
    let e := (chartAt (Qa ℝ (Fin n)) a).symm
    have he : Qi (𝓡 n) (𝓡 n) ∞ e e.source := contMDiffOn_chart_symm
    have hei : Qi (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart
    have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
      ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
    have jU : ∀ᵐ z ∂volume.restrict e.source,
        e z ∈ U a → Qt (𝓡 n) 𝓘(ℝ, ℝ) f (e z) := by
      filter_upwards [ae_restrict_of_ae
        (Poincare.Analysis.crZ.fHg volume (hO a) (hC a)),
        ae_restrict_mem e.open_source.measurableSet] with z hz hzs hza
      have hzO : z ∈ O a := by
        have hh := hza.2
        change e.symm (e z) ∈ O a at hh
        rwa [e.left_inv hzs] at hh
      have hf' : Qt (𝓡 n) 𝓘(ℝ, ℝ) (f ∘ e) (e.symm (e z)) := by
        rw [e.left_inv hzs]
        exact (hz hzO).hasFDerivAt.hasMFDerivAt.mdifferentiableAt
      apply (hf'.comp (e z) (hD.symm.mdifferentiableAt (e.map_source hzs))).congr_of_eventuallyEq
      filter_upwards [e.open_target.mem_nhds (e.map_source hzs)] with y hy
      simp only [Function.comp_apply, e.right_inv hy]
    have h := (ae_restrict_iff' e.open_target.measurableSet).mp
      (g.kVm e he hei
        (P := fun y => y ∈ U a → Qt (𝓡 n) 𝓘(ℝ, ℝ) f y) jU)
    filter_upwards [h] with y hy hyU
    exact hy hyU.1 hyU
  obtain ⟨s, hs, hsc⟩ := isLindelof_univ.elim_countable_subcover U hU hcover
  let : Countable s := hs.to_subtype
  have hall : ∀ᵐ x ∂g.e6, ∀ i : s,
      x ∈ U i → Qt (𝓡 n) 𝓘(ℝ, ℝ) f x :=
    ae_all_iff.mpr (fun i => hae i)
  filter_upwards [hall] with x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hsc (mem_univ x))
  exact hx ⟨i, hi⟩ hxi
end PoincareMT.RiemannianMetric
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qc M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem tye
    {f : M → ℝ} {F : ℝ → ℝ} (hF : LocallyLipschitz F)
    (hlocal : ∀ a : M, ∃ O : Set (Qa ℝ (Fin n)),
      IsOpen O ∧ (chartAt (Qa ℝ (Fin n)) a) a ∈ O ∧
      O ⊆ (chartAt (Qa ℝ (Fin n)) a).target ∧
      ∃ C : ℝ≥0, LipschitzOnWith C
        (f ∘ (chartAt (Qa ℝ (Fin n)) a).symm) O) :
    ∀ a : M, ∃ O : Set (Qa ℝ (Fin n)),
      IsOpen O ∧ (chartAt (Qa ℝ (Fin n)) a) a ∈ O ∧
      O ⊆ (chartAt (Qa ℝ (Fin n)) a).target ∧
      ∃ C : ℝ≥0, LipschitzOnWith C
        ((F ∘ f) ∘ (chartAt (Qa ℝ (Fin n)) a).symm) O := by
  intro a
  obtain ⟨O, hO, ha, hOs, C, hC⟩ := hlocal a
  let e := chartAt (Qa ℝ (Fin n)) a
  obtain ⟨D, T, hT, hDT⟩ := hF (f (e.symm (e a)))
  have hn : (f ∘ e.symm) ⁻¹' T ∈ 𝓝 (e a) :=
    (hC.continuousOn.continuousAt (hO.mem_nhds ha)).tendsto hT
  obtain ⟨W, hW, hWo, haW⟩ := mem_nhds_iff.mp (inter_mem (hO.mem_nhds ha) hn)
  exact ⟨W, hWo, haW, (fun x hx => hOs (hW hx).1), D * C,
    hDT.comp (hC.mono (fun x hx => (hW hx).1)) (fun x hx => (hW hx).2)⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators InnerProductSpace
private theorem kNP
    {V W : Type*} [Qb V] [Qu ℝ V]
    [Qb W] [Qu ℝ W]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (L : V →ₗ[ℝ] W) (hL : ∀ u v, ⟪L u, L v⟫_ℝ = ⟪u, v⟫_ℝ)
    (N : W) (hN : ⟪N, N⟫_ℝ = 1) (hNT : ∀ u, ⟪N, L u⟫_ℝ = 0)
    (hdim : Module.finrank ℝ W = Fintype.card ι + 1) :
    ∃ B : OrthonormalBasis (Option ι) ℝ W,
      B none = N ∧ ∀ i, B (some i) = L (b i) := by
  classical
  let v : Option ι → W := fun i => i.elim N (fun j => L (b j))
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    cases i with
    | none =>
      cases j with
      | none => exact hN
      | some j => exact hNT (b j)
    | some i =>
      cases j with
      | none => exact (real_inner_comm _ _).trans (hNT (b i))
      | some j => simpa only [v, Option.elim_some, hL, Option.some.injEq]
          using b.inner_eq_ite i j
  have hcard : Fintype.card (Option ι) = Module.finrank ℝ W := by
    simpa using hdim.symm
  let a := basisOfOrthonormalOfCardEqFinrank hv hcard
  have ha : Orthonormal ℝ a := by simpa [a] using hv
  refine ⟨a.toOrthonormalBasis ha, ?_, ?_⟩ <;> simp [a, v]
theorem PoincareMT.RiemannianMetric.dxY.sWS
    {n : ℕ} {M S : Type*} [Qc M] [Qc S]
    [Qg (Qa ℝ (Fin (n + 1))) M]
    [Qg (Qa ℝ (Fin n)) S]
    [Qh (𝓡 (n + 1)) ∞ M] [Qh (𝓡 n) ∞ S]
    {g : PoincareMT.RiemannianMetric (n + 1) M}
    {h : PoincareMT.RiemannianMetric n S}
    (D : PoincareMT.aO g) (Dh : PoincareMT.aO h) (x : M) (y : S)
    (L : Qe (𝓡 n) y →ₗ[ℝ] Qe (𝓡 (n + 1)) x)
    (hL : ∀ u v, g.inner x (L u) (L v) = h.inner y u v)
    (ν : Qe (𝓡 (n + 1)) x)
    (hν : g.inner x ν ν = 1) (hνT : ∀ u, g.inner x ν (L u) = 0)
    (hR : ∀ u v w z, Dh.jW y u v w z =
      D.jW x (L u) (L v) (L w) (L z))
    (hzero : ∀ u v w,
      D.jW x ν u v w = 0 ∧ D.jW x u ν v w = 0 ∧
      D.jW x u v ν w = 0 ∧ D.jW x u v w ν = 0)
    {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ u v : Qe (𝓡 n) y, -K ≤ Dh.oH y u v) :
    ∀ u v : Qe (𝓡 (n + 1)) x, -K ≤ D.oH x u v := by
  classical
  let : Bundle.RiemannianBundle (Qe (𝓡 (n + 1)) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qe (𝓡 n) : S → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let b := h.orthonormalBasis y
  obtain ⟨B, hB0, hBi⟩ := kNP b L hL ν hν hνT (by
    change Module.finrank ℝ (Qa ℝ (Fin (n + 1))) =
      Fintype.card (Fin (Module.finrank ℝ (Qa ℝ (Fin n)))) + 1
    simp)
  have decompose (u : Qe (𝓡 (n + 1)) x) :
      ∃ a : Qe (𝓡 n) y, ∃ s : ℝ, u = L a + s • ν := by
    refine ⟨∑ i, (B.repr u (some i)) • b i, B.repr u none, ?_⟩
    have hh := B.sum_repr u
    rw [Fintype.sum_option, hB0] at hh
    simp_rw [hBi] at hh
    rw [map_sum]
    simp only [map_smul]
    exact hh.symm.trans (add_comm _ _)
  intro u v
  obtain ⟨a,s,rfl⟩ := decompose u
  obtain ⟨b,t,rfl⟩ := decompose v
  have z₁ := fun u v w => (hzero u v w).1
  have z₂ := fun u v w => (hzero u v w).2.1
  have z₃ := fun u v w => (hzero u v w).2.2.1
  have z₄ := fun u v w => (hzero u v w).2.2.2
  have kq :
      D.jW x (L a + s • ν) (L b + t • ν) (L a + s • ν) (L b + t • ν) =
        Dh.jW y a b a b := by
    simp only [D.ceb, D.cki,
      D.cx2, D.b8Z,
      D.bnX, D.bxr,
      D.bN8, D.bst,
      z₁, z₂, z₃, z₄, mul_zero, add_zero, hR]
  have hi (a b : Qe (𝓡 n) y) (s t : ℝ) :
      g.inner x (L a + s • ν) (L b + t • ν) = h.inner y a b + s*t := by
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
      hL, hν, hνT, g.symm x (L a) ν, mul_zero, mul_one, zero_add, add_zero]
    ring
  let Δ := h.inner y a a * h.inner y b b - (h.inner y a b)^2
  let Γ := g.inner x (L a + s • ν) (L a + s • ν) *
      g.inner x (L b + t • ν) (L b + t • ν) -
        (g.inner x (L a + s • ν) (L b + t • ν))^2
  have hΔ : 0 ≤ Δ := by
    have hcs := real_inner_mul_inner_self_le a b
    change h.inner y a b * h.inner y a b ≤ h.inner y a a * h.inner y b b at hcs
    dsimp [Δ]
    nlinarith
  have acM : Δ ≤ Γ := by
    have hn : 0 ≤ inner ℝ (t • a - s • b) (t • a - s • b) := real_inner_self_nonneg
    change 0 ≤ h.inner y (t • a - s • b) (t • a - s • b) at hn
    simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul,
      h.symm y b a] at hn
    dsimp [Δ, Γ]
    rw [hi, hi, hi]
    nlinarith only [hn]
  have hΓ : 0 ≤ Γ := hΔ.trans acM
  have jG : -K * Γ ≤ Dh.jW y a b a b := by
    rw [Dh.g7z]
    change -K * Γ ≤ Dh.oH y a b * Δ
    exact (mul_le_mul_of_nonpos_left acM (neg_nonpos.mpr hK)).trans
      (mul_le_mul_of_nonneg_right (hsec a b) hΔ)
  by_cases bsF : Γ = 0
  · have hz := D.gk2 x
      (L a + s • ν) (L b + t • ν) bsF
    rw [hz]
    linarith
  · unfold PoincareMT.aO.oH
    rw [kq]
    change -K ≤ Dh.jW y a b a b / Γ
    exact (le_div_iff₀ (lt_of_le_of_ne hΓ (Ne.symm bsF))).mpr jG
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle InnerProductSpace
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem cOk (D : aO g)
    (x : M) (c : ℝ)
    (hc : ∀ a b : Qe (𝓡 n) x,
      g.inner x a a = 1 → g.inner x b b = 1 → g.inner x a b = 0 →
        D.oH x a b = c)
    (u v : Qe (𝓡 n) x)
    (acN : g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 ≠ 0) :
    D.oH x u v = c := by
  let : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hu : u ≠ 0 := by
    rintro rfl
    simp at acN
  have huu : 0 < g.inner x u u := real_inner_self_pos.mpr hu
  let μ := g.inner x u v / g.inner x u u
  let z := v - μ • u
  have huz : g.inner x u z = 0 := by
    change g.inner x u (v - μ • u) = 0
    rw [map_sub, map_smul]
    change g.inner x u v - μ * g.inner x u u = 0
    dsimp [μ]
    rw [div_mul_cancel₀ _ huu.ne', sub_self]
  have hgz : g.inner x u u * g.inner x z z =
      g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 := by
    dsimp [z]
    simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul,
      g.symm x v u]
    dsimp [μ]
    field_simp
    ring
  have hz : z ≠ 0 := by
    intro hz
    apply acN
    rw [← hgz, hz]
    simp
  have hzz : 0 < g.inner x z z := real_inner_self_pos.mpr hz
  let a := (Real.sqrt (g.inner x u u))⁻¹
  let b := (Real.sqrt (g.inner x z z))⁻¹
  have ha : a * a * g.inner x u u = 1 := by
    dsimp [a]
    field_simp
    exact (Real.sq_sqrt huu.le).symm
  have hb : b * b * g.inner x z z = 1 := by
    dsimp [b]
    field_simp
    exact (Real.sq_sqrt hzz.le).symm
  have hpa : g.inner x (a • u) (a • u) = 1 := by
    simpa only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc] using ha
  have hqb : g.inner x (b • z) (b • z) = 1 := by
    simpa only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc] using hb
  have hpq : g.inner x (a • u) (b • z) = 0 := by
    simp only [map_smul, smul_apply, smul_eq_mul, huz, mul_zero]
  have hsec := hc (a • u) (b • z) hpa hqb hpq
  rw [oH, hpa, hqb, hpq] at hsec
  simp only [one_mul, zero_pow (by decide : 2 ≠ 0), sub_zero, div_one,
    bnX, bxr,
    bN8, bst] at hsec
  have hR : D.jW x u z u z = D.jW x u v u v := by
    dsimp [z]
    simp only [sub_eq_add_neg, ← neg_smul, cki,
      b8Z, bxr,
      bst, cec,
      cGe, mul_zero, add_zero]
  have hnum : D.jW x u v u v =
      c * (g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2) := by
    rw [← hR, ← hgz]
    calc
      D.jW x u z u z =
          (a * a * g.inner x u u) * (b * b * g.inner x z z) *
            D.jW x u z u z := by rw [ha, hb]; ring
      _ = (b * (a * (b * (a * D.jW x u z u z)))) *
          (g.inner x u u * g.inner x z z) := by ring
      _ = c * (g.inner x u u * g.inner x z z) := by rw [hsec]
  exact (div_eq_iff acN).mpr hnum
theorem eHF (D : aO g)
    (x : M) (c : ℝ)
    (hc : ∀ a b : Qe (𝓡 n) x,
      g.inner x a a * g.inner x b b - (g.inner x a b) ^ 2 ≠ 0 →
        D.oH x a b = c)
    (u v : Qe (𝓡 n) x) :
    D.e4 x u v = ((n : ℝ) - 1) * c * g.inner x u v := by
  let : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hsum := (g.orthonormalBasis x).sum_inner_mul_inner u v
  change (∑ i, g.inner x u (g.orthonormalBasis x i) *
    g.inner x (g.orthonormalBasis x i) v) = g.inner x u v at hsum
  have hunit (i) : g.inner x (g.orthonormalBasis x i) (g.orthonormalBasis x i) = 1 := by
    change inner ℝ (g.orthonormalBasis x i) (g.orthonormalBasis x i) = 1
    simp
  unfold e4
  simp_rw [D.kId x c hc, hunit, mul_one]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp_rw [mul_comm (g.inner x (g.orthonormalBasis x _) v)]
  rw [hsum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdim : Module.finrank ℝ (Qe (𝓡 n) x) = n := by
    simp [TangentSpace]
  rw [hdim]
  ring
theorem e9d (D : aO g)
    (x : M) (c : ℝ)
    (hc : ∀ a b : Qe (𝓡 n) x,
      g.inner x a a * g.inner x b b - (g.inner x a b) ^ 2 ≠ 0 →
        D.oH x a b = c) :
    D.aF x = (n : ℝ) * ((n : ℝ) - 1) * c := by
  let : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hunit (i) : g.inner x (g.orthonormalBasis x i) (g.orthonormalBasis x i) = 1 := by
    change inner ℝ (g.orthonormalBasis x i) (g.orthonormalBasis x i) = 1
    simp
  unfold aF
  simp_rw [D.eHF x c hc, hunit, mul_one]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdim : Module.finrank ℝ (Qe (𝓡 n) x) = n := by
    simp [TangentSpace]
  rw [hdim]
  ring
end PoincareMT.aO
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology BigOperators InnerProductSpace
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M] [T2Space M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
local instance (x : M) : FiniteDimensional ℝ (Qe (𝓡 n) x) := by
  unfold TangentSpace
  infer_instance
theorem odk (D : aO g) (p : M) :
    letI : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ (r : ℝ) (Y : Qe (𝓡 n) p → Qa ℝ (Fin n) → Qa ℝ (Fin n)),
      0 < r ∧ Metric.ball 0 r ⊆ cZf (n := n) p ∧
      (∀ v, Qm ℝ ∞ (Y v)) ∧
      (∀ v, aVB p (Y v) p = v) ∧
      (∀ v z, z ∈ Metric.ball 0 r → ∀ t ∈ Icc (-1 : ℝ) 1,
        Qr (fun s : ℝ => Y v (s • z))
          (-(D.cPH p (t • z) z (Y v (t • z)))) t) ∧
      ∃ P : (x : cZg (n := n) p r) →
          Qe (𝓡 n) p ≃ₗᵢ[ℝ] Qe (𝓡 n) x.1,
        (∀ x v, P x v = aVB p (Y v) x.1) ∧
        ∀ (k : ℕ) (T : (x : M) → aei (Qe (𝓡 n) x) k)
          (K : (x : M) → Set (aei (Qe (𝓡 n) x) k))
          (hT : vX (fun x v => T x v)),
          (K p).Nonempty → IsClosed (K p) → Convex ℝ (K p) →
          (∀ x : cZg (n := n) p r,
            aei.transport (P x) k '' K p = K x.1) →
          ∀ q : aei (Qe (𝓡 n) p) k × aei (Qe (𝓡 n) p) k,
            q ∈ Poincare.acI.bV7 (K p) →
            ⟪q.2, T p - q.1⟫_ℝ = Metric.infDist (T p) (K p) →
            IsLocalMax (fun x => Metric.infDist (T x) (K x)) p →
            ⟪q.2, D.dOl hT p⟫_ℝ ≤ 0 := by
  let : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨r, Y, hr, hrU, hY, oC, hpar, fO, kJ, P, hP⟩ :=
    D.hN8 p
  refine ⟨r, Y, hr, hrU, hY, oC, hpar, P, hP, ?_⟩
  intro k T K hT hne hclosed hconv hmap q hq aaD hmax
  let b := g.orthonormalBasis p
  let J := Fin k → Fin (Module.finrank ℝ (Qe (𝓡 n) p))
  let c : J → ℝ := fun a => q.2 (fun i => b (a i))
  let W : J → Fin k → (x : M) → Qe (𝓡 n) x :=
    fun a i => aVB p (Y (b (a i)))
  let f : M → ℝ := fun x => ∑ a : J, c a * T x (fun i => W a i x)
  have hW (a : J) (i : Fin k) :
      Qi (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (W a i))
        (cZg (n := n) p r) := by
    intro x hx
    exact (dlC p (hY _).contDiffAt hx.1).contMDiffWithinAt
  have hfp : f p = ⟪q.2, T p⟫_ℝ := by
    rw [aei.gqE b]
    simp only [f, c, W, oC]
    rfl
  have hfy (x : cZg (n := n) p r) :
      f x.1 = ⟪aei.transport (P x) k q.2, T x.1⟫_ℝ := by
    rw [aei.tAb b]
    simp only [hP]
    rfl
  have tAc : IsLocalMax f p := by
    filter_upwards [(fcm (n := n) p r).mem_nhds
      (fco (n := n) p hr), hmax]
      with x hx hdist
    have hsupport := Poincare.acI.tAd
      hne hclosed hconv (aei.transport (P ⟨x, hx⟩) k) (hmap ⟨x, hx⟩) hq (T x)
    rw [inner_sub_right, (aei.transport (P ⟨x, hx⟩) k).inner_map_map,
      ← hfy ⟨x, hx⟩] at hsupport
    rw [inner_sub_right, ← hfp] at aaD
    linarith
  have hsign := D.odl hT c W
    (fcm (n := n) p r) hW (fco (n := n) p hr)
    (fun a i v => fO (b (a i)) v)
    (fun a i v => kJ (b (a i)) v) tAc
  rw [aei.gqE b]
  simpa only [hN9, c, W, oC] using hsign
end PoincareMT.aO
end
end
section
attribute [local instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
set_option backward.isDefEq.respectTransparency false
open Bundle
open scoped Manifold ContDiff Bundle Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qc X]
theorem zpC (A : apE n X) :
    letI := aHZ A
    letI : Qh (gI n) ∞ X := cKK A
    letI := bUu A
    letI := b7f A
    letI := cvK A
    letI := drK A
    Qn ((gI n).prod 𝓘(ℝ, ahC n))
      ((gI n).prod (𝓡 n)) ∞
      (fun v : TangentBundle (gI n) X ↦
        TotalSpace.mk' (Qa ℝ (Fin n))
          (E := fun p ↦ bDE A p) v.proj
          (iGl A v.proj v.2)) := by
  let := aHZ A
  let : Qh (gI n) ∞ X := cKK A
  let := bUu A
  let := b7f A
  let := cvK A
  let := drK A
  apply (qlA A _).mpr
  have hid : Qn ((gI n).prod 𝓘(ℝ, ahC n))
      ((gI n).prod 𝓘(ℝ, ahC n)) ∞
      (fun v : TangentBundle (gI n) X ↦
        TotalSpace.mk' (ahC n) v.proj v.2) := contMDiff_id
  have hdt : Qn ((gI n).prod 𝓘(ℝ, ahC n)) 𝓘(ℝ) ∞
      (fun v : TangentBundle (gI n) X ↦
        mfderiv (gI n) 𝓘(ℝ) A.time v.proj v.2) :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp
      ((j4y A).contMDiff_tangentMap (m := ∞) (by simp))
  have bvj : Qn ((gI n).prod 𝓘(ℝ, ahC n))
      ((gI n).prod 𝓘(ℝ, ahC n)) ∞
      (fun v : TangentBundle (gI n) X ↦
        TotalSpace.mk' (ahC n) v.proj (ezk A v.proj)) :=
    (qk0 A).comp
      (contMDiff_proj (Qe (gI n) : X → Type _))
  exact zqs hid (zqt hdt bvj)
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
set_option backward.isDefEq.respectTransparency false
open Bundle
open scoped Manifold ContDiff Bundle Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qc X]
noncomputable def zqT (A : apE n X) (t : ℝ) :
    letI := bhP A t
    TangentBundle (𝓡 n) (bes A.time t) →
      TotalSpace (Qa ℝ (Fin n)) (fun p ↦ bDE A p) :=
  letI := bhP A t
  fun v ↦ TotalSpace.mk' (Qa ℝ (Fin n)) v.proj.val
    (c3F A t v.proj v.2)
theorem qlI (A : apE n X) (t : ℝ) :
    letI := aHZ A
    letI : Qh (gI n) ∞ X := cKK A
    letI := bhP A t
    letI : Qh (𝓡 n) ∞ (bes A.time t) := f2q A t
    letI := bUu A
    letI := b7f A
    letI := cvK A
    letI := drK A
    Qn ((𝓡 n).prod (𝓡 n)) ((gI n).prod (𝓡 n)) ∞
      (zqT A t) := by
  let := aHZ A
  let : Qh (gI n) ∞ X := cKK A
  let := bhP A t
  let : Qh (𝓡 n) ∞ (bes A.time t) := f2q A t
  let := bUu A
  let := b7f A
  let := cvK A
  let := drK A
  apply (qlA A _).mpr
  have h := (fqs A t).contMDiff_tangentMap (m := ∞) (by simp)
  apply h.congr
  intro v
  apply TotalSpace.ext
  · rfl
  · exact heq_of_eq (gNn A t v.proj v.2)
theorem zqU (A : apE n X) (t : ℝ)
    (p : bes A.time t) :
    letI := aHZ A
    letI := bhP A t
    Function.Injective
      (mfderiv (𝓡 n) (gI n) (Subtype.val : bes A.time t → X) p) := by
  let := aHZ A
  let := bhP A t
  intro v w h
  apply (c3F A t p).injective
  apply Subtype.ext
  simpa only [gNn] using h
end Poincare.l9.Realization
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
structure moG
    {M : Type u} [Qc M] [Qj M] [Qo M]
    [Qg (Qa ℝ (Fin 3)) M]
    [Qh (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M]
    {N : aPs (M := M)}
    (I : bf9 N) (C : f2y I) where
  zt9 : ∀ j : Fin C.gNv,
    (a13 I C.cil (C.cim j).1).conclusion.kind
      (C.cim j).2.1 = .f2z
  iGB : ∀ j : Fin C.gNv,
    Diffeomorph (𝓡 3) (𝓡 3) (C.pieces j).carrier aBi ∞
end PoincareMT
end
section
noncomputable section
open CategoryTheory HomologicalComplex Set Metric Topology
open Poincare.Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Topology.a41
theorem ac5K
    {M : Type u} [Qc M] [T2Space M]
    [Qg (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
    (S : dFB (M := M)) :
    ¬ IsPreconnected (range S.sphere)ᶜ := by
  classical
  intro hconn
  obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty
    (E := EuclideanSpace ℝ (Fin 3)) (x := 0) (r := 1) |>.mpr (by norm_num)
  let x0 : aZ := ⟨x, hx⟩
  let E := ULift.{u} (Qa ℝ (Fin 2))
  obtain ⟨e, hx0, he0, sO⟩ := ac6j S x0
  have h0 : (0 : E × ℝ) ∈ e.target := he0 ▸ e.map_source hx0
  obtain ⟨r, hr, hKt⟩ := e.ac6k h0
  let D := closedBall (0 : E) r
  let K := D ×ˢ Icc (-r) r
  let KX := e.symm '' K
  let L := KXᶜ
  let S0 := range S.sphere
  let A := S0 ∪ L
  let Q : Set (E × ℝ) := {z | z.2 = 0} ∪ Kᶜ
  let U := e.target
  let AV : Set U := (Subtype.val : U → E × ℝ) ⁻¹' Q
  let LV : Set U := (Subtype.val : U → E × ℝ) ⁻¹' Kᶜ
  let f : C(U, M) := ⟨fun z => e.symm z, e.symm.continuousOn.domRestrict⟩
  let g : C(U, E × ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hf : IsOpenEmbedding f := e.symm.isOpenEmbedding_restrict
  have hg : IsOpenEmbedding g := e.open_target.isOpenEmbedding_subtypeVal
  have hD : Qk D := isCompact_closedBall _ _
  have hK : Qk K := hD.prod isCompact_Icc
  have hconv : Convex ℝ K := (convex_closedBall (0 : E) r).prod (convex_Icc (-r) r)
  have hKX : Qk KX := hK.image_of_continuousOn (e.symm.continuousOn.mono hKt)
  have kwb : KX ⊆ range f := by
    rintro y ⟨z, hz, rfl⟩
    exact ⟨⟨z, hKt hz⟩, rfl⟩
  have nmP : K ⊆ range g := fun z hz => ⟨⟨z, hKt hz⟩, rfl⟩
  have hKmem (z : U) : f z ∈ KX ↔ z.val ∈ K := by
    constructor
    · rintro ⟨w, hw, heq⟩
      exact (e.symm.injOn (hKt hw) z.property heq) ▸ hw
    · exact fun hz => ⟨z.val, hz, rfl⟩
  have hfL (z : U) : z ∈ LV ↔ f z ∈ L := (not_congr (hKmem z)).symm
  have hfA (z : U) : z ∈ AV ↔ f z ∈ A := by
    have hs : f z ∈ S0 ↔ z.val.2 = 0 := by
      change e.symm z.val ∈ range S.sphere ↔ z.val.2 = 0
      simpa only [e.right_inv z.property] using
        sO (e.symm z.val) (e.map_target z.property)
    exact or_congr hs.symm (hfL z)
  have hSA : S0 ⊆ A := subset_union_left
  have hLA : L ⊆ A := subset_union_right
  have nmU : LV ⊆ AV := fun _ hz => Or.inr hz
  obtain ⟨alpha, aal⟩ := ac6f S 2 (by decide)
    (gfK S)
  let beta := homologyMap (aAK hSA) 3 alpha
  let F := homologyMap (aqg f (fun z hz => (hfA z).mp hz)) 3
  let : IsIso F := i5b f hf hfA
    hKX.isClosed kwb subset_union_right 3
  obtain ⟨b, hb⟩ := (asIso F).toLinearEquiv.surjective beta
  change F b = beta at hb
  let G := homologyMap (aqg g (A := AV) (B := Q) (fun _ hz => hz)) 3
  let a := G b
  let c := r / 2
  have hc : 0 < c := half_pos hr
  have h0D : (0 : E) ∈ D := mem_closedBall_self hr.le
  have hp : ((0 : E), c) ∈ K := ⟨h0D, by dsimp [c]; constructor <;> linarith⟩
  have hm : ((0 : E), -c) ∈ K := ⟨h0D, by dsimp [c]; constructor <;> linarith⟩
  let p : U := ⟨(0, c), hKt hp⟩
  let m : U := ⟨(0, -c), hKt hm⟩
  have hQp : Q ⊆ ({g p}ᶜ : Set (E × ℝ)) := subset_compl_singleton_iff.mpr (by
    rintro (hz | hz)
    · exact (ne_of_gt hc) hz
    · exact hz hp)
  have hQm : Q ⊆ ({g m}ᶜ : Set (E × ℝ)) := subset_compl_singleton_iff.mpr (by
    rintro (hz | hz)
    · exact (neg_ne_zero.mpr (ne_of_gt hc)) hz
    · exact hz hm)
  have hAp : A ⊆ ({f p}ᶜ : Set M) :=
    subset_compl_singleton_iff.mpr (fun hz => hQp ((hfA p).mpr hz) rfl)
  have hAm : A ⊆ ({f m}ᶜ : Set M) :=
    subset_compl_singleton_iff.mpr (fun hz => hQm ((hfA m).mpr hz) rfl)
  have hpoint (z : U) (hQz : Q ⊆ ({g z}ᶜ : Set (E × ℝ)))
      (hAz : A ⊆ ({f z}ᶜ : Set M)) :
      Even (homologyMap (aAK hQz) 3 a) ↔
        Even (homologyMap (aAK (hSA.trans hAz)) 3 alpha) := by
    have hVz : AV ⊆ ({z}ᶜ : Set U) :=
      subset_compl_singleton_iff.mpr (fun hz => hQz hz rfl)
    have hfp := rOB f hf
      (fun y hy => (hfA y).mp hy) z hVz hAz 3 b
    have hgp := rOB g hg
      (A := AV) (B := Q) (fun _ hy => hy) z hVz hQz 3 b
    change Even (homologyMap (aAK hAz) 3 (F b)) ↔ _ at hfp
    rw [hb] at hfp
    have hcomp : homologyMap (aAK hSA) 3 ≫
        homologyMap (aAK hAz) 3 =
        homologyMap (aAK (hSA.trans hAz)) 3 := by
      rw [← homologyMap_comp, g0K]
    have ac6l : Even (homologyMap (aAK hAz) 3 beta) ↔
        Even (homologyMap (aAK (hSA.trans hAz)) 3 alpha) := by
      change Even ((homologyMap (aAK hSA) 3 ≫
        homologyMap (aAK hAz) 3) alpha) ↔ _
      rw [hcomp]
    exact hgp.trans (hfp.symm.trans ac6l)
  have hpar : Even (homologyMap (aAK hQp) 3 a) ↔
      Even (homologyMap (aAK hQm) 3 a) :=
    (hpoint p hQp hAp).trans
      ((ac56 S0 hconn alpha
        (hSA.trans hAp) (hSA.trans hAm)).trans (hpoint m hQm hAm).symm)
  have hdim : Module.finrank ℝ (E × ℝ) = 3 := by simp [E, Module.finrank_prod]
  obtain ⟨ep⟩ := rOA hdim ((0 : E), c)
  obtain ⟨em⟩ := rOA hdim ((0 : E), -c)
  have oq : Even (cNf Q Kᶜ subset_union_right 2 a) := by
    apply ac6m K hK hconv c hc hp hm 2 ep em a
    let T := homologyMap (aAK
      (fzx K c hc hp hm)) 3
    let rp := ahH
      (subset_union_left : ({((0 : E), c)} : Set (E × ℝ)) ⊆ {(0, c)} ∪ {(0, -c)}) 3
    let rm := ahH
      (subset_union_right : ({((0 : E), -c)} : Set (E × ℝ)) ⊆ {(0, c)} ∪ {(0, -c)}) 3
    have edk : T ≫ rp = homologyMap (aAK hQp) 3 := by
      change homologyMap (aAK _) 3 ≫
        homologyMap (aAK _) 3 = _
      rw [← homologyMap_comp, g0K]
    have ac6n : T ≫ rm = homologyMap (aAK hQm) 3 := by
      change homologyMap (aAK _) 3 ≫
        homologyMap (aAK _) 3 = _
      rw [← homologyMap_comp, g0K]
    change Even ((T ≫ rp) a) ↔ Even ((T ≫ rm) a)
    rw [edk, ac6n]
    exact hpar
  have hlocal : Even (cNf AV LV nmU 2 b) :=
    (rOC g hg nmU subset_union_right
      (fun _ => Iff.rfl) (fun _ => Iff.rfl) hK.isClosed nmP Subset.rfl 2 b).mp oq
  have ahv := (rOC f hf nmU hLA hfA hfL
    hKX.isClosed kwb Subset.rfl 2 b).mpr hlocal
  change Even (cNf A L hLA 2 (F b)) at ahv
  rw [hb] at ahv
  have hxK : S.sphere x0 ∈ KX := by
    refine ⟨0, ⟨h0D, neg_nonpos.mpr hr.le, hr.le⟩, ?_⟩
    rw [← he0, e.left_inv hx0]
  let sx : range S.sphere := ⟨S.sphere x0, mem_range_self x0⟩
  have hj := ac5T S0 e sO D hD r hr hKt 2
  exact ac6d S hSA hLA sx (fun hz => hz hxK)
    alpha aal hj ahv
end PoincareMT.Topology.a41
end
end
section
open Poincare.Manifold.kG.Plane
open Set
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qb E] [Qf ℝ E]
  [FiniteDimensional ℝ E]
private theorem i7s {n d : ℕ}
    (p : Polygon E (n + 2)) (X : E →ₗ[ℝ] ℝ)
    (hLR : X (p 0) < X (p (Fin.last (n + 1))))
    (hX : ∀ i, i ≠ 0 → i ≠ Fin.last (n + 1) →
      X (p 0) < X (p i) ∧ X (p i) < X (p (Fin.last (n + 1))))
    (s : Polygon E d) (hd : 0 < d)
    (hv : ∀ i, ∃ j, j ≠ 0 ∧ j ≠ Fin.last (n + 1) ∧ s i = p j) :
    p 0 ∈ aHy s ∧ p (Fin.last (n + 1)) ∈ aHy s := by
  classical
  let Xc : E →L[ℝ] ℝ := X.toContinuousLinearMap
  let y := p (Fin.last (n + 1)) - p 0
  have hy : Xc y ≠ 0 := by
    change X (p (Fin.last (n + 1)) - p 0) ≠ 0
    rw [map_sub]
    exact ne_of_gt (sub_pos.mpr hLR)
  have hsurj : Function.Surjective Xc := by
    intro t
    refine ⟨(t / Xc y) • y, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hy]
  have hneg : Function.Surjective (-Xc) := by
    intro t
    obtain ⟨x, hx⟩ := hsurj (-t)
    refine ⟨x, ?_⟩
    change -(Xc x) = t
    rw [hx, neg_neg]
  have hbound (L : E →L[ℝ] ℝ) (hL : Function.Surjective L) (x : E)
      (hx : ∀ i, L x < L (s i)) : x ∈ aHy s := by
    have huniv : (Finset.univ : Finset (Fin d)).Nonempty :=
      ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
      (fun i => L (s i)) huniv
    exact j60 s L hL (L (s j))
      (fun i => hj i (Finset.mem_univ i)) (hx j)
  constructor
  · apply hbound Xc hsurj
    intro i
    obtain ⟨j, hj0, hjl, hj⟩ := hv i
    rw [hj]
    exact (hX j hj0 hjl).1
  · apply hbound (-Xc) hneg
    intro i
    obtain ⟨j, hj0, hjl, hj⟩ := hv i
    rw [hj]
    exact neg_lt_neg (hX j hj0 hjl).2
omit [FiniteDimensional ℝ E] in
private theorem kyn {n ell : ℕ}
    (p : Polygon E (n + 2)) (a b : Fin (n + 2))
    (ha0 : a ≠ 0) (hal : a ≠ Fin.last (n + 1))
    (hb0 : b ≠ 0) (hbl : b ≠ Fin.last (n + 1))
    (hlen : ell + 1 = Nat.dist a.val b.val) (q : Polygon E (ell + 2))
    (aeu : ∀ j : Fin (ell + 2), q j = anj p
      (if a < b then (a.val : ℝ) + j.val else (a.val : ℝ) - j.val)) :
    ∀ j, ∃ i, i ≠ 0 ∧ i ≠ Fin.last (n + 1) ∧ q j = p i := by
  have hinc (h : a < b) : a.val + (ell + 1) = b.val := by
    rw [Nat.dist_eq_sub_of_le (show a.val ≤ b.val from h.le)] at hlen
    omega
  have hdec (h : ¬ a < b) : b.val + (ell + 1) = a.val := by
    rw [Nat.dist_eq_sub_of_le_right (show b.val ≤ a.val from le_of_not_gt h)] at hlen
    omega
  let f : Fin (ell + 2) → Fin (n + 2) := fun j =>
    ⟨if a < b then a.val + j.val else a.val - j.val, by
      split_ifs with h
      · have := hinc h
        omega
      · have := hdec h
        omega⟩
  have hqf (j : Fin (ell + 2)) : q j = p (f j) := by
    rw [aeu j, ← bsb p (f j)]
    congr 1
    by_cases h : a < b
    · simp only [f, if_pos h, Nat.cast_add]
    · have hj : j.val ≤ a.val := by have := hdec h; omega
      simp only [f, if_neg h, Nat.cast_sub hj]
  have hapos : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha0 (Fin.ext h))
  have hbpos : 0 < b.val := Nat.pos_of_ne_zero (fun h => hb0 (Fin.ext h))
  have halt : a.val < n + 1 := Fin.lt_last_iff_ne_last.mpr hal
  have fMj : b.val < n + 1 := Fin.lt_last_iff_ne_last.mpr hbl
  intro j
  have hbounds : 0 < (f j).val ∧ (f j).val < n + 1 := by
    by_cases h : a < b
    · have := hinc h
      simp only [f, if_pos h]
      constructor <;> omega
    · have := hdec h
      simp only [f, if_neg h]
      constructor <;> omega
  refine ⟨f j, ?_, ?_, hqf j⟩
  · intro hz
    have := congrArg Fin.val hz
    simp only [Fin.val_zero] at this
    omega
  · intro hl
    have := congrArg Fin.val hl
    simp only [Fin.val_last] at this
    omega
omit [FiniteDimensional ℝ E] in
private theorem adpR {n k : ℕ}
    (_hdim : Module.finrank ℝ E = 2)
    {p : Polygon E (n + 2)} (hp : aq8 p)
    (hk : 2 ≤ k) (u : Fin (n + 2))
    (cT : Fin (k + 1) ↪ Fin (n + 2))
    (_hcT0 : cT 0 = u)
    (adpS : ∀ i, cT i ≠ 0 ∧ cT i ≠ Fin.last (n + 1))
    (hadj : cT (Fin.last k) = (finRotate (n + 2)).symm (cT 0) ∨
      cT (Fin.last k) = finRotate (n + 2) (cT 0))
    (diy : (if cT (Fin.last k) = (finRotate (n + 2)).symm (cT 0)
      then finRotate (n + 2) (cT 0) else (finRotate (n + 2)).symm (cT 0)) ∉ range cT)
    (g : Fin (n + 2) → Fin (n + 2))
    (rVH : ∀ i : Fin k, cT i.succ = g (cT i.castSucc))
    (rVI : ∀ i : Fin k,
      cT i.castSucc ≠ 0 ∧ cT i.castSucc ≠ Fin.last (n + 1) ∧
        ¬ bde p (cT i.castSucc))
    (dms : ∀ x : Fin (n + 2),
      x ≠ 0 → x ≠ Fin.last (n + 1) → ¬ bde p x →
      ∃ f : E ≃ᴬ[ℝ] (ℝ × ℝ),
        f (p x) = (0, 0) ∧
        f (p ((finRotate (n + 2)).symm x)) = (1, 0) ∧
        f (p (finRotate (n + 2) x)) = (0, 1) ∧
        g x ≠ 0 ∧ g x ≠ Fin.last (n + 1) ∧ g x ≠ x ∧
        g x ≠ (finRotate (n + 2)).symm x ∧ g x ≠ finRotate (n + 2) x ∧
        f (p (g x)) ∈ aFX ∧
        0 < (f (p (g x))).1 ∧ 0 < (f (p (g x))).2 ∧
        (∀ l, l ≠ x → l ≠ (finRotate (n + 2)).symm x →
          l ≠ finRotate (n + 2) x → f (p l) ∈ aFX →
          (f (p (g x))).1 + (f (p (g x))).2 ≤
            (f (p l)).1 + (f (p l)).2) ∧
        Disjoint (openSegment ℝ (p x) (p (g x))) (aul p))
    (cdN : ∀ j : Fin k,
      Disjoint (openSegment ℝ (p (cT j.castSucc)) (p (cT j.succ)))
        (aul p))
    (hinc : ∀ i j : Fin k, i ≠ j →
      segment ℝ (p (cT i.castSucc)) (p (cT i.succ)) ∩
          segment ℝ (p (cT j.castSucc)) (p (cT j.succ)) =
        {p (cT i.castSucc), p (cT i.succ)} ∩
          {p (cT j.castSucc), p (cT j.succ)}) :
    ∀ i : Fin (k + 1), i ≠ 0 → i ≠ Fin.last k →
      ∃ ε : ℝ, 0 < ε ∧ ∃ W A B : Set E,
        IsOpen W ∧ p (cT i) ∈ W ∧
        IsPreconnected A ∧ IsPreconnected B ∧
        A ∪ B = W \ (Polygon.mk (fun j => p (cT j))).boundary ℝ ∧
        (∀ t ∈ Ioo 0 ε, AffineMap.lineMap (p (cT i))
          (p ((finRotate (n + 2)).symm (cT i))) t ∈ A) ∧
        (∀ t ∈ Ioo 0 ε, AffineMap.lineMap (p (cT i))
          (p (finRotate (n + 2) (cT i))) t ∈ B) := by
  classical
  obtain ⟨hr, u6, _, _, _, _⟩ :=
    hp.rVp hk cT adpS hadj diy cdN hinc
  let r : Polygon E (k + 1) := ⟨fun j => p (cT j)⟩
  have hri (j : Fin (k + 1)) : r j = p (cT j) := rfl
  intro i hi0 c0s
  have afCV : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))
  have hi_lt : i.val < k := Fin.lt_last_iff_ne_last.mpr c0s
  let a0 : Fin k := ⟨i.val - 1, by omega⟩
  let b0 : Fin k := ⟨i.val, hi_lt⟩
  have kyo : b0.castSucc = i := by
    apply Fin.ext
    rfl
  have nsP : a0.succ = i := by
    apply Fin.ext
    dsimp [a0]
    omega
  have adpT : b0.succ = ⟨i.val + 1, by omega⟩ := by
    apply Fin.ext
    rfl
  let ipV : Fin (k + 1) := a0.castSucc
  let kyp : Fin (k + 1) := b0.succ
  let i7t : Fin (k + 1) := (finRotate (k + 1)).symm i
  have adpU : i7t = ipV := by
    apply (finRotate (k + 1)).injective
    rw [Equiv.apply_symm_apply]
    calc
      i = a0.succ := nsP.symm
      _ = finRotate (k + 1) a0.castSucc := by
        symm
        apply finRotate_of_lt
        exact a0.isLt
  have hgl : g (cT ipV) = cT i := by
    have hh := rVH a0
    rw [nsP] at hh
    exact hh.symm
  have hgk : g (cT i) = cT kyp := by
    have hh := rVH b0
    rw [kyo, adpT] at hh
    exact hh.symm
  have hlB := rVI a0
  have hkB := rVI b0
  have hl0 : cT ipV ≠ 0 := by simpa [ipV] using hlB.1
  have hll : cT ipV ≠ Fin.last (n + 1) := by simpa [ipV] using hlB.2.1
  have rVJ : cT i ≠ 0 := by simpa [kyo] using hkB.1
  have rVK : cT i ≠ Fin.last (n + 1) := by simpa [kyo] using hkB.2.1
  have hla := dms (cT ipV) hl0 hll hlB.2.2
  rw [hgl] at hla
  obtain ⟨F, hFl, hFp, hFs, h0, hlast, hne, hpred, hsucc, hT,
    c8y, dlf, hmin, _⟩ := hla
  have ju := hp.nsr (cT ipV) (cT i) F
    hl0 hll h0 hlast hFl hFp hFs hne hpred hsucc hT hmin
  let H : E →ᵃ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).toAffineMap.comp
      F.toAffineEquiv.toAffineMap
  have hHl : H (p (cT ipV)) < H (p (cT i)) := by
    change (F (p (cT ipV))).1 + (F (p (cT ipV))).2 <
      (F (p (cT i))).1 + (F (p (cT i))).2
    rw [hFl]
    simpa only [Prod.fst, Prod.snd, zero_add] using add_pos c8y dlf
  have hka := dms (cT i) rVJ rVK hkB.2.2
  rw [hgk] at hka
  obtain ⟨f, hfk, hfp, hfs, _, _, _, _, _, _, nsB, nsC, _⟩ := hka
  obtain ⟨U, hU, hiU, hUeq⟩ := gOj
    (fun a : Fin (k + 1) => r.edgeSet ℝ a)
    (fun a => (eYH r a).isClosed) {i7t, i} (r i) (by
      intro a ha
      rcases (hr.aVV i a).mp ha with hh | hh
      · exact Or.inr hh.symm
      · left
        apply (finRotate (k + 1)).injective
        exact hh.symm.trans ((finRotate (k + 1)).apply_symm_apply i).symm)
  have i7n : r.edgeSet ℝ i7t = segment ℝ (p (cT i)) (p (cT ipV)) := by
    calc
      r.edgeSet ℝ i7t = r.edgeSet ℝ ipV := by rw [adpU]
      _ = r.edgeSet ℝ a0.castSucc := by rfl
      _ = segment ℝ (p (cT a0.castSucc)) (p (cT a0.succ)) := u6 a0
      _ = segment ℝ (p (cT i)) (p (cT ipV)) := by
        rw [nsP, segment_symm]
  have i7o : r.edgeSet ℝ i = segment ℝ (p (cT i)) (p (cT kyp)) := by
    rw [← kyo, u6 b0]
  have c3u (x : E) (hx : x ∈ U) :
      x ∈ r.boundary ℝ ↔
        x ∈ segment ℝ (p (cT i)) (p (cT ipV)) ∪
          segment ℝ (p (cT i)) (p (cT kyp)) := by
    have hh := hUeq x hx
    change x ∈ r.boundary ℝ ↔ _ at hh
    rw [hh]
    constructor
    · rintro ⟨a, ha, hxa⟩
      rcases ha with rfl | rfl
      · exact Or.inl (i7n ▸ hxa)
      · exact Or.inr (i7o ▸ hxa)
    · rintro (hx' | hx')
      · exact ⟨i7t, Or.inl rfl, i7n.symm ▸ hx'⟩
      · exact ⟨i, Or.inr rfl, i7o.symm ▸ hx'⟩
  obtain ⟨e, rho, eps, _, _, _, _, _, _, _, oQ, _, hW, hkW, _, _,
      hCm, hCp, _, hcover, _, _, _, _, _, _, _, _, _, bAh⟩ :=
    rVg hp (cT i) (cT ipV) (cT kyp)
      rVJ rVK f H hfk hfp hfs ⟨nsB, nsC⟩ hHl ju.1 ju.2
      (r.boundary ℝ) U univ hU (hri i ▸ hiU) c3u isOpen_univ (mem_univ _)
  refine ⟨eps, oQ, e ⁻¹' (Ioo (-rho) rho ×ˢ Ioo (-rho) rho),
    e ⁻¹' (Ioo (-rho) rho ×ˢ Ioo 0 rho),
    e ⁻¹' (Ioo (-rho) rho ×ˢ Ioo (-rho) 0), hW,
    (hri i).symm ▸ hkW, hCp.isPreconnected, hCm.isPreconnected, ?_, ?_, ?_⟩
  · rw [union_comm]
    exact hcover
  · intro t ht
    rw [hri]
    exact (bAh t ht).1
  · intro t ht
    rw [hri]
    exact (bAh t ht).2.1
theorem aq8.rUB
    {n : ℕ} {p : Polygon E (n + 2)} (hp : aq8 p)
    (hdim : Module.finrank ℝ E = 2) (X : E →ₗ[ℝ] ℝ)
    (hLR : X (p 0) < X (p (Fin.last (n + 1))))
    (hX : ∀ i, i ≠ 0 → i ≠ Fin.last (n + 1) →
      X (p 0) < X (p i) ∧ X (p i) < X (p (Fin.last (n + 1))))
    (u : Fin (n + 2)) (hu0 : u ≠ 0) (hul : u ≠ Fin.last (n + 1))
    (kyk : ¬ bde p u) :
    ∃ i, bde p i ∧
      i ≠ (finRotate (n + 2)).symm u ∧ i ≠ finRotate (n + 2) u := by
  classical
  obtain ⟨ei, ej, hei, hej, hep, hes, _⟩ :=
    b8o u hu0 hul
  have hup : u ≠ (finRotate (n + 2)).symm u := by
    rw [← hep, ← hei]
    intro hh
    have hv := congrArg Fin.val hh
    simp only [Fin.val_succ, Fin.val_castSucc] at hv
    omega
  have hus : u ≠ finRotate (n + 2) u := by
    rw [← hes, ← hej]
    intro hh
    have hv := congrArg Fin.val hh
    simp only [Fin.val_succ, Fin.val_castSucc] at hv
    omega
  have hps : (finRotate (n + 2)).symm u ≠ finRotate (n + 2) u := by
    intro hh
    have hv := congrArg Fin.val (hep.trans (hh.trans hes.symm))
    have hu := congrArg Fin.val (hei.trans hej.symm)
    simp only [Fin.val_succ, Fin.val_castSucc] at hv hu
    omega
  by_cases had : bde p u
  · exact ⟨u, had, hup, hus⟩
  obtain ⟨g, N, hout, dms, h1, h2, cdN, hinc, hN, hact, hinj,
      cMc, ae3⟩ :=
    hp.adoD hdim X hLR hX u hu0 hul kyk
  let v (t : ℕ) := g^[t] u
  rcases ae3 with ⟨bqV, rVL⟩ | hC
  · exact ⟨v N, bqV, rVL.1, rVL.2.1⟩
  rcases hC with
    ⟨hterm, htwo, e3l, cT, hcT, ekS, rVM, i7u, g1B,
      hcA, hcw⟩ | ⟨j, lZ⟩
  · let r : Polygon E (N + 1) := ⟨fun i => p (cT i)⟩
    have nsQ (i : Fin N) : cT i.castSucc ∈
        {k : Fin (n + 2) | k ≠ 0 ∧ k ≠ Fin.last (n + 1) ∧
          ¬ bde p k} := by
      simpa only [Set.mem_ofPred_eq] using (hcA i).1
    have nsR (i : Fin N) :
        Disjoint (openSegment ℝ (p (cT i.castSucc)) (p (cT i.succ)))
          (aul p) := by
      simpa only [i7u i] using cdN (cT i.castSucc) (hcA i).1
    have kyq (i j : Fin N) (hij : i ≠ j) :
        segment ℝ (p (cT i.castSucc)) (p (cT i.succ)) ∩
            segment ℝ (p (cT j.castSucc)) (p (cT j.succ)) =
          {p (cT i.castSucc), p (cT i.succ)} ∩
            {p (cT j.castSucc), p (cT j.succ)} := by
      have hne : cT i.castSucc ≠ cT j.castSucc := by
        intro hh
        have heq := cT.injective hh
        apply hij
        apply Fin.ext
        simpa only [Fin.val_castSucc] using congrArg Fin.val heq
      simpa only [i7u i, i7u j] using
        hinc (cT i.castSucc) (hcA i).1 (cT j.castSucc) (hcA j).1 hne
    have er7 : cT (Fin.last N) = (finRotate (n + 2)).symm (cT 0) ∨
        cT (Fin.last N) = finRotate (n + 2) (cT 0) := by
      rw [rVM, ekS]
      exact hterm
    have nsS : (if cT (Fin.last N) = (finRotate (n + 2)).symm (cT 0)
        then finRotate (n + 2) (cT 0) else (finRotate (n + 2)).symm (cT 0)) ∉
        range cT := by
      simpa only [rVM, ekS] using hcw
    obtain ⟨hr, cLR, afCW, eiZ, adpV, hfree⟩ :=
      hp.rVp htwo cT g1B er7 nsS nsR kyq
    have j6 := i7s p X hLR hX r (by omega)
      (fun i => ⟨cT i, (g1B i).1, (g1B i).2, rfl⟩)
    have kVL := adpR hdim hp htwo u cT ekS g1B
      er7 nsS g i7u
      (fun i => by
        exact ⟨(nsQ i).1, (nsQ i).2.1, (nsQ i).2.2⟩)
      (fun x hx0 hxl had => dms x ⟨hx0, hxl, had⟩)
      nsR kyq
    have huB : u ∈ {k : Fin (n + 2) | k ≠ 0 ∧ k ≠ Fin.last (n + 1) ∧
        ¬ bde p k} := ⟨hu0, hul, kyk⟩
    obtain ⟨f, hf0, hfp, hfs, _, _, _, _, _, _, adpW, adpX, _⟩ :=
      dms u huB
    have jOq : cT ⟨1, by omega⟩ = g u := by
      have hh := i7u (⟨0, by omega⟩ : Fin N)
      have adpY : (⟨0, by omega⟩ : Fin N).succ = ⟨1, by omega⟩ := by
        apply Fin.ext
        rfl
      have adpZ : (⟨0, by omega⟩ : Fin N).castSucc = (0 : Fin (N + 1)) := by
        apply Fin.ext
        rfl
      rw [adpY, adpZ, ekS] at hh
      exact hh
    have hf0' : f (p (cT 0)) = (0, 0) := by
      rw [ekS]
      exact hf0
    have eAD : f (p ((finRotate (n + 2)).symm (cT 0))) = (1, 0) := by
      rw [ekS]
      exact hfp
    have hfs' : f (p (finRotate (n + 2) (cT 0))) = (0, 1) := by
      rw [ekS]
      exact hfs
    have hfpos : 0 < (f (p (cT ⟨1, by omega⟩))).1 ∧
        0 < (f (p (cT ⟨1, by omega⟩))).2 := by
      rw [jOq]
      exact ⟨adpW, adpX⟩
    obtain ⟨j, hjpos, hS, nZ, hw, hv, adp0, ell, q, hlen, bFs,
      hq0, hq1, hqv, adp1, cy0, etR⟩ :=
      hp.adou hdim htwo cT g1B er7 nsS
        f hf0' eAD hfs' hfpos hr adpV j6.1 j6.2 kVL nsR
    have hja : cT j.castSucc ≠ 0 ∧ cT j.castSucc ≠ Fin.last (n + 1) ∧
        ¬ bde p (cT j.castSucc) := by
      simpa only [Set.mem_ofPred_eq] using (hcA j).1
    have hjb : cT j.succ ≠ 0 ∧ cT j.succ ≠ Fin.last (n + 1) :=
      g1B j.succ
    have hab : cT j.castSucc ≠ cT j.succ := by
      intro hh
      have hd := hlen
      rw [hh] at hd
      simp at hd
    obtain ⟨c6r, nW, apz, hadm, _⟩ :=
      hp.rU1 hdim
        (cT j.castSucc) (cT j.succ) hab hja.1 hja.2.1 hjb.1 hjb.2
        hlen q hqv adp0
        (by
          obtain ⟨h0, _⟩ := i7s p X hLR hX q
            (by omega)
            (kyn p (cT j.castSucc) (cT j.succ)
              hja.1 hja.2.1 hjb.1 hjb.2 hlen q hqv)
          exact h0)
        (by
          obtain ⟨_, hl⟩ := i7s p X hLR hX q
            (by omega)
            (kyn p (cT j.castSucc) (cT j.succ)
              hja.1 hja.2.1 hjb.1 hjb.2 hlen q hqv)
          exact hl)
    have d2n : p c6r ∈ anj p '' Icc
        (min ((cT j.castSucc).val : ℝ) ((cT j.succ).val : ℝ))
        (max ((cT j.castSucc).val : ℝ) ((cT j.succ).val : ℝ)) := by
      exact ⟨(c6r.val : ℝ), ⟨by exact_mod_cast nW.le,
        by exact_mod_cast apz.le⟩,
        bsb p c6r⟩
    have bzF : p c6r ∈ anj p '' Ioo
        (min ((cT j.castSucc).val : ℝ) ((cT j.succ).val : ℝ))
        (max ((cT j.castSucc).val : ℝ) ((cT j.succ).val : ℝ)) := by
      exact ⟨(c6r.val : ℝ), ⟨by exact_mod_cast nW,
        by exact_mod_cast apz⟩,
        bsb p c6r⟩
    have aHg : c6r ≠ (finRotate (n + 2)).symm u ∧
        c6r ≠ finRotate (n + 2) u := by
      rcases er7 with rVN | rVO
      · have hw' : p (finRotate (n + 2) u) ∉
            anj p '' Icc
              (min ((cT j.castSucc).val : ℝ) ((cT j.succ).val : ℝ))
              (max ((cT j.castSucc).val : ℝ) ((cT j.succ).val : ℝ)) := by
          simpa [rVN, ekS] using hw
        have hv' : p ((finRotate (n + 2)).symm u) ∉
            anj p '' Ioo
              (min ((cT j.castSucc).val : ℝ) ((cT j.succ).val : ℝ))
              (max ((cT j.castSucc).val : ℝ) ((cT j.succ).val : ℝ)) := by
          simpa [rVN, ekS] using hv
        exact ⟨fun hh => hv' (hh ▸ bzF), fun hh => hw' (hh ▸ d2n)⟩
      · have hw' : p ((finRotate (n + 2)).symm u) ∉
            anj p '' Icc
              (min ((cT j.castSucc).val : ℝ) ((cT j.succ).val : ℝ))
              (max ((cT j.castSucc).val : ℝ) ((cT j.succ).val : ℝ)) := by
          have hsp : finRotate (n + 2) u ≠ (finRotate (n + 2)).symm u := by
            intro hh
            exact hps hh.symm
          simpa only [rVO, ekS, if_neg hsp] using hw
        have hv' : p (finRotate (n + 2) u) ∉
            anj p '' Ioo
              (min ((cT j.castSucc).val : ℝ) ((cT j.succ).val : ℝ))
              (max ((cT j.castSucc).val : ℝ) ((cT j.succ).val : ℝ)) := by
          have hsp : finRotate (n + 2) u ≠ (finRotate (n + 2)).symm u := by
            intro hh
            exact hps hh.symm
          simpa only [rVO, ekS, if_neg hsp] using hv
        exact ⟨fun hh => hw' (hh ▸ d2n), fun hh => hv' (hh ▸ bzF)⟩
    exact ⟨c6r, hadm, aHg.1, aHg.2⟩
  · rcases lZ with
      ⟨hEq, aGy, c, r, hc, hrv, hr, hnext, u6, kS,
        hleft, hright, mD⟩
    let m := N - j.val
    have hbound (i : Fin m) : j.val + i.val < N := by
      have hi := i.isLt
      dsimp [m] at hi ⊢
      omega
    have hri (i : Fin m) : r i = p (c i) := by
      rw [hrv]
    have hcA (i : Fin m) : c i ∈
        {k : Fin (n + 2) | k ∈
          {k : Fin (n + 2) | k ≠ 0 ∧ k ≠ Fin.last (n + 1) ∧
            ¬ bde p k} ∧
          k ≠ (finRotate (n + 2)).symm u ∧ k ≠ finRotate (n + 2) u} := hnext i |>.1
    have kyl (i : Fin m) : c (finRotate m i) = g (c i) := by
      have hh := (hnext i).2
      exact hh
    obtain ⟨i, k, q, hai, hlen, bFs, hq0, hq1, hqv, adp1,
      cy0, etR, hS, nZ, hwu, hwp, adp2⟩ :=
      ado9 hp hr hdim c (fun i => hri i)
        (fun i => by
          have hi : c i ≠ 0 ∧ c i ≠ Fin.last (n + 1) ∧
              ¬ bde p (c i) := by
            simpa only [Set.mem_ofPred_eq] using (hcA i).1
          exact ⟨hi.1, hi.2.1⟩) kS
        hleft hright
        u hu0 hul
        (fun i => ⟨(hcA i).2.1, (hcA i).2.2⟩)
        (fun i => by
          rw [kyl]
          exact cdN (c i) (hcA i).1)
        (fun i => by
          obtain ⟨eps, oQ, W, A, B, hW, hriW, hAp, hBp, hcover,
            hpred, hsucc⟩ := mD i
          exact ⟨eps, oQ, W, A, B, hW, hriW, hAp, hBp,
            hcover, hpred, hsucc⟩)
    obtain ⟨c6r, nW, apz, hadm, _⟩ :=
      hp.rU1 hdim
        (c i) (c (finRotate m i)) (by
          intro hh
          exact hai (by simpa only [m] using hh))
        (hcA i).1.1 (hcA i).1.2.1
        (hcA (finRotate m i)).1.1 (hcA (finRotate m i)).1.2.1
        hlen q hqv adp2
        (by
          obtain ⟨h0, _⟩ := i7s p X hLR hX q
            (by omega)
            (kyn p (c i) (c (finRotate m i))
              (hcA i).1.1 (hcA i).1.2.1 (hcA (finRotate m i)).1.1
              (hcA (finRotate m i)).1.2.1 hlen q hqv)
          exact h0)
        (by
          obtain ⟨_, hl⟩ := i7s p X hLR hX q
            (by omega)
            (kyn p (c i) (c (finRotate m i))
              (hcA i).1.1 (hcA i).1.2.1 (hcA (finRotate m i)).1.1
              (hcA (finRotate m i)).1.2.1 hlen q hqv)
          exact hl)
    have aHg : c6r ≠ (finRotate (n + 2)).symm u ∧
        c6r ≠ finRotate (n + 2) u := by
      have hmem : p c6r ∈ anj p '' Icc
          (min ((c i).val : ℝ) ((c (finRotate m i)).val : ℝ))
          (max ((c i).val : ℝ) ((c (finRotate m i)).val : ℝ)) := by
        exact ⟨(c6r.val : ℝ), ⟨by exact_mod_cast nW.le,
          by exact_mod_cast apz.le⟩,
          bsb p c6r⟩
      exact ⟨fun hh => hwu (hh ▸ hmem), fun hh => hwp (hh ▸ hmem)⟩
    exact ⟨c6r, hadm, aHg.1, aHg.2⟩
end PoincareMT.M25.abJ
end
section
noncomputable section
open CategoryTheory HomologicalComplex Set
open scoped Topology unitInterval
namespace Poincare.Topology.Orientation.ProjectivePlane
open Poincare.Topology
abbrev E3 := Qa Real (Fin 3)
def bTC : aqA E3 := by
  exact ⟨ntA.choose,
    ntA.choose_spec.1,
    ntA.choose_spec.2⟩
def translation (a : E3) : C(E3, E3) := ⟨fun x => x + a, by fun_prop⟩
theorem e6I (a : E3) :
    MapsTo (translation a) ({0}ᶜ : Set E3) ({a}ᶜ : Set E3) := by
  intro x hx h
  apply hx
  change x + a = a at h
  exact add_right_cancel (h.trans (zero_add a).symm)
theorem kyA (O : aqA E3) (a : E3) :
    homologyMap (aqg (translation a) (e6I a)) 3
        (O.aql 0) = O.aql a := by
  let K : Set E3 := segment Real 0 a
  have hK : Qk K := by
    rw [show K = segment Real 0 a from rfl, segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have h0K : (0 : E3) ∈ K := left_mem_segment Real 0 a
  have haK : a ∈ K := right_mem_segment Real 0 a
  let c := aBO eFq
    O.aql ⟨K, hK⟩ O.fzW
  have hc (x : E3) (hx : x ∈ K) :
      ahH (singleton_subset_iff.mpr hx) 3 c =
        O.aql x :=
    g1J eFq
      O.aql ⟨K, hK⟩ O.fzW x hx
  let H : ContinuousMap.Homotopy (ContinuousMap.id E3) (translation a) :=
    { toFun := fun z => z.2 + (z.1 : Real) • a
      continuous_toFun := by fun_prop
      map_zero_left := by intro x; simp
      map_one_left := by intro x; simp [translation] }
  have hH : ∀ t : unitInterval, MapsTo (fun x => H (t, x)) Kᶜ ({a}ᶜ : Set E3) := by
    intro t x hx he
    apply hx
    have hxa : x = (1 - (t : Real)) • a := by
      have he' : x + (t : Real) • a = a := he
      rw [sub_smul, one_smul]
      exact eq_sub_iff_add_eq.mpr he'
    rw [hxa]
    exact ⟨(t : Real), 1 - (t : Real), t.property.1,
      sub_nonneg.mpr t.property.2, by ring, by simp⟩
  have hid : MapsTo (ContinuousMap.id E3) Kᶜ ({a}ᶜ : Set E3) := by
    intro x hx h
    change x = a at h
    exact hx (h.symm ▸ haK)
  have ht : MapsTo (translation a) Kᶜ ({a}ᶜ : Set E3) := by
    intro x hx
    exact e6I a (fun h => hx (h.symm ▸ h0K))
  have adwb : aqg (ContinuousMap.id E3) hid =
      aP0 (singleton_subset_iff.mpr haK) := by
    apply (cancel_epi (agk Kᶜ)).mp
    rw [bjA, bBa]
    change aju.map (𝟙 (TopCat.of E3)) ≫ _ = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  have adwc : aqg (translation a) ht =
      aP0 (singleton_subset_iff.mpr h0K) ≫
        aqg (translation a) (e6I a) := by
    apply (cancel_epi (agk Kᶜ)).mp
    rw [bjA, ← Category.assoc,
      bBa, bjA]
  have hh := congrArg (fun f => f c)
    (ntx H hid ht hH 3)
  rw [adwb, adwc, homologyMap_comp, ModuleCat.comp_apply] at hh
  change ahH (singleton_subset_iff.mpr haK) 3 c =
    homologyMap (aqg (translation a) (e6I a)) 3
      (ahH (singleton_subset_iff.mpr h0K) 3 c) at hh
  rw [hc a haK, hc 0 h0K] at hh
  exact hh.symm
end Poincare.Topology.Orientation.ProjectivePlane
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory HomologicalComplex Set Metric
universe u
namespace Poincare.Topology.Orientation.ProjectivePlane
open Poincare.Topology
variable {E : Type u} [Qb E] [Qu Real E]
  [FiniteDimensional Real E]
theorem adwh (n : Nat) [Fact (Module.finrank Real E = n + 1)]
    (p : sphere (0 : E) 1) (k : Nat) :
    homologyMap (aju.map
      (TopCat.ofHom (ggX (cXv p)))) (k + 1) =
        -𝟙 (ayQ (sphere (0 : E) 1) (k + 1)) := by
  let A : Set (sphere (0 : E) 1) := {p}ᶜ
  let B : Set (sphere (0 : E) 1) := {-p}ᶜ
  obtain ⟨a, _⟩ := i5c n p
  obtain ⟨b, _⟩ := i5c n (-p)
  let : ContractibleSpace A := a.contractibleSpace
  let : ContractibleSpace B := b.contractibleSpace
  have hcover : A ∪ B = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    by_cases hx : x = p
    · right
      change x ≠ -p
      simpa only [hx] using ne_neg_of_mem_unit_sphere Real p
    · exact Or.inl hx
  apply adwi A B isOpen_compl_singleton isOpen_compl_singleton
    hcover (ggX (cXv p)) (ntB p)
      (ntC p) k
  obtain ⟨H⟩ := adwj p
  let H' : TopCat.Homotopy (𝟙 (TopCat.of (↥(A ∩ B))))
      (TopCat.ofHom (i7C A B (ggX (cXv p))
        (ntB p) (ntC p))) := H
  simpa only [CategoryTheory.Functor.map_id, homologyMap_id] using
    (H'.congr_homologyMap_singularChainComplexFunctor akY k).symm
omit [FiniteDimensional Real E] in
theorem kyB (R : E ≃ₗᵢ[Real] E) :
    MapsTo (⟨R, R.continuous⟩ : C(E, E)) ({0}ᶜ : Set E) ({0}ᶜ : Set E) := by
  intro x hx h
  exact hx (R.injective (h.trans R.map_zero.symm))
omit [FiniteDimensional Real E] in
theorem adwk (R : E ≃ₗᵢ[Real] E) (k : Nat) :
    homologyMap (aju.map (TopCat.ofHom
      (kyC (⟨R, R.continuous⟩ : C(E, E)) (kyB R)))) k ≫
        (cjH (e6K E) k).hom =
      (cjH (e6K E) k).hom ≫
        homologyMap (aju.map (TopCat.ofHom (ggX R))) k := by
  change homologyMap _ k ≫ homologyMap _ k = homologyMap _ k ≫ homologyMap _ k
  rw [← homologyMap_comp, ← homologyMap_comp,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  congr 2
  ext x
  change ‖R x.val‖⁻¹ • R x.val = R (‖x.val‖⁻¹ • x.val)
  rw [R.norm_map, map_smul]
theorem adwl
    (p : sphere (0 : Qa Real (Fin 3)) 1) :
    homologyMap (aqg
      (⟨cXv p, (cXv p).continuous⟩ :
        C(Qa Real (Fin 3), Qa Real (Fin 3)))
      (kyB (cXv p))) 3 =
        -𝟙 (a2o ({0}ᶜ : Set (Qa Real (Fin 3))) 3) := by
  let E := Qa Real (Fin 3)
  let R := cXv p
  let f : C(E, E) := ⟨R, R.continuous⟩
  let : Fact (Module.finrank Real E = 2 + 1) := ⟨by simp [E]⟩
  have hS := adwh 2 p 1
  have hP : homologyMap (aju.map
      (TopCat.ofHom (kyC f (kyB R)))) 2 =
        -𝟙 (ayQ ({0}ᶜ : Set E) 2) := by
    let e := cjH (e6K E) 2
    apply (cancel_mono e.hom).mp
    rw [adwk R 2, hS]
    simp only [Preadditive.comp_neg, Preadditive.neg_comp, Category.comp_id, Category.id_comp]
    simp [e, E]
  let : IsIso (cxw ({0}ᶜ : Set E) 2) :=
    adwm _ 1
  apply (cancel_mono (cxw ({0}ᶜ : Set E) 2)).mp
  rw [kwg, hP]
  simp only [Preadditive.comp_neg, Preadditive.neg_comp, Category.comp_id, Category.id_comp]
theorem adwn :
    homologyMap (aqg
      (⟨ContinuousLinearEquiv.neg Real,
        (ContinuousLinearEquiv.neg Real).continuous⟩ :
        C(Qa Real (Fin 3), Qa Real (Fin 3)))
      (by
        intro x hx h
        exact hx (by simpa using h))) 3 =
      -𝟙 (a2o
        ({0}ᶜ : Set (Qa Real (Fin 3))) 3) := by
  let E := Qa Real (Fin 3)
  let N : E ≃L[Real] E := ContinuousLinearEquiv.neg Real
  let p : sphere (0 : E) 1 :=
    Classical.choice (NormedSpace.sphere_nonempty.mpr
      (show (0 : ℝ) ≤ 1 by norm_num)).coe_sort
  let R : E ≃ₗᵢ[Real] E := cXv p
  let L : E ≃L[Real] E := R.toContinuousLinearEquiv.trans N
  let : Fact (Module.finrank Real E = 2 + 1) := ⟨by
    simp [E, finrank_euclideanSpace]⟩
  have hp : p.val ≠ 0 := by
    exact ne_of_mem_sphere p.property one_ne_zero
  have adwo : R.toLinearEquiv.toLinearMap.det = -1 := by
    change LinearMap.det (Real ∙ p.val)ᗮ.reflection.toLinearMap = -1
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
      finrank_span_singleton hp]
    norm_num
  have eU2 : N.toLinearEquiv.toLinearMap =
      (-1 : Real) • (LinearMap.id : E →ₗ[Real] E) := by
    ext x
    simp [N]
  have adwp : N.toLinearEquiv.toLinearMap.det = -1 := by
    rw [eU2, LinearMap.det_smul, LinearMap.det_id]
    norm_num [E, finrank_euclideanSpace]
  have nty : 0 < L.toLinearEquiv.toLinearMap.det := by
    change 0 < (N.toLinearEquiv.toLinearMap.comp R.toLinearEquiv.toLinearMap).det
    rw [LinearMap.det_comp, adwp, adwo]
    norm_num
  let fR : C(E, E) := ⟨R, R.continuous⟩
  let fL : C(E, E) := ⟨L, L.continuous⟩
  let fN : C(E, E) := ⟨N, N.continuous⟩
  have adwq : MapsTo fR ({0}ᶜ : Set E) ({0}ᶜ : Set E) :=
    kyB R
  have adwr : MapsTo fL ({0}ᶜ : Set E) ({0}ᶜ : Set E) := by
    intro x hx h
    exact hx (L.injective (h.trans L.map_zero.symm))
  have adws : MapsTo fN ({0}ᶜ : Set E) ({0}ᶜ : Set E) := by
    intro x hx h
    exact hx (N.injective (h.trans N.map_zero.symm))
  have hcomp : aqg fR adwq ≫ aqg fL adwr =
      aqg fN adws := by
    rw [diD]
    congr 1
    ext x : 1
    change N (R (R x)) = N x
    simp [R, cXv, Submodule.reflection_reflection]
  have hR := adwl p
  have hL := rXg L nty 3
  have hN := congrArg (fun k => homologyMap k 3) hcomp
  rw [homologyMap_comp, hR, hL] at hN
  simpa [fN, N] using hN.symm
end Poincare.Topology.Orientation.ProjectivePlane
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory HomologicalComplex Set
universe u v
namespace Poincare.Topology.Orientation.ProjectivePlane
open Poincare.Topology
namespace aqA
variable {X Y Z : Type u} [Qc X] [Qc Y]
  [Qc Z]
theorem pullback_comp [T2Space X] [T2Space Y] [T2Space Z]
    [Qy X] [Qy Y]
    (O : aqA Z) (f : C(X, Y)) (g : C(Y, Z))
    (hf : _root_.Topology.IsOpenEmbedding f) (hg : _root_.Topology.IsOpenEmbedding g)
    (x : X) :
    ((O.pullback g hg).pullback f hf).aql x =
      (O.pullback (g.comp f) (hg.comp hf)).aql x := by
  apply (bRi (g.comp f) (hg.comp hf) x 3).injective
  change aJX (g.comp f) (hg.injective.comp hf.injective) x 3 _ =
    aJX (g.comp f) (hg.injective.comp hf.injective) x 3 _
  rw [← dKX f g hf.injective hg.injective,
    ModuleCat.comp_apply,
    aqA.map_pullback (O.pullback g hg) f hf x]
  rw [dKX f g hf.injective hg.injective]
  exact (aqA.map_pullback O g hg (f x)).trans
    (aqA.map_pullback O (g.comp f) (hg.comp hf) x).symm
theorem bsN [T2Space X] [T2Space Y] [Qy X]
    (O : aqA Y) (f g : C(X, Y))
    (hf : _root_.Topology.IsOpenEmbedding f) (hg : _root_.Topology.IsOpenEmbedding g)
    (hfg : f = g) (x : X) :
    (O.pullback f hf).aql x = (O.pullback g hg).aql x := by
  subst g
  rfl
theorem dy2 [T2Space X] [T2Space Y] [Qy X]
    (O P : aqA Y) (a : Int)
    (h : ∀ y, O.aql y = a • P.aql y)
    (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f) (x : X) :
    (O.pullback f hf).aql x = a • (P.pullback f hf).aql x := by
  apply (bRi f hf x 3).injective
  change aJX f hf.injective x 3 _ = aJX f hf.injective x 3 _
  rw [map_zsmul, map_pullback, map_pullback, h]
theorem adv3 [T2Space X] [Qv X]
    (O P : aqA X) (x : X) :
    ∃ a : Int, ∀ y, O.aql y = a • P.aql y := by
  refine ⟨(P.basis x).symm (O.aql x), ?_⟩
  intro y
  have h := (O.m81 P).apply_eq_of_preconnectedSpace y x
  have he := congrArg (P.basis y) h
  simpa only [LinearEquiv.apply_symm_apply, basis_apply] using he
def b8p {U : Set X} (O : aqA U) (x : U) :
    dKW X x 3 :=
  aJX (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))
    Subtype.val_injective x 3 (O.aql x)
def glue [T2Space X] {I : Type v}
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (O : ∀ i, aqA (U i)) (hcover : ∀ x : X, ∃ i, x ∈ U i)
    (lV : ∀ (i j : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j),
      (O i).b8p ⟨x, hi⟩ = (O j).b8p ⟨x, hj⟩) :
    aqA X := by
  let idx (x : X) : I := (hcover x).choose
  have hidx (x : X) : x ∈ U (idx x) := (hcover x).choose_spec
  refine {
    aql := fun x => (O (idx x)).b8p ⟨x, hidx x⟩
    generates := ?_
    fzW := ?_ }
  · intro x
    let inc : C(U (idx x), X) := ⟨Subtype.val, continuous_subtype_val⟩
    refine ⟨((O (idx x)).basis ⟨x, hidx x⟩).trans
      (bRi inc (hU (idx x)).isOpenEmbedding_subtypeVal ⟨x, hidx x⟩ 3), ?_⟩
    change bRi inc (hU (idx x)).isOpenEmbedding_subtypeVal ⟨x, hidx x⟩ 3
        ((O (idx x)).basis ⟨x, hidx x⟩ 1) = _
    rw [basis_one]
    rfl
  · intro x
    let i := idx x
    let inc : C(U i, X) := ⟨Subtype.val, continuous_subtype_val⟩
    obtain ⟨V, hV, hxV, b, hb⟩ := (O i).fzW ⟨x, hidx x⟩
    refine ⟨inc '' V, (hU i).isOpenMap_subtype_val V hV,
      ⟨⟨x, hidx x⟩, hxV, rfl⟩,
      homologyMap (aFZ inc Subtype.val_injective V) 3 b, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    have h := congrArg (fun k => k b)
      (adwz inc Subtype.val_injective z hz 3)
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, hb z hz] at h
    exact h.symm.trans (lV i (idx z.val) z.val z.property (hidx z.val))
theorem rXs [T2Space X] {I : Type v}
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (O : ∀ i, aqA (U i)) (hcover : ∀ x : X, ∃ i, x ∈ U i)
    (lV : ∀ (i j : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j),
      (O i).b8p ⟨x, hi⟩ = (O j).b8p ⟨x, hj⟩)
    (i : I) (x : X) (hx : x ∈ U i) :
    (glue U hU O hcover lV).aql x = (O i).b8p ⟨x, hx⟩ :=
  lV (hcover x).choose i x (hcover x).choose_spec hx
end aqA
end Poincare.Topology.Orientation.ProjectivePlane
end
end
section
universe u
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT
def advE : Prop :=
  ∀ (_hService : ∀ (M : Type u) [Qc M] [Qj M]
    [Qo M] [T2Space M] [T3Space M] [SecondCountableTopology M]
    [Qg (Qa ℝ (Fin 3)) M]
    [Qh (𝓡 3) ∞ M] [CompactSpace M] [SimplyConnectedSpace M],
    ∃ N : aPs (M := M),
      Nonempty (ntt N)),
    ggV.{u}
end PoincareMT
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
theorem rfA
    {E V X ι : Type*} [Qb E] [Qf ℝ E]
    [FiniteDimensional ℝ E] [Qb V] [Qf ℝ V]
    [FiniteDimensional ℝ V] [Qc X]
    (e : ι → Qd X V)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {C : Set X} (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (F : X → E) (hHF : ∀ y : C, (H y : E) = F y)
    (T B : SimplicialComplex ℝ E) (hTK : T ≤ K) (hBT : B ≤ T)
    (x : K.space) (hxB : (x : E) ∈ B.space)
    {O : Set K.space} (hO : IsOpen O) (xQ : x ∈ O)
    (hOT : Subtype.val '' O ⊆ T.space)
    (G : Qd X V)
    (hsource : MapsTo (fun z => (g z : X)) T.space G.source)
    (lU : G.source ⊆ interior C)
    (jU : T.n9 (fun z => G (g z)))
    (lV : ∀ i, (e i).symm.trans G ∈ jz V)
    {f : E → ℝ} (hf : T.n9 f)
    (hreg : ∀ v ∈ T.vertices, f v ≠ f x)
    (psi : V →ᴬ[ℝ] ℝ)
    (aad : ∀ z ∈ B.space, psi (G (g z)) = psi (G (g x))) :
    ∃ (b : V →ᴬ[ℝ] ℝ) (w : V) (Q : Qd X V),
      b.contLinear w = 1 ∧ psi.contLinear w = 0 ∧
      (g x : X) ∈ Q.source ∧ Q (g x) = G (g x) ∧ b (Q (g x)) = 0 ∧
      Q.source ⊆ G.source ∩ interior C ∧ MapsTo F Q.source T.space ∧
      (∀ i, (e i).symm.trans Q ∈ jz V) ∧
      (∀ y ∈ Q.source, b (Q y) = f (F y) - f x) ∧
      (∀ y ∈ Q.source, psi (Q y) = psi (G y)) ∧
      ∀ z ∈ Q.target, psi (G (Q.symm z)) = psi z := by
  have rfF : T.space ⊆ K.space := zV hTK
  have hxT : (x : E) ∈ T.space := zV hBT hxB
  obtain ⟨hinj, _, aIa⟩ :=
    K.abx0 H g hg rfF x
      hO xQ hOT (lU (hsource hxT)) G hsource
  obtain ⟨ell, w, P, cVn, cpe, hxP, hPx, hPs, _, bpB,
    ju, abyW, czK⟩ :=
    jU.abvC (hK.subset hTK) hinj hf hxT
      aIa hreg B hBT hxB psi aad
  let b := ell - ContinuousAffineMap.const ℝ V (f x)
  let Q := G.trans P
  have hbw : b.contLinear w = 1 := by
    simpa only [b, ContinuousAffineMap.sub_contLinear,
      ContinuousAffineMap.const_contLinear, sub_zero] using cVn
  have hFg (z : E) (hz : z ∈ K.space) : F (g z) = z := by
    have hgz : g z = H.symm ⟨z, hz⟩ := Subtype.ext (hg ⟨z, hz⟩)
    have hHgz : H (g z) = ⟨z, hz⟩ := by rw [hgz, H.apply_symm_apply]
    exact (hHF (g z)).symm.trans (congrArg Subtype.val hHgz)
  have gyR (y : X) (hy : y ∈ Q.source) :
      F y ∈ T.space ∧ (g (F y) : X) = y := by
    obtain ⟨z, hz, hzG⟩ := interior_subset (hPs hy.2)
    have hzy : (g z : X) = y := G.injOn (hsource hz) hy.1 hzG
    have hFy : F y = z := (congrArg F hzy.symm).trans (hFg z (rfF hz))
    refine ⟨hFy.symm ▸ hz, ?_⟩
    exact (congrArg (fun v => (g v : X)) hFy).trans hzy
  have hQx : Q (g x) = G (g x) := hPx
  have hbx : b (Q (g x)) = 0 := by
    have egM : ell (G (g x)) = f x := by
      simpa only [hPx] using ju x hxT hxP
    change ell (Q (g x)) - f x = 0
    rw [hQx, egM, sub_self]
  refine ⟨b, w, Q, hbw, cpe, ⟨hsource hxT, hxP⟩, hQx, hbx,
    (fun y hy => ⟨hy.1, lU hy.1⟩), (fun y hy => (gyR y hy).1),
    ?_, ?_, ?_, ?_⟩
  · intro i
    simpa only [Q, ← OpenPartialHomeomorph.trans_assoc] using
      (jz V).trans (lV i) bpB
  · intro y hy
    obtain ⟨hyT, hgy⟩ := gyR y hy
    have hyP : G (g (F y)) ∈ P.source := by
      rw [hgy]
      exact hy.2
    have hh := ju (F y) hyT hyP
    rw [hgy] at hh
    change ell (P (G y)) - f x = f (F y) - f x
    rw [hh]
  · intro y _
    exact abyW (G y)
  · intro z hz
    change psi (G (G.symm (P.symm z))) = psi z
    rw [G.right_inv hz.2]
    exact czK z
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry
theorem e5.project
    {V E X Y ι κ : Type*} [Qb V] [Qf ℝ V]
    [Qb E] [Qf ℝ E]
    [Qc X] [Qc Y]
    {e : ι → Qd X E}
    {d : κ → Qd Y E} (index : κ → ι)
    {p : Y → X} (hp : Qp p)
    (hsource : ∀ k, MapsTo p (d k).source (e (index k)).source)
    (hval : ∀ k, EqOn (d k) ((e (index k)) ∘ p) (d k).source)
    {j : V → Y} {S : Set V} (hj : e5 d j S) :
    e5 e (p ∘ j) S := by
  refine ⟨hp.comp_continuousOn hj.continuousOn, ?_⟩
  intro x
  obtain ⟨k, J, W, hJ, hJS, hW, hxW, hWJ, hjJ, aae⟩ := hj.coordinates x
  refine ⟨index k, J, W, hJ, hJS, hW, hxW, hWJ,
    fun y hy => hsource k (hjJ hy), ?_⟩
  apply aae.congr
  intro y hy
  exact hval k (hjJ hy)
end Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem abuV
    {V X ι : Type*} [Qb V] [Qf ℝ V]
    [Qc X] {Y F : Set X}
    {e : ι → Qd X V3}
    {d : ι × Y → Qd Y V3}
    (hFY : F ⊆ Y)
    (hsource : ∀ k, MapsTo (Subtype.val : Y → X) (d k).source (e k.1).source)
    (hval : ∀ k, (d k : Y → V3) = (e k.1) ∘ Subtype.val)
    {P : Set Y} (cW : frontier P = (Subtype.val : Y → X) ⁻¹' F)
    {S T : Set V} {j : V → Y} (hj : e5 d j S)
    (hemb : Topology.IsEmbedding (fun x : S => j x.val))
    (gamma : C(T, ↥((Subtype.val : Y → X) ⁻¹' F)))
    (lW : ∀ x : T, j x.val = (gamma x : Y))
    (kZ : ∀ x : S, j x.val ∈ frontier P ↔ x.val ∈ T) :
    ∃ H : ((Subtype.val : Y → X) ⁻¹' F) ≃ₜ F,
      (∀ x, (H x : X) = ((x : Y) : X)) ∧
      e5 e ((Subtype.val : Y → X) ∘ j) S ∧
      Topology.IsEmbedding (fun x : S => (j x.val : X)) ∧
      MapsTo ((Subtype.val : Y → X) ∘ j) S Y ∧
      (∀ x : T, (j x.val : X) = (H (gamma x) : X)) ∧
      ∀ x : S, (j x.val : X) ∈ F ↔ x.val ∈ T := by
  have hrange : F ⊆ range (Subtype.val : Y → X) := by
    simpa only [Subtype.range_coe] using hFY
  let H := Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange hrange
  refine ⟨H, fun _ => rfl,
    hj.project Prod.fst continuous_subtype_val hsource
      (fun k y _ => congrFun (hval k) y),
    Topology.IsEmbedding.subtypeVal.comp hemb,
    fun x _ => (j x).property, ?_, ?_⟩
  · intro x
    change (j x.val : X) = ((gamma x : Y) : X)
    exact congrArg (Subtype.val : Y → X) (lW x)
  · intro x
    change j x.val ∈ (Subtype.val : Y → X) ⁻¹' F ↔ x.val ∈ T
    rw [← cW]
    exact kZ x
end PoincareMT.aY
end
section
open Set Geometry
namespace Set.Finite
theorem rdS
    {E : Type*} [Qb E] [Qf ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hS : S.Finite) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = S := by
  classical
  let : Finite S := hS.to_subtype
  obtain ⟨K, hK, hKs, _⟩ :=
    SimplicialComplex.dtt
      (fun x : S => ({(x : E)} : Finset E))
      (fun _ => affineIndependent_of_subsingleton ℝ _)
  refine ⟨K, hK, hKs.trans ?_⟩
  simp only [Finset.coe_singleton, convexHull_singleton]
  ext y
  simp
end Set.Finite
namespace Geometry
theorem abuu
    {E F X ι : Type*} [Qb E] [Qf ℝ E]
    [FiniteDimensional ℝ E] [Qb F] [Qf ℝ F]
    [Qc X] (e : ι → Qd X F)
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (f : E → X) {S : Set E} (hS : S.Finite) :
    e5 e f S := by
  classical
  let : Finite S := hS.to_subtype
  refine ⟨hS.continuousOn f, ?_⟩
  intro x
  obtain ⟨i, hi⟩ := hcover (f x)
  obtain ⟨J, hJ, hJs⟩ := (finite_singleton (x : E)).rdS
  have hJx {y : E} (hy : y ∈ J.space) : y = x := by
    simpa only [hJs, mem_singleton_iff] using hy
  refine ⟨i, J, {x}, hJ, ?_, isOpen_discrete _, mem_singleton x, ?_, ?_, ?_⟩
  · intro y hy
    rw [hJx hy]
    exact x.property
  · rintro _ ⟨y, hy, rfl⟩
    rcases mem_singleton_iff.mp hy with rfl
    rw [hJs]
    exact mem_singleton _
  · intro y hy
    rw [hJx hy]
    exact hi
  · apply ((J.wY
      (ContinuousAffineMap.const ℝ E (e i (f x)))).afb hJ).congr
    intro y hy
    change e i (f x) = e i (f y)
    rw [hJx hy]
end Geometry
end
section
open Set Geometry
namespace ContinuousLinearMap
theorem mKg
    {E : Type*} [Qb E] [Qf ℝ E] [FiniteDimensional ℝ E]
    (ell : E →L[ℝ] ℝ) (a b : E) (ha : ell a = 0) (hb : ell b = 0) :
    ∃ H : E ≃ₜ E, H.toOpenPartialHomeomorph ∈ jz E ∧
      (∀ x, H x = x - min (ell x) 0 • a - max (ell x) 0 • b) ∧
      (∀ x, H.symm x = x + min (ell x) 0 • a + max (ell x) 0 • b) ∧
      ∀ x, ell (H x) = ell x := by
  let F : E → E := fun x => x - min (ell x) 0 • a - max (ell x) 0 • b
  let G : E → E := fun x => x + min (ell x) 0 • a + max (ell x) 0 • b
  have csZ (x : E) : ell (F x) = ell x := by
    simp only [F, map_sub, map_smul, ha, hb, smul_zero, sub_zero]
  have abuq (x : E) : ell (G x) = ell x := by
    simp only [G, map_add, map_smul, ha, hb, smul_zero, add_zero]
  let H : E ≃ₜ E :=
    { toFun := F
      invFun := G
      left_inv := by
        intro x
        change F x + min (ell (F x)) 0 • a + max (ell (F x)) 0 • b = x
        rw [csZ]
        dsimp only [F]
        abel
      right_inv := by
        intro x
        change G x - min (ell (G x)) 0 • a - max (ell (G x)) 0 • b = x
        rw [abuq]
        dsimp only [G]
        abel
      continuous_toFun :=
        (continuous_id.sub ((ell.continuous.min continuous_const).smul continuous_const)).sub
          ((ell.continuous.max continuous_const).smul continuous_const)
      continuous_invFun :=
        (continuous_id.add ((ell.continuous.min continuous_const).smul continuous_const)).add
          ((ell.continuous.max continuous_const).smul continuous_const) }
  have hfinite (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) :
      fF F K.space := by
    have hid := (K.wY
      (ContinuousAffineMap.id ℝ E)).afb hK
    have hl := (K.wY ell.toContinuousAffineMap).afb hK
    have hz := (K.wY
      (ContinuousAffineMap.const ℝ E (0 : ℝ))).afb hK
    have hm : fF (fun x => min (ell x) 0 • a) K.space :=
      ((hl.min hz).postcomp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight a).toContinuousAffineMap).congr (fun _ _ => rfl)
    have hp : fF (fun x => max (ell x) 0 • b) K.space :=
      ((hl.max hz).postcomp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight b).toContinuousAffineMap).congr (fun _ _ => rfl)
    exact (hid.sub hm).sub hp
  refine ⟨H, ?_, fun _ => rfl, fun _ => rfl, csZ⟩
  apply (amL H.toOpenPartialHomeomorph).mpr
  intro x _
  obtain ⟨K, hK, hxK, _⟩ :=
    SimplicialComplex.a3s isCompact_singleton
      isOpen_univ (singleton_subset_iff.mpr (mem_univ x))
  obtain ⟨J, hJ, hJK, hPL⟩ := hfinite K hK
  refine ⟨J, hJ, ?_, fun _ _ => mem_univ _, ?_⟩
  · rw [hJK]
    exact hxK (mem_singleton x)
  · exact hPL
end ContinuousLinearMap
end
section
open Set Geometry Geometry.SimplicialComplex unitInterval
namespace PoincareMT.aY
theorem abBA
    {E X V : Type*} [Qb E] [Qf ℝ E]
    [FiniteDimensional ℝ E] [Qw E]
    [Qc X] [Qb V] [Qf ℝ V]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hdim : Module.finrank ℝ E = 2)
    (hcv : Convex ℝ K.space) (hne : (interior K.space).Nonempty)
    (a b : {s : K.faces // s.val.card = 2} → K.vertices)
    (hpair : ∀ k, ({(a k : E), (b k : E)} : Finset E) = k.val.val)
    (T : SimplicialComplex ℝ E) (hTS : T.space = ⋃ k, segment ℝ (a k : E) (b k : E))
    (G : C(I × T.space, X)) (f : E → X) (p : K.vertices → C(I, X))
    (F : Set X) (fq : ∀ x ∈ frontier K.space, f x ∉ F)
    (bM6 : ∀ w : K.vertices, f w ∉ F → ∀ t, p w t = f w)
    (B : K.vertices → Qd X V)
    (hsource : ∀ w : K.vertices, MapsTo f (K.jZ w).space (B w).source)
    (jU : ∀ w : K.vertices, (K.jZ w).n9 (B w ∘ f))
    (oA : ∀ k (t r : I)
      (hx : AffineMap.lineMap (a k : E) (b k : E) (r : ℝ) ∈ T.space),
      G (t, ⟨AffineMap.lineMap (a k : E) (b k : E) (r : ℝ), hx⟩) ∈ (B (a k)).source ∧
      B (a k) (G (t, ⟨AffineMap.lineMap (a k : E) (b k : E) (r : ℝ), hx⟩)) =
        AffineMap.lineMap (B (a k) (p (a k) t)) (B (a k) (p (b k) t)) (r : ℝ))
    (j6 : ∀ k (t : I) (ha : (a k : E) ∈ T.space) (hb : (b k : E) ∈ T.space),
      G (t, ⟨a k, ha⟩) = p (a k) t ∧ G (t, ⟨b k, hb⟩) = p (b k) t) :
    ∀ (t : I) (x : T.space), (x : E) ∈ frontier K.space → G (t, x) = f x := by
  classical
  have cLR (k : {s : K.faces // s.val.card = 2}) :
      segment ℝ (a k : E) (b k : E) ⊆ T.space :=
    fun _ hx => hTS.symm.subset (mem_iUnion.mpr ⟨k, hx⟩)
  have agu (t : I) (x : T.space) (hxv : (x : E) ∈ K.vertices) (hxF : f x ∉ F) :
      G (t, x) = f x := by
    obtain ⟨s, hs, hxs, hc⟩ := K.fxg hK hcv hne hxv
    have hx : (x : E) ∈ s := hxs (Finset.mem_singleton_self _)
    have bM5 : (s.erase (x : E)).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hx, hc, hdim]
      decide
    obtain ⟨w, hw⟩ := bM5
    have he : {(x : E), w} ∈ K.faces := K.down_closed hs
      (by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hx, (Finset.mem_erase.mp hw).2⟩)
      (by simp)
    let k : {s : K.faces // s.val.card = 2} :=
      ⟨⟨{(x : E), w}, he⟩, Finset.card_pair (Finset.mem_erase.mp hw).1.symm⟩
    have hxm : (x : E) ∈ ({(a k : E), (b k : E)} : Finset E) :=
      (hpair k).symm ▸ Finset.mem_insert_self (x : E) {w}
    have hh := j6 k t (cLR k (left_mem_segment ℝ _ _)) (cLR k (right_mem_segment ℝ _ _))
    rcases Finset.mem_insert.mp hxm with hxa | hxb
    · have cye : x = ⟨a k, cLR k (left_mem_segment ℝ _ _)⟩ := Subtype.ext hxa
      rw [cye, hh.1, bM6 (a k) (by simpa only [hxa] using hxF)]
    · have hxb := Finset.mem_singleton.mp hxb
      have cye : x = ⟨b k, cLR k (right_mem_segment ℝ _ _)⟩ := Subtype.ext hxb
      rw [cye, hh.2, bM6 (b k) (by simpa only [hxb] using hxF)]
  intro t x hx
  rcases K.rgL hK hdim hcv hne hx with hxv | ⟨u, v, huv, he, hu, hv, aPP⟩
  · exact agu t x hxv (fq x hx)
  let k : {s : K.faces // s.val.card = 2} := ⟨⟨{u, v}, he⟩, Finset.card_pair huv⟩
  have rP (w : E) (hw : w ∈ k.val.val) : w ∈ frontier K.space := by
    change w ∈ ({u, v} : Finset E) at hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hu
    · exact Finset.mem_singleton.mp hw ▸ hv
  have ha : (a k : E) ∈ k.val.val := hpair k ▸ Finset.mem_insert_self _ _
  have hb : (b k : E) ∈ k.val.val := hpair k ▸ (by simp)
  have ab8 : k.val.val ∈ (K.jZ (a k)).faces := by
    exact ⟨k.val.property, by simpa only [Finset.insert_eq_of_mem ha] using k.val.property⟩
  obtain ⟨A, hA⟩ := jU (a k) k.val.val ab8
  have acW : convexHull ℝ (k.val.val : Set E) = segment ℝ (a k : E) (b k : E) := by
    rw [← hpair k, Finset.coe_pair, convexHull_pair]
  have biI : (x : E) ∈ segment ℝ (a k : E) (b k : E) := by
    rw [← acW]
    simpa only [k, Finset.coe_pair, convexHull_pair] using openSegment_subset_segment ℝ u v aPP
  obtain ⟨r, hr, hxr⟩ := (segment_eq_image_lineMap ℝ (a k : E) (b k : E)).subset biI
  let rI : I := ⟨r, hr⟩
  have hxT : AffineMap.lineMap (a k : E) (b k : E) r ∈ T.space := hxr.symm ▸ x.property
  have hG := oA k t rI hxT
  have cye : (⟨AffineMap.lineMap (a k : E) (b k : E) r, hxT⟩ : T.space) = x := Subtype.ext hxr
  rw [cye] at hG
  apply (B (a k)).injOn hG.1 (hsource (a k) (convexHull_subset_space ab8 (acW.symm.subset biI)))
  rw [hG.2, bM6 (a k) (fq _ (rP _ ha)), bM6 (b k) (fq _ (rP _ hb))]
  have hAa := hA (subset_convexHull ℝ (k.val.val : Set E) ha)
  have hAb := hA (subset_convexHull ℝ (k.val.val : Set E) hb)
  have hAx := hA (acW.symm.subset biI)
  change B (a k) (f x) = A x at hAx
  change B (a k) (f (a k)) = A (a k) at hAa
  change B (a k) (f (b k)) = A (b k) at hAb
  rw [hAa, hAb, hAx]
  exact (A.toAffineMap.apply_lineMap (a k : E) (b k : E) r).symm.trans (congrArg A hxr)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
theorem abxE
    {E : Type*} [Qb E] [Qf ℝ E]
    [FiniteDimensional ℝ E] [Qw E] (K : SimplicialComplex ℝ E)
    {v : K.vertices} (w : K.lJ.pZ.Walk v v)
    {n : ℕ} (P : Polygon E (n + 3)) (hlen : n + 3 = w.length)
    (aeu : ∀ i : Fin (n + 3), P i = (w.getVert i.val : E))
    (hbase : P 0 = (v : E)) (hP : P.vH)
    (hinj : Function.Injective P) (hsub : P.boundary ℝ ⊆ K.space) :
    ∃ (a : Q ≃ₜ P.boundary ℝ) (d : V2 → E) (rim : C(Q, K.space))
      (hzero : rim ajf = (⟨v, K.vertices_subset_space v.property⟩ : K.space)),
      a.f8 ∧ fF d Q ∧
      (∀ x : Q, d x = (a x : E)) ∧
      (∀ x : Q, (rim x : E) = d x) ∧
      d '' Q = P.boundary ℝ ∧ Topology.IsEmbedding rim ∧
      ((acZ.map rim.continuous).cast hzero.symm hzero.symm).Homotopic
        (K.bBq w) := by
  obtain ⟨a, ha, ha0, oA⟩ := kia P hP hinj
  obtain ⟨d, hd, had⟩ := ha
  let incl : C(P.boundary ℝ, K.space) := ⟨Set.inclusion hsub, continuous_inclusion hsub⟩
  let rim : C(Q, K.space) := incl.comp ⟨a, a.continuous⟩
  have hzero : rim ajf = (⟨v, K.vertices_subset_space v.property⟩ : K.space) :=
    Subtype.ext (ha0.trans hbase)
  have ha0' : a ajf = (⟨P 0, P.aWK 0⟩ : P.boundary ℝ) :=
    Subtype.ext ha0
  let sigma := (acZ.map a.continuous).cast ha0'.symm ha0'.symm
  have oO : sigma.Homotopic P.e1F :=
    P.q1C sigma (fun i u s hs => oA i u s hs)
  have bap := K.iPq
    w P hlen aeu hbase hsub
  have aM0 : ((acZ.map rim.continuous).cast hzero.symm hzero.symm).Homotopic
      (K.bBq w) :=
    ((oO.map incl).pathCast (Subtype.ext hbase.symm) (Subtype.ext hbase.symm)).trans bap
  have himage : d '' Q = P.boundary ℝ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← had ⟨x, hx⟩]
      exact (a ⟨x, hx⟩).property
    · intro hy
      refine ⟨a.symm ⟨y, hy⟩, (a.symm ⟨y, hy⟩).property, ?_⟩
      rw [← had, a.apply_symm_apply]
  refine ⟨a, d, rim, hzero, ⟨d, hd, had⟩, hd, (fun x => (had x).symm),
    had, himage, ?_, aM0⟩
  exact (Topology.IsEmbedding.inclusion hsub).comp a.isEmbedding
end PoincareMT.aY.dO
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qf ℝ E]
  [FiniteDimensional ℝ E] (K : SimplicialComplex ℝ E) [Fintype K.faces]
theorem abx2
    (A : SimplicialComplex ℝ E) (hAK : A ≤ K) :
    ∃ (h : E → ℝ) (f g : E → E) (e : K.space ≃ₜ K.space),
      K.n9 h ∧
      (∀ v ∈ K.vertices, (v ∈ A.vertices → h v = 1) ∧
        (v ∉ A.vertices → h v = 0)) ∧
      MapsTo h K.space (Icc (0 : ℝ) 1) ∧
      K.aaB.n9 f ∧
      (K.aK3 (fun s => s.val.br3 A.vertices)
        (K.eD3 A.vertices)).n9 g ∧
      e.f8 ∧ e.symm.f8 ∧
      (∀ s : K.faces, f (s.val.centroid ℝ id) = s.val.br3 A.vertices) ∧
      (∀ x : K.space, (e x : E) = f x) ∧
      (∀ x : K.space, (e.symm x : E) = g x) ∧
      (∀ L : SimplicialComplex ℝ E, L ≤ K →
        f '' L.space = L.space ∧ g '' L.space = L.space) ∧
      EqOn f id A.space ∧
      f '' (K.ai9 A).space =
        K.space ∩ {x | (1 / 2 : ℝ) ≤ h x} ∧
      (∀ x : K.space, (x : E) ∈ (K.ai9 A).space ↔
        (1 / 2 : ℝ) ≤ h (e x)) := by
  obtain ⟨h, hh, ae5, hbounds⟩ := K.abx3 A.vertices
  obtain ⟨f, g, e, hf, hg, he, hei, akf, _, hval, hinv, hmarks, hfix⟩ :=
    K.abx4 A hAK
  have himage := K.kl3 A hf akf hh ae5
  refine ⟨h, f, g, e, hh, ae5, hbounds, hf, hg, he, hei,
    akf, hval, hinv, hmarks, hfix, himage, ?_⟩
  intro x
  constructor
  · intro hx
    have hmem := himage.subset ⟨x, hx, rfl⟩
    rw [hval x]
    exact hmem.2
  · intro hx
    obtain ⟨y, hy, heq⟩ := himage.superset ⟨(e x).property, hx⟩
    have hyK : y ∈ K.space := by
      have hyB := zV (K.bJ4 A) hy
      exact K.azA.aaN ▸ hyB
    have hey : e ⟨y, hyK⟩ = e x := Subtype.ext ((hval ⟨y, hyK⟩).trans heq)
    have hyx : y = (x : E) := congrArg Subtype.val (e.injective hey)
    rwa [hyx] at hy
end Geometry.SimplicialComplex
end
section
open Set unitInterval
namespace Geometry.SimplicialComplex
theorem q8O
    {E ι : Type*} [Qb E] [Qf ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    (J Q K K₀ : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    (hcv : Convex ℝ J.space) (hQJ : Q ≤ J)
    (cW : frontier J.space ⊆ Q.space) (hKJ : K ≤ J)
    (kL : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ K₀.vertices) → s ∈ K₀.faces)
    (auI : K₀.space ⊆ Q.space)
    (hfree : ∀ v ∈ K.vertices, v ∉ K₀.vertices → v ∉ Q.vertices)
    (A : AffineSubspace ℝ E) (hKA : K.space ⊆ A)
    (L : ι → SimplicialComplex ℝ E) (hL : ∀ i, (L i).faces.Finite)
    (hLA : ∀ i, (L i).space ⊆ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : aCl J.space Q.space ε,
      J.n9 (H.map 1) ∧
      (∀ t x, x ∈ K₀.space → H.map t x = x) ∧
      (∀ t x, H.map t x - x ∈ A.direction) ∧
      ∀ i s, s ∈ K.faces → s ∉ K₀.faces → ∀ t, t ∈ (L i).faces →
        affineSpan ℝ (H.map 1 '' (s : Set E) ∪ (t : Set E)) = A ∨
          Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (s : Set E))))
            (convexHull ℝ (t : Set E)) := by
  classical
  have hK : K.faces.Finite := hJ.subset hKJ
  let V : Set E := K.vertices \ K₀.vertices
  have hV : V.Finite := (K.asy hK).sdiff
  let l : List E := hV.toFinset.toList
  have hmem (v : E) : v ∈ l ↔ v ∈ V := by
    simp only [l, Finset.mem_toList, hV.mem_toFinset]
  have aeu (v : E) (hv : v ∈ l) : v ∈ J.vertices :=
    hKJ ((hmem v).mp hv).1
  have kks (v : E) (hv : v ∈ l) : v ∈ A :=
    hKA (K.vertices_subset_space ((hmem v).mp hv).1)
  have aGM (v : E) (hv : v ∈ l) : v ∉ Q.vertices := by
    have h := (hmem v).mp hv
    exact hfree v h.1 h.2
  let T : Set E := K.vertices ∪ ⋃ i, (L i).vertices
  have hT : T.Finite := (K.asy hK).union
    (Set.finite_iUnion fun i => (L i).asy (hL i))
  have hTA : T ⊆ A := by
    intro x hx
    rcases hx with hx | hx
    · exact hKA (K.vertices_subset_space hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hLA i ((L i).vertices_subset_space hi)
  obtain ⟨H, a18, bYJ, eDB, mQx⟩ :=
    abhE J Q hJ hcv hQJ cW A l
      hV.toFinset.nodup_toList aeu kks aGM T hT hTA hε
  have abhO (x : E) (hx : x ∈ A) : H.map 1 x ∈ A := by
    simpa only [vadd_eq_add, sub_add_cancel] using
      A.vadd_mem_of_mem_direction (eDB 1 x) hx
  refine ⟨H, a18, fun t x hx => H.a4Q t x (auI hx), eDB, ?_⟩
  intro i s hs hs₀ t ht
  have f8H (w : E) (hw : w ∈ s) : w ∈ K.vertices :=
    K.down_closed hs (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)
  have q8P (w : E) (hw : w ∈ t) : w ∈ (L i).vertices :=
    (L i).down_closed ht (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)
  have hexists : ∃ v ∈ s, v ∉ K₀.vertices := by
    by_contra h
    push Not at h
    exact hs₀ (kL s hs h)
  have aeG : ∃ v ∈ l, v ∈ s := by
    obtain ⟨v, hv, hv₀⟩ := hexists
    exact ⟨v, (hmem v).mpr ⟨f8H v hv, hv₀⟩, hv⟩
  apply abgX A l (H.map 1) T mQx s t aeG
  · intro w hw hwl
    rw [bYJ 1 w (hKJ (f8H w hw)) hwl]
    exact Or.inl (f8H w hw)
  · intro w hw
    exact Or.inr (mem_iUnion.mpr ⟨i, q8P w hw⟩)
  · intro w hw
    exact abhO w (hKA (K.vertices_subset_space (f8H w hw)))
  · intro w hw
    exact hLA i ((L i).vertices_subset_space (q8P w hw))
end Geometry.SimplicialComplex
end
section
open scoped BigOperators
open PreAbstractSimplicialComplex.afK
namespace PreAbstractSimplicialComplex.afK
variable {ι β : Type*} [Fintype ι] [Fintype β]
  (A : PreAbstractSimplicialComplex ι)
noncomputable def gU7 (B : β → Edge A → Prop) :
    (β → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) (Edge A → ZMod 2) :=
  ∑ i, (LinearMap.proj i).smulRight (dus A (B i))
open Classical in
theorem mVN (B : β → Edge A → Prop) (r : β → ZMod 2) :
    gU7 A B r = ∑ i, r i • dus A (B i) := by
  simp [gU7]
open Classical in
theorem q66
    (B : β → Edge A → Prop)
    (hdis : ∀ i j, i ≠ j → ∀ e, B i e → ¬ B j e)
    (r : β → ZMod 2) {i : β} {e : Edge A} (he : B i e) :
    gU7 A B r (Pi.single e 1) = r i := by
  classical
  rw [mVN, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul, q65]
  rw [Finset.sum_eq_single i]
  · simp only [if_pos he, mul_one]
  · intro j _ hji
    simp only [if_neg (hdis i j hji.symm e he), mul_zero]
  · simp
open Classical in
theorem abeh
    (B : β → Edge A → Prop)
    (hdis : ∀ i j, i ≠ j → ∀ e, B i e → ¬ B j e)
    (hne : ∀ i, ∃ e, B i e) : Function.Injective (gU7 A B) := by
  intro r s hrs
  funext i
  obtain ⟨e, he⟩ := hne i
  exact (q66 A B hdis r he).symm.trans
    ((congrArg (fun c ↦ c (Pi.single e 1)) hrs).trans
      (q66 A B hdis s he))
open Classical in
theorem abdN [Nonempty β]
    (B : β → Edge A → Prop)
    (hdis : ∀ i j, i ≠ j → ∀ e, B i e → ¬ B j e)
    (hne : ∀ i, ∃ e, B i e)
    (bap : ∀ i, (apR A).dualMap (dus A (B i)) = 0)
    (k9 : ∀ e : Edge A,
      (azV A e).card = if ∃ i, B i e then 1 else 2)
    (htri : (bNt A).Connected) :
    Nat.card β + Nat.card (Triangle A) ≤
      Module.finrank (ZMod 2) (LinearMap.ker (apR A).dualMap) + 1 := by
  classical
  let W := LinearMap.range (gU7 A B)
  let T := LinearMap.range (ak5 A).dualMap
  let Z := LinearMap.ker (apR A).dualMap
  have hW : Module.finrank (ZMod 2) W = Nat.card β := by
    have h := LinearMap.finrank_range_of_inj (abeh A B hdis hne)
    simpa only [Module.finrank_pi, Nat.card_eq_fintype_card] using h
  have hone : ∃ e : Edge A, (azV A e).card = 1 := by
    obtain ⟨i⟩ := ‹Nonempty β›
    obtain ⟨e, he⟩ := hne i
    exact ⟨e, by rw [k9, if_pos ⟨i, he⟩]⟩
  have hle (e : Edge A) : (azV A e).card ≤ 2 := by
    rw [k9]
    split_ifs <;> norm_num
  have hT : Module.finrank (ZMod 2) T = Nat.card (Triangle A) := by
    have h := (ak5 A).dualMap.finrank_range_add_finrank_ker
    rw [mVO A hle htri.preconnected hone,
      add_zero, Subspace.dual_finrank_eq, Module.finrank_pi] at h
    simpa only [Nat.card_eq_fintype_card] using h
  have hInf : (W ⊓ T : Submodule (ZMod 2) _) ≤
      Submodule.span (ZMod 2) {dus A (fun e ↦ ∃ i, B i e)} := by
    rintro z ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
    obtain ⟨a, _, ha⟩ := abef A
      (fun e ↦ ∃ i, B i e) (fun e ↦ by
        by_cases he : ∃ i, B i e <;> simpa only [he, ite_true, ite_false] using k9 e)
      htri c (by
        intro e he
        rw [hc, ← hr, mVN, LinearMap.sum_apply]
        apply Finset.sum_eq_zero
        intro i _
        simp only [LinearMap.smul_apply, smul_eq_mul, q65,
          if_neg (fun hi ↦ he ⟨i, hi⟩), mul_zero])
    rw [← hc, ha]
    exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton _))
  have afzw : Module.finrank (ZMod 2) (W ⊓ T : Submodule (ZMod 2) _) ≤ 1 :=
    (Submodule.finrank_mono hInf).trans (by
      simpa using finrank_span_le_card
        ({dus A (fun e ↦ ∃ i, B i e)} : Set _))
  have hWZ : W ≤ Z := by
    rintro _ ⟨r, rfl⟩
    change (apR A).dualMap (gU7 A B r) = 0
    rw [mVN, map_sum]
    simp only [map_smul, bap, smul_zero, Finset.sum_const_zero]
  have hTZ : T ≤ Z := by
    rintro _ ⟨c, rfl⟩
    apply LinearMap.ext
    intro v
    change c (ak5 A (apR A v)) = 0
    rw [dgW, map_zero]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq W T
  have hsup := Submodule.finrank_mono (sup_le hWZ hTZ)
  rw [hW, hT] at hdim
  dsimp only [Z] at hsup
  omega
end PreAbstractSimplicialComplex.afK
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qf ℝ E]
  (K N : SimplicialComplex ℝ E)
def auK : SimplicialComplex ℝ E where
  faces := {s | s ∈ K.faces ∧ ∃ t ∈ K.faces, t ∉ N.faces ∧ s ⊆ t}
  indep hs := K.indep hs.1
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
    intro r hrs hr
    obtain ⟨t, ht, htN, hst⟩ := hs.2
    exact ⟨K.down_closed hs.1 hrs hr, t, ht, htN, hrs.trans hst⟩
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1
theorem egW : K.auK N ≤ K := fun _ hs ↦ hs.1
theorem gSJ (hK : K.faces.Finite) :
    (K.auK N).faces.Finite :=
  hK.subset (K.egW N)
theorem q6N (hNK : N ≤ K) :
    N.faces ∪ (K.auK N).faces = K.faces := by
  ext s
  constructor
  · rintro (hs | hs)
    · exact hNK hs
    · exact hs.1
  · intro hs
    by_cases hsN : s ∈ N.faces
    · exact Or.inl hsN
    · exact Or.inr ⟨hs, s, hs, hsN, subset_rfl⟩
theorem gSI :
    (K.auK N).space = ⋃ t ∈ K.faces \ N.faces,
      convexHull ℝ (t : Set E) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨t, ht, htN, hst⟩ := hs.2
    exact mem_iUnion₂.mpr ⟨t, ⟨ht, htN⟩, convexHull_mono hst hxs⟩
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
    exact (K.auK N).convexHull_subset_space
      ⟨ht.1, t, ht.1, ht.2, subset_rfl⟩ hxt
theorem mLb (hNK : N ≤ K) :
    N.space ∪ (K.auK N).space = K.space := by
  apply Subset.antisymm
  · rintro x (hx | hx)
    · obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
      exact K.convexHull_subset_space (hNK hs) hxs
    · obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
      exact K.convexHull_subset_space hs.1 hxs
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    rcases (K.q6N N hNK).symm.subset hs with hs | hs
    · exact Or.inl (N.convexHull_subset_space hs hxs)
    · exact Or.inr ((K.auK N).convexHull_subset_space hs hxs)
theorem q6O (hK : K.faces.Finite) (hNK : N ≤ K) :
    K.aiu + (N ⊓ K.auK N).aiu =
      N.aiu + (K.auK N).aiu :=
  N.dgO (K.auK N) K
    (hK.subset hNK) (K.gSJ N hK)
    (K.q6N N hNK).symm
theorem kjU
    (hdim : ∀ s ∈ K.faces, s.card ≤ 3) {t : Finset E} (htc : t.card = 3) :
    t ∈ (K.auK N).faces ↔ t ∈ K.faces ∧ t ∉ N.faces := by
  constructor
  · rintro ⟨ht, u, hu, huN, htu⟩
    have heq : t = u := Finset.eq_of_subset_of_card_le htu (by simpa [htc] using hdim u hu)
    exact ⟨ht, heq.symm ▸ huN⟩
  · exact fun ht ↦ ⟨ht.1, t, ht.1, ht.2, subset_rfl⟩
theorem f7v
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t) :
    ∀ s ∈ (K.auK N).faces,
      ∃ t ∈ (K.auK N).faces, t.card = 3 ∧ s ⊆ t := by
  rintro s ⟨hs, u, hu, huN, hsu⟩
  obtain ⟨t, ht, htc, hut⟩ := hpure u hu
  have htN : t ∉ N.faces := fun htN ↦
    huN (N.down_closed htN hut (K.nonempty_of_mem_faces hu))
  exact ⟨t, ⟨ht, t, ht, htN, subset_rfl⟩, htc, hsu.trans hut⟩
theorem aaNH
    (hdim : ∀ s ∈ K.faces, s.card ≤ 3) :
    ∀ s ∈ (N ⊓ K.auK N).faces, s.card ≤ 2 := by
  intro s hs
  have hsc := hdim s hs.2.1
  by_contra hnot
  have aGy : s.card = 3 := by omega
  exact ((K.kjU N hdim aGy).mp hs.2).2 hs.1
open Classical in
theorem mLh
    (hK : K.faces.Finite) (hNK : N ≤ K)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (dtd : ∀ s ∈ N.faces, ∃ t ∈ N.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    {s : Finset E} (hs : s ∈ (K.auK N).faces) (hsc : s.card = 2) :
    {t : Finset E | t ∈ (K.auK N).faces ∧
      t.card = 3 ∧ s ⊆ t}.ncard = if s ∈ N.faces then 1 else 2 := by
  classical
  have hdim (t : Finset E) (ht : t ∈ K.faces) : t.card ≤ 3 := by
    obtain ⟨u, _, huc, htu⟩ := hpure t ht
    exact (Finset.card_le_card htu).trans_eq huc
  let S := {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}
  let T := {t : Finset E | t ∈ (K.auK N).faces ∧
    t.card = 3 ∧ s ⊆ t}
  have hST : S.Finite := hK.subset fun _ ht ↦ ht.1
  have hsub : T ⊆ S := fun _ ht ↦ ⟨ht.1.1, ht.2⟩
  have hcount : S.ncard = 2 := k9 s hs.1 hsc
  change T.ncard = _
  by_cases hsN : s ∈ N.faces
  · rw [if_pos hsN]
    obtain ⟨r, hr, hrc, hsr⟩ := dtd s hsN
    obtain ⟨u, hu, huc, hsu⟩ := K.f7v N hpure s hs
    have huN := ((K.kjU N hdim huc).mp hu).2
    have hru : r ≠ u := fun he ↦ huN (he ▸ hr)
    have hpair : S = {r, u} := by
      apply (eq_of_subset_of_ncard_le ?_ ?_ hST).symm
      · rintro t (rfl | rfl)
        · exact ⟨hNK hr, hrc, hsr⟩
        · exact ⟨hu.1, huc, hsu⟩
      · rw [hcount, ncard_pair hru]
    have hT : T = {u} := by
      ext t
      constructor
      · intro ht
        rcases hpair.subset (hsub ht) with rfl | rfl
        · exact (((K.kjU N hdim hrc).mp ht.1).2 hr).elim
        · rfl
      · rintro rfl
        exact ⟨hu, huc, hsu⟩
    rw [hT, ncard_singleton]
  · rw [if_neg hsN]
    have hTS : T = S := by
      apply Subset.antisymm hsub
      intro t ht
      have htN : t ∉ N.faces := fun htN ↦
        hsN (N.down_closed htN ht.2.2 (K.nonempty_of_mem_faces hs.1))
      exact ⟨(K.kjU N hdim ht.2.1).mpr ⟨ht.1, htN⟩, ht.2⟩
    exact hTS ▸ hcount
theorem abdU [Fintype K.faces]
    (L : SimplicialComplex ℝ E) [Finite L.faces] (hLK : L ≤ K) :
    Disjoint (K.aaB.auK
      (K.ai9 L)).space L.space := by
  rw [disjoint_left]
  intro x hx hxL
  rw [gSI] at hx
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
  exact ht.2 (K.mVD hLK ht.1 ⟨x, hxt, hxL⟩)
end Geometry.SimplicialComplex
end
section
open Set unitInterval
namespace Geometry.SimplicialComplex
theorem mG4
    {E ι : Type*} [Qb E] [Qf ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    (J Q K K₀ : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    (hcv : Convex ℝ J.space) (hQJ : Q ≤ J)
    (cW : frontier J.space ⊆ Q.space) (hKJ : K ≤ J)
    (kL : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ K₀.vertices) → s ∈ K₀.faces)
    (auI : K₀.space ⊆ Q.space)
    (hfree : ∀ v ∈ K.vertices, v ∉ K₀.vertices → v ∉ Q.vertices)
    (L : ι → SimplicialComplex ℝ E) (hL : ∀ i, (L i).faces.Finite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : aCl J.space Q.space ε,
      J.n9 (H.map 1) ∧
      (∀ t x, x ∈ K₀.space → H.map t x = x) ∧
      ∀ i s, s ∈ K.faces → s ∉ K₀.faces → ∀ t, t ∈ (L i).faces →
        affineSpan ℝ (H.map 1 '' (s : Set E) ∪ (t : Set E)) = ⊤ ∨
          Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (s : Set E))))
            (convexHull ℝ (t : Set E)) := by
  classical
  have hK : K.faces.Finite := hJ.subset hKJ
  let V : Set E := K.vertices \ K₀.vertices
  have hV : V.Finite := (K.asy hK).sdiff
  let l : List E := hV.toFinset.toList
  have hmem (v : E) : v ∈ l ↔ v ∈ V := by
    simp only [l, Finset.mem_toList, hV.mem_toFinset]
  have aeu (v : E) (hv : v ∈ l) : v ∈ J.vertices :=
    hKJ ((hmem v).mp hv).1
  have aGM (v : E) (hv : v ∈ l) : v ∉ Q.vertices := by
    have h := (hmem v).mp hv
    exact hfree v h.1 h.2
  let T : Set E := J.vertices ∪ ⋃ i, (L i).vertices
  have hT : T.Finite := (J.asy hJ).union
    (Set.finite_iUnion fun i => (L i).asy (hL i))
  obtain ⟨H, a18, bYJ, mQx⟩ :=
    aa22 J Q hJ hcv hQJ cW l
      hV.toFinset.nodup_toList aeu aGM T hT hε
  refine ⟨H, a18, fun t x hx => H.a4Q t x (auI hx), ?_⟩
  intro i s hs hs₀ t ht
  have f8H (w : E) (hw : w ∈ s) : w ∈ K.vertices :=
    K.down_closed hs (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)
  have hexists : ∃ v ∈ s, v ∉ K₀.vertices := by
    by_contra h
    push Not at h
    exact hs₀ (kL s hs h)
  have aeG : ∃ v ∈ l, v ∈ s := by
    obtain ⟨v, hv, hv₀⟩ := hexists
    exact ⟨v, (hmem v).mpr ⟨f8H v hv, hv₀⟩, hv⟩
  apply aa23 l
    (H.map 1) T mQx s t aeG
  · intro w hw hwl
    have hwJ : w ∈ J.vertices := hKJ (f8H w hw)
    rw [bYJ 1 w hwJ hwl]
    exact Or.inl hwJ
  · intro w hw
    exact Or.inr (mem_iUnion.mpr ⟨i, (L i).down_closed ht
      (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)⟩)
end Geometry.SimplicialComplex
end
section
open PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qf ℝ E]
  (K A : SimplicialComplex ℝ E)
local notation "KA" => K.lJ.toPreAbstractSimplicialComplex
local notation "AA" => A.lJ.toPreAbstractSimplicialComplex
theorem khE (hAK : A ≤ K)
    (a : K.vertices → ZMod 2) :
    apR AA (a ∘ K.cVR A hAK) =
      (apR KA a) ∘ K.a9C A hAK 2 := by
  classical
  funext e
  change apR AA (a ∘ K.cVR A hAK) e =
    apR KA a (K.a9C A hAK 2 e)
  rw [e2o, e2o,
    K.khI, Finset.sum_map]
  rfl
variable [Fintype K.vertices] [Fintype A.vertices]
open Classical in
theorem aa2K (hAK : A ≤ K) (t : Triangle AA) :
    dYN KA (K.a9C A hAK 3 t) =
      (dYN AA t).map (K.a9C A hAK 2) := by
  ext s
  simp only [dYN, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro hst
    obtain ⟨u, ⟨hu, hut⟩, _⟩ := K.aa2L A hAK s t hst
    exact ⟨u, hut, hu⟩
  · rintro ⟨u, hut, rfl⟩
    exact (K.q1l A hAK u t).mpr hut
theorem iRb (hAK : A ≤ K)
    (z : Edge KA → ZMod 2) :
    ak5 AA (z ∘ K.a9C A hAK 2) =
      (ak5 KA z) ∘ K.a9C A hAK 3 := by
  classical
  funext t
  change ak5 AA (z ∘ K.a9C A hAK 2) t =
    ak5 KA z (K.a9C A hAK 3 t)
  rw [f8C, f8C,
    K.aa2K A hAK, Finset.sum_map]
  rfl
theorem aa2M (hAK : A ≤ K)
    (c : Module.Dual (ZMod 2) (Triangle AA → ZMod 2)) :
    (ak5 KA).dualMap
        ((LinearMap.funLeft (ZMod 2) (ZMod 2)
          (K.a9C A hAK 3)).dualMap c) =
      (LinearMap.funLeft (ZMod 2) (ZMod 2)
        (K.a9C A hAK 2)).dualMap ((ak5 AA).dualMap c) := by
  ext z
  change c ((ak5 KA z) ∘ K.a9C A hAK 3) =
    c (ak5 AA (z ∘ K.a9C A hAK 2))
  rw [K.iRb A hAK]
end Geometry.SimplicialComplex
end
section
open PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qf ℝ E] [Qw E]
  (K : SimplicialComplex ℝ E) [Fintype K.vertices]
local notation "L" => K.lJ.toPreAbstractSimplicialComplex
open Classical in
noncomputable def abk0
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3)
    (k9 : ∀ e : Edge L, (azV L e).card = 2)
    (abz : ∀ p : K.vertices,
      (K.aaQ {p.val}).lJ.pZ.Preconnected) :
    LinearMap.ker (apR L) ≃ₗ[ZMod 2]
      LinearMap.ker (ak5 L).dualMap := by
  classical
  have n8 (s : Finset K.vertices) (hs : s ∈ K.lJ.faces) :
      ∃ q : Triangle L, s ⊆ q.val := by
    obtain ⟨q, hq, hsq, hqc⟩ := hpure _ hs
    let qg : Triangle K.toPreAbstractSimplicialComplex := ⟨q, hq, hqc⟩
    refine ⟨(K.aFD 3).symm qg, ?_⟩
    apply Finset.map_subset_map.mp
    change s.map (Function.Embedding.subtype _) ⊆
      ((K.aFD 3).symm qg).val.map (Function.Embedding.subtype _)
    rw [K.bQX]
    exact hsq
  have adp (p : K.vertices) : ∃ q : Triangle L, p ∈ q.val := by
    obtain ⟨q, hq⟩ := n8 {p} (K.lJ.singleton_mem p)
    exact ⟨q, hq (Finset.mem_singleton_self p)⟩
  choose t ht using adp
  have agu (q : Triangle L) : ∃ p : K.vertices, p ∈ q.val :=
    Finset.card_pos.mp (by rw [q.property.2]; decide)
  choose v hv using agu
  have apV (b : Triangle L → ZMod 2) (q : Triangle L) :
      dZn (Triangle L) b (Pi.single q 1) = b q := by
    convert mXq (Triangle L) b q using 1
    congr 1
    funext s
    by_cases hs : s = q <;> simp [hs]
  have yI (a : LinearMap.ker (apR L)) :
      (ak5 L).dualMap
        (dZn (Triangle L) (fun q => a.val (v q))) = 0 :=
    abk1 L k9 v hv a.val a.property
  have ano (c : LinearMap.ker (ak5 L).dualMap) :
      apR L (fun p => c.val (Pi.single (t p) 1)) = 0 := by
    funext e
    rw [e2o]
    obtain ⟨u, w, huw, he⟩ := Finset.card_eq_two.mp e.property.2
    obtain ⟨q, heq⟩ := n8 e.val e.property.1
    have huq : u ∈ q.val := heq (by rw [he]; simp)
    have hwq : w ∈ q.val := heq (by rw [he]; simp)
    have hu := K.mYd hpure
      (fun e => (k9 e).le) u (abz u) c.val c.property (t u) q (ht u) huq
    have hw := K.mYd hpure
      (fun e => (k9 e).le) w (abz w) c.val c.property (t w) q (ht w) hwq
    rw [he, Finset.sum_pair huw, hu, hw]
    exact CharTwo.add_self_eq_zero (c.val (Pi.single q 1))
  refine {
    toFun := fun a => ⟨dZn (Triangle L) (fun q => a.val (v q)), yI a⟩
    invFun := fun c => ⟨fun p => c.val (Pi.single (t p) 1), ano c⟩
    left_inv := by
      intro a
      apply Subtype.ext
      funext p
      change dZn (Triangle L) (fun q => a.val (v q))
        (Pi.single (t p) 1) = a.val p
      rw [apV]
      exact mYe L a.val a.property (t p).property.1 (hv (t p)) (ht p)
    right_inv := by
      intro c
      apply Subtype.ext
      apply (Pi.basisFun (ZMod 2) (Triangle L)).ext
      intro q
      rw [Pi.basisFun_apply]
      change dZn (Triangle L)
        (fun s => c.val (Pi.single (t (v s)) 1)) (Pi.single q 1) =
          c.val (Pi.single q 1)
      rw [apV]
      exact K.mYd hpure
        (fun e => (k9 e).le) (v q) (abz (v q)) c.val c.property
        (t (v q)) q (ht (v q)) (hv q)
    map_add' := by
      intro a b
      apply Subtype.ext
      exact (dZn (Triangle L)).map_add
        (fun q => a.val (v q)) (fun q => b.val (v q))
    map_smul' := by
      intro r a
      apply Subtype.ext
      exact (dZn (Triangle L)).map_smul r (fun q => a.val (v q)) }
end Geometry.SimplicialComplex
end
section
namespace PreAbstractSimplicialComplex.afK
variable {ι : Type*} (A : PreAbstractSimplicialComplex ι)
def ayq (T : SimpleGraph ι) : SimpleGraph (Triangle A) where
  Adj q r := q ≠ r ∧ ∃ e : Edge A,
    ¬bEb A T e ∧ e.val ⊆ q.val ∧ e.val ⊆ r.val
  symm := ⟨by
    rintro q r ⟨hqr, e, he, heq, her⟩
    exact ⟨Ne.symm hqr, e, he, her, heq⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
variable [Fintype ι]
theorem q95 (T : SimpleGraph ι) (hT : T.IsAcyclic)
    (k9 : ∀ e : Edge A, (azV A e).card = 2)
    (htri : (bNt A).Connected) :
    (ayq A T).Connected := by
  classical
  let G := ayq A T
  let : Nonempty (Triangle A) := htri.nonempty
  refine ⟨?_⟩
  intro q r
  by_contra hnot
  let a : Triangle A → ZMod 2 := fun t => if G.Reachable q t then 1 else 0
  let c := dZn (Triangle A) a
  have apV (t : Triangle A) : c (Pi.single t 1) = a t := by
    convert mXq (Triangle A) a t using 1
    congr 1
    funext s
    by_cases hs : s = t <;> simp [hs]
  have bap : (apR A).dualMap ((ak5 A).dualMap c) = 0 := by
    apply LinearMap.ext
    intro v
    change c (ak5 A (apR A v)) = 0
    rw [dgW, map_zero]
  have hsupport (e : Edge A) (he : ¬bEb A T e) :
      (ak5 A).dualMap c (Pi.single e 1) = 0 := by
    obtain ⟨s, t, hst, hpair⟩ := Finset.card_eq_two.mp (k9 e)
    have hes : e.val ⊆ s.val := (Finset.mem_filter.mp
      (show s ∈ azV A e by rw [hpair]; simp)).2
    have het : e.val ⊆ t.val := (Finset.mem_filter.mp
      (show t ∈ azV A e by rw [hpair]; simp)).2
    have hadj : G.Adj s t := ⟨hst, e, he, hes, het⟩
    have hast : a s = a t := by
      have h : G.Reachable q s ↔ G.Reachable q t :=
        ⟨fun hs => hs.trans hadj.reachable, fun ht => ht.trans hadj.symm.reachable⟩
      dsimp only [a]
      by_cases hs : G.Reachable q s
      · rw [if_pos hs, if_pos (h.mp hs)]
      · rw [if_neg hs, if_neg (fun ht => hs (h.mpr ht))]
    rw [f9J, hpair, Finset.sum_pair hst,
      apV, apV, hast]
    exact CharTwo.add_self_eq_zero (a t)
  have hc := aa3h A T hT
    ((ak5 A).dualMap c) bap hsupport
  have hconstant := q7X A (fun e => (k9 e).le)
    htri.preconnected c hc q r
  rw [apV, apV] at hconstant
  change (if G.Reachable q q then (1 : ZMod 2) else 0) =
    (if G.Reachable q r then (1 : ZMod 2) else 0) at hconstant
  rw [if_pos (SimpleGraph.Reachable.refl q), if_neg hnot] at hconstant
  exact one_ne_zero hconstant
end PreAbstractSimplicialComplex.afK
end
section
namespace Sym2
variable {ι : Type*} [Qw ι]
theorem toFinset_injective : Function.Injective (toFinset : Sym2 ι → Finset ι) := by
  intro p q h
  apply Sym2.ext
  intro x
  rw [← mem_toFinset, ← mem_toFinset, h]
end Sym2
open PreAbstractSimplicialComplex.afK
namespace AbstractSimplicialComplex
variable {ι : Type*} [Qw ι] (A : AbstractSimplicialComplex ι)
theorem kko (T : SimpleGraph ι) (hT : T ≤ A.pZ)
    (q : T.edgeSet) :
    ∃ e : Edge A.toPreAbstractSimplicialComplex,
      e.val = q.val.toFinset ∧ bEb A.toPreAbstractSimplicialComplex T e := by
  rcases q with ⟨q, hq⟩
  induction q using Sym2.ind with
  | h u v =>
    have huv := T.mem_edgeSet.mp hq
    let e : Edge A.toPreAbstractSimplicialComplex :=
      ⟨{u, v}, (hT huv).2, Finset.card_pair huv.ne⟩
    refine ⟨e, ?_, u, v, huv, ?_⟩
    · exact Sym2.toFinset_mk_eq.symm
    · ext x
      simp only [e, Finset.mem_insert, Finset.mem_singleton]
noncomputable def ablf (T : SimpleGraph ι) (hT : T ≤ A.pZ) :
    T.edgeSet ≃ {e : Edge A.toPreAbstractSimplicialComplex //
      bEb A.toPreAbstractSimplicialComplex T e} := by
  classical
  choose f n8 hmark using A.kko T hT
  let j : T.edgeSet → {e : Edge A.toPreAbstractSimplicialComplex //
      bEb A.toPreAbstractSimplicialComplex T e} := fun q => ⟨f q, hmark q⟩
  apply Equiv.ofBijective j
  constructor
  · intro p q hpq
    apply Subtype.ext
    apply Sym2.toFinset_injective
    have h := congrArg (fun e : {e : Edge A.toPreAbstractSimplicialComplex //
      bEb A.toPreAbstractSimplicialComplex T e} => e.val.val) hpq
    change (f p).val = (f q).val at h
    rwa [n8 p, n8 q] at h
  · intro e
    obtain ⟨u, v, huv, he⟩ := e.property
    let q : T.edgeSet := ⟨s(u, v), T.mem_edgeSet.mpr huv⟩
    refine ⟨q, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change (f q).val = e.val.val
    rw [n8 q]
    ext x
    rw [he]
    simp only [q, Sym2.mem_toFinset, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
theorem mTF (T : SimpleGraph ι) (hT : T ≤ A.pZ) :
    Nat.card T.edgeSet = Nat.card {e : Edge A.toPreAbstractSimplicialComplex //
      bEb A.toPreAbstractSimplicialComplex T e} :=
  Nat.card_congr (A.ablf T hT)
end AbstractSimplicialComplex
end
section
open Set
namespace Geometry
theorem e5.cwp {E F X ι : Type*}
    [Qb E] [Qf ℝ E] [FiniteDimensional ℝ E]
    [Qb F] [Qf ℝ F] [FiniteDimensional ℝ F]
    [Qc X]
    {e : ι → Qd X F} {f : E → X}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hf : e5 e f K.space) (G : X ≃ₜ X)
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (hG : ∀ i j, (e i).symm.trans (G.toOpenPartialHomeomorph.trans (e j)) ∈
      jz F) :
    e5 e (G ∘ f) K.space := by
  have hcont : Qq (G ∘ f) K.space := G.continuous.comp_continuousOn hf.continuousOn
  refine ⟨hcont, ?_⟩
  intro x
  obtain ⟨i, J, V, _, _, hV, hxV, hVJ, hfJ, aae⟩ := hf.coordinates x
  obtain ⟨j, hxj⟩ := hcover (G (f x))
  let O : Set K.space := V ∩ (fun y => G (f y)) ⁻¹' (e j).source
  have hO : IsOpen O := hV.inter ((e j).open_source.preimage
    (hcont.comp_continuous continuous_subtype_val (fun y => y.property)))
  obtain ⟨L, W, hL, hLK, hW, hxW, hWL, hLO⟩ :=
    K.a7f hK x hO ⟨hxV, hxj⟩
  have hLV (y : E) (hy : y ∈ L.space) : (⟨y, hLK hy⟩ : K.space) ∈ V :=
    (hLO (show (⟨y, hLK hy⟩ : K.space) ∈ Subtype.val ⁻¹' L.space from hy)).1
  have hLj (y : E) (hy : y ∈ L.space) : G (f y) ∈ (e j).source :=
    (hLO (show (⟨y, hLK hy⟩ : K.space) ∈ Subtype.val ⁻¹' L.space from hy)).2
  have hLJ : L.space ⊆ J.space := by
    intro y hy
    exact hVJ ⟨⟨y, hLK hy⟩, hLV y hy, rfl⟩
  let T := (e i).symm.trans (G.toOpenPartialHomeomorph.trans (e j))
  have aw1 : k7 T T.source :=
    ((aTW F T).mp (hG i j)).1
  have hmaps : MapsTo ((e i) ∘ f) L.space T.source := by
    intro y hy
    have hfi : f y ∈ (e i).source := hfJ (hLJ hy)
    refine ⟨(e i).map_source hfi, mem_univ _, ?_⟩
    change G ((e i).symm ((e i) (f y))) ∈ (e j).source
    rw [(e i).left_inv hfi]
    exact hLj y hy
  refine ⟨j, L, W, hL, hLK, hW, hxW, hWL, fun y hy => hLj y hy, ?_⟩
  apply (aw1.afH (aae.restrict L hL hLJ) hmaps).congr
  intro y hy
  change (e j) (G ((e i).symm ((e i) (f y)))) = (e j) (G (f y))
  rw [(e i).left_inv (hfJ (hLJ hy))]
end Geometry
end
section
open Set
namespace Geometry
theorem e5.c4F
    {E F X ι : Type*} [Qb E] [Qf ℝ E]
    [FiniteDimensional ℝ E] [Qb F] [Qf ℝ F]
    [FiniteDimensional ℝ F] [Qc X]
    {e : ι → Qd X F}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : e5 e f K.space)
    (Q : Qd X F)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz F)
    (himage : MapsTo f K.space Q.source) :
    fF (Q ∘ f) K.space := by
  apply K.duf hK
  intro x
  obtain ⟨i, N, V, _, hNK, hV, hxV, hVN, hfi, aae⟩ := hf.coordinates x
  have apo := ((aTW F _).mp (hQ i)).1
  have akj := apo.afH aae (by
    intro y hy
    change e i (f y) ∈ (e i).target ∧ (e i).symm (e i (f y)) ∈ Q.source
    refine ⟨(e i).mapsTo (hfi hy), ?_⟩
    rw [(e i).left_inv (hfi hy)]
    exact himage (hNK hy))
  have nT : fF (Q ∘ f) N.space := akj.congr (by
    intro y hy
    change Q ((e i).symm (e i (f y))) = Q (f y)
    rw [(e i).left_inv (hfi hy)])
  obtain ⟨J, hJ, hJN, hJF⟩ := nT
  exact ⟨J, V, hJ, hV, hxV, fun y hy => hJN.symm.subset (hVN hy), hJF⟩
end Geometry
end
section
open Set
namespace Geometry.SimplicialComplex
variable {V E : Type*} [Qb V] [Qf ℝ V]
  [FiniteDimensional ℝ V] [Qw V]
  [Qb E] [Qf ℝ E] [FiniteDimensional ℝ E]
theorem gRE
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (ac6 : ∀ p : V, {p} ∈ K.faces → ∃ a : V → E,
      (K.ags {p}).n9 a ∧
      InjOn a (K.ags {p}).space ∧
      a p ∈ interior (a '' (K.ags {p}).space)) :
    ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = Module.finrank ℝ E + 1 := by
  classical
  intro s hs
  obtain ⟨p, hps⟩ := K.nonempty_of_mem_faces hs
  have hp : {p} ∈ K.faces :=
    K.down_closed hs (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
  obtain ⟨a, hf, hinj, hint⟩ := ac6 p hp
  let S := K.ags {p}
  have hS : S.faces.Finite := gZf hK {p}
  have hsS : s ∈ S.faces := ⟨hs, by simpa [Finset.singleton_union, hps] using hs⟩
  let J := hf.afc hinj
  have hJ : J.faces.Finite := hf.apx hinj hS
  have hsJ : s.image a ∈ J.faces :=
    (hf.aNm hinj (S.subset_space hsS)).mpr hsS
  have cEc : a p ∈ interior J.space := by
    rw [hf.akX hinj]
    exact hint
  obtain ⟨t, ht, hst, htcard⟩ := J.iYw hJ hsJ
    ⟨a p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩), cEc⟩
  rw [hf.aq0 hinj] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  refine ⟨u, hu.1, ?_, ?_⟩
  · intro v hvs
    obtain ⟨w, hwu, hwv⟩ := Finset.mem_image.mp
      (hst (Finset.mem_image.mpr ⟨v, hvs, rfl⟩))
    have iN4 := hinj (S.subset_space hu hwu) (S.subset_space hsS hvs) hwv
    exact iN4 ▸ hwu
  · exact (Finset.card_image_iff.mpr (hinj.mono (S.subset_space hu))).symm.trans htcard
theorem abTk
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (ac6 : ∀ p : V, {p} ∈ K.faces → ∃ a : V →ᴬ[ℝ] E,
      InjOn a (K.ags {p}).space ∧
      a p ∈ interior (a '' (K.ags {p}).space)) :
    ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = Module.finrank ℝ E + 1 := by
  apply K.gRE hK
  intro p hp
  obtain ⟨a, hinj, hint⟩ := ac6 p hp
  exact ⟨a, (K.ags {p}).wY a, hinj, hint⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
variable {E : Type*} [Qb E] [Qf ℝ E]
  [FiniteDimensional ℝ E]
theorem AffineMap.gTm (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0) :
    interior {x | A x ≤ 0} = {x | A x < 0} := by
  have hopen := A.isOpenMap A.continuous_of_finiteDimensional
    (A.linear_surjective_iff.mp (LinearMap.surjective hA))
  simpa only [interior_Iic, preimage, mem_Iic, mem_Iio] using
    (hopen.preimage_interior_eq_interior_preimage A.continuous_of_finiteDimensional
      (Iic (0 : ℝ))).symm
theorem eCy {ι : Type*} [Finite ι]
    (A : ι → E →ᵃ[ℝ] ℝ) (hA : ∀ i, (A i).linear ≠ 0) :
    interior {x | ∀ i, A i x ≤ 0} = {x | ∀ i, A i x < 0} := by
  simp only [ofPred_forall, interior_iInter_of_finite]
  exact iInter_congr fun i => (A i).gTm (hA i)
theorem ac1k {ι : Type*} [Finite ι]
    (A : ι → E →ᵃ[ℝ] ℝ) (hA : ∀ i, (A i).linear ≠ 0) :
    frontier {x | ∀ i, A i x ≤ 0} =
      {x | (∀ i, A i x ≤ 0) ∧ ∃ i, A i x = 0} := by
  classical
  have hclosed : IsClosed {x | ∀ i, A i x ≤ 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (A i).continuous_of_finiteDimensional
      continuous_const
  rw [frontier, hclosed.closure_eq, eCy A hA]
  ext x
  change ((∀ i, A i x ≤ 0) ∧ ¬ ∀ i, A i x < 0) ↔
    ((∀ i, A i x ≤ 0) ∧ ∃ i, A i x = 0)
  constructor
  · rintro ⟨hx, hstrict⟩
    obtain ⟨i, hi⟩ := not_forall.mp hstrict
    exact ⟨hx, i, le_antisymm (hx i) (not_lt.mp hi)⟩
  · rintro ⟨hx, i, hi⟩
    refine ⟨hx, fun hstrict => ?_⟩
    have h := hstrict i
    rw [hi] at h
    exact lt_irrefl _ h
namespace Set
theorem IsCompact.b3f {s : Set E}
    (hs : Qk s) (H : Finset (E →ᵃ[ℝ] ℝ))
    (hrep : s = {x | ∀ A ∈ H, A x ≤ 0}) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = s := by
  obtain ⟨K, hK, hSK, _⟩ := SimplicialComplex.a3s
    hs isOpen_univ (subset_univ _)
  obtain ⟨L, hL, oD⟩ := K.bKa hK H
  rw [← hrep] at oD
  exact ⟨L, hL, oD.trans (inter_eq_right.mpr (fun _ hx => interior_subset (hSK hx)))⟩
theorem e11 {s : Set E}
    (hs : Qk s) (H : Finset (E →ᵃ[ℝ] ℝ))
    (hrep : s = {x | ∀ A ∈ H, A x ≤ 0}) (hne : (interior s).Nonempty) :
    c8 E s (frontier s) := by
  obtain ⟨K, hK, oD⟩ := hs.b3f H hrep
  have hcv : Convex ℝ s := by
    rw [hrep]
    simp only [ofPred_forall]
    exact convex_iInter fun A => convex_iInter fun _ => (convex_Iic (0 : ℝ)).affine_preimage A
  exact dtb hs hcv hne K hK oD
end Set
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {M E V : Type*} [Qc M]
  [Qb E] [Qf ℝ E]
  [Qb V] [Qf ℝ V] [Qw V]
theorem ac0J
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite) (H : K.space ≃ₜ M)
    {ι : Type*} (e : ι → Qd M E) (U : ι → Set M)
    (hU : ∀ i, IsOpen (U i)) (hUs : ∀ i, U i ⊆ (e i).source)
    (hcover : ∀ x : M, ∃ i, x ∈ U i) (a : ι → V →ᴬ[ℝ] E)
    (ha : ∀ i, ∀ y : K.space, H y ∈ U i → e i (H y) = a i y) :
    ∃ L : SimplicialComplex ℝ V, L.faces.Finite ∧ L.aqi K ∧
      ∀ p : V, {p} ∈ L.faces → ∃ i,
        InjOn (a i) (L.ags {p}).space ∧
        a i p ∈ interior (a i '' (L.ags {p}).space) := by
  classical
  let W : ι → Set K.space := fun i => H ⁻¹' U i
  have hW (i : ι) : IsOpen (W i) := (hU i).preimage H.continuous
  have b2P (y : K.space) : ∃ i, y ∈ W i := hcover (H y)
  obtain ⟨L, hL, hLK, ac6⟩ := K.fv8 hK W hW b2P
  let H' : L.space ≃ₜ M := (Homeomorph.setCongr hLK.aaN).trans H
  refine ⟨L, hL, hLK, ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := ac6 p hp
  have lP (y : L.space) (hy : (y : V) ∈ (L.ags {p}).space) :
      H' y ∈ U i := hi ⟨y, hLK.aaN ▸ y.property⟩ hy
  let d : Qd L.space E := H'.toOpenPartialHomeomorph.trans (e i)
  have hsource (y : L.space) (hy : (y : V) ∈ (L.ags {p}).space) :
      y ∈ d.source := ⟨mem_univ y, hUs i (lP y hy)⟩
  have heq (y : L.space) (hy : (y : V) ∈ (L.ags {p}).space) :
      d y = a i y := ha i ⟨y, hLK.aaN ▸ y.property⟩ (lP y hy)
  exact ⟨i, L.qQy hL hp d (a i) hsource heq⟩
end Geometry.SimplicialComplex
end
section
open Set Filter
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qb E] [Qf ℝ E]
  [FiniteDimensional ℝ E] [Qw E]
  [Qb F] [Qf ℝ F] [FiniteDimensional ℝ F]
theorem ac3N
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {ι : Type*} [Finite ι] (d q : ι → Set E)
    (hball : ∀ i, c8 F (d i) (q i))
    (hsub : ∀ i, d i ⊆ K.space)
    (hopen : ∀ i, IsOpen ((Subtype.val : K.space → E) ⁻¹' (d i \ q i)))
    (hcover : ∀ x : K.space, ∃ i, (x : E) ∈ d i \ q i)
    (A : E →ᵃ[ℝ] ℝ) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.aqi K ∧
      L.aTV A ∧
      ∀ p : E, {p} ∈ L.faces → ∃ f : E → F,
        (L.ags {p}).n9 f ∧
        InjOn f (L.ags {p}).space ∧
        f p ∈ interior (f '' (L.ags {p}).space) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose C hC hcv hne e he fq using fun i => (hball i).2
  choose f hf heval using he
  choose g hg hgf _ _ using fun i =>
    (hf i).ds8 K hK (hsub i) isOpen_univ (subset_univ _)
  obtain ⟨R, hR, hRK, hgR⟩ := fF.f6J K hK hg
  obtain ⟨T, hT, hTK, hTR⟩ :=
    K.dgp R hK hR hRK.symm
  have hgT (i : ι) : T.n9 (g i) :=
    (hTR.a50 hgR).postcomp
      (ContinuousLinearMap.proj i : (ι → F) →L[ℝ] F).toContinuousAffineMap
  let N := hT.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ T.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hT.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨D, hD, hDT, _, hDA⟩ := T.i4S hT hN A
  have hDK : D.aqi K := hDT.trans hTK
  let U : ι → Set D.space := fun i => Subtype.val ⁻¹' (d i \ q i)
  have hU (i : ι) : IsOpen (U i) :=
    (hopen i).preimage (Homeomorph.setCongr hDK.aaN).continuous
  have hUcover (x : D.space) : ∃ i, x ∈ U i :=
    hcover ⟨x, hDK.aaN.subset x.property⟩
  obtain ⟨L, hL, hLD, ac6⟩ := D.fv8 hD U hU hUcover
  have hLK := hLD.trans hDK
  refine ⟨L, hL, hLK, hLD.eEk hDA, ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := ac6 p hp
  let S := (L.ags {p}).space
  have hSL : S ⊆ L.space := zV (fun _ ht => ht.1)
  have nmA : S ⊆ d i \ q i := by
    intro x hx
    exact hi ⟨x, hLD.aaN.subset (hSL hx)⟩ hx
  have hpL : p ∈ L.space := L.convexHull_subset_space hp (by simp)
  have hnS : (Subtype.val ⁻¹' S : Set L.space) ∈ 𝓝 (⟨p, hpL⟩ : L.space) :=
    L.dto hL hp ⟨p, hpL⟩ (by
      simp [intrinsicInterior_singleton])
  have hpS : p ∈ S :=
    (show (⟨p, hpL⟩ : L.space) ∈ Subtype.val ⁻¹' S from mem_of_mem_nhds hnS)
  have hpd : p ∈ d i := (nmA hpS).1
  have aMk : (e i ⟨p, hpd⟩ : F) ∈ interior (C i) := by
    by_contra hnot
    exact (nmA hpS).2 ((fq i ⟨p, hpd⟩).mpr
      ⟨subset_closure (e i ⟨p, hpd⟩).property, hnot⟩)
  have hrep (x : d i) : (e i x : F) = g i x :=
    (heval i x).trans ((hgf i x.property).symm)
  have hdsL : d i ⊆ L.space := fun x hx => hLK.aaN.symm.subset (hsub i hx)
  have lC := (e i).ac0e
    (g i) hrep hdsL (nmA.trans sdiff_subset) hpd aMk hnS
  have hgL : L.n9 (g i) := (hLD.trans hDT).a50 (hgT i)
  exact ⟨g i, (fun s hs => hgL s hs.1), lC⟩
theorem m57
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hlocal : ∀ x : K.space, ∃ d q : Set E,
      c8 F d q ∧ d ⊆ K.space ∧ (x : E) ∈ d \ q ∧
        IsOpen ((Subtype.val : K.space → E) ⁻¹' (d \ q)))
    (A : E →ᵃ[ℝ] ℝ) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.aqi K ∧
      L.aTV A ∧
      ∀ p : E, {p} ∈ L.faces → ∃ f : E → F,
        (L.ags {p}).n9 f ∧
        InjOn f (L.ags {p}).space ∧
        f p ∈ interior (f '' (L.ags {p}).space) := by
  classical
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp (K.adC hK)
  choose d q hball hsub hx hopen using hlocal
  let U : K.space → Set K.space := fun x => Subtype.val ⁻¹' (d x \ q x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hopen
    (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  apply K.ac3N hK
    (fun x : t => d x) (fun x : t => q x) (fun x => hball x)
    (fun x => hsub x) (fun x => hopen x) ?_ A
  intro x
  obtain ⟨y, hyt, hy⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  exact ⟨⟨y, hyt⟩, hy⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.aml
variable {E : Type*} [Qb E] [Qf ℝ E]
  [FiniteDimensional ℝ E]
theorem rJS
    {S s₀ s₁ d : Set E} {B : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S B q β)
    (hs₀ : IsClosed s₀) (hs₁ : IsClosed s₁) (hunion : s₀ ∪ s₁ = S)
    (hq : q ∈ s₀) (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hKs : K.space = s₀)
    (L : E → ℝ) {δ c : ℝ} (hδ : 0 < δ) (hc : δ < |c|)
    (azo : ∀ x : E, |B x| = |L x - c|)
    (j8 : s₀ ∩ s₁ ⊆ {x | L x = 0}) (hd : d ⊆ {x | L x = 0})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ, γ ∈ Ioo 0 ε ∧ γ ≤ β ∧
      ∀ H : E ≃ₜ E, (∀ x, δ ≤ |L x| → H x = x) →
        (H '' (s₀ ∪ d)) ∩ {x | B x ∈ Icc 0 γ} =
          s₀ ∩ {x | B x ∈ Icc 0 γ} ∧
        Nonempty (aml (H '' (s₀ ∪ d)) B q γ) := by
  let m := min β (min ε (|c| - δ))
  have hm : 0 < m := lt_min M.anr (lt_min hε (sub_pos.mpr hc))
  have hmβ : m ≤ β := min_le_left _ _
  have hmε : m ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hmd : m ≤ |c| - δ := (min_le_right _ _).trans (min_le_right _ _)
  let γ := m / 2
  have hγ : γ ∈ Ioo 0 ε := by
    dsimp only [γ]
    constructor <;> linarith
  have hγβ : γ ≤ β := by dsimp only [γ]; linarith
  have hsep : δ + γ ≤ |c| := by dsimp only [γ]; linarith
  obtain ⟨N, _, _, _⟩ := M.iZm hγ.1 hγβ
  have sW : ∀ x : E, B x ∈ Icc 0 γ → δ ≤ |L x| := by
    intro x hx
    have iJ : |L x - c| ≤ γ := by
      rw [← azo x, abs_of_nonneg hx.1]
      exact hx.2
    have adp : |c| ≤ |L x| + |L x - c| := by
      calc
        |c| = |L x + (c - L x)| := by congr 1; ring
        _ ≤ |L x| + |c - L x| := abs_add_le _ _
        _ = |L x| + |L x - c| := by rw [abs_sub_comm c (L x)]
    linarith
  refine ⟨γ, hγ, hγβ, ?_⟩
  intro H hfix
  exact N.acSA hs₀ hs₁ hunion hq K hK hKs L hδ
    j8 hd sW H hfix
end Geometry.aml
end
section
open Set Geometry
namespace Geometry
variable {E F G H X Y Z W ι κ nu μ : Type*}
  [Qb E] [Qf ℝ E] [FiniteDimensional ℝ E]
  [Qb F] [Qf ℝ F] [FiniteDimensional ℝ F]
  [Qb G] [Qf ℝ G] [FiniteDimensional ℝ G]
  [Qb H] [Qf ℝ H] [FiniteDimensional ℝ H]
  [Qc X] [Qc Y] [Qc Z] [Qc W]
namespace aCq
omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
theorem prodMap {Q : ι → Qd E X}
    {R : κ → Qd F Y} {S : nu → Qd G Z}
    {T : μ → Qd H W} {f : X → Y} {g : Z → W}
    {U : Set X} {V : Set Z} (hf : aCq Q R f U) (hg : aCq S T g V) :
    aCq (fun i : ι × nu => (Q i.1).prod (S i.2))
      (fun j : κ × μ => (R j.1).prod (T j.2)) (Prod.map f g) (U ×ˢ V) := by
  refine ⟨hf.isOpen.prod hg.isOpen, hf.continuousOn.prodMap hg.continuousOn, ?_⟩
  intro i j
  have hPL := (hf.coordinates i.1 j.1).prodMap (hg.coordinates i.2 j.2)
  have hdom : cFs ((Q i.1).prod (S i.2)) ((R j.1).prod (T j.2))
      (Prod.map f g) (U ×ˢ V) =
      cFs (Q i.1) (R j.1) f U ×ˢ cFs (S i.2) (T j.2) g V := by
    ext z
    constructor
    · intro hz
      exact ⟨⟨⟨hz.1.1.1, hz.1.2.1⟩, hz.2.1⟩,
        ⟨⟨hz.1.1.2, hz.1.2.2⟩, hz.2.2⟩⟩
    · intro hz
      exact ⟨⟨⟨hz.1.1.1, hz.2.1.1⟩, ⟨hz.1.1.2, hz.2.1.2⟩⟩, ⟨hz.1.2, hz.2.2⟩⟩
  rw [hdom]
  exact hPL
omit [FiniteDimensional ℝ F] in
theorem locality {Q : ι → Qd E X}
    {R : κ → Qd F Y} {f : X → Y} {U : Set X}
    (hU : IsOpen U)
    (hlocal : ∀ x ∈ U, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ aCq Q R f (U ∩ V)) :
    aCq Q R f U := by
  have hcont : Qq f U := continuousOn_of_locally_continuousOn
    (fun x hx => by
      obtain ⟨V, hV, hxV, hPL⟩ := hlocal x hx
      exact ⟨V, hV, hxV, hPL.continuousOn⟩)
  refine ⟨hU, hcont, ?_⟩
  intro i j
  have hD := eE6 (Q i) (R j) f U hU hcont
  apply k7.locality
  intro x hx
  obtain ⟨V, hV, hxV, hPL⟩ := hlocal (Q i x) hx.1.2
  let A := (Q i).source ∩ (Q i) ⁻¹' V
  have hA : IsOpen A :=
    (Q i).continuousOn_toFun.isOpen_inter_preimage (Q i).open_source hV
  refine ⟨A, ⟨hx.1.1, hxV⟩, ?_⟩
  exact (hPL.coordinates i j).mono (hD.inter hA)
    (fun _ hy => ⟨⟨hy.1.1.1, ⟨hy.1.1.2, hy.2.2⟩⟩, hy.1.2⟩)
omit [FiniteDimensional ℝ F] in
theorem union {Q : ι → Qd E X}
    {R : κ → Qd F Y} {f : X → Y} {U V : Set X}
    (hU : aCq Q R f U) (hV : aCq Q R f V) :
    aCq Q R f (U ∪ V) := by
  apply locality (hU.isOpen.union hV.isOpen)
  intro x hx
  rcases hx with hx | hx
  · exact ⟨U, hU.isOpen, hx,
      hU.mono ((hU.isOpen.union hV.isOpen).inter hU.isOpen) inter_subset_right⟩
  · exact ⟨V, hV.isOpen, hx,
      hV.mono ((hU.isOpen.union hV.isOpen).inter hV.isOpen) inter_subset_right⟩
end aCq
end Geometry
end
section
open Set
namespace Geometry
variable {E : Type*} [Qb E] [Qf ℝ E]
theorem aml.rGZ
    {S TY b : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S A q β) (hTY : TY ⊆ M.collar)
    (hY : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)},
      (M.chart p : E) ∈ TY → (p : E × ℝ).1 ∈ b) :
    TY ∩ {x | A x = 0} ⊆ b := by
  intro x hx
  let p := M.chart.symm ⟨x, hTY hx.1⟩
  have hp : (M.chart p : E) = x := congrArg Subtype.val (M.chart.apply_symm_apply _)
  have hz : (p : E × ℝ).2 = 0 := (M.height p).symm.trans ((congrArg A hp).trans hx.2)
  have hpx : (p : E × ℝ).1 = x := (M.bottom p hz).symm.trans hp
  exact hpx ▸ hY p (hp.symm ▸ hx.1)
theorem aml.acLp
    {S s d TX TY : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S A q β) (hs : s ⊆ S)
    (hsplit : M.collar ∩ s = TX ∪ TY) (hd : d ⊆ {x | A x = 0})
    (H : E ≃ₜ E) (aD3 : ∀ x, A x ≤ A (H x))
    (hneg : ∀ x ∈ s, A x < 0 → H x = x)
    (tW : ∀ x, β ≤ A x → H x = x)
    (hR : ∀ x ∈ M.residual, H x = x) :
    (H '' TX) ∪ ((M.residual ∩ s) ∪ (H '' (TY ∪ d))) =
      (H '' (s ∪ d)) ∩ {x | A x ∈ Icc 0 β} := by
  have hT : M.collar ⊆ S ∩ {x | A x ∈ Icc 0 β} :=
    subset_union_left.trans M.cover.subset
  have hres : M.residual ⊆ S ∩ {x | A x ∈ Icc 0 β} :=
    subset_union_right.trans M.cover.subset
  have hX : TX ⊆ M.collar ∩ s := subset_union_left.trans hsplit.symm.subset
  have hY : TY ⊆ M.collar ∩ s := subset_union_right.trans hsplit.symm.subset
  have sW (x : E) (hx : A x ∈ Icc 0 β) : A (H x) ∈ Icc 0 β := by
    refine ⟨hx.1.trans (aD3 x), ?_⟩
    by_contra hn
    have hy : β ≤ A (H x) := (lt_of_not_ge hn).le
    have heq : H x = x := H.injective (tW (H x) hy)
    exact (not_le_of_gt (lt_of_not_ge hn)) (heq.symm ▸ hx.2)
  ext y
  constructor
  · rintro (hyX | hyR | hyY)
    · obtain ⟨x, hx, rfl⟩ := hyX
      exact ⟨⟨x, Or.inl (hX hx).2, rfl⟩, sW x (hT (hX hx).1).2⟩
    · exact ⟨⟨y, Or.inl hyR.2, hR y hyR.1⟩, (hres hyR.1).2⟩
    · obtain ⟨x, hx | hx, rfl⟩ := hyY
      · exact ⟨⟨x, Or.inl (hY hx).2, rfl⟩, sW x (hT (hY hx).1).2⟩
      · have hxA : A x = 0 := hd hx
        exact ⟨⟨x, Or.inr hx, rfl⟩, sW x (by rw [hxA]; exact ⟨le_rfl, M.anr.le⟩)⟩
  · rintro ⟨⟨x, hx | hx, rfl⟩, hxA⟩
    · have hxnonneg : 0 ≤ A x := by
        by_contra hn
        have hfix := hneg x hx (lt_of_not_ge hn)
        rw [hfix] at hxA
        exact hn hxA.1
      have d8r : A x ≤ β := (aD3 x).trans hxA.2
      rcases M.cover.symm.subset ⟨hs hx, hxnonneg, d8r⟩ with hxT | hxR
      · rcases hsplit.subset ⟨hxT, hx⟩ with hxX | hxY
        · exact Or.inl ⟨x, hxX, rfl⟩
        · exact Or.inr (Or.inr ⟨x, Or.inl hxY, rfl⟩)
      · exact Or.inr (Or.inl ((hR x hxR).symm ▸ And.intro hxR hx))
    · exact Or.inr (Or.inr ⟨x, Or.inr hx, rfl⟩)
theorem aml.acLq
    {S s d TY : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S A q β) (hTY : TY ⊆ M.collar)
    (i3W : TY ∩ {x | A x = 0} ⊆ d)
    (H : E ≃ₜ E) (aD3 : ∀ x, A x ≤ A (H x))
    (gZ9 : (H '' d) ∩ {x | A x = 0} ⊆ {q}) :
    ((M.residual ∩ s) ∪ (H '' (TY ∪ d))) ∩ {x | A x = 0} ⊆ {q} := by
  intro y hy
  rcases hy.1 with hyR | caD
  · exact M.cWF ⟨hyR.1, hy.2⟩
  · obtain ⟨x, hx | hx, hxy⟩ := caD
    · have hxnonneg : 0 ≤ A x := (M.cover.subset (Or.inl (hTY hx))).2.1
      have amE : A x = 0 := le_antisymm
        ((aD3 x).trans_eq ((congrArg A hxy).trans hy.2)) hxnonneg
      exact gZ9 ⟨⟨x, i3W ⟨hx, amE⟩, hxy⟩, hy.2⟩
    · exact gZ9 ⟨⟨x, hx, hxy⟩, hy.2⟩
end Geometry
end
section
open Set Geometry
namespace IsLocalHomeomorph
theorem iQZ
    {X M E ι : Type*} [Qc X] [Qc M]
    [Qb E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {p : X → M} (hp : IsLocalHomeomorph p)
    (c : ι → Qd M E)
    (hcover : ∀ y, ∃ i, y ∈ (c i).source)
    (lV : ∀ i j, (c i).symm.trans (c j) ∈ jz E) :
    ∃ d : ι × X → Qd X E,
      (∀ x, ∃ k, x ∈ (d k).source) ∧
      (∀ i x, x ∈ (d (i, x)).source ↔ p x ∈ (c i).source) ∧
      (∀ k, MapsTo p (d k).source (c k.1).source) ∧
      (∀ k, (d k).target ⊆ (c k.1).target) ∧
      (∀ k, (d k : X → E) = (c k.1) ∘ p) ∧
      (∀ k, EqOn (p ∘ (d k).symm) (c k.1).symm (d k).target) ∧
      ∀ k l, (d k).symm.trans (d l) ∈ jz E := by
  let d : ι × X → Qd X E :=
    fun k => (hp.localInverseAt k.2).symm.trans (c k.1)
  have hval (k : ι × X) : (d k : X → E) = (c k.1) ∘ p := by
    funext x
    change c k.1 ((hp.localInverseAt k.2).symm x) = c k.1 (p x)
    rw [hp.localInverseAt_symm]
  have hsource (k : ι × X) : MapsTo p (d k).source (c k.1).source := by
    intro x hx
    change x ∈ (hp.localInverseAt k.2).target ∧
      (hp.localInverseAt k.2).symm x ∈ (c k.1).source at hx
    simpa only [hp.localInverseAt_symm] using hx.2
  have htarget (k : ι × X) : (d k).target ⊆ (c k.1).target := fun _ hx => hx.1
  have hinv (k : ι × X) :
      EqOn (p ∘ (d k).symm) (c k.1).symm (d k).target := by
    intro y hy
    exact hp.apply_localInverseAt_of_mem hy.2
  have hcenter (i : ι) (x : X) :
      x ∈ (d (i, x)).source ↔ p x ∈ (c i).source := by
    change (x ∈ (hp.localInverseAt x).target ∧
      (hp.localInverseAt x).symm x ∈ (c i).source) ↔ _
    simp only [hp.self_mem_localInverseAt_target, hp.localInverseAt_symm, true_and]
  refine ⟨d, ?_, hcenter, hsource, htarget, hval, hinv, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := hcover (p x)
    exact ⟨(i, x), (hcenter i x).mpr hi⟩
  · intro k l
    have hsub : ((d k).symm.trans (d l)).source ⊆
        ((c k.1).symm.trans (c l.1)).source := by
      intro y hy
      refine ⟨htarget k hy.1, ?_⟩
      have h := hsource l hy.2
      have he : p ((d k).symm y) = (c k.1).symm y := hinv k hy.1
      change p ((d k).symm y) ∈ (c l.1).source at h
      change (c k.1).symm y ∈ (c l.1).source
      exact he ▸ h
    have heq : EqOn ((d k).symm.trans (d l))
        ((c k.1).symm.trans (c l.1)) ((d k).symm.trans (d l)).source := by
      intro y hy
      change d l ((d k).symm y) = c l.1 ((c k.1).symm y)
      rw [hval l]
      exact congrArg (c l.1) (hinv k hy.1)
    apply (amL _).mpr
    exact (((amL _).mp (lV k.1 l.1)).mono
      ((d k).symm.trans (d l)).open_source hsub).congr heq.symm
end IsLocalHomeomorph
namespace Geometry
theorem e5.lift
    {V E M X ι : Type*} [Qb V] [Qf ℝ V]
    [FiniteDimensional ℝ V]
    [Qb E] [Qf ℝ E]
    [Qc M] [Qc X]
    {p : X → M} {c : ι → Qd M E}
    (d : ι × X → Qd X E)
    (hcenter : ∀ i x, p x ∈ (c i).source → x ∈ (d (i, x)).source)
    (hval : ∀ k, EqOn (d k) ((c k.1) ∘ p) (d k).source)
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    {f : V → M} (hf : e5 c f K.space)
    {g : V → X} (hg : Qq g K.space) (hpg : EqOn (p ∘ g) f K.space) :
    e5 d g K.space := by
  refine ⟨hg, ?_⟩
  intro x
  obtain ⟨i, J, W, _, _, hW, hxW, hWJ, hfJ, aae⟩ := hf.coordinates x
  let k : ι × X := (i, g x)
  let O : Set K.space := W ∩ (fun y : K.space => g y) ⁻¹' (d k).source
  have hgc : Qp (fun y : K.space => g y) :=
    hg.comp_continuous continuous_subtype_val (fun y => y.property)
  have hO : IsOpen O := hW.inter ((d k).open_source.preimage hgc)
  have xQ : x ∈ O := by
    refine ⟨hxW, hcenter i (g x) ?_⟩
    change (p ∘ g) x ∈ (c i).source
    rw [hpg x.property]
    exact hfJ (hWJ (mem_image_of_mem Subtype.val hxW))
  obtain ⟨L, U, hL, hLK, hU, hxU, hUL, hLO⟩ :=
    K.a7f hK x hO xQ
  have hLJ : L.space ⊆ J.space := by
    intro y hy
    have hyO := hLO (show (⟨y, hLK hy⟩ : K.space) ∈ Subtype.val ⁻¹' L.space from hy)
    exact hWJ (mem_image_of_mem Subtype.val hyO.1)
  have hgL : MapsTo g L.space (d k).source := by
    intro y hy
    exact (hLO (show (⟨y, hLK hy⟩ : K.space) ∈ Subtype.val ⁻¹' L.space from hy)).2
  refine ⟨k, L, U, hL, hLK, hU, hxU, hUL, hgL, ?_⟩
  apply (aae.restrict L hL hLJ).congr
  intro y hy
  change c i (f y) = d k (g y)
  rw [hval k (hgL hy)]
  exact congrArg (c i) (hpg (hLK hy)).symm
end Geometry
end
section
open Set
namespace Polygon
theorem dgr (P : Polygon (ℝ × ℝ) 3)
    (hP : AffineIndependent ℝ P) :
    c8 (ℝ × ℝ) (convexHull ℝ (range P))
      (frontier (convexHull ℝ (range P))) := by
  classical
  let b : AffineBasis (Fin 3) ℝ (ℝ × ℝ) := ⟨P, hP,
    hP.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Module.finrank_prod])⟩
  let V := Finset.univ.image P
  have hV : (V : Set (ℝ × ℝ)) = range P := by simp [V]
  have hVi : AffineIndependent ℝ ((↑) : V → ℝ × ℝ) := by
    change AffineIndependent ℝ ((↑) : ↥(V : Set (ℝ × ℝ)) → ℝ × ℝ)
    rw [hV]
    exact hP.range
  have hne : (interior (convexHull ℝ (V : Set (ℝ × ℝ)))).Nonempty := by
    rw [hV]
    exact ⟨_, b.centroid_mem_interior_convexHull⟩
  simpa only [hV] using qWy V hVi hne
theorem acPw (P : Polygon (ℝ × ℝ) 3)
    (hP : P.vH) (hinj : Function.Injective P) :
    c8 (ℝ × ℝ) (closure P.inside) (P.boundary ℝ) := by
  rw [← P.bJb hP hinj, P.rJi hP hinj]
  exact P.dgr (P.bRu hP hinj)
end Polygon
end
section
open Set
namespace Geometry
variable {E : Type*} [Qb E] [Qf ℝ E]
theorem aml.acLz
    {S s s' b k d TX TY : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S A q β)
    (hs : IsClosed s) (hs' : IsClosed s') (hunion : s ∪ s' = S)
    (hinter : s ∩ s' ⊆ b) (hB : S ∩ {x | A x = 0} = b ∪ k)
    (ayF : Disjoint b k) (hcap : d ∩ S = b)
    (aeG : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)},
      (p : E × ℝ).1 ∈ b → (M.chart p : E) ∈ s)
    (hTX : TX ⊆ M.collar) (hTY : TY ⊆ M.collar)
    (hX : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)},
      (M.chart p : E) ∈ TX ↔ (p : E × ℝ).1 ∈ k ∩ s)
    (hY : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)},
      (M.chart p : E) ∈ TY ↔ (p : E × ℝ).1 ∈ b) :
    TX ⊆ s ∧ TY ⊆ s ∧ M.collar ∩ s = TX ∪ TY ∧
      Disjoint TX TY ∧ Disjoint d TX := by
  have hTS : M.collar ⊆ S :=
    (subset_union_left.trans M.cover.subset).trans inter_subset_left
  have aDA : b ⊆ {x | A x = 0} :=
    (subset_union_left.trans hB.symm.subset).trans inter_subset_right
  have aiS := M.chart.fy7 M.height M.bottom hs hs'
    (hTS.trans hunion.symm.subset) hinter aDA
  have hXs : TX ⊆ s := by
    intro x hx
    let p := M.chart.symm ⟨x, hTX hx⟩
    have hp : (M.chart p : E) = x := congrArg Subtype.val (M.chart.apply_symm_apply _)
    have hpk := (hX p).mp (hp.symm ▸ hx)
    have hpb : (p : E × ℝ).1 ∉ b :=
      fun hb => disjoint_left.mp ayF hb hpk.1
    exact hp ▸ (aiS p hpb).1.mpr hpk.2
  have hYs : TY ⊆ s := by
    intro x hx
    let p := M.chart.symm ⟨x, hTY hx⟩
    have hp : (M.chart p : E) = x := congrArg Subtype.val (M.chart.apply_symm_apply _)
    exact hp ▸ aeG p ((hY p).mp (hp.symm ▸ hx))
  refine ⟨hXs, hYs, ?_, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      let p := M.chart.symm ⟨x, hx.1⟩
      have hp : (M.chart p : E) = x := congrArg Subtype.val (M.chart.apply_symm_apply _)
      by_cases hpb : (p : E × ℝ).1 ∈ b
      · exact Or.inr (hp ▸ (hY p).mpr hpb)
      · have hpk := (hB.subset p.property.1).resolve_left hpb
        have hps := (aiS p hpb).1.mp (hp.symm ▸ hx.2)
        exact Or.inl (hp ▸ (hX p).mpr ⟨hpk, hps⟩)
    · exact fun hx => hx.elim (fun h => ⟨hTX h, hXs h⟩) (fun h => ⟨hTY h, hYs h⟩)
  · apply disjoint_left.mpr
    intro x hx hy
    let p := M.chart.symm ⟨x, hTX hx⟩
    have hp : (M.chart p : E) = x := congrArg Subtype.val (M.chart.apply_symm_apply _)
    exact disjoint_left.mp ayF ((hY p).mp (hp.symm ▸ hy))
      ((hX p).mp (hp.symm ▸ hx)).1
  · apply disjoint_left.mpr
    intro x hxd hx
    have hxb : x ∈ b := hcap.subset ⟨hxd, hTS (hTX hx)⟩
    let p := M.chart.symm ⟨x, hTX hx⟩
    have hp : (M.chart p : E) = x := congrArg Subtype.val (M.chart.apply_symm_apply _)
    have hz : (p : E × ℝ).2 = 0 :=
      (M.height p).symm.trans ((congrArg A hp).trans (aDA hxb))
    have hpx : (p : E × ℝ).1 = x := (M.bottom p hz).symm.trans hp
    exact disjoint_left.mp ayF (hpx.symm ▸ hxb) ((hX p).mp (hp.symm ▸ hx)).1
end Geometry
end
section
open Set
namespace Geometry
variable {E : Type*} [Qb E] [Qf ℝ E]
  [FiniteDimensional ℝ E]
theorem aml.acKP
    {S s s' d : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S A q β)
    (hs' : IsClosed s') (hunion : s ∪ s' = S)
    (j8 : s ∩ s' ⊆ {x | A x = 0})
    (H : E ≃ₜ E) (hfix : ∀ x ∈ M.residual, H x = x)
    {x : E} (hx : x ∈ M.residual ∩ s) (hxT : x ∉ M.collar)
    (hxA : A x ∈ Ioo (0 : ℝ) β)
    (hlo : x ∈ closure (S ∩ {y | A y < A x}))
    (hhi : x ∈ closure (S ∩ {y | A x < A y})) :
    x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
      x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y}) := by
  have hT : IsClosed M.collar :=
    (M.rGq isClosed_univ Subset.rfl
      (fun p => iff_of_true (M.chart p).property (mem_univ _))).isClosed
  have hTS : M.collar ⊆ S :=
    (subset_union_left.trans M.cover.subset).trans inter_subset_left
  have hRS : M.residual ⊆ S :=
    (subset_union_right.trans M.cover.subset).trans inter_subset_left
  let Z := (M.collar ∪ s') ∩ {y | A y ∈ Icc (0 : ℝ) β}
  have hZ : IsClosed Z := (hT.union hs').inter
    (isClosed_Icc.preimage A.continuous_of_finiteDimensional)
  have hcover : ((M.residual ∩ s) ∩ {y | A y ∈ Icc (0 : ℝ) β}) ∪ Z =
      S ∩ {y | A y ∈ Icc (0 : ℝ) β} := by
    ext y
    constructor
    · rintro (⟨hyR, hyA⟩ | ⟨hyT | hys', hyA⟩)
      · exact ⟨hRS hyR.1, hyA⟩
      · exact ⟨hTS hyT, hyA⟩
      · exact ⟨hunion.subset (Or.inr hys'), hyA⟩
    · intro hy
      rcases M.cover.symm.subset hy with hyT | hyR
      · exact Or.inr ⟨Or.inl hyT, hy.2⟩
      · rcases hunion.symm.subset hy.1 with hys | hys'
        · exact Or.inl ⟨⟨hyR, hys⟩, hy.2⟩
        · exact Or.inr ⟨Or.inr hys', hy.2⟩
  have hxZ : x ∉ Z := by
    rintro ⟨hxT' | hxs', _⟩
    · exact hxT hxT'
    · exact hxA.1.ne' (j8 ⟨hx.2, hxs'⟩)
  let e := Homeomorph.refl (M.residual ∩ s : Set E)
  have ajv := e.ni4
      A A A.continuous_of_finiteDimensional
      (fun _ => rfl) hZ hcover ⟨x, hx⟩ hxZ hxA.1 hxA.2 hlo hhi
  have htarget : M.residual ∩ s ⊆ H '' (s ∪ d) :=
    fun y hy => ⟨y, Or.inl hy.2, hfix y hy.1⟩
  exact ⟨closure_mono (inter_subset_inter_left _ htarget) ajv.1,
    closure_mono (inter_subset_inter_left _ htarget) ajv.2⟩
end Geometry
end
section
open Set
namespace Geometry
variable {E : Type*} [Qb E] [Qf ℝ E]
  [FiniteDimensional ℝ E]
theorem aml.acJF
    {S s s' d rim TX TY : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β t : ℝ}
    (M : aml S A q β)
    (hs' : IsClosed s') (hunion : s ∪ s' = S)
    (j8 : s ∩ s' ⊆ {x | A x = 0})
    (hsplit : M.collar ∩ s = TX ∪ TY) (hdisj : Disjoint TX TY)
    (lW : IsClosed rim)
    (hY : ∀ w : {w : E × ℝ | w.1 ∈ S ∩ {x | A x = 0} ∧
        w.2 ∈ Icc 0 (M.upper w.1)},
      (M.chart w : E) ∈ TY ↔ (w : E × ℝ).1 ∈ rim)
    (H : E ≃ₜ E) (hfix : ∀ x ∈ M.residual, H x = x)
    (ht : t < β) (aZf : ∀ x ∈ rim, t < M.upper x)
    (F : (TX ∪ (M.residual ∩ s) : Set E) ≃ₜ
      ((H '' TX) ∪ (M.residual ∩ s) : Set E))
    (hFA : ∀ x, A (F x) = A x)
    (hsource : ∀ x ∈ S, A x ∈ Ioc (0 : ℝ) t →
      x ∈ closure (S ∩ {y | A y < A x}) ∧
        x ∈ closure (S ∩ {y | A x < A y})) :
    ∀ x ∈ (H '' TX) ∪ (M.residual ∩ s), A x ∈ Ioc (0 : ℝ) t →
      x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
        x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y}) := by
  have hsS : s ⊆ S := subset_union_left.trans hunion.subset
  have hXs : TX ⊆ s :=
    (subset_union_left.trans hsplit.symm.subset).trans inter_subset_right
  have hYs : TY ⊆ s :=
    (subset_union_right.trans hsplit.symm.subset).trans inter_subset_right
  have hYT : TY ⊆ M.collar :=
    (subset_union_right.trans hsplit.symm.subset).trans inter_subset_left
  have hRs : TX ∪ (M.residual ∩ s) ⊆ s := union_subset hXs inter_subset_right
  have hTY : IsClosed TY := (M.rGq lW hYT hY).isClosed
  let Z := (TY ∪ s') ∩ {x | A x ∈ Icc (0 : ℝ) β}
  have hZ : IsClosed Z := (hTY.union hs').inter
    (isClosed_Icc.preimage A.continuous_of_finiteDimensional)
  have hcover : ((TX ∪ (M.residual ∩ s)) ∩ {x | A x ∈ Icc (0 : ℝ) β}) ∪ Z =
      S ∩ {x | A x ∈ Icc (0 : ℝ) β} := by
    ext x
    constructor
    · rintro (⟨hxR, hxA⟩ | ⟨hxY | hxs', hxA⟩)
      · exact ⟨hsS (hRs hxR), hxA⟩
      · exact ⟨hsS (hYs hxY), hxA⟩
      · exact ⟨hunion.subset (Or.inr hxs'), hxA⟩
    · intro hx
      rcases hunion.symm.subset hx.1 with hxs | hxs'
      · have e5I := (i3H hsS M.cover hx.2).symm.subset ⟨hxs, rfl⟩
        rcases e5I.1 with hxT | hxR
        · rcases hsplit.subset hxT with hxX | hxY
          · exact Or.inl ⟨Or.inl hxX, hx.2⟩
          · exact Or.inr ⟨Or.inl hxY, hx.2⟩
        · exact Or.inl ⟨Or.inr hxR, hx.2⟩
      · exact Or.inr ⟨Or.inr hxs', hx.2⟩
  have htarget : (H '' TX) ∪ (M.residual ∩ s) ⊆ H '' (s ∪ d) := by
    rintro x (hxX | hxR)
    · exact image_mono (hXs.trans subset_union_left) hxX
    · exact ⟨x, Or.inl hxR.2, hfix x hxR.1⟩
  intro x hx hxA
  let y := F.symm ⟨x, hx⟩
  have hFy : (F y : E) = x := congrArg Subtype.val (F.apply_symm_apply _)
  have hyA : A y ∈ Ioc (0 : ℝ) t :=
    ((hFA y).symm.trans (congrArg A hFy)).symm ▸ hxA
  have hyZ : (y : E) ∉ Z := by
    intro hy
    rcases hy.1 with hyY | hys'
    · rcases y.property with hyX | hyR
      · exact disjoint_left.mp hdisj hyX hyY
      · let w := M.chart.symm ⟨y, hYT hyY⟩
        have hw : (M.chart w : E) = y := congrArg Subtype.val (M.chart.apply_symm_apply _)
        have e46 := (hY w).mp (hw.symm ▸ hyY)
        have htop := (M.avx_contact w).mp (hw.symm ▸ hyR.1)
        have hAy : A y = M.upper (w : E × ℝ).1 :=
          (congrArg A hw).symm.trans ((M.height w).trans htop)
        exact ((aZf _ e46).trans_eq hAy.symm).not_ge hyA.2
    · exact hyA.1.ne' (j8 ⟨hRs y.property, hys'⟩)
  obtain ⟨hlo, hhi⟩ := hsource y (hsS (hRs y.property)) hyA
  have ajv := F.ni4 A A
    A.continuous_of_finiteDimensional hFA hZ hcover y hyZ hyA.1 (hyA.2.trans_lt ht) hlo hhi
  rw [hFy] at ajv
  exact ⟨closure_mono (inter_subset_inter_left _ htarget) ajv.1,
    closure_mono (inter_subset_inter_left _ htarget) ajv.2⟩
end Geometry
end
section
open Set Geometry
namespace AddCircle
theorem abOr
    (p : ℝ) [Fact (0 < p)] {F : Type*} [Qb F] [Qf ℝ F]
    (f : (AddCircle p × AddCircle p) → F) (U : Set (AddCircle p × AddCircle p))
    (hf : let T := (openPartialHomeomorphCoe p 0).prod (openPartialHomeomorphCoe p 0)
      k7 (f ∘ T) (T.source ∩ T ⁻¹' U)) :
    k7 (f ∘ b75 p)
      ((b75 p).source ∩ b75 p ⁻¹' U) := by
  let A := ContinuousAffineEquiv.constVAdd ℝ (ℝ × ℝ) (p / 2, p / 2)
  let T := (openPartialHomeomorphCoe p 0).prod (openPartialHomeomorphCoe p 0)
  have hA : k7 A (univ : Set (ℝ × ℝ)) :=
    adV A.toContinuousAffineMap isOpen_univ
  have hcomp := hf.comp hA
  change k7 ((f ∘ T) ∘ A)
    ((univ ∩ A ⁻¹' T.source) ∩ (fun x => T (A x)) ⁻¹' U)
  convert hcomp using 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_univ, true_and]
  rfl
end AddCircle
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qf ℝ E]
  [Qw E]
theorem rIA
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzero : (0 : E) ∈ K.vertices) (L : E →ₗ[ℝ] ℝ)
    (hpos : (0 : E) ∈ closure (K.space ∩ {x | 0 < L x})) :
    ∃ y ∈ (K.link 0).space, 0 < L y := by
  obtain ⟨ε, hε, iJ⟩ := K.b3e hK hzero
  obtain ⟨x, apn, hxK, hxL⟩ := mem_closure_iff.mp hpos (Metric.ball 0 ε)
    Metric.isOpen_ball (Metric.mem_ball_self hε)
  change 0 < L x at hxL
  have amE : x ≠ 0 := by
    intro hx
    simp only [hx, map_zero, lt_self_iff_false] at hxL
  obtain ⟨y, hy, r, hr, hxy⟩ := dts (iJ ⟨hxK, apn⟩) amE
  refine ⟨y, hy, ?_⟩
  rw [hxy, map_smul, smul_eq_mul] at hxL
  exact (mul_pos_iff_of_pos_left hr.1).mp hxL
theorem f8f
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzero : (0 : E) ∈ K.vertices) (L : E →ₗ[ℝ] ℝ)
    (hpos : (0 : E) ∈ closure (K.space ∩ {x | 0 < L x}))
    (hneg : (0 : E) ∈ closure (K.space ∩ {x | L x < 0})) :
    (∃ y ∈ (K.link 0).space, 0 < L y) ∧
      ∃ y ∈ (K.link 0).space, L y < 0 := by
  refine ⟨K.rIA hK hzero L hpos, ?_⟩
  have cev : (0 : E) ∈ closure (K.space ∩ {x | 0 < (-L) x}) := by
    simpa only [LinearMap.neg_apply, neg_pos] using hneg
  simpa only [LinearMap.neg_apply, neg_pos] using
    K.rIA hK hzero (-L) cev
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry
variable {E : Type*} [Qb E] [Qf ℝ E]
theorem aml.rHs
    {S : Set E} {A : E →ᵃ[ℝ] ℝ} {q x : E} {β : ℝ}
    (M : aml S A q β)
    (hx : x ∈ closure ((S ∩ {y | A y = 0}) \ {q})) :
    x ∈ closure (S ∩ {y | 0 < A y}) := by
  have hsub : (S ∩ {y | A y = 0}) \ {q} ⊆ closure (S ∩ {y | 0 < A y}) := by
    intro y hy
    exact M.i3G hy.1 hy.2
  have h := closure_mono hsub hx
  rwa [closure_closure] at h
theorem aml.acJm
    {S : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β γ : ℝ}
    (M : aml S A q β) (bby : aml S (-A) q γ)
    (hq : q ∈ closure ((S ∩ {y | A y = 0}) \ {q}))
    {x : E} (hx : x ∈ S ∩ {y | A y = 0}) :
    x ∈ closure (S ∩ {y | 0 < A y}) ∧
      x ∈ closure (S ∩ {y | A y < 0}) := by
  have hpos : x ∈ closure (S ∩ {y | 0 < A y}) := by
    by_cases hxq : x = q
    · subst x
      exact M.rHs hq
    · exact M.i3G hx hxq
  refine ⟨hpos, ?_⟩
  have fYR : x ∈ S ∩ {y | (-A) y = 0} := by
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using hx
  have hneg : x ∈ closure (S ∩ {y | 0 < (-A) y}) := by
    by_cases hxq : x = q
    · subst x
      apply bby.rHs
      simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using hq
    · exact bby.i3G fYR hxq
  simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using hneg
end Geometry
end
section
open Set Filter
open scoped Topology
variable {E : Type*} [Qb E] [Qf ℝ E]
theorem Set.eBU {U : Set E}
    (hU : U ∈ 𝓝 (0 : E)) (x : E) :
    ∃ r : ℝ, r ∈ Ioc 0 1 ∧ r • x ∈ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let r : ℝ := min (1 / 2) (ε / (2 * (‖x‖ + 1)))
  have hden : 0 < 2 * (‖x‖ + 1) := by positivity
  have hr : 0 < r := lt_min (by norm_num) (div_pos hε hden)
  have hbound : r * (2 * (‖x‖ + 1)) ≤ ε :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  refine ⟨r, ⟨hr, (min_le_left _ _).trans (by norm_num)⟩, hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
  nlinarith [norm_nonneg x]
namespace NormedSpace
theorem iPm {x u : E}
    (hx : x ∈ segment ℝ 0 u) (hx0 : x ≠ 0) : normalize x = normalize u := by
  obtain ⟨a, b, _, hb, _, heq⟩ := hx
  simp only [smul_zero, zero_add] at heq
  have hb0 : b ≠ 0 := by
    intro h
    exact hx0 (by simpa only [h, zero_smul] using heq.symm)
  rw [← heq]
  exact normalize_smul_of_pos (lt_of_le_of_ne hb hb0.symm) u
theorem njv {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (hinter : segment ℝ 0 u ∩ segment ℝ 0 v ⊆ {0}) :
    normalize u ≠ normalize v := by
  have hcase (x y : E) (hx : x ≠ 0) (hy : y ≠ 0)
      (hxy : normalize x = normalize y) (hle : ‖x‖ ≤ ‖y‖) :
      x ∈ segment ℝ 0 y := by
    have hr : ‖x‖ / ‖y‖ ∈ Icc (0 : ℝ) 1 :=
      ⟨(div_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)).le,
        (div_le_one (norm_pos_iff.mpr hy)).mpr hle⟩
    have heq : (‖x‖ / ‖y‖) • y = x := by
      calc
        (‖x‖ / ‖y‖) • y = ‖x‖ • normalize y := by
          rw [NormedSpace.normalize, smul_smul, div_eq_mul_inv]
        _ = ‖x‖ • normalize x := by rw [hxy]
        _ = x := norm_smul_normalize x
    exact heq ▸ (convex_segment (0 : E) y).smul_mem_of_zero_mem
      (left_mem_segment ℝ 0 y) (right_mem_segment ℝ 0 y) hr
  intro h
  rcases le_total ‖u‖ ‖v‖ with hle | hle
  · exact hu (hinter ⟨right_mem_segment ℝ 0 u, hcase u v hu hv h hle⟩)
  · exact hv (hinter ⟨hcase v u hv hu h.symm hle, right_mem_segment ℝ 0 v⟩)
end NormedSpace
namespace Geometry.SimplicialComplex
variable [Qw E]
theorem iPp
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzero : (0 : E) ∈ K.vertices) (L : E →ₗ[ℝ] ℝ)
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (hlocal : ∀ᶠ x in 𝓝 (0 : E),
      x ∈ K.space ∩ {y | L y = 0} ↔ x ∈ segment ℝ 0 u ∪ segment ℝ 0 v) :
    NormedSpace.normalize '' ((K.link 0).space ∩ {x | L x = 0}) =
      {NormedSpace.normalize u, NormedSpace.normalize v} := by
  obtain ⟨ε, hε, hball⟩ := K.b3e hK hzero
  have hN : {x | x ∈ K.space ∩ {y | L y = 0} ↔
      x ∈ segment ℝ 0 u ∪ segment ℝ 0 v} ∩ Metric.ball 0 ε ∈ 𝓝 (0 : E) :=
    inter_mem hlocal (Metric.ball_mem_nhds 0 hε)
  have hsmul (y : E) (hy : y ∈ (K.link 0).space) {r : ℝ} (hr : r ∈ Icc 0 1) :
      r • y ∈ K.space := by
    obtain ⟨s, hs, hys⟩ := mem_space_iff.mp hy
    apply K.convexHull_subset_space hs.2.2
    exact (convex_convexHull ℝ _).smul_mem_of_zero_mem
      (subset_convexHull ℝ _ (Finset.mem_insert_self _ _))
      (convexHull_mono (Finset.subset_insert _ _) hys) hr
  apply Subset.antisymm
  · rintro z ⟨y, hy, rfl⟩
    obtain ⟨r, hr, hNry⟩ := Set.eBU hN y
    have hy0 : y ≠ 0 := fun h => K.fsN (h ▸ hy.1)
    have hry : r • y ∈ K.space ∩ {x | L x = 0} :=
      ⟨hsmul y hy.1 ⟨hr.1.le, hr.2⟩, by
        change L (r • y) = 0
        rw [map_smul, hy.2, smul_zero]⟩
    rcases hNry.1.mp hry with hru | hrv
    · exact Or.inl ((NormedSpace.normalize_smul_of_pos hr.1 y).symm.trans
        (NormedSpace.iPm hru (smul_ne_zero hr.1.ne' hy0)))
    · exact Or.inr ((NormedSpace.normalize_smul_of_pos hr.1 y).symm.trans
        (NormedSpace.iPm hrv (smul_ne_zero hr.1.ne' hy0)))
  · have hdir (w : E) (hw : w ≠ 0)
        (acW : segment ℝ 0 w ⊆ segment ℝ 0 u ∪ segment ℝ 0 v) :
        NormedSpace.normalize w ∈
          NormedSpace.normalize '' ((K.link 0).space ∩ {x | L x = 0}) := by
      obtain ⟨r, hr, rH1⟩ := Set.eBU hN w
      have acNu : r • w ∈ segment ℝ 0 w :=
        (convex_segment (0 : E) w).smul_mem_of_zero_mem
          (left_mem_segment ℝ 0 w) (right_mem_segment ℝ 0 w) ⟨hr.1.le, hr.2⟩
      have hrw := rH1.1.mpr (acW acNu)
      obtain ⟨y, hy, a, ha, hya⟩ := dts
        (hball ⟨hrw.1, rH1.2⟩) (smul_ne_zero hr.1.ne' hw)
      have hLy : L y = 0 := by
        have rH2 : L (r • w) = 0 := hrw.2
        rw [hya, map_smul, smul_eq_mul] at rH2
        exact (mul_eq_zero.mp rH2).resolve_left ha.1.ne'
      refine ⟨y, ⟨hy, hLy⟩, ?_⟩
      calc
        NormedSpace.normalize y = NormedSpace.normalize (a • y) :=
          (NormedSpace.normalize_smul_of_pos ha.1 y).symm
        _ = NormedSpace.normalize (r • w) := congrArg NormedSpace.normalize hya.symm
        _ = NormedSpace.normalize w := NormedSpace.normalize_smul_of_pos hr.1 w
    intro z hz
    rcases hz with rfl | rfl
    · exact hdir u hu subset_union_left
    · exact hdir v hv subset_union_right
theorem ftd
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzero : (0 : E) ∈ K.vertices) (L : E →ₗ[ℝ] ℝ)
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (hinter : segment ℝ 0 u ∩ segment ℝ 0 v ⊆ {0})
    (hlocal : ∀ᶠ x in 𝓝 (0 : E),
      x ∈ K.space ∩ {y | L y = 0} ↔ x ∈ segment ℝ 0 u ∪ segment ℝ 0 v) :
    ((K.link 0).space ∩ {x | L x = 0}).ncard = 2 := by
  have hinj : InjOn (NormedSpace.normalize : E → E)
      ((K.link 0).space ∩ {x | L x = 0}) := K.ciF.mono inter_subset_left
  rw [← hinj.ncard_image, K.iPp hK hzero L hu hv hlocal]
  exact ncard_pair (NormedSpace.njv hu hv hinter)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace gZ3
theorem acNb (R c : ℝ) (hc : |c| < 1) :
    ∃ V : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      V.toOpenPartialHomeomorph ∈ jz (ℝ × ℝ) ∧
      (∀ z, R ≤ ‖z‖ → V z = z) ∧
      ∀ z, 2 * ‖z‖ ≤ R → V z = (z.1, z.2 + c * z.1) := by
  obtain ⟨H, apQ, _, auH, bk8⟩ := rHR R c hc
  let S := Homeomorph.prodComm ℝ ℝ
  have iUX : S.toOpenPartialHomeomorph ∈ jz (ℝ × ℝ) := by
    apply (amL S.toOpenPartialHomeomorph).mpr
    exact adV
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap.toContinuousAffineMap
      isOpen_univ
  let V := S.trans (H.trans S)
  have hval (z : ℝ × ℝ) : V z = (H z.swap).swap := rfl
  refine ⟨V, ?_, ?_, ?_⟩
  · dsimp only [V]
    rw [Homeomorph.trans_toOpenPartialHomeomorph, Homeomorph.trans_toOpenPartialHomeomorph]
    exact (jz (ℝ × ℝ)).trans iUX
      ((jz (ℝ × ℝ)).trans apQ iUX)
  · intro z hz
    have hz' : R ≤ ‖z.swap‖ := by simpa [Prod.norm_def, max_comm] using hz
    rw [hval, auH z.swap hz', Prod.swap_swap]
  · intro z hz
    have hz' : 2 * ‖z.swap‖ ≤ R := by simpa [Prod.norm_def, max_comm] using hz
    rw [hval, bk8 z.swap hz']
    rfl
theorem acJD {a : ℝ} (ha : 0 < a) :
    ∃ F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      F.toOpenPartialHomeomorph ∈ jz (ℝ × ℝ) ∧
      (∀ z, ‖z‖ ≤ a → F z = (-z.2, z.1)) ∧
      ∀ z, 4 * a ≤ ‖z‖ → F z = z := by
  obtain ⟨H, apQ, _, auH, bk8⟩ :=
    rHR (4 * a) (-1 / 2) (by norm_num)
  obtain ⟨V, eEy, njS, gA3⟩ :=
    acNb (4 * a) (1 / 2) (by norm_num)
  let A := H.trans H
  let B := V.trans V
  let F := A.trans (B.trans A)
  have adx (G₁ G₂ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
      (h₁ : G₁.toOpenPartialHomeomorph ∈ jz (ℝ × ℝ))
      (h₂ : G₂.toOpenPartialHomeomorph ∈ jz (ℝ × ℝ)) :
      (G₁.trans G₂).toOpenPartialHomeomorph ∈ jz (ℝ × ℝ) := by
    rw [Homeomorph.trans_toOpenPartialHomeomorph]
    exact (jz (ℝ × ℝ)).trans h₁ h₂
  have hA : A.toOpenPartialHomeomorph ∈ jz (ℝ × ℝ) :=
    adx H H apQ apQ
  have hB : B.toOpenPartialHomeomorph ∈ jz (ℝ × ℝ) :=
    adx V V eEy eEy
  have kuB (x y : ℝ) (h : ‖(x, y)‖ ≤ 2 * a) :
      H (x, y) = (x - y / 2, y) := by
    rw [bk8 (x, y) (by linarith)]
    congr 1
    ring
  have rHS (x y : ℝ) (h : ‖(x, y)‖ ≤ 2 * a) :
      V (x, y) = (x, y + x / 2) := by
    rw [gA3 (x, y) (by linarith)]
    congr 1
    ring
  refine ⟨F, adx A (B.trans A) hA (adx B A hB hA), ?_, ?_⟩
  · rintro ⟨x, y⟩ hz
    have hx : -a ≤ x ∧ x ≤ a := abs_le.mp ((norm_fst_le (x, y)).trans hz)
    have hy : -a ≤ y ∧ y ≤ a := abs_le.mp ((norm_snd_le (x, y)).trans hz)
    have h₀ : ‖(x, y)‖ ≤ 2 * a := by linarith
    have h₁ : ‖(x - y / 2, y)‖ ≤ 2 * a := by
      simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
      constructor <;> constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have h₂ : ‖(x - y, y)‖ ≤ 2 * a := by
      simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
      constructor <;> constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have h₃ : ‖(x - y, y + (x - y) / 2)‖ ≤ 2 * a := by
      simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
      constructor <;> constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have h₄ : ‖(x - y, x)‖ ≤ 2 * a := by
      simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
      constructor <;> constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have h₅ : ‖(x - y - x / 2, x)‖ ≤ 2 * a := by
      simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
      constructor <;> constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have acNc : H (H (x, y)) = (x - y, y) := by
      rw [kuB x y h₀, kuB (x - y / 2) y h₁]
      congr 1
      ring
    have acNd : V (V (x - y, y)) = (x - y, x) := by
      rw [rHS (x - y) y h₂, rHS (x - y) (y + (x - y) / 2) h₃]
      congr 1
      ring
    have acNe : H (H (x - y, x)) = (-y, x) := by
      rw [kuB (x - y) x h₄, kuB (x - y - x / 2) x h₅]
      congr 1
      ring
    change H (H (V (V (H (H (x, y)))))) = (-y, x)
    rw [acNc, acNd, acNe]
  · intro z hz
    change H (H (V (V (H (H z))))) = z
    simp only [auH z hz, njS z hz]
end gZ3
end
section
open Set Geometry
namespace OpenPartialHomeomorph
variable {M E ι : Type*} [Qc M] [T2Space M]
  [Qb E] [Qf ℝ E] [FiniteDimensional ℝ E]
theorem acTS
    (c : ι → Qd M E) (d : Qd M E)
    (lV : ∀ i j, (c i).symm.trans (c j) ∈ jz E)
    {A B N K : Set M} (hA : Qk A) (hB : Qk B)
    (hN : IsOpen N) (hK : IsClosed K)
    (hAU : A ⊆ ⋃ i, (c i).source) (hBV : B ⊆ d.source) (hAB : A ∩ B ⊆ N)
    (hKU : K ⊆ (⋃ i, (c i).source) ∩ d.source)
    (h : ((⋃ i, (c i).source) ∩ d.source : Set M) ≃ₜ
      ((⋃ i, (c i).source) ∩ d.source : Set M))
    (hfix : ∀ x : ((⋃ i, (c i).source) ∩ d.source : Set M),
      (x : M) ∉ K → h x = x)
    (F : M → E)
    (hF : ∀ x : ((⋃ i, (c i).source) ∩ d.source : Set M), F x = d (h x))
    (aQu : ∀ i, k7 (F ∘ (c i).symm)
      ((c i).target ∩ (c i).symm ⁻¹' N)) :
    ∃ (H : M ≃ₜ M) (U V : Set M) (C : Option ι → Qd M E),
      (∀ x : ((⋃ i, (c i).source) ∩ d.source : Set M), H x = (h x : M)) ∧
      EqOn (H : M → M) id Kᶜ ∧
      H ⁻¹' (⋃ i, (c i).source) = ⋃ i, (c i).source ∧
      (H.transOpenPartialHomeomorph d).source = d.source ∧
      (H.transOpenPartialHomeomorph d).target = d.target ∧
      EqOn (H.transOpenPartialHomeomorph d : M → E) d Kᶜ ∧
      IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧
      U ⊆ ⋃ i, (c i).source ∧ V ⊆ d.source ∧ U ∩ V ⊆ N ∧
      C none = (H.transOpenPartialHomeomorph d).restr V ∧
      (∀ i, C (some i) = (c i).restr U) ∧
      (∀ i j, (C i).symm.trans (C j) ∈ jz E) ∧
      (⋃ i, (C i).source) = U ∪ V := by
  obtain ⟨H, hlocal, nT, hpres, hsource, htarget, mbB, hoff⟩ :=
    d.acTN
      (isOpen_iUnion fun i => (c i).open_source) hK hKU h hfix
  let e := H.transOpenPartialHomeomorph d
  have hPL (i : ι) : (c i).symm.trans (e.restr N) ∈ jz E := by
    apply (amL _).mpr
    have hmono : k7 (F ∘ (c i).symm)
        ((c i).symm.trans (e.restr N)).source :=
      (aQu i).mono ((c i).symm.trans (e.restr N)).open_source
        (fun x hx => by
          refine ⟨hx.1, ?_⟩
          change (c i).symm x ∈ N
          exact interior_subset hx.2.2)
    apply hmono.congr
    intro x hx
    have hxU : (c i).symm x ∈ ⋃ j, (c j).source :=
      mem_iUnion.mpr ⟨i, (c i).map_target hx.1⟩
    have hxV : (c i).symm x ∈ d.source := hsource.subset hx.2.1
    let y : ((⋃ j, (c j).source) ∩ d.source : Set M) :=
      ⟨(c i).symm x, hxU, hxV⟩
    change F ((c i).symm x) = e ((c i).symm x)
    exact (hF y).trans (mbB y).symm
  have hBe : B ⊆ e.source := hBV.trans hsource.symm.subset
  obtain ⟨U, V, C, hU, hV, hAC, hBC, hUc, hVe, hUV, hCn, hCs, hCC, hcover⟩ :=
    acTV c e lV hA hB hN hAU hBe hAB hPL
  exact ⟨H, U, V, C, hlocal, nT, hpres, hsource, htarget, hoff,
    hU, hV, hAC, hBC, hUc, hVe.trans hsource.subset, hUV, hCn, hCs, hCC, hcover⟩
end OpenPartialHomeomorph
end
section
open Set Filter
open scoped Topology
namespace Geometry.aLx
variable {X Y E F : Type*} [Qb X] [Qf ℝ X]
  [FiniteDimensional ℝ X] [Qb Y] [Qf ℝ Y]
  [FiniteDimensional ℝ Y] [Qb E] [Qu ℝ E]
  [FiniteDimensional ℝ E] [Qb F] [Qu ℝ F]
  [FiniteDimensional ℝ F]
theorem a9G.acHG
    {P : E → aLx E} {U B : Set E} (hP : a9G P U)
    (hU : IsOpen U) (hB : IsClosed B) (hBU : B ⊆ U)
    (a : F →ᴬ[ℝ] E) (b : (X × Y) ≃L[ℝ] F) (hJ : Function.Injective a.contLinear)
    {C : Set X} (hC : Qk C) (hc : Convex ℝ C) (hi : (interior C).Nonempty)
    (fq : (fun x => a (b (x, 0))) '' frontier C ⊆ U)
    (hBC : B ∩ (fun x => a (b (x, 0))) '' C ⊆
      (fun x => a (b (x, 0))) '' frontier C)
    (hdim : ∀ x ∈ U,
      Module.finrank ℝ (P x).subspace + Module.finrank ℝ F = Module.finrank ℝ E)
    (A : Set E)
    (hdisjoint : ∀ L : Submodule ℝ E, L.aHD A → Disjoint a.contLinear.range L)
    [ContractibleSpace {Q : E →L[ℝ] F // Function.RightInverse a.contLinear Q ∧
      Q.ker.aHD A}]
    (adx : ∀ x ∈ frontier C, (P (a (b (x, 0)))).subspace.aHD A) :
    ∃ W : Set E, IsOpen W ∧ B ∪ (fun x => a (b (x, 0))) '' C ⊆ W ∧
      ∃ R : E → aLx E, a9G R W ∧
        (∀ y ∈ W, Module.finrank ℝ (R y).subspace + Module.finrank ℝ F = Module.finrank ℝ E) ∧
        R =ᶠ[𝓝ˢ B] P ∧
        ∀ x ∈ C, (R (a (b (x, 0)))).subspace.aHD A := by
  let c : X → E := fun x => a (b (x, 0))
  have hcc : Qp c := a.continuous.comp
    (b.continuous.comp (continuous_id.prodMk continuous_const))
  have hci : Function.Injective c := by
    intro x y hxy
    exact congrArg Prod.fst (b.injective (a.toAffineMap.linear_injective_iff.mp hJ hxy))
  let V := U ∩ P ⁻¹' {L : aLx E | L.subspace.aHD A}
  have hV : IsOpen V := hP.continuousOn.isOpen_inter_preimage hU (niz A)
  have dA3 : frontier C ⊆ c ⁻¹' V := by
    intro x hx
    exact ⟨fq ⟨x, hx, rfl⟩, adx x hx⟩
  obtain ⟨D, hD, hDc, hDi, hDC, acHQ, ad6, hinter, hcover⟩ :=
    hC.acHR hc hi (hV.preimage hcc) dA3
  have fwS : D ⊆ C := hDC.trans interior_subset
  have bhB : frontier D ⊆ C \ interior D := fun x hx =>
    ⟨fwS (hD.isClosed.frontier_subset hx), hx.2⟩
  have acHS : c '' frontier D ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact ad6 (bhB hx)
  obtain ⟨N, hN, hDN, Q, hQ, rFn, hPQ⟩ :=
    (hP.mono (show V ⊆ U from inter_subset_left)).acHT hV a b hJ
      hD hDc hDi acHS (fun x hx => hdim x hx.1) A hdisjoint
      (fun x hx => (ad6 (bhB hx)).2)
  let B' := B ∪ c '' (C \ interior D)
  have hB' : IsClosed B' := hB.union (acHQ.image hcc).isClosed
  have hB'U : B' ⊆ U := by
    rintro y (hy | ⟨x, hx, rfl⟩)
    · exact hBU hy
    · exact (ad6 hx).1
  have hBD : Disjoint B (c '' D) := by
    apply disjoint_left.mpr
    rintro _ hyB ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hzx⟩ := hBC ⟨hyB, ⟨x, fwS hx, rfl⟩⟩
    have he : z = x := hci hzx
    subst z
    exact hz.2 (hDC hx)
  have acHV : B' ∩ c '' D = c '' frontier D := by
    dsimp only [B']
    rw [union_inter_distrib_right, hBD.inter_eq, empty_union, ← image_inter hci, hinter]
  have dfV : B' ∪ c '' D = B ∪ c '' C := by
    dsimp only [B']
    rw [union_assoc, ← image_union, hcover]
  have mOl : P =ᶠ[𝓝ˢ (B' ∩ c '' D)] Q := by
    rw [acHV]
    exact hPQ
  obtain ⟨W, hW, hBW, R, hR, hsource, hRP, hRQ⟩ :=
    hP.rFh hQ hU hN hB' (hD.image hcc).isClosed hB'U hDN mOl
  refine ⟨W, hW, ?_, R, hR, ?_, ?_, ?_⟩
  · rwa [dfV] at hBW
  · intro y hy
    rcases hsource y hy with ⟨hyU, hRy⟩ | ⟨hyN, hRy⟩
    · rw [hRy]
      exact hdim y hyU
    · rw [hRy]
      exact (rFn y hyN).1
  · exact hRP.filter_mono (nhdsSet_mono (show B ⊆ B' from subset_union_left))
  · intro x hx
    by_cases hxD : x ∈ D
    · rw [hRQ.self_of_nhdsSet ⟨x, hxD, rfl⟩]
      exact (rFn (c x) (hDN ⟨x, hxD, rfl⟩)).2
    · have rFo : x ∈ C \ interior D := ⟨hx, fun hxi => hxD (interior_subset hxi)⟩
      rw [hRP.self_of_nhdsSet (show c x ∈ B' from Or.inr ⟨x, rFo, rfl⟩)]
      exact (ad6 rFo).2
end Geometry.aLx
end
section
open Set Filter
open scoped Topology ContDiff
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qb E] [Qu ℝ E]
  [FiniteDimensional ℝ E] [Qw E]
  [Qb F] [Qf ℝ F] [FiniteDimensional ℝ F]
theorem acHH (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite)
    (hpure : ∀ t ∈ K.faces, ∃ u ∈ K.faces,
      t ⊆ u ∧ u.card = Module.finrank ℝ F + 1)
    {s : Finset E} (hs : s ∈ K.faces)
    (hpair : ∀ t ∈ K.faces, s ⊆ t → t.card = Module.finrank ℝ F →
      K.d0U (Module.finrank ℝ F) t)
    (a : K.space) (ha : (a : E) ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    {U : Set E} (hU : IsOpen U) (haU : (a : E) ∈ U)
    (Q : E → E →L[ℝ] F) (hQ : ContDiffOn ℝ ∞ Q U)
    (J : F →L[ℝ] E) (hJ : ∀ y ∈ U, Function.RightInverse J (Q y))
    (aSm : ∀ y ∈ U, ∀ᶠ z in 𝓝 y, z - y ∈ (Q y).ker → Q z = Q y)
    (adx : (Q a).ker.aHD (K.ags s).space) :
    ∃ e : Qd K.space F, a ∈ e.source ∧
      e.source ⊆ Subtype.val ⁻¹' U ∧
      ∀ y ∈ e.source, e y = Q y ((y : E) - a) ∧
        (a : E) + J (e y) ∈ U ∧ Q ((a : E) + J (e y)) = Q y ∧
        (a : E) + J (e y) - y ∈ (Q y).ker := by
  obtain ⟨W, hW, haW, hWU, hspec⟩ :=
    hQ.continuousOn.acHJ hU haU J hJ aSm
  have eZa : (Subtype.val ⁻¹' W : Set K.space) ∈ 𝓝 a :=
    (hW.preimage continuous_subtype_val).mem_nhds haW
  obtain ⟨e, hae, b9E, he⟩ := K.acHK hfinite hpure hs hpair a ha Q
    (hQ.contDiffAt (hU.mem_nhds haU)) J (hJ a haU) adx eZa
  refine ⟨e, hae, fun y hy => hWU (b9E hy).2, fun y hy => ⟨he y hy, ?_⟩⟩
  rw [he y hy]
  exact hspec y (b9E hy).2
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Set
variable {E X : Type*} [Qb E] [Qf ℝ E]
  [Qb X] [Qf ℝ X] [FiniteDimensional ℝ X]
theorem c8.acJs
    {s b d R : Set X} (hs : c8 E s b) (A : X →ᵃ[ℝ] ℝ)
    (aiW : d ⊆ {x | A x = 0}) {β : ℝ} (H : X ≃ₜ X)
    (aD3 : ∀ x, A x ≤ A (H x))
    (hneg : ∀ x ∈ (s ∪ d) ∩ {x | A x < 0}, H x = x)
    (tW : ∀ x, β ≤ A x → H x = x)
    (ao2 : ∀ c ∈ Ioo (0 : ℝ) β,
      ∃ F : (s ∩ {x | A x = c} : Set X) ≃ₜ
          ((H '' (s ∪ d)) ∩ {x | A x = c} : Set X), F.f8 ∧
        ∀ x : ((R ∩ s) ∩ {x | A x = c} : Set X),
          ∃ y : (s ∩ {x | A x = c} : Set X), (y : X) = x ∧ (F y : X) = x) :
    ∀ c : ℝ, c ≠ 0 →
      ∃ F : (s ∩ {x | A x = c} : Set X) ≃ₜ
          ((H '' (s ∪ d)) ∩ {x | A x = c} : Set X), F.f8 ∧
        ∀ x : ((R ∩ s) ∩ {x | A x = c} : Set X),
          ∃ y : (s ∩ {x | A x = c} : Set X), (y : X) = x ∧ (F y : X) = x := by
  intro c hc
  by_cases hin : c ∈ Ioo (0 : ℝ) β
  · exact ao2 c hin
  have hold : (s ∪ d) ∩ {x | A x = c} = s ∩ {x | A x = c} := by
    ext x
    constructor
    · rintro ⟨hx | hx, hxA⟩
      · exact ⟨hx, hxA⟩
      · exact (hc (hxA.symm.trans (aiW hx))).elim
    · exact fun hx => ⟨Or.inl hx.1, hx.2⟩
  have heq : (H '' (s ∪ d)) ∩ {x | A x = c} = s ∩ {x | A x = c} := by
    by_cases hn : c < 0
    · exact (rJD A H (fun x _ => aD3 x)
        (fun x hx hxA => hneg x ⟨hx, hxA⟩) hn).trans hold
    · have hpos : 0 < c := lt_of_le_of_ne (le_of_not_gt hn) hc.symm
      have aR9 : β ≤ c := le_of_not_gt (fun h => hin ⟨hpos, h⟩)
      exact (H.injective.rJC (t := {x | A x = c})
        (fun x hx => tW x (hx ▸ aR9))).trans hold
  have hcopy := hs
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hcopy
  obtain ⟨J, hJ, a1w⟩ := K.co9 hK A c
  rw [hKs] at a1w
  let F := Homeomorph.setCongr heq.symm
  have hF : F.f8 :=
    ⟨id, ⟨J, hJ, a1w, J.wY (ContinuousAffineMap.id ℝ X)⟩,
      fun _ => rfl⟩
  exact ⟨F, hF, fun x => ⟨⟨x, x.property.1.2, x.property.2⟩, rfl, rfl⟩⟩
end Set
end
section
open Set Geometry unitInterval
namespace OpenPartialHomeomorph
theorem acRr
    {M E G ι : Type*} [Qc M] [T2Space M]
    [Qb E] [Qf ℝ E] [FiniteDimensional ℝ E]
    [Qb G] [Qf ℝ G] [FiniteDimensional ℝ G]
    (e : ι → Qd M E)
    {C A : Set M} (hC : Qk C) (fzh : A ⊆ interior C)
    (K J : SimplicialComplex ℝ G) (hK : K.faces.Finite) (hJ : J.faces.Finite)
    (H : C ≃ₜ K.space) (F : M → G) (hF : Qp F)
    (akw : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hHF : ∀ x : C, (H x : G) = F x) (hJA : J.space = F '' A)
    (ell : G →ᵃ[ℝ] ℝ) (aRQ : K.aTV ell) :
    ∃ (z : M → ℝ) (Q : Set M), Qk Q ∧ Q ⊆ interior C ∧
      Qp z ∧ (∀ x, x ∉ Q → z x = 0) ∧
      (∀ i, k7 (z ∘ (e i).symm) (e i).target) ∧
      (∀ x ∈ A, z x = 1) ∧
      ∀ c : ℝ, 0 < c → c < 1 →
        let P : Set M := {x | c ≤ z x}
        let O : Set M := {x | c < z x}
        Qk P ∧ IsOpen O ∧ A ⊆ O ∧ O ⊆ P ∧ P ⊆ interior C ∧
          ∃ (r : C(O, O)) (T : (ContinuousMap.id O).HomotopyRel r {x | (x : M) ∈ A}),
            range r = {x | (x : M) ∈ A} ∧
            (∀ (t : I) (x : O), 0 ≤ ell (F x) → 0 ≤ ell (F (T (t, x)))) ∧
            (∀ (t : I) (x : O), ell (F x) = 0 → ell (F (T (t, x))) = 0) ∧
            ∀ (t : I) (x : O), z (T (t, x)) =
              (1 - (t : ℝ)) * z x + (t : ℝ) := by
  obtain ⟨z, Q, hQ, hQC, hz, cv8, ejL, hzA, oW⟩ :=
    rJt e hC fzh K J hK hJ H F hF
      akw hHF hJA ell aRQ
  refine ⟨z, Q, hQ, hQC, hz, cv8, ejL, hzA, ?_⟩
  intro c hc hc1
  obtain ⟨hP, _, hPC, T, _, hT0, hT1, hfix, hpos, hzero, al5⟩ := oW c hc hc1
  obtain ⟨hO, hAO, r, L, hLT, hr⟩ :=
    ContinuousMap.acRs hz hc1 hzA T hT0 hT1 hfix al5
  refine ⟨hP, hO, hAO, fun x hx => (show c < z x from hx).le,
    hPC, r, L, hr, ?_, ?_, ?_⟩
  · intro t x hx
    rw [hLT]
    exact hpos t ⟨x, (show c < z x from x.property).le⟩ hx
  · intro t x hx
    rw [hLT]
    exact hzero t ⟨x, (show c < z x from x.property).le⟩ hx
  · intro t x
    rw [hLT]
    exact al5 t ⟨x, (show c < z x from x.property).le⟩
end OpenPartialHomeomorph
end
section
open Set Geometry NormedSpace unitInterval
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qb E] [Qf ℝ E]
  [FiniteDimensional ℝ E] [Qw E]
  [Qb F] [Qf ℝ F]
private theorem rFF
    {K : SimplicialComplex ℝ E} {b : E → F} (hb : K.n9 b)
    (T : E ≃ᴬ[ℝ] E) :
    ((show K.n9 (T : E → E) from
      K.wY T.toContinuousAffineMap).afc T.injective.injOn).n9
      (b ∘ T.symm) := by
  intro s hs
  rw [n9.aq0] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  obtain ⟨a, ha⟩ := hb t ht
  refine ⟨a.comp T.symm.toContinuousAffineMap, ?_⟩
  intro x hx
  rw [Finset.coe_image] at hx
  change x ∈ convexHull ℝ (T.toAffineEquiv.toAffineMap '' (t : Set E)) at hx
  rw [← T.toAffineEquiv.toAffineMap.image_convexHull] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  simpa using ha hy
theorem n9.abA6 [Nontrivial E]
    {K : SimplicialComplex ℝ E} {b : E → F} (hb : K.n9 b)
    (hK : K.faces.Finite) {S : Set E} (hS : Qk S) (b3H : Convex ℝ S)
    (c : E) (hc : c ∈ interior S) (hKS : K.space = frontier S)
    {W : Set F} (hW : Convex ℝ W) (f : E →ᴬ[ℝ] F) (hfW : MapsTo f S W)
    (B : C(I × frontier S, W))
    (hB0 : ∀ u : frontier S, (B (0, u) : F) = f u)
    (hB1 : ∀ u : frontier S, (B (1, u) : F) = b u)
    (a : F) (ha : a ∈ W) :
    ∃ (L : SimplicialComplex ℝ E) (g : E → F) (H : C(I × S, W)),
      L.faces.Finite ∧ L.space = S ∧ K ≤ L ∧ L.vertices = insert c K.vertices ∧
      (∀ s ∈ K.faces, insert c s ∈ L.faces) ∧
      (∀ s, s ∈ L.faces ↔ s.Nonempty ∧ (s.erase c = ∅ ∨ s.erase c ∈ K.faces)) ∧
      L.n9 g ∧ fF g S ∧ g c = a ∧
      EqOn g b (frontier S) ∧ MapsTo g S W ∧
      (∀ u ∈ frontier S, ∀ r ∈ Icc (0 : ℝ) 1,
        g ((1 - r) • c + r • u) = (1 - r) • a + r • b u) ∧
      (∀ x : S, (H (0, x) : F) = f x) ∧
      (∀ x : S, (H (1, x) : F) = g x) ∧
      ∀ (t : I) (u : frontier S),
        H (t, ⟨u, hS.isClosed.frontier_subset u.property⟩) = B (t, u) := by
  classical
  let T : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-c)
  have hTc : T c = 0 := by change -c + c = 0; exact neg_add_cancel c
  have rFG : T.symm 0 = c := T.injective (by rw [T.apply_symm_apply, hTc])
  let S0 := T '' S
  let hT : K.n9 (T : E → E) := K.wY T.toContinuousAffineMap
  let K0 := hT.afc T.injective.injOn
  have hK0 : K0.faces.Finite := hT.apx T.injective.injOn hK
  have hS0 : Qk S0 := hS.image T.continuous
  have acIw : Convex ℝ S0 := b3H.affine_image T.toAffineEquiv.toAffineMap
  have hzero : (0 : E) ∈ interior S0 := by
    rw [show S0 = T.toHomeomorph '' S from rfl, ← T.toHomeomorph.image_interior]
    exact ⟨c, hc, hTc⟩
  have cW : T '' frontier S = frontier S0 := T.toHomeomorph.image_frontier S
  have hK0S : K0.space = frontier S0 := by
    rw [hT.akX, hKS, cW]
  have hb0 : K0.n9 (b ∘ T.symm) := rFF hb T
  let U : frontier S ≃ₜ frontier S0 :=
    (T.toHomeomorph.image (frontier S)).trans (Homeomorph.setCongr cW)
  have hU (u : frontier S) : (U u : E) = T u := rfl
  have hUi (u : frontier S0) : (U.symm u : E) = T.symm u := by
    apply T.injective
    rw [T.apply_symm_apply]
    exact (hU (U.symm u)).symm.trans
      (congrArg Subtype.val (U.apply_symm_apply u))
  let B0 : C(I × frontier S0, W) :=
    B.comp ⟨fun z => (z.1, U.symm z.2),
      continuous_fst.prodMk (U.symm.continuous.comp continuous_snd)⟩
  let f0 := f.comp T.symm.toContinuousAffineMap
  have hf0W : MapsTo f0 S0 W := by
    rintro _ ⟨x, hx, rfl⟩
    change f (T.symm (T x)) ∈ W
    simpa using hfW hx
  have k6I (u : frontier S0) : (B0 (0, u) : F) = f0 u := by
    change (B (0, U.symm u) : F) = f (T.symm u)
    rw [hB0, hUi]
  have k6J (u : frontier S0) : (B0 (1, u) : F) = (b ∘ T.symm) u := by
    change (B (1, U.symm u) : F) = b (T.symm u)
    rw [hB1, hUi]
  obtain ⟨hlin, hrad, q, H0, hC0S, hq, akv, hq0, hqb, hqW, m2E,
    hH00, hH01, hH0B⟩ :=
    hb0.acIl hK0 hS0 acIw hzero hK0S
      hW f0 hf0W B0 k6I k6J a ha
  let C0 := K0.aNl hlin hrad
  let hTi : C0.n9 (T.symm : E → E) := C0.wY T.symm.toContinuousAffineMap
  let L := hTi.afc T.symm.injective.injOn
  let g : E → F := q ∘ T
  have hL : L.faces.Finite := hTi.apx T.symm.injective.injOn
    (cU2 hK0 hlin hrad)
  have hLS : L.space = S := by
    rw [hTi.akX, hC0S]
    change T.symm '' (T '' S) = S
    rw [image_image]
    simp
  have hg : L.n9 g := rFF hq T.symm
  have bn3 (s : Finset E) : (s.image T).image T.symm = s := by
    ext x
    simp
  have hKL : K ≤ L := by
    intro s hs
    change s ∈ L.faces
    rw [hTi.aq0]
    refine ⟨s.image T, dhh hlin hrad ?_, bn3 s⟩
    change s.image T ∈ K0.faces
    rw [hT.aq0]
    exact ⟨s, hs, rfl⟩
  have acID : L.vertices = insert c K.vertices := by
    rw [hTi.aTS, kt1, hT.aTS,
      image_insert_eq, image_image, rFG]
    simp
  have hcone (s : Finset E) (hs : s ∈ K.faces) : insert c s ∈ L.faces := by
    rw [hTi.aq0]
    refine ⟨insert 0 (s.image T), e29 hlin hrad ?_, ?_⟩
    · rw [hT.aq0]
      exact ⟨s, hs, rfl⟩
    · change (insert 0 (s.image T)).image T.symm = insert c s
      simp only [Finset.image_insert, bn3, rFG]
  have f6I (s : Finset E) :
      s ∈ L.faces ↔ s.Nonempty ∧ (s.erase c = ∅ ∨ s.erase c ∈ K.faces) := by
    have acIE : s ∈ L.faces ↔ s.image T ∈ C0.faces := by
      rw [hTi.aq0]
      constructor
      · rintro ⟨t, ht, hts⟩
        have hst : s.image T = t := by
          rw [← hts]
          ext x
          simp
        exact hst.symm ▸ ht
      · intro hs
        exact ⟨s.image T, hs, bn3 s⟩
    have geV (t : Finset E) : t.image T ∈ K0.faces ↔ t ∈ K.faces := by
      rw [hT.aq0]
      constructor
      · rintro ⟨u, hu, hut⟩
        have hut' : u = t := (bn3 u).symm.trans
          ((congrArg (fun r : Finset E => r.image T.symm) hut).trans (bn3 t))
        exact hut' ▸ hu
      · intro ht
        exact ⟨t, ht, rfl⟩
    rw [acIE]
    change (s.image T).Nonempty ∧
      ((s.image T).erase 0 = ∅ ∨ (s.image T).erase 0 ∈ K0.faces) ↔ _
    rw [← hTc, ← Finset.image_erase T.injective s c,
      Finset.image_nonempty, Finset.image_eq_empty, geV]
  have abw : fF g S := hLS ▸ hg.afb hL
  have hgc : g c = a := by change q (T c) = a; rw [hTc, hq0]
  have hgb : EqOn g b (frontier S) := by
    intro u hu
    have hTu : T u ∈ frontier S0 := cW.subset (mem_image_of_mem T hu)
    change q (T u) = b u
    simpa using hqb hTu
  have hgW : MapsTo g S W := fun _ hx => hqW (mem_image_of_mem T hx)
  let j : S → S0 := fun x => ⟨T x, mem_image_of_mem T x.property⟩
  have hj : Qp j := (T.continuous.comp continuous_subtype_val).subtype_mk _
  let H : C(I × S, W) :=
    H0.comp ⟨fun z => (z.1, j z.2), continuous_fst.prodMk (hj.comp continuous_snd)⟩
  refine ⟨L, g, H, hL, hLS, hKL, acID, hcone, f6I, hg, abw, hgc,
    hgb, hgW, ?_, ?_, ?_, ?_⟩
  · intro u hu r hr
    have hTu : T u ∈ frontier S0 := cW.subset (mem_image_of_mem T hu)
    have jU : T ((1 - r) • c + r • u) = r • T u := by
      change -c + ((1 - r) • c + r • u) = r • (-c + u)
      module
    change q (T ((1 - r) • c + r • u)) = _
    rw [jU, m2E (T u) hTu r hr]
    simp
  · intro x
    exact (hH00 (j x)).trans (by change f (T.symm (T x)) = f x; rw [T.symm_apply_apply])
  · intro x
    exact hH01 (j x)
  · intro t u
    have hju : j ⟨u, hS.isClosed.frontier_subset u.property⟩ =
        ⟨U u, hS0.isClosed.frontier_subset (U u).property⟩ := rfl
    change H0 (t, j ⟨u, hS.isClosed.frontier_subset u.property⟩) = B (t, u)
    rw [hju, hH0B]
    change B (t, U.symm (U u)) = B (t, u)
    rw [U.symm_apply_apply]
end Geometry.SimplicialComplex
end
section
open Set
namespace Polygon
theorem rI0 {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 4))
    (hP : P.vH) (hinj : Function.Injective P) :
    ∃ a b : Fin (n + 4), a ≠ b ∧ b ≠ finRotate (n + 4) a ∧
      a ≠ finRotate (n + 4) b ∧ openSegment ℝ (P a) (P b) ⊆ P.inside := by
  obtain ⟨i, e, L, hp, hi, hn, hL, hd⟩ := P.acUE hP hinj
  let Q := P.aUZ e.toAffineEquiv.toAffineMap
  have hQ : Q.vH :=
    P.dXC hP _ e.injective
  have fMe : Function.Injective Q := e.injective.comp hinj
  obtain ⟨a, b, hab, hba, hab', acW⟩ :=
    Q.acU7 hQ fMe i hp hi hn L hL hd
  refine ⟨a, b, hab, hba, hab', ?_⟩
  intro x hx
  apply (P.rKO e x).mp
  apply acW
  change e x ∈ openSegment ℝ (e.toAffineEquiv.toAffineMap (P a))
    (e.toAffineEquiv.toAffineMap (P b))
  have himage := image_openSegment ℝ e.toAffineEquiv.toAffineMap (P a) (P b)
  rw [← himage]
  exact mem_image_of_mem _ hx
end Polygon
end
section
open Set
namespace Polygon
theorem rJg {m n : ℕ} (u : Fin (m + 2) → ℝ × ℝ)
    (v : Fin (n + 2) → ℝ × ℝ)
    (hP : (mk (Fin.append u v)).vH)
    (hinj : Function.Injective (Fin.append u v))
    (hd : openSegment ℝ (u 0) (v 0) ⊆ (mk (Fin.append u v)).inside) :
    (∀ x ∈ closure (mk (Fin.snoc u (v 0))).inside,
      x ∈ (mk (Fin.append u v)).boundary ℝ ↔
        x ∈ (mk (Fin.snoc u (v 0))).boundary ℝ ∧ x ∉ openSegment ℝ (u 0) (v 0)) ∧
    (∀ x ∈ closure (mk (Fin.snoc v (u 0))).inside,
      x ∈ (mk (Fin.append u v)).boundary ℝ ↔
        x ∈ (mk (Fin.snoc v (u 0))).boundary ℝ ∧ x ∉ openSegment ℝ (u 0) (v 0)) := by
  have ahd : segment ℝ (u 0) (v 0) ∩ (mk (Fin.append u v)).boundary ℝ ⊆ {u 0, v 0} := by
    rintro x ⟨hx, hxb⟩
    rw [← insert_endpoints_openSegment] at hx
    rcases hx with rfl | rfl | hx
    · simp
    · simp
    · exact ((hd hx).1 hxb).elim
  obtain ⟨hsQ, hsR⟩ := i4p u v hP hinj ahd
  obtain ⟨hiQ, hiR⟩ := g0j u v hinj
  obtain ⟨_, hcover, _⟩ := nkz u v hP hinj hd
  have hfP : frontier (closure (mk (Fin.append u v)).inside) =
      (mk (Fin.append u v)).boundary ℝ := by
    cases n <;> exact bJb _ hP hinj
  have hiP : interior (closure (mk (Fin.append u v)).inside) =
      (mk (Fin.append u v)).inside := by
    cases n <;> exact bF3 _ hP hinj
  have hfQ := bJb (mk (Fin.snoc u (v 0))) hsQ hiQ
  have hfR := bJb (mk (Fin.snoc v (u 0))) hsR hiR
  have agu (i) : (Fin.append u v) i ∈ (mk (Fin.append u v)).boundary ℝ := by
    exact mem_iUnion.mpr ⟨i, 0, by simp, by simp [AffineMap.lineMap_apply_zero]⟩
  have hu : u 0 ∈ (mk (Fin.append u v)).boundary ℝ := by
    simpa only [Fin.append_left] using agu ((0 : Fin (m + 2)).castAdd (n + 2))
  have hv : v 0 ∈ (mk (Fin.append u v)).boundary ℝ := by
    simpa only [Fin.append_right] using agu (Fin.natAdd (m + 2) (0 : Fin (n + 2)))
  have hboth : (mk (Fin.snoc u (v 0))).boundary ℝ ∪ (mk (Fin.snoc v (u 0))).boundary ℝ ⊆
      (mk (Fin.append u v)).boundary ℝ ∪ openSegment ℝ (u 0) (v 0) := by
    rw [nlf]
    rintro x (hx | hx)
    · exact Or.inl hx
    · rw [← insert_endpoints_openSegment] at hx
      rcases hx with rfl | rfl | hx
      · exact Or.inl hu
      · exact Or.inl hv
      · exact Or.inr hx
  have hdi : openSegment ℝ (u 0) (v 0) ⊆ interior (closure (mk (Fin.append u v)).inside) := by
    rwa [hiP]
  constructor
  · intro x hx
    have hsub : closure (mk (Fin.snoc u (v 0))).inside ⊆ closure (mk (Fin.append u v)).inside := by
      rw [hcover]
      exact subset_union_left
    have cW : frontier (closure (mk (Fin.snoc u (v 0))).inside) ⊆
        frontier (closure (mk (Fin.append u v)).inside) ∪ openSegment ℝ (u 0) (v 0) := by
      rw [hfQ, hfP]
      exact subset_union_left.trans hboth
    simpa only [hfQ, hfP] using kuP hsub cW hdi hx
  · intro x hx
    have hsub : closure (mk (Fin.snoc v (u 0))).inside ⊆ closure (mk (Fin.append u v)).inside := by
      rw [hcover]
      exact subset_union_right
    have cW : frontier (closure (mk (Fin.snoc v (u 0))).inside) ⊆
        frontier (closure (mk (Fin.append u v)).inside) ∪ openSegment ℝ (u 0) (v 0) := by
      rw [hfR, hfP]
      exact subset_union_right.trans hboth
    simpa only [hfR, hfP] using kuP hsub cW hdi hx
end Polygon
end
section
open Set Geometry
namespace Polygon
theorem acVe {m n : ℕ} (u : Fin (m + 2) → ℝ × ℝ)
    (v : Fin (n + 2) → ℝ × ℝ)
    (hP : (mk (Fin.append u v)).vH)
    (hinj : Function.Injective (Fin.append u v))
    (hdiagonal : openSegment ℝ (u 0) (v 0) ⊆ (mk (Fin.append u v)).inside)
    (C D : SimplicialComplex ℝ (ℝ × ℝ))
    (hC : (mk (Fin.snoc u (v 0))).e5U C)
    (hD : (mk (Fin.snoc v (u 0))).e5U D) :
    ∃ K : SimplicialComplex ℝ (ℝ × ℝ), (mk (Fin.append u v)).e5U K := by
  classical
  obtain ⟨_, hcover, hinter⟩ := nkz u v hP hinj hdiagonal
  let d : Finset (ℝ × ℝ) := {u 0, v 0}
  have hdC : d ∈ C.faces := by
    have heq : (mk (Fin.snoc u (v 0))).aq4 (Fin.last (m + 2)) = d := by
      apply Finset.coe_injective
      rw [g0q]
      simp [d, pair_comm]
    exact heq ▸ hC.edge_mem (Fin.last (m + 2))
  have hdD : d ∈ D.faces := by
    have heq : (mk (Fin.snoc v (u 0))).aq4 (Fin.last (n + 2)) = d := by
      apply Finset.coe_injective
      rw [g0q]
      simp [d]
    exact heq ▸ hD.edge_mem (Fin.last (n + 2))
  have hCD : C.space ∩ D.space ⊆ convexHull ℝ (d : Set (ℝ × ℝ)) := by
    rw [hC.aaN, hD.aaN, hinter]
    simp only [d, Finset.coe_pair, convexHull_pair, Subset.rfl]
  have mD := fun s hs t ht => C.acVf D d hdC hdD hCD
    (s := s) (t := t) hs ht
  let K := C.cEB D mD
  refine ⟨K, ?_⟩
  constructor
  · exact C.q4X D mD hC.e0D hD.e0D
  · rw [C.dIM, hC.aaN, hD.aaN]
    exact hcover.symm
  · intro x hx
    rcases hx with hx | hx
    · exact (rKj u v).1 (hC.c4S hx)
    · exact (rKj u v).2 (hD.c4S hx)
  · intro i
    change _ ∈ C.faces ∪ D.faces
    induction i using Fin.addCases with
    | left i =>
      rw [← kvk u v i]
      exact Or.inl (hC.edge_mem i.castSucc)
    | right i =>
      rw [← kvl u v i]
      exact Or.inr (hD.edge_mem i.castSucc)
  · intro s hs
    rcases hs with hs | hs
    · obtain ⟨t, ht, hst, hcard⟩ := hC.pure s hs
      exact ⟨t, Or.inl ht, hst, hcard⟩
    · obtain ⟨t, ht, hst, hcard⟩ := hD.pure s hs
      exact ⟨t, Or.inr ht, hst, hcard⟩
end Polygon
end
section
open Set
namespace Geometry
variable {E F X ι : Type*} [Qb E] [Qf ℝ E]
  [FiniteDimensional ℝ E] [Qb F] [Qf ℝ F]
  [FiniteDimensional ℝ F] [Qc X]
  {e : ι → Qd X F}
theorem e5.dIF
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : e5 e f K.space)
    (i0 : ι) (himage : MapsTo f K.space (e i0).source) :
    fF ((e i0) ∘ f) K.space := by
  apply K.duf hK
  intro x
  obtain ⟨i, N, V, _, hNK, hV, hxV, hVN, hfi, aae⟩ := hf.coordinates x
  have apo := ((aTW _ _).mp (lV i i0)).1
  have akj := apo.afH aae (by
    intro y hy
    change e i (f y) ∈ (e i).target ∧ (e i).symm (e i (f y)) ∈ (e i0).source
    exact ⟨(e i).mapsTo (hfi hy), by
      rw [(e i).left_inv (hfi hy)]
      exact himage (hNK hy)⟩)
  have nT : fF ((e i0) ∘ f) N.space :=
    akj.congr (by
      intro y hy
      change e i0 ((e i).symm (e i (f y))) = e i0 (f y)
      rw [(e i).left_inv (hfi hy)])
  obtain ⟨J, hJ, hJN, hJF⟩ := nT
  exact ⟨J, V, hJ, hV, hxV, fun y hy => hJN.symm.subset (hVN hy), hJF⟩
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem cwN
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → F} (hf : fF f K.space)
    (i : ι) (himage : MapsTo f K.space (e i).target) :
    e5 e ((e i).symm ∘ f) K.space := by
  refine ⟨(e i).symm.continuousOn.comp hf.continuousOn himage, ?_⟩
  intro x
  refine ⟨i, K, univ, hK, subset_rfl, isOpen_univ, mem_univ _, ?_, ?_, ?_⟩
  · rintro y ⟨z, _, rfl⟩
    exact z.property
  · intro y hy
    exact (e i).map_target (himage hy)
  · exact hf.congr (fun y hy => ((e i).right_inv (himage hy)).symm)
end Geometry
end
section
open Set Geometry
namespace Set
variable {E F X : Type*} [Qb E] [Qf ℝ E]
  [Qb F] [Qf ℝ F]
  [Qb X] [Qf ℝ X] [FiniteDimensional ℝ X]
theorem c8.rGk
    {s b d : Set X} (hs : c8 E s b) (hd : c8 F d b)
    (A : X →ᵃ[ℝ] ℝ) (q : X) (N : SimplicialComplex ℝ X) (hN : N.faces.Finite)
    (kH : d ∩ closure ((s ∪ d) ∩ {x | A x < 0}) ⊆ {q})
    (hdN : d ∩ N.space ⊆ {q}) (aUI : (s ∩ {x | A x = 0}) \ b ⊆ N.space) :
    ∃ Q : SimplicialComplex ℝ X, Q.faces.Finite ∧
      Q.space = closure ((s ∪ d) ∩ {x | A x < 0}) ∪ N.space ∧
      d ∩ Q.space ⊆ {q} ∧ (s ∪ d) ∩ {x | A x < 0} ⊆ Q.space ∧
      (((s ∪ d) ∩ {x | A x = 0}) \ d) ⊆ Q.space := by
  have dit := hs
  have cDY := hd
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := dit
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨L, hL, hLd, _⟩, _⟩, _⟩ := cDY
  obtain ⟨J, hJ, a1w⟩ := K.a8k L hK hL
  rw [hKs, hLd] at a1w
  have hcover : (((s ∪ d) ∩ {x | A x = 0}) \ d) ⊆ N.space := by
    rintro x ⟨⟨hxs | hxd, hxA⟩, fzc⟩
    · exact aUI ⟨⟨hxs, hxA⟩, fun hxb => fzc (hd.1 hxb)⟩
    · exact (fzc hxd).elim
  rw [← a1w] at kH hcover ⊢
  exact J.acWL N hJ hN A q kH hdN hcover
end Set
end
section
open Set Geometry
namespace Set
variable {E F X : Type*} [Qb E] [Qf ℝ E]
  [Qb F] [Qf ℝ F]
  [Qb X] [Qf ℝ X] [FiniteDimensional ℝ X]
theorem c8.acJr
    {S s b d T R : Set X} (hs : c8 E s b) (hd : c8 F d b)
    (A : X →ᵃ[ℝ] ℝ) {β : ℝ} (hsS : s ⊆ S)
    (abC : T ∪ R = S ∩ {x | A x ∈ Icc 0 β})
    (Q J : SimplicialComplex ℝ X) (hQ : Q.faces.Finite) (hJ : J.faces.Finite)
    (hJR : J.space = R) (hneg : s ∩ {x | A x < 0} ⊆ Q.space)
    (f : X → X) (hfd : fF f d) (hfT : fF f T)
    (a16 : ∀ x ∈ Q.space, f x = x) (bfi : ∀ x ∈ R, f x = x)
    (tW : ∀ x, β ≤ A x → f x = x) :
    fF f (s ∪ d) := by
  classical
  have dit := hs
  have cDY := hd
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := dit
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨L, hL, hLd, _⟩, _⟩, _⟩ := cDY
  obtain ⟨W, hW, ac2Z⟩ := K.bKa hK
    {AffineMap.const ℝ X β - A}
  have hWs : W.space = s ∩ {x | β ≤ A x} := by
    rw [ac2Z, hKs]
    congr 1
    ext x
    simp only [Finset.mem_singleton, forall_eq, mem_ofPred_eq]
    change (β - A x ≤ 0) ↔ β ≤ A x
    exact sub_nonpos
  have nmo (Z : SimplicialComplex ℝ X) (hZ : Z.faces.Finite)
      (hfix : ∀ x ∈ Z.space, f x = x) : fF f Z.space := by
    apply ((Z.wY (ContinuousAffineMap.id ℝ X)).afb hZ).congr
    exact fun x hx => (hfix x hx).symm
  have hfQ := nmo Q hQ a16
  have hfR : fF f R := by
    rw [← hJR]
    exact nmo J hJ (fun x hx => bfi x (hJR.subset hx))
  have hfW := nmo W hW (fun x hx => tW x (hWs.subset hx).2)
  have kL := bJZ
    (bJZ (bJZ hfd hfT) hfR)
    (bJZ hfQ hfW)
  have hcover : s ∪ d ⊆ ((d ∪ T) ∪ R) ∪ (Q.space ∪ W.space) := by
    rintro x (hxs | hxd)
    · by_cases hn : A x < 0
      · exact Or.inr (Or.inl (hneg ⟨hxs, hn⟩))
      · by_cases hh : A x ≤ β
        · rcases abC.symm.subset ⟨hsS hxs, le_of_not_gt hn, hh⟩ with hxT | hxR
          · exact Or.inl (Or.inl (Or.inr hxT))
          · exact Or.inl (Or.inr hxR)
        · exact Or.inr (Or.inr (hWs.symm.subset ⟨hxs, (lt_of_not_ge hh).le⟩))
    · exact Or.inl (Or.inl (Or.inl hxd))
  obtain ⟨V, hV, nmp⟩ := K.a8k L hK hL
  rw [hKs, hLd] at nmp
  rw [← nmp]
  exact kL.restrict V hV (nmp.subset.trans hcover)
end Set
end
section
open Set Geometry
namespace aPj
noncomputable def value (delta w t : ℝ) : ℝ :=
  delta * t + (1 - delta) * max (-w) (min t w)
theorem ef2 {delta w t : ℝ} (hw : 0 ≤ w) (ht : t ≤ -w) :
    value delta w t = delta * t - (1 - delta) * w := by
  rw [value, min_eq_left (by linarith), max_eq_left ht]
  ring
theorem c4r {delta w t : ℝ} (ht : t ∈ Icc (-w) w) :
    value delta w t = t := by
  rw [value, min_eq_left ht.2, max_eq_right ht.1]
  ring
theorem df2 {delta w t : ℝ} (hw : 0 ≤ w) (ht : w ≤ t) :
    value delta w t = delta * t + (1 - delta) * w := by
  rw [value, min_eq_right ht, max_eq_right (by linarith)]
theorem iPB (delta t : ℝ) : value delta 0 t = delta * t := by
  simp only [value, neg_zero, max_eq_left (min_le_right t 0), mul_zero, add_zero]
theorem fsI (delta : ℝ) :
    Continuous (fun z : ℝ × ℝ => value delta z.1 z.2) := by
  unfold value
  fun_prop
theorem f5M {delta w : ℝ} (hd : 0 < delta) (hw : 0 ≤ w) :
    StrictMono (value delta w) := by
  intro a b hab
  by_cases ha : a ≤ -w
  · rw [ef2 hw ha]
    by_cases hb : b ≤ -w
    · rw [ef2 hw hb]
      nlinarith [mul_pos hd (sub_pos.mpr hab)]
    · by_cases hb' : b ≤ w
      · rw [c4r ⟨le_of_not_ge hb, hb'⟩]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hd.le (show a + w ≤ 0 by linarith)]
      · rw [df2 hw (le_of_not_ge hb')]
        nlinarith [mul_pos hd (sub_pos.mpr hab),
          mul_nonpos_of_nonneg_of_nonpos hd.le (show a + w ≤ 0 by linarith),
          mul_nonneg hd.le (show 0 ≤ b - w by linarith)]
  · by_cases ha' : a ≤ w
    · rw [c4r ⟨le_of_not_ge ha, ha'⟩]
      by_cases hb : b ≤ w
      · rw [c4r ⟨by linarith, hb⟩]
        exact hab
      · rw [df2 hw (le_of_not_ge hb)]
        nlinarith [mul_pos hd (show 0 < b - w by linarith)]
    · rw [df2 hw (le_of_not_ge ha'),
        df2 hw (by linarith)]
      nlinarith [mul_pos hd (sub_pos.mpr hab)]
theorem aU4 {delta w : ℝ} (hd : 0 < delta) (hw : 0 ≤ w) (t : ℝ) :
    value delta⁻¹ w (value delta w t) = t := by
  by_cases ht : t ≤ -w
  · have hv : value delta w t ≤ -w := by
      rw [ef2 hw ht]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hd.le (show t + w ≤ 0 by linarith)]
    rw [ef2 hw hv, ef2 hw ht]
    field_simp
    ring
  · by_cases ht' : t ≤ w
    · rw [c4r ⟨le_of_not_ge ht, ht'⟩,
        c4r ⟨le_of_not_ge ht, ht'⟩]
    · have hv : w ≤ value delta w t := by
        rw [df2 hw (le_of_not_ge ht')]
        nlinarith [mul_nonneg hd.le (show 0 ≤ t - w by linarith)]
      rw [df2 hw hv, df2 hw (le_of_not_ge ht')]
      field_simp
      ring
theorem ac2T {delta w : ℝ} (hd : 0 < delta)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    value delta w '' Ioo (-1) 1 =
      Ioo (-(delta + (1 - delta) * w)) (delta + (1 - delta) * w) := by
  have hc : Continuous (value delta w) :=
    (fsI delta).comp (continuous_const.prodMk continuous_id)
  rw [hc.image_Ioo_of_strictMono (f5M hd hw),
    ef2 hw (by linarith), df2 hw hw1]
  congr 1 <;> ring
theorem ac2U {delta w t : ℝ} (hd : 0 < delta)
    (hd1 : delta ≤ 1) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (ht : t ∈ Ioo (-1) 1) : value delta w t ∈ Ioo (-1) 1 := by
  have h := ac2T hd hw hw1 ▸ mem_image_of_mem (value delta w) ht
  have htop : delta + (1 - delta) * w ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hw1)]
  exact ⟨lt_of_le_of_lt (by linarith) h.1, lt_of_lt_of_le h.2 htop⟩
theorem rFJ {delta w t : ℝ} (hd : 1 ≤ delta) (hw : 0 ≤ w) :
    |value delta w t| ≤ delta * |t| := by
  by_cases ht : t ≤ -w
  · rw [ef2 hw ht, abs_of_nonpos (show t ≤ 0 by linarith)]
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hd) hw,
      mul_nonneg (show 0 ≤ delta by linarith) (show 0 ≤ -t - w by linarith)]
  · by_cases ht' : t ≤ w
    · rw [c4r ⟨le_of_not_ge ht, ht'⟩]
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) (abs_nonneg t)]
    · rw [df2 hw (le_of_not_ge ht'),
        abs_of_nonneg (show 0 ≤ t by linarith)]
      apply abs_le.mpr
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hd) hw,
        mul_nonneg (show 0 ≤ delta by linarith) (show 0 ≤ t - w by linarith)]
noncomputable def homeomorph {X : Type*} [Qc X]
    (delta : ℝ) (hd : 0 < delta) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hc : Qp w) : (X × ℝ) ≃ₜ (X × ℝ) where
  toFun z := (z.1, value delta (w z.1) z.2)
  invFun z := (z.1, value delta⁻¹ (w z.1) z.2)
  left_inv z := Prod.ext rfl (aU4 hd (hw z.1) z.2)
  right_inv z := Prod.ext rfl (by
    simpa only [inv_inv] using aU4 (inv_pos.mpr hd) (hw z.1) z.2)
  continuous_toFun := continuous_fst.prodMk ((fsI delta).comp
    ((hc.comp continuous_fst).prodMk continuous_snd))
  continuous_invFun := continuous_fst.prodMk ((fsI delta⁻¹).comp
    ((hc.comp continuous_fst).prodMk continuous_snd))
theorem kbY {E : Type*}
    [Qb E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {w t : E → ℝ} {S : Set E} (delta : ℝ)
    (hw : fF w S) (ht : fF t S) :
    fF (fun x => value delta (w x) (t x)) S := by
  have hn : fF (fun x => -w x) S :=
    (hw.postcomp (-ContinuousAffineMap.id ℝ ℝ)).congr (fun _ _ => rfl)
  have hm := hn.max (ht.min hw)
  have hdt : fF (fun x => delta * t x) S :=
    (ht.postcomp (delta • ContinuousAffineMap.id ℝ ℝ)).congr (fun _ _ => rfl)
  have hdm : fF
      (fun x => (1 - delta) * max (-w x) (min (t x) (w x))) S :=
    (hm.postcomp ((1 - delta) • ContinuousAffineMap.id ℝ ℝ)).congr (fun _ _ => rfl)
  exact hdt.add hdm
theorem ac2V (delta : ℝ) :
    k7 (fun z : ℝ × ℝ => value delta z.1 z.2) univ := by
  intro z _
  obtain ⟨K, hK, hzK, _⟩ :=
    SimplicialComplex.a3s
      isCompact_singleton isOpen_univ (singleton_subset_iff.mpr (mem_univ z))
  have hw := (K.wY
    (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap).afb hK
  have ht := (K.wY
    (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap).afb hK
  obtain ⟨J, hJ, hJK, hf⟩ := kbY delta hw ht
  refine ⟨J, hJ, ?_, fun _ _ => mem_univ _, hf⟩
  rw [hJK]
  exact hzK (mem_singleton z)
theorem gZ4 {E : Type*}
    [Qb E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {w t : E → ℝ} {U : Set E} (delta : ℝ)
    (hw : k7 w U) (ht : k7 t U) :
    k7 (fun x => value delta (w x) (t x)) U := by
  exact ((ac2V delta).comp
    (hw.prod_mk ht)).mono hw.isOpen (fun _ hx => ⟨hx, mem_univ _⟩)
theorem gSP {E : Type*}
    [Qb E] [Qf ℝ E] [FiniteDimensional ℝ E]
    (delta : ℝ) (hd : 0 < delta) (w : E → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hc : Qp w) (hPL : k7 w univ) :
    (homeomorph delta hd w hw hc).toOpenPartialHomeomorph ∈
      jz (E × ℝ) := by
  have hfst := adV
    (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap isOpen_univ
  have hsnd := adV
    (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap isOpen_univ
  have hw' := (hPL.comp hfst).mono isOpen_univ (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
  apply (amL
    (homeomorph delta hd w hw hc).toOpenPartialHomeomorph).mpr
  exact hfst.prod_mk (gZ4 delta hw' hsnd)
end aPj
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*}
  [Qb E] [Qf ℝ E] [FiniteDimensional ℝ E]
  [Qb F] [Qf ℝ F] [FiniteDimensional ℝ F] [Qw E]
theorem f8.mY7
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzero : (0 : E) ∈ K.vertices) (hne : (K.link 0).space.Nonempty)
    {T : Set F} {e : (K.link 0).space ≃ₜ frontier T} (he : e.f8)
    (hT : Qk T) (hcv : Convex ℝ T) (hT0 : (0 : F) ∈ interior T) :
    ∃ (g : E → F) (H : (K.jZ 0).space ≃ₜ T), H.f8 ∧
      (∀ x, (H x : F) = g x) ∧ g 0 = 0 ∧
      (∀ x : (K.link 0).space, g x = e x) ∧
      ∀ (x : (K.link 0).space) (r : ℝ), r ∈ Icc 0 1 →
        g (r • (x : E)) = r • (e x : F) := by
  classical
  obtain ⟨f, ⟨J, hJ, hJs, hf⟩, hef⟩ := he
  obtain ⟨R, hR, hRJ, hRK⟩ := J.iLY
    (K.link 0) hJ (SimplicialComplex.bGT hK 0) hJs.subset
  have hRs : R.space = (K.link 0).space := hRJ.aaN.trans hJs
  have hfR := hRJ.a50 hf
  have hinj : InjOn f R.space := by
    intro x hx y hy hxy
    have hexy : e ⟨x, hRs ▸ hx⟩ = e ⟨y, hRs ▸ hy⟩ := by
      apply Subtype.ext
      simpa only [hef] using hxy
    exact congrArg Subtype.val (e.injective hexy)
  let L := hfR.afc hinj
  have hLs : L.space = frontier T := by
    rw [hfR.akX, hRs]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hef ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hef, e.apply_symm_apply]
  have cLs := R.kbH (K.link 0)
    (fun _ hs => SimplicialComplex.cLt hs) hRK
  have bGQ : InjOn (NormedSpace.normalize : E → E) R.space :=
    hRs.symm ▸ K.ciF
  have a51 := L.cLu hcv hT0 hLs.subset
  have bGU : InjOn (NormedSpace.normalize : F → F) L.space :=
    hLs.symm ▸ hcv.bNb hT0
  have efU : (R.aNl cLs bGQ).space = (K.jZ 0).space := by
    rw [R.coL cLs bGQ (hRs.symm ▸ hne), hRs,
      ← SimplicialComplex.fsy K hzero]
    exact ((K.link 0).coL
      (fun _ hs => SimplicialComplex.cLt hs)
      K.ciF hne).symm
  have cU1 := L.ei6 a51 bGU hT hcv hT0 hLs
  obtain ⟨g, H, hg, hg0, hbase, hH⟩ :=
    hfR.fsz hinj hR cLs bGQ a51 bGU
  have apQ : H.f8 :=
    ⟨g, hg.afb
      (SimplicialComplex.cU2 hR cLs bGQ), hH⟩
  let G := (Homeomorph.setCongr efU.symm).trans
    (H.trans (Homeomorph.setCongr cU1))
  refine ⟨g, G, apQ.setCongr efU cU1, ?_, hg0, ?_, ?_⟩
  · intro x
    exact hH ⟨x, efU.symm.subset x.property⟩
  · intro x
    exact (hbase (hRs.symm.subset x.property)).trans (hef x).symm
  · intro x r hr
    rw [hg.iLZ hg0 hbase (hRs.symm.subset x.property) hr, ← hef x]
theorem f8.ac4D
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzero : (0 : E) ∈ K.vertices) (hne : (K.link 0).space.Nonempty)
    {T : Set F} {e : (K.link 0).space ≃ₜ frontier T} (he : e.f8)
    (hT : Qk T) (hcv : Convex ℝ T) (hT0 : (0 : F) ∈ interior T) :
    ∃ H : (K.jZ 0).space ≃ₜ T, H.f8 ∧
      ∀ x : (K.link 0).space,
        H ⟨x, SimplicialComplex.zV (K.c4x 0) x.property⟩ =
          ⟨e x, hT.isClosed.frontier_subset (e x).property⟩ := by
  obtain ⟨g, H, hH, hHg, _, hbase, _⟩ :=
    he.mY7 K hK hzero hne hT hcv hT0
  refine ⟨H, hH, fun x => ?_⟩
  apply Subtype.ext
  exact (hHg ⟨x,
    SimplicialComplex.zV (K.c4x 0) x.property⟩).trans (hbase x)
theorem f8.rI1
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzero : (0 : E) ∈ K.vertices) (hne : (K.link 0).space.Nonempty)
    {T : Set F} {e : (K.link 0).space ≃ₜ frontier T} (he : e.f8)
    (hT : Qk T) (hcv : Convex ℝ T) (hT0 : (0 : F) ∈ interior T) :
    c8 F (K.jZ 0).space (K.link 0).space := by
  obtain ⟨H, hH, aas⟩ := he.ac4D K hK hzero hne hT hcv hT0
  have hsub := SimplicialComplex.zV (K.c4x 0)
  exact ⟨hsub, T, hT, hcv, ⟨0, hT0⟩, H, hH,
    H.aH0 e hsub hT.isClosed.frontier_subset aas⟩
end Homeomorph
end
section
open Set Geometry
namespace Geometry
variable {E F : Type*} [Qb E] [Qf ℝ E]
  [Qb F] [Qf ℝ F]
theorem fF.akI {f : E → F} {s : Set E}
    (hf : fF f s) (hinj : InjOn f s) :
    ∃ e : s ≃ₜ f '' s, e.f8 ∧ ∀ x : s, (e x : F) = f x := by
  obtain ⟨K, hK, rfl, q7⟩ := hf
  exact ⟨q7.homeomorphImage hK hinj,
    ⟨f, q7.afb hK, fun _ => rfl⟩, fun _ => rfl⟩
end Geometry
namespace Set
variable {E X Y : Type*} [Qb E] [Qf ℝ E]
  [Qb X] [Qf ℝ X] [FiniteDimensional ℝ X]
  [Qb Y] [Qf ℝ Y] [FiniteDimensional ℝ Y]
theorem c8.image {s b : Set X} (hs : c8 E s b)
    {f : X → Y} (hf : fF f s) (hinj : InjOn f s) :
    c8 E (f '' s) (f '' b) := by
  obtain ⟨e, he, heval⟩ := hf.akI hinj
  apply hs.bnm (image_mono hs.1) e.symm he.symm
  intro y
  have hy : f (e.symm y) = (y : Y) := by
    rw [← heval, e.apply_symm_apply]
  constructor
  · rintro ⟨x, hx, hxy⟩
    have hxe : x = (e.symm y : X) := hinj (hs.1 hx) (e.symm y).property (hxy.trans hy.symm)
    rwa [← hxe]
  · intro hx
    exact ⟨e.symm y, hx, hy⟩
theorem c8.aqT {s b t : Set X}
    (hs : c8 E s b) {f : X → Y}
    (hf : fF f t) (hst : s ⊆ t) (hinj : InjOn f t) :
    c8 E (f '' s) (f '' b) := by
  have hcopy := hs
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hcopy
  have hfs : fF f s := by
    rw [← hKs]
    exact hf.restrict K hK (hKs.subset.trans hst)
  exact hs.image hfs (hinj.mono hst)
theorem c8.affine_image {s b : Set X}
    (hs : c8 E s b) (a : X →ᴬ[ℝ] Y) (ha : InjOn a s) :
    c8 E (a '' s) (a '' b) := by
  have hcopy := hs
  obtain ⟨_, _, _, _, _, e, ⟨f, ⟨K, hK, oD, _⟩, _⟩, _⟩ := hcopy
  exact hs.image ⟨K, hK, oD, K.wY a⟩ ha
end Set
end
section
namespace Submodule
variable {E F : Type*} [Qb E] [Qu ℝ E]
  [FiniteDimensional ℝ E] [Qb F] [Qf ℝ F]
theorem m7t (L U : Submodule ℝ E) (J : F →L[ℝ] ↥(Lᗮ))
    (hL : L ≤ U) (hJ : ∀ z, (J z : E) ∈ U) : (L.cWO J).range ≤ U := by
  rintro x ⟨z, rfl⟩
  change (J z.1 : E) + (z.2 : E) ∈ U
  exact U.add_mem (hJ z.1) (hL z.2.property)
end Submodule
namespace AffineSubspace
variable {E : Type*} [Qb E] [Qu ℝ E]
  [FiniteDimensional ℝ E]
theorem rmZ (U V : AffineSubspace ℝ E)
    (hUV : U ≤ V) {p x : E} (hp : p ∈ U) (hx : x ∈ V) :
    (U.direction.cWN p x : E) ∈ V.direction := by
  change U.directionᗮ.starProjection (x - p) ∈ V.direction
  rw [U.direction.starProjection_orthogonal_val]
  exact V.direction.sub_mem (V.vsub_mem_direction hx (hUV hp))
    (direction_le hUV (U.direction.starProjection_apply_mem (x - p)))
theorem abTq (U V : AffineSubspace ℝ E)
    (hUV : U ≤ V) {p x : E} (hp : p ∈ U) (hx : x ∈ V) :
    (U.direction.cWO
      (ContinuousLinearMap.toSpanSingleton ℝ (U.direction.cWN p x))).range ≤
      V.direction := by
  apply U.direction.m7t V.direction _ (direction_le hUV)
  intro r
  exact V.direction.smul_mem r (U.rmZ V hUV hp hx)
end AffineSubspace
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M38
noncomputable def aadu
    (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
    [IsEmpty (F.slice T).carrier]
    (t : Set.Ico (F.aPe T hT).kQ T)
    (C : a8b (F.slice t.val) (F.slice T)) :
    iGG F T hT :=
  z8S (aadv C ((F.aPe T hT).abr t).symm)
end PoincareMT.M38
end
