/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Order.IntermediateValue
import PoincareCore.Part317
import PoincareCore.Part316
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Terminal
open ahp Poincare.Geometry.Manifold.ahV
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
private theorem qrr
    {h : S2 → Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    {a b : Real} (hab : a ≤ b)
    (l7 : ∀ q : S2, h q ∈ Icc a b → mfderiv (𝓡 2) 𝓘(Real, Real) h q ≠ 0)
    (htop : IsConnected (h ⁻¹' {b})) : IsConnected (h ⁻¹' {a}) := by
  obtain ⟨U, _, _, _, kL, hreg, V, δ, Φ, _, _, _, _, _, _, _, ao2⟩ :=
    f2X hh hab l7
  let := ahu hh U hreg 1 a
  let := ahu hh U hreg 1 b
  obtain ⟨e, _⟩ := ao2 b ⟨hab, le_rfl⟩
  let : ConnectedSpace ↥(h ⁻¹' {b}) := isConnected_iff_connectedSpace.mp htop
  let j : ↥(h ⁻¹' {b}) → akZ h U b :=
    fun q => ⟨⟨q, (inter_eq_right.mp (kL b ⟨hab, le_rfl⟩)) q.property⟩, q.property⟩
  have hj : Continuous j := (continuous_subtype_val.subtype_mk _).subtype_mk _
  let k : ↥(h ⁻¹' {b}) → S2 := aai h U a ∘ e.symm ∘ j
  have hk : Continuous k :=
    (bHy h U a).continuous.comp (e.symm.continuous.comp hj)
  have hrange : range k = h ⁻¹' {a} := by
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      exact (e.symm (j x)).property
    · intro hq
      let qa : akZ h U a :=
        ⟨⟨q, (inter_eq_right.mp (kL a ⟨le_rfl, hab⟩)) hq⟩, hq⟩
      let qb : ↥(h ⁻¹' {b}) := ⟨aai h U b (e qa), (e qa).property⟩
      refine ⟨qb, ?_⟩
      change aai h U a (e.symm (j qb)) = q
      have zCG : j qb = e qa := rfl
      rw [zCG, e.symm_apply_apply]
      rfl
  rw [← hrange]
  exact isConnected_range hk
private theorem zCH :
    IsConnected (Saddle.height ⁻¹' {(1 / 2 : Real)}) := by
  let r := Real.sqrt (3 / 4 : Real)
  have hr : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hs (q : sphere (0 : E2) r) : (q : E2) ∈ ball (0 : E2) 1 :=
    Saddle.iHN (sphere_subset_closedBall q.property)
  have hm (q : sphere (0 : E2) r) :
      Saddle.shear.symm (Saddle.bYk q) ∈ sphere (0 : E3) 1 := by
    have awY : Saddle.bYk q ∈ Saddle.shear '' sphere (0 : E3) 1 := by
      rw [Saddle.f27]
      exact Saddle.qrs (hs q)
    obtain ⟨y, hy, heq⟩ := awY
    rw [← heq, Saddle.shear.symm_apply_apply]
    exact hy
  let γ : sphere (0 : E2) r → S2 :=
    fun q => ⟨Saddle.shear.symm (Saddle.bYk q), hm q⟩
  have hγ : Continuous γ := by
    apply Continuous.subtype_mk
    apply Saddle.shear.symm.continuous.comp
    exact Saddle.zCI.continuousOn.comp_continuous
      continuous_subtype_val hs
  let : ConnectedSpace (sphere (0 : E2) r) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by simp [← Module.finrank_eq_rank, E2]) (0 : E2) hr.le)
  have ju (q : sphere (0 : E2) r) : Saddle.height (γ q) = 1 / 2 := by
    change Saddle.shear (Saddle.shear.symm (Saddle.bYk q)) 2 = _
    rw [Saddle.shear.apply_symm_apply]
    exact Saddle.zCJ q.property
  have hcover : range γ = Saddle.height ⁻¹' {(1 / 2 : Real)} := by
    ext q
    constructor
    · rintro ⟨z, rfl⟩
      exact ju z
    · intro hq
      have a9a : Saddle.height q = 1 / 2 := hq
      have awY : Saddle.polynomial (Saddle.shear q) = 1 := by
        change Saddle.shear q ∈ {y | Saddle.polynomial y = 1}
        rw [← Saddle.f27]
        exact mem_image_of_mem Saddle.shear q.property
      obtain ⟨u, hu, heq⟩ := Saddle.qrt.symm ▸
        (show Saddle.shear q ∈ {y | Saddle.polynomial y = 1 ∧ 1 / 2 ≤ y 2} from
          ⟨awY, a9a.ge⟩)
      have ebC : Saddle.bYk u 2 = 1 / 2 := by rw [heq]; exact a9a
      have g63 := (Saddle.zCK
        (Saddle.iHN hu)).mp ebC
      have hur : u ∈ sphere (0 : E2) r := by
        rw [mem_sphere_zero_iff_norm]
        have bOk : r ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
        nlinarith [norm_nonneg u]
      refine ⟨⟨u, hur⟩, ?_⟩
      apply Subtype.ext
      change Saddle.shear.symm (Saddle.bYk u) = q
      rw [heq, Saddle.shear.symm_apply_apply]
  rw [← hcover]
  exact isConnected_range hγ
theorem zCL
    {a : Real} (ha : -1 < a) (hau : a ≤ 1 / 2) :
    ∃ C : S1 → S2,
      ContMDiff (𝓡 1) (𝓡 2) ∞ C ∧ Injective C ∧
      (∀ q, Injective (mfderiv (𝓡 1) (𝓡 2) C q)) ∧
      range C = Saddle.height ⁻¹' {a} := by
  have l7 (q : S2) (hq : Saddle.height q ∈ Icc a (1 / 2 : Real)) :
      mfderiv (𝓡 2) 𝓘(Real, Real) Saddle.height q ≠ 0 := by
    intro hc
    rcases Saddle.mqR hc with hh | hh | hh <;> linarith [hq.1, hq.2]
  have hconn := qrr Saddle.bYb hau
    l7 zCH
  obtain ⟨q, hq⟩ := hconn.nonempty
  obtain ⟨C, hC, hi, hd, hrange⟩ := f3c
    Saddle.bYb a (fun q hq => l7 q ⟨hq.ge, hq.trans_le hau⟩) q hq
  refine ⟨C, hC, hi, hd, ?_⟩
  rw [hrange, hconn.isPreconnected.connectedComponentIn hq]
theorem zCM
    {p : S2} (hp : mfderiv (𝓡 2) 𝓘(Real, Real) Saddle.Nested.height p = 0)
    (hpz : (p : E3) 2 ∈ Ioo (3 / 5 : Real) (5 / 8))
    {a : Real} (hpa : Saddle.Nested.height p < a) (ha : a ≤ (13 / 10 : Real)) :
    ∃ C : S1 → S2,
      ContMDiff (𝓡 1) (𝓡 2) ∞ C ∧ Injective C ∧
      (∀ q, Injective (mfderiv (𝓡 1) (𝓡 2) C q)) ∧
      range C = Saddle.Nested.height ⁻¹' {a} := by
  obtain ⟨p₀, mp0, mp1, hp₀, _⟩ := Saddle.Nested.f2Y
  have mp2 : p₀ = p := Saddle.Nested.gNP hp₀ hp
    (Ioo_subset_Icc_self mp0) (Ioo_subset_Icc_self hpz)
  have hph : (1 : Real) < Saddle.Nested.height p := mp2 ▸ mp1.1
  have l7 (q : S2) (hq : Saddle.Nested.height q ∈ Icc a (13 / 10 : Real)) :
      mfderiv (𝓡 2) 𝓘(Real, Real) Saddle.Nested.height q ≠ 0 := by
    intro hc
    have hqp := (Saddle.Nested.gNO hp hpz q
      ⟨hph.le.trans (hpa.le.trans hq.1), hq.2⟩).mp hc
    subst q
    exact hpa.not_ge hq.1
  have hconn := qrr Saddle.Nested.bYb ha l7
    Saddle.Nested.mrw
  obtain ⟨q, hq⟩ := hconn.nonempty
  obtain ⟨C, hC, hi, hd, hrange⟩ := f3c
    Saddle.Nested.bYb a (fun q hq => l7 q ⟨hq.ge, hq.trans_le ha⟩) q hq
  refine ⟨C, hC, hi, hd, ?_⟩
  rw [hrange, hconn.isPreconnected.connectedComponentIn hq]
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
theorem zCj
    (d : alJ M P p e)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2) :
    ∃ ε : Real, 0 < ε ∧ ∀ t ∈ Ioc (0 : Real) ε,
      ∃ C : S1 → S2,
        ContMDiff (𝓡 1) (𝓡 2) ∞ C ∧ Injective C ∧
        (∀ q, Injective (mfderiv (𝓡 1) (𝓡 2) C q)) ∧
        range C = {q : S2 | inner Real (M.v : E3) (d.aa7 q) =
          inner Real (M.v : E3) (g p) + t} := by
  let c := inner Real (M.v : E3) (g p)
  rcases d.aqJ with oq | oq
  · have hcenter := fq0 d oq zF
    have ju : d.model (d.ap8 0) 2 = -1 := by
      rw [oq, hcenter]
      exact Saddle.dWh
    have aar (q : S2) : inner Real (M.v : E3) (d.aa7 q) =
        c + d.scale * (Saddle.height q + 1) := by
      change inner Real (M.v : E3) (d.transport (d.model q)) = _
      rw [d.bUz, ju, oq]
      change c + d.scale * (Saddle.height q - -1) = _
      ring
    refine ⟨d.scale / 2, div_pos d.iO (by norm_num), ?_⟩
    intro t ht
    have hs : 0 < t / d.scale := div_pos ht.1 d.iO
    have hsu : t / d.scale ≤ 1 / 2 := (div_le_iff₀ d.iO).mpr (by
      nlinarith [ht.2])
    obtain ⟨C, hC, hi, hd, hcover⟩ := zCL
      (a := -1 + t / d.scale) (by linarith) (by linarith)
    refine ⟨C, hC, hi, hd, hcover.trans ?_⟩
    ext q
    change Saddle.height q = -1 + t / d.scale ↔
      inner Real (M.v : E3) (d.aa7 q) = c + t
    rw [aar]
    have hmul : t / d.scale * d.scale = t := div_mul_cancel₀ t d.iO.ne'
    constructor <;> intro h <;> nlinarith [d.iO]
  · have hp := eeP d zF
    rw [oq] at hp
    have hpz := f3b d oq zF
    have j4 : Saddle.Nested.height (d.ap8 0) < (13 / 10 : Real) :=
      (Saddle.Nested.mpZ hp hpz).trans (by norm_num)
    have aar (q : S2) : inner Real (M.v : E3) (d.aa7 q) =
        c + d.scale * (Saddle.Nested.height q - Saddle.Nested.height (d.ap8 0)) := by
      change inner Real (M.v : E3) (d.transport (d.model q)) = _
      rw [d.bUz, oq]
      rfl
    refine ⟨d.scale * (13 / 10 - Saddle.Nested.height (d.ap8 0)),
      mul_pos d.iO (sub_pos.mpr j4), ?_⟩
    intro t ht
    have hs : 0 < t / d.scale := div_pos ht.1 d.iO
    have hsu : t / d.scale ≤ 13 / 10 - Saddle.Nested.height (d.ap8 0) :=
      (div_le_iff₀ d.iO).mpr (by simpa only [mul_comm] using ht.2)
    obtain ⟨C, hC, hi, hd, hcover⟩ := zCM hp hpz
      (a := Saddle.Nested.height (d.ap8 0) + t / d.scale)
      (by linarith) (by linarith)
    refine ⟨C, hC, hi, hd, hcover.trans ?_⟩
    ext q
    change Saddle.Nested.height q = Saddle.Nested.height (d.ap8 0) + t / d.scale ↔
      inner Real (M.v : E3) (d.aa7 q) = c + t
    rw [aar]
    have hmul : t / d.scale * d.scale = t := div_mul_cancel₀ t d.iO.ne'
    constructor <;> intro h <;> nlinarith [d.iO]
end Poincare.Manifold.kG.akl.Terminal
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Terminal.Reflection
open Poincare.Geometry.Euclidean
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
structure cvT (f : S2 → E3) (p : S2) where
  reduction : ama f
  leaf : S2 → E3
  iH7 : leaf ∈ reduction.tree.leaves
  path : amr (reduction.v : E3) (fun q => reduction.D (f q)) leaf
  protects : path.aIS
    ((fun q => inner Real (reduction.v : E3) (reduction.D (f q))) ''
      {q | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun y => inner Real (reduction.v : E3) (reduction.D (f y))) q = 0})
  eYG : path.a4M
  j6G : p ∈ interior path.core
  critical : mfderiv (𝓡 2) 𝓘(Real, Real)
    (fun q => inner Real (reduction.v : E3) (leaf q)) p = 0
  unique : ∀ q ∈ path.core, mfderiv (𝓡 2) 𝓘(Real, Real)
    (fun y => inner Real (reduction.v : E3) (leaf y)) q = 0 → q = p
  chart : OpenPartialHomeomorph E2 S2
  cvM : 0 ∈ chart.source
  gOg : chart 0 = p
  a4n : ContMDiffOn (𝓡 2) (𝓡 2) ∞ chart chart.source
  j6H : ContMDiffOn (𝓡 2) (𝓡 2) ∞ chart.symm chart.target
  cC9 : chart.target ⊆ interior path.core
  form : ∀ x ∈ chart.source, inner Real (reduction.v : E3) (leaf (chart x)) =
    inner Real (reduction.v : E3) (leaf p) - x 0 ^ 2 + x 1 ^ 2
namespace cvT
theorem j6I {f : S2 → E3} {p : S2} (s : cvT f p) :
    ∃ s' : cvT s.reduction.bjG p,
      s'.reduction.v = s.reduction.v ∧ s'.reduction.D = s.reduction.D ∧
      s'.leaf = arS (mem_sphere_zero_iff_norm.mp s.reduction.v.property) ∘ s.leaf ∧
      s'.path.core = s.path.core ∧ s'.chart = bGL s.chart ∧
      ∀ q, s'.reduction.D (s.reduction.bjG q) =
        arS (mem_sphere_zero_iff_norm.mp s.reduction.v.property)
          (s.reduction.D (f q)) := by
  let hv : ‖(s.reduction.v : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp s.reduction.v.property
  let J := arS hv
  obtain ⟨R, hvR, hDR, _, oC, dWn⟩ := s.reduction.j6I
  have abf : ∃ P : amr (R.v : E3)
      (fun q => R.D (s.reduction.bjG q)) (J ∘ s.leaf),
      P.core = s.path.core ∧
      P.aIS ((fun q => inner Real (R.v : E3) (R.D (s.reduction.bjG q))) ''
        {q | mfderiv (𝓡 2) 𝓘(Real, Real)
          (fun y => inner Real (R.v : E3) (R.D (s.reduction.bjG y))) q = 0}) ∧
      P.a4M := by
    rw [hvR]
    rw [funext oC]
    refine ⟨s.path.reflected hv, s.path.qrM hv, ?_, s.eYG.reflected hv⟩
    have ju : (fun q => inner Real (s.reduction.v : E3)
        (R.D (s.reduction.bjG q))) =
        (fun q => inner Real (s.reduction.v : E3) (J (s.reduction.D (f q)))) := by
      funext q
      rw [oC]
    rw [ju]
    have aFj :
        {q : S2 | mfderiv (𝓡 2) 𝓘(Real, Real)
          (fun y => inner Real (s.reduction.v : E3) (J (s.reduction.D (f y)))) q = 0} =
        {q : S2 | mfderiv (𝓡 2) 𝓘(Real, Real)
          (fun y => inner Real (s.reduction.v : E3) (s.reduction.D (f y))) q = 0} :=
      Set.ext (fun q => mrN hv (fun y => s.reduction.D (f y)) q)
    rw [aFj]
    have ae5 :
        (fun q => inner Real (s.reduction.v : E3) (J (s.reduction.D (f q)))) ''
          {q | mfderiv (𝓡 2) 𝓘(Real, Real)
            (fun y => inner Real (s.reduction.v : E3) (s.reduction.D (f y))) q = 0} =
        Neg.neg '' ((fun q => inner Real (s.reduction.v : E3) (s.reduction.D (f q))) ''
          {q | mfderiv (𝓡 2) 𝓘(Real, Real)
            (fun y => inner Real (s.reduction.v : E3) (s.reduction.D (f y))) q = 0}) := by
      rw [image_image]
      exact image_congr (fun q _ => aWU hv _)
    rw [ae5]
    exact s.protects.reflected hv
  obtain ⟨P, lP, aHb, adJ⟩ := abf
  have aFj (q : S2) :
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun y => inner Real (R.v : E3) ((J ∘ s.leaf) y)) q = 0 ↔
      mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun y => inner Real (s.reduction.v : E3) (s.leaf y)) q = 0 := by
    rw [hvR]
    exact mrN hv s.leaf q
  obtain ⟨hzero, hcenter⟩ := iHR s.chart s.cvM
  obtain ⟨hsmooth, yQ⟩ := iHQ s.chart
    s.a4n s.j6H
  let s' : cvT s.reduction.bjG p := {
    reduction := R
    leaf := J ∘ s.leaf
    iH7 := dWn _ s.iH7
    path := P
    protects := aHb
    eYG := adJ
    j6G := lP.symm ▸ s.j6G
    critical := (aFj p).mpr s.critical
    unique := fun q hq hc => s.unique q (lP ▸ hq) ((aFj q).mp hc)
    chart := bGL s.chart
    cvM := hzero
    gOg := hcenter.trans s.gOg
    a4n := hsmooth
    j6H := yQ
    cC9 := by
      rw [zDM, lP]
      exact s.cC9
    form := by
      rw [hvR]
      exact zDN hv s.chart s.form }
  exact ⟨s', hvR, hDR, rfl, lP, rfl, oC⟩
end cvT
end Poincare.Manifold.kG.akl.Terminal.Reflection
end
end
