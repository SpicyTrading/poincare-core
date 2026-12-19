/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Multilinear.Basis
import PoincareCore.Part349
import PoincareCore.Part350
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => NormedAddCommGroup
local notation:max "Qg" => ContMDiffOn
local notation:max "Qh" => NormedSpace
local notation:max "Qi" => PartialDiffeomorph
local notation:max "Qj" => MeasurableSpace
local notation:max "Qk" => ContinuousOn
local notation:max "Ql" => IsCompact
local notation:max "Qm" => IntervalIntegrable
local notation:max "Qn" => ConnectedSpace
local notation:max "Qo" => BorelSpace
local notation:max "Qp" => ContMDiffAt
local notation:max "Qq" => ContinuousMultilinearMap
local notation:max "Qr" => OpenPartialHomeomorph
local notation:max "Qs" => LipschitzOnWith
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle BigOperators intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
  (R : agU G p)
theorem jEL (jo : kD.{0})
    (j5 : aaM.{u} n)
    (P : Fin n → ∀ s, G.Horizontal (R.curve s))
    (hP : ∀ i, bFV R (Real.sqrt a) (Real.sqrt b) (P i))
    (EP : ∀ i, ahK G R.curve (nU a b) (P i))
    (horth : ∀ s ∈ nU a b, ∀ i j,
      G.e9.q8.inner (R.curve s) (P i s) (P j s) =
        if i = j then 1 else 0)
    (hK : Qm (fun t => t * Real.sqrt t * ct5 G p
      (fun r => aQB G (afA G.wC)
        (p.curve r)) t) MeasureTheory.volume a b) :
    (∑ i, ∫ s in Real.sqrt a..Real.sqrt b,
      aIn R (bmN (EP i))
        (bmN (EP i)) s) =
      (n : ℝ) / (Real.sqrt b - Real.sqrt a) -
        2 * Real.sqrt b * afA G.wC (R.curve (Real.sqrt b)) -
        (∫ t in a..b, Real.sqrt t * (Real.sqrt t - Real.sqrt a) ^ 2 *
          ct5 G p
            (fun r => aQB G (afA G.wC)
              (p.curve r)) t) / (Real.sqrt b - Real.sqrt a) ^ 2 := by
  let H := ct5 G p
    (fun r => aQB G (afA G.wC) (p.curve r))
  let J : Fin n → ℝ → ℝ := fun i => aIn R
    (bmN (EP i)) (bmN (EP i))
  let B := derivWithin (d87 R) (nU a b)
  let Q : ℝ → ℝ := fun s => 2 * s ^ 2 * (s - Real.sqrt a) ^ 2 * H (s ^ 2)
  have hab := Real.sqrt_lt_sqrt p.akW p.ad4
  have hd : Real.sqrt b - Real.sqrt a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have v8 := j5.bjb X time I G.e9 G.slices
    G.oZ G.jN G.wC
  have hJ (i : Fin n) : Qm (J i) MeasureTheory.volume
      (Real.sqrt a) (Real.sqrt b) :=
    (fPQ R
      (dbH v8 (bmN (EP i)))
      (bmN (EP i)) jo j5).continuousOn.intervalIntegrable_of_Icc hab.le
  have hC := uniqueDiffOn_Icc hab
  have hB : Qm B MeasureTheory.volume (Real.sqrt a) (Real.sqrt b) :=
    (((oYK j5 R).derivWithin hC (m := ∞)
      (by simp)).continuousOn).intervalIntegrable_of_Icc hab.le
  have hQ : Qm Q MeasureTheory.volume (Real.sqrt a) (Real.sqrt b) :=
    vyN p.akW p.ad4 H hK
  have hpoint (s : ℝ) (hs : s ∈ Ioo (Real.sqrt a) (Real.sqrt b)) :
      (∑ i, J i s) = ((n : ℝ) - B s - Q s) / (Real.sqrt b - Real.sqrt a) ^ 2 :=
    vAq R aXQ j5 P hP EP hs
      (horth s (Ioo_subset_Icc_self hs)) (vyK jo j5 (R.curve s))
  have hBi : (∫ s in Real.sqrt a..Real.sqrt b, B s) =
      2 * Real.sqrt b * (Real.sqrt b - Real.sqrt a) ^ 2 *
        afA G.wC (R.curve (Real.sqrt b)) :=
    vAC j5 R
  have hQi : (∫ s in Real.sqrt a..Real.sqrt b, Q s) =
      ∫ t in a..b, Real.sqrt t * (Real.sqrt t - Real.sqrt a) ^ 2 * H t :=
    (vyM p.akW p.ad4 H).symm
  calc
    _ = ∫ s in Real.sqrt a..Real.sqrt b, ∑ i, J i s :=
      (intervalIntegral.integral_finsetSum (fun i _ => hJ i)).symm
    _ = ∫ s in Real.sqrt a..Real.sqrt b,
        ((n : ℝ) - B s - Q s) / (Real.sqrt b - Real.sqrt a) ^ 2 :=
      intervalIntegral.integral_congr_Ioo_of_le hab.le hpoint
    _ = _ := by
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_sub (intervalIntegrable_const.sub hB) hQ,
        intervalIntegral.integral_sub intervalIntegrable_const hB,
        intervalIntegral.integral_const, hBi, hQi]
      simp only [smul_eq_mul]
      field_simp [hd]
      rfl
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
theorem vBf
    (v8 : ao8.{0} n) (j5 : aaM.{u} n)
    (E₀ : ahK G p.curve (Ioo τ₁ τ₂) p.zP)
    (atM : b6c G p E₀)
    (E : ahK G (d81 p v8 j5 E₀ atM).curve
      (nU τ₁ τ₂)
      (d81 p v8 j5 E₀ atM).zP)
    {s : ℝ} (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
    (W : G.Horizontal (p.curve (s ^ 2))) :
    aCy G (d81 p v8 j5 E₀ atM)
      E s W = 0 := by
  let R := d81 p v8 j5 E₀ atM
  let J := Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)
  have hsub : J ⊆ nU τ₁ τ₂ := Ioo_subset_Icc_self
  have hY : ∀ r ∈ J, R.zP r = (2 * r) • p.zP (r ^ 2) := by
    intro r hr
    exact R.doh r hr
  let F := bXg E hsub
  let ER : ahK G (fun r => p.curve (r ^ 2)) J
      (fun r => (2 * r) • p.zP (r ^ 2)) :=
    eQN F rfl (fun r hr => heq_of_eq (hY r hr))
  have arT := lu9 E hsub (isOpen_Ioo.mem_nhds hs)
  have hcongr := iiL F rfl
    (fun r hr => heq_of_eq (hY r hr)) s
  have l7 : MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (gI n)
      (fun r => p.curve (r ^ 2)) J s :=
    ((R.smooth.mono hsub) s hs).mdifferentiableWithinAt (by simp)
  have hind := eub ER (fQj p E₀)
    hs (isOpen_Ioo.uniqueDiffOn s hs) l7
  have hDX : as7 G R.curve
      (nU τ₁ τ₂) R.zP E s =
      as7 G (fun r => p.curve (r ^ 2)) J
        (fun r => (2 * r) • p.zP (r ^ 2)) (fQj p E₀) s :=
    arT.trans ((eq_of_heq hcongr).trans hind)
  change G.e9.q8.inner (p.curve (s ^ 2))
      (as7 G R.curve (nU τ₁ τ₂)
        R.zP E s) W -
    2 * s ^ 2 * aKR G (p.curve (s ^ 2)) W.val +
    4 * s * arB G.wC (p.curve (s ^ 2)) (R.zP s) W = 0
  rw [hDX, hY s hs, oY7 p j5 E₀ hs W]
  have hτ : s ^ 2 ∈ Ioo τ₁ τ₂ := ⟨Real.lt_sq_of_sqrt_lt hs.1,
    (Real.lt_sqrt ((Real.sqrt_nonneg τ₁).trans_lt hs.1).le).mp hs.2⟩
  rw [atM _ hτ W, mul_zero]
theorem oY8
    (v8 : ao8.{0} n) (j5 : aaM.{u} n)
    (E₀ : ahK G p.curve (Ioo τ₁ τ₂) p.zP)
    (atM : b6c G p E₀)
    (E : ahK G (d81 p v8 j5 E₀ atM).curve
      (nU τ₁ τ₂)
      (d81 p v8 j5 E₀ atM).zP)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂)
    (W : G.Horizontal (p.curve (s ^ 2))) :
    aCy G (d81 p v8 j5 E₀ atM)
      E s W = 0 := by
  let R := d81 p v8 j5 E₀ atM
  obtain ⟨Z, hZ, hZs⟩ := FiberBundle.gzI
    (I := gI n) (F := Qa ℝ (Fin n)) W
  have hcont := oYU (R := R) j5 E Z hZ
  have hzero : EqOn (fun r => aCy G R E r (Z (R.curve r)))
      (fun _ => 0) (Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) := by
    intro r hr
    exact vBf p v8 j5 E₀ atM E hr _
  have hclosed := hzero.of_subset_closure hcont continuousOn_const Ioo_subset_Icc_self
    (show nU τ₁ τ₂ ⊆ closure (Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) by
      rw [closure_Ioo (Real.sqrt_lt_sqrt p.akW p.ad4).ne]
      exact Subset.rfl)
  have vBg : Z (R.curve s) = W := hZs
  simpa only [vBg] using hclosed hs
theorem jES (v8 : ao8.{0} n)
    (j5 : aaM.{u} n) : oYg G := by
  intro T τ₁ τ₂ x y p E₀ atM
  let R := d81 p v8 j5 E₀ atM
  obtain ⟨E⟩ := dCl R
  exact ⟨R, E, fun _ hs W => oY8 p v8 j5 E₀ atM E hs W⟩
theorem lva
    (v8 : ao8.{0} n) (j5 : aaM.{u} n)
    (E₀ : ahK G p.curve (Ioo τ₁ τ₂) p.zP)
    (atM : b6c G p E₀) (R : agU G p)
    (E : ahK G R.curve (nU τ₁ τ₂)
      R.zP) {s : ℝ} (hs : s ∈ nU τ₁ τ₂)
    (W : G.Horizontal (R.curve s)) : aCy G R E s W = 0 := by
  let S := d81 p v8 j5 E₀ atM
  obtain ⟨F⟩ := dCl S
  obtain ⟨W', hW⟩ : ∃ W' : G.Horizontal (S.curve s), HEq W W' := by
    rw [← gz2 R S hs]
    exact ⟨W, HEq.rfl⟩
  exact (vBh R S E F hs hW).trans
    (oY8 p v8 j5 E₀ atM F hs W')
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M] [T3Space M]
  [SecondCountableTopology M] [Qn M] [NoncompactSpace M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem jL4
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {t : ℝ} (ht : t ≤ 0) {S : Set M} {A : ℝ}
    (hscalar : ∀ x ∈ S, (F.connection t).aF x ≤ A) :
    ∀ s ≤ t, ∀ x ∈ S, (F.connection s).iQ x ≤ (n : ℝ) ^ 2 * A := by
  intro s hs x hx
  have hs0 := hs.trans ht
  apply ((F.connection s).b1X
    (hC.acO n M (F.metric s) (F.connection s)) x (yZ s hs0 x)).trans
  exact mul_le_mul_of_nonneg_left
    (((F.ioP hC hcomplete yZ hK hbound x)
      hs0 ht hs).trans (hscalar x hx)) (sq_nonneg _)
theorem wpC
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {t : ℝ} (ht : t ≤ 0) (p : M)
    (aFo : ¬ BddAbove (range (fun x =>
      ((F.metric t).edist p x).toReal ^ 2 * (F.connection t).aF x))) :
    ∃ q : ℕ → M, ∃ r : ℕ → ℝ,
      (∀ i, 0 < (F.connection t).aF (q i) ∧ 0 < r i ∧
        (∀ y ∈ (F.metric t).ball (q i) (r i),
          (F.connection t).aF y ≤ 4 * (F.connection t).aF (q i)) ∧
        ∀ s ≤ t, ∀ y ∈ (F.metric t).ball (q i) (r i),
          (F.connection s).iQ y ≤
            4 * (n : ℝ) ^ 2 * (F.connection t).aF (q i)) ∧
      Tendsto (fun i => ((F.metric t).edist p (q i)).toReal) atTop atTop ∧
      Tendsto r atTop atTop ∧
      Tendsto (fun i => r i * Real.sqrt ((F.connection t).aF (q i))) atTop atTop ∧
      Tendsto (fun i => ((F.metric t).edist p (q i)).toReal *
        Real.sqrt ((F.connection t).aF (q i))) atTop atTop ∧
      Tendsto (fun i => r i / ((F.metric t).edist p (q i)).toReal) atTop (𝓝 0) ∧
      BddAbove (range (fun i => (F.connection t).aF (q i))) := by
  have hscalar (x : M) : 0 ≤ (F.connection t).aF x :=
    ((F.connection t).eay
      (hC.acO n M (F.metric t) (F.connection t)) x (yZ t ht x)).1
  have hbounded : BddAbove (range (F.connection t).aF) := by
    refine ⟨(n : ℝ) ^ 2 * K, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (le_abs_self _).trans (((F.connection t).bkD x).trans
      (mul_le_mul_of_nonneg_left (hbound t ht x) (sq_nonneg _)))
  obtain ⟨q, r, adh, eaA⟩ :=
    (F.metric t).lHx
      (F.connection t).aF hscalar hbounded p aFo
  refine ⟨q, r, ?_, eaA⟩
  intro i
  refine ⟨(adh i).1, (adh i).2.1, (adh i).2.2, ?_⟩
  simpa only [mul_left_comm, mul_assoc] using
    F.jL4 hC hcomplete yZ hK hbound
      ht (adh i).2.2
theorem piJ
    [Qj M] [Qo M]
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {κ : ℝ}
    (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤ (F.metric t).e6 ((F.metric t).ball x r))
    {t : ℝ} (ht : t ≤ 0) (x : M) {r A : ℝ} (hr : 0 < r)
    (hscalar : ∀ y ∈ (F.metric t).ball x r, (F.connection t).aF y ≤ A)
    (jg : (n : ℝ) ^ 2 * A ≤ r⁻¹ ^ 2) :
    ENNReal.ofReal (κ * r ^ n) ≤ (F.metric t).e6 ((F.metric t).ball x r) := by
  apply ark t ht x r hr
  intro s hs y hy
  exact (F.jL4
    hC hcomplete yZ hK hbound ht hscalar s hs.2 y hy).trans jg
end PoincareMT.bY
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral ENNReal
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
private theorem wpq
    (F : bY n M (Iic 0))
    (m5 : ∀ t ≤ 0, ∀ x : M, ∀ v : Qb (𝓡 n) x,
      0 ≤ (F.connection t).e4 x v v)
    {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) (x : M) (v : Qb (𝓡 n) x) :
    (F.metric b).inner x v v ≤ (F.metric a).inner x v v := by
  have hsub : Icc a b ⊆ Iic (0 : ℝ) := fun _ ht => ht.2.trans hb
  have hcont : Qk (fun t => (F.metric t).inner x v v) (Icc a b) := by
    intro t ht
    exact (F.equation t (hsub ht) x v v).continuousWithinAt.mono hsub
  have hderiv (t : ℝ) (ht : t ∈ interior (Icc a b)) :
      HasDerivAt (fun s => (F.metric s).inner x v v)
        (-2 * (F.connection t).e4 x v v) t := by
    have ht' : t ∈ Ioo a b := by simpa only [interior_Icc] using ht
    exact (F.equation t (ht'.2.le.trans hb) x v v).hasDerivAt
      (Iic_mem_nhds (ht'.2.trans_le hb))
  have hmono : AntitoneOn (fun t => (F.metric t).inner x v v) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont
      (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hderiv t ht).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (m5 t (hsub (interior_subset ht)) x v)
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
private theorem wpr
    [T3Space M] [PreconnectedSpace M]
    (F : bY n M (Iic 0))
    (m5 : ∀ t ≤ 0, ∀ x : M, ∀ v : Qb (𝓡 n) x,
      0 ≤ (F.connection t).e4 x v v)
    {a b : ℝ} (hab : a < b) (hb : b ≤ 0)
    (hcomplete : mC (F.metric a)) (x y : M) :
    ∃ η : ℝ → M, Qg 𝓘(ℝ, ℝ) (𝓡 n) 1 η (Icc a b) ∧
      η a = x ∧ η b = y ∧
      b1W F η a b ≤ ((F.metric a).edist x y).toReal ^ 2 / (b - a) := by
  let g := F.metric a
  let R := (g.edist x x).toReal + (g.edist x y).toReal + 1
  obtain ⟨γ, hγ, hγ0, hγ1, _, oM⟩ :=
    g.jmT hcomplete x x y
      (show (g.edist x x).toReal ≤ R by
        dsimp [R]; linarith [ENNReal.toReal_nonneg (a := g.edist x y)])
      (show (g.edist x y).toReal ≤ R by
        dsimp [R]; linarith [ENNReal.toReal_nonneg (a := g.edist x x)])
  let δ := b - a
  have hδ : 0 < δ := sub_pos.mpr hab
  let z : ℝ → ℝ := fun t => (t - a) / δ
  let η : ℝ → M := γ ∘ z
  have hz : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 z := by
    apply contMDiff_iff_contDiff.mpr
    dsimp only [z]
    fun_prop
  have hmap : MapsTo z (Icc a b) (Icc (0 : ℝ) 1) := by
    intro t ht
    exact ⟨div_nonneg (sub_nonneg.mpr ht.1) hδ.le,
      (div_le_one hδ).mpr (sub_le_sub_right ht.2 a)⟩
  have hη : Qg 𝓘(ℝ, ℝ) (𝓡 n) 1 η (Icc a b) :=
    hγ.comp hz.contMDiffOn hmap
  have hηa : η a = x := by simp only [η, Function.comp_apply, z, sub_self, zero_div, hγ0]
  have hηb : η b = y := by
    simp only [η, Function.comp_apply, z, ← show δ = b - a from rfl, div_self hδ.ne', hγ1]
  refine ⟨η, hη, hηa, hηb, ?_⟩
  have lHv (t : ℝ) (ht : t ∈ Ioo a b) :
      g.inner (η t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η t 1) = (g.edist x y).toReal ^ 2 / δ ^ 2 := by
    have hzt : z t ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (sub_pos.mpr ht.1) hδ,
        (div_lt_one hδ).mpr (sub_lt_sub_right ht.2 a)⟩
    have hγt := (hγ (z t) (Ioo_subset_Icc_self hzt)).contMDiffAt (Icc_mem_nhds hzt.1 hzt.2)
    have hzd : HasDerivAt z δ⁻¹ t := by
      simpa only [z, id_eq, one_div] using ((hasDerivAt_id t).sub_const a).div_const δ
    have aev : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η t 1 =
        δ⁻¹ • mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (z t) 1 := by
      rw [show η = γ ∘ z from rfl, mfderiv_comp_apply t
        (hγt.mdifferentiableAt one_ne_zero) (hz.mdifferentiable one_ne_zero t),
        mfderiv_eq_fderiv, hzd.hasFDerivAt.fderiv]
      change (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (z t)) ((1 : ℝ) • δ⁻¹) =
        δ⁻¹ • (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (z t)) 1
      rw [one_smul, ← map_smul, smul_eq_mul, mul_one]
    rw [aev]
    simp only [map_smul, smul_apply, smul_eq_mul]
    change δ⁻¹ * (δ⁻¹ * g.inner (γ (z t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (z t) 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (z t) 1)) = _
    rw [oM (z t) (Ioo_subset_Icc_self hzt)]
    field_simp
  have hint := Poincare.Geometry.bY.ad8.jLL
    F hab (fun t ht => ht.2.trans hb) η hη
  calc
    b1W F η a b ≤ ∫ _t in a..b, (g.edist x y).toReal ^ 2 / δ ^ 2 := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hab.le hint intervalIntegrable_const
      intro t ht
      exact (F.wpq m5 ht.1.le
        (ht.2.le.trans hb) (η t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η t 1)).trans_eq (lHv t ht)
    _ = ((F.metric a).edist x y).toReal ^ 2 / (b - a) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      change δ * ((g.edist x y).toReal ^ 2 / δ ^ 2) = (g.edist x y).toReal ^ 2 / δ
      field_simp
variable [T3Space M] [SecondCountableTopology M] [Qn M] [NoncompactSpace M]
theorem wps
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    (aBm : ∃ p : M, 0 < (F.connection 0).aF p)
    {a b : ℝ} (hab : a < b) (hb : b ≤ 0) (x y : M) :
    (F.connection a).aF x ≤ (F.connection b).aF y *
      Real.exp (((F.metric a).edist x y).toReal ^ 2 / (2 * (b - a))) := by
  have m5 : ∀ t ≤ 0, ∀ z : M, ∀ v : Qb (𝓡 n) z,
      0 ≤ (F.connection t).e4 z v v := by
    intro t ht z v
    exact ((F.connection t).aH9
      (hC.acO n M (F.metric t) (F.connection t)) z (yZ t ht z) v).1
  obtain ⟨η, hη, hηa, hηb, zQ⟩ :=
    F.wpr m5 hab hb (hcomplete a (hab.le.trans hb)) x y
  have hi := Poincare.Geometry.bY.ad8.lGT
    hC F yZ (F.lHw hC hcomplete yZ hK hbound)
    hab hb η hη hηa hηb
  have fO : (F.connection a).aF x ≤ (F.connection b).aF y *
      Real.exp (b1W F η a b / 2) := by
    have hh := mul_le_mul_of_nonneg_right hi (Real.exp_pos (b1W F η a b / 2)).le
    have he : Real.exp (-b1W F η a b / 2) *
        Real.exp (b1W F η a b / 2) = 1 := by
      rw [← Real.exp_add,
        show -b1W F η a b / 2 + b1W F η a b / 2 = 0 by ring,
        Real.exp_zero]
    simpa only [mul_assoc, he, mul_one] using hh
  apply fO.trans
  apply mul_le_mul_of_nonneg_left _
    (F.jL2 hC hcomplete yZ hK hbound aBm b hb y).le
  apply Real.exp_le_exp.mpr
  have h := div_le_div_of_nonneg_right zQ (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [div_div, mul_comm (b - a) 2] using h
theorem wpt
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    (aBm : ∃ p : M, 0 < (F.connection 0).aF p)
    {a b D : ℝ} (hab : a < b) (hb : b ≤ 0) (x y : M)
    (hD : ((F.metric a).edist x y).toReal ≤ D) :
    (F.connection a).aF x ≤ (F.connection b).aF y *
      Real.exp (D ^ 2 / (2 * (b - a))) := by
  apply (F.wps
    hC hcomplete yZ hK hbound aBm hab hb x y).trans
  apply mul_le_mul_of_nonneg_left _
    (F.jL2 hC hcomplete yZ hK hbound aBm b hb y).le
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ ENNReal.toReal_nonneg hD 2) (by positivity)
theorem wpu
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    (aBm : ∃ p : M, 0 < (F.connection 0).aF p)
    {a b D : ℝ} (hab : a < b) (hb : b ≤ 0) (x y : M)
    (hD : ((F.metric a).edist x y).toReal ≤ D) :
    (F.connection a).iQ x ≤ (n : ℝ) ^ 2 *
      ((F.connection b).aF y * Real.exp (D ^ 2 / (2 * (b - a)))) := by
  apply ((F.connection a).b1X
    (hC.acO n M (F.metric a) (F.connection a)) x
    (yZ a (hab.le.trans hb) x)).trans
  exact mul_le_mul_of_nonneg_left
    (F.wpt
      hC hcomplete yZ hK hbound aBm hab hb x y hD) (sq_nonneg _)
end PoincareMT.bY
end
section
noncomputable section
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology NNReal ENNReal Bundle
universe u
namespace PoincareMT.RiemannianMetric
variable {n : ℕ}
private theorem wqH
    (U : Opens (Qa ℝ (Fin n)))
    (g : RiemannianMetric n U) (h : RiemannianMetric n (Qa ℝ (Fin n)))
    (d7 : ∀ (x : U) (v w : Qa ℝ (Fin n)),
      g.inner x v w = h.inner (x : Qa ℝ (Fin n)) v w)
    (p : U) {y : Qa ℝ (Fin n)}
    (hy : y ∈ (extChartAt (𝓡 n) p).target) :
    g.c7 (extChartAt (𝓡 n) p).symm y = h.jd y := by
  let c := extChartAt (𝓡 n) p
  have hinv : mfderiv (𝓡 n) (𝓡 n) c.symm y =
      ContinuousLinearMap.id ℝ (Qa ℝ (Fin n)) := by
    have hh := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hy
    simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hh
    change (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → EuclideanSpace ℝ (Fin n))
      (c.symm y)).comp (mfderiv (𝓡 n) (𝓡 n) c.symm y) = _ at hh
    rw [Poincare.Geometry.Manifold.ahV.a6g] at hh
    ext v
    exact congrArg (fun A => A v) hh
  ext v w
  change g.inner (c.symm y)
    (mfderiv (𝓡 n) (𝓡 n) c.symm y v) (mfderiv (𝓡 n) (𝓡 n) c.symm y w) = h.inner y v w
  rw [hinv]
  change g.inner (c.symm y) v w = h.inner y v w
  rw [d7]
  exact congrArg (fun z => h.inner z v w) (c.right_inv hy)
theorem og.pi3
    {U : Opens (Qa ℝ (Fin n))}
    {g : RiemannianMetric n U} {h : RiemannianMetric n (Qa ℝ (Fin n))}
    (d7 : ∀ (x : U) (v w : Qa ℝ (Fin n)),
      g.inner x v w = h.inner (x : Qa ℝ (Fin n)) v w)
    {γ : ℝ → U} {J : Set ℝ} (hγ : g.og γ J) (hJ : IsOpen J) :
    h.og (fun t => (γ t : Qa ℝ (Fin n))) J := by
  let q : ℝ → Qa ℝ (Fin n) := fun t => γ t
  have z4 (t : ℝ) (ht : t ∈ J) :
      HasDerivAt q (deriv q t) t ∧ HasDerivAt (deriv q)
        (-ajp h.jd (q t) (deriv q t) (deriv q t)) t := by
    let c := extChartAt (𝓡 n) (γ t)
    have ho := hγ.aQV ht (γ t) (mem_extChartAt_source _)
    change HasDerivAt q (deriv q t) t ∧ HasDerivAt (deriv q)
      (-ajp (g.c7 c.symm) (q t) (deriv q t) (deriv q t)) t at ho
    have hcoeff : g.c7 c.symm =ᶠ[𝓝 (q t)] h.jd := by
      filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) (γ t)).mem_nhds
        (mem_extChartAt_target (γ t))] with y hy
      exact wqH U g h d7 (γ t) hy
    have hΓ : ajp (g.c7 c.symm) (q t) =
        ajp h.jd (q t) := by
      unfold ajp
      rw [hcoeff.self_of_nhds, hcoeff.fderiv_eq]
    rw [hΓ] at ho
    exact ho
  have hcoeff : h.c7 id = h.jd := by
    ext x v w
    simp only [c7, mfderiv_id, jd]
    rfl
  have hh := h.dx6 (0 : Qa ℝ (Fin n)) hJ
    (q := q) (w := deriv q) (fun t ht => by
      simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, PartialEquiv.refl_target, mem_univ, hcoeff, true_and]
        using z4 t ht)
  simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, id_eq] using hh
theorem pi4
    {U : Opens (Qa ℝ (Fin n))}
    {g : RiemannianMetric n U} {h : RiemannianMetric n (Qa ℝ (Fin n))}
    (d7 : ∀ (x : U) (v w : Qa ℝ (Fin n)),
      g.inner x v w = h.inner (x : Qa ℝ (Fin n)) v w)
    {γ : ℝ → U} {t : ℝ} (hγ : MDifferentiableAt (𝓘(ℝ, ℝ)) (𝓡 n) γ t) :
    g.cV (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1) =
      h.cV (γ t : Qa ℝ (Fin n))
        (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun s => (γ s : Qa ℝ (Fin n))) t 1) := by
  have hval : MDifferentiableAt (𝓡 n) (𝓡 n)
      (Subtype.val : U → Qa ℝ (Fin n)) (γ t) :=
    (contMDiff_subtype_val (I := 𝓡 n) (n := ∞)).mdifferentiable (by simp) (γ t)
  have hv := congrArg (fun A => A (1 : ℝ)) (mfderiv_comp t hval hγ)
  rw [Poincare.Geometry.Manifold.ahV.a6g] at hv
  change mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun s => (γ s : EuclideanSpace ℝ (Fin n))) t 1 =
    mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1 at hv
  unfold cV
  rw [hv, d7]
private theorem wqI
    {g : RiemannianMetric n (Qa ℝ (Fin n))}
    {γ : ℝ → Qa ℝ (Fin n)} {ε : ℝ}
    (hε : 0 < ε) (hγ : g.og γ (Ioo (-ε) (1 + ε)))
    (hmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist (γ 0) (γ 1)) :
    g.cV (γ 0) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ 0 1) =
      (g.edist (γ 0) (γ 1)).toReal := by
  have h0 : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
  have hv := (hγ.aQV h0 (γ 0) (mem_extChartAt_source _)).1
  have hh := hγ.bxn hε rfl hv hmin
  have oM := hγ.bVJ h0 rfl hv
  have hh' := congrArg ENNReal.toReal hh
  rw [ENNReal.toReal_ofReal (show 0 ≤ g.cV (γ 0)
    (deriv (fun u => extChartAt (𝓡 n) (γ 0) (γ u)) 0) from Real.sqrt_nonneg _)] at hh'
  simp only [bHH] at oM
  exact oM.trans hh'
private theorem wqJ
    {g : RiemannianMetric n (Qa ℝ (Fin n))}
    {γ : ℝ → Qa ℝ (Fin n)} {a b : ℝ} (ha : 0 ≤ a)
    (hγ : Qp (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ b) :
    g.cV (γ (a * 0 + b))
      (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun t => γ (a * t + b)) 0 1) =
      a * g.cV (γ b) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ b 1) := by
  have hp : HasDerivAt (fun t : ℝ => a * t + b) a 0 := by
    simpa only [mul_one, id_eq] using! ((hasDerivAt_id (0 : ℝ)).const_mul a).add_const b
  have hγ' : MDifferentiableAt (𝓘(ℝ, ℝ)) (𝓡 n) γ (a * 0 + b) := by
    simpa only [mul_zero, zero_add] using hγ.mdifferentiableAt one_ne_zero
  have hd := congrArg (fun L => L (1 : ℝ))
    (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓡 n) 0
      hγ' hp.differentiableAt.mdifferentiableAt)
  change mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun t => γ (a * t + b)) 0 1 =
    mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ (a * 0 + b)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (fun t => a * t + b) 0 1) at hd
  have hp' : fderiv ℝ (fun t : ℝ => a * t + b) 0 1 = a := by
    rw [fderiv_eq_smul_deriv, one_smul, hp.deriv]
  have hp'' : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (fun t : ℝ => a * t + b) 0 1 = a := by
    rw [mfderiv_eq_fderiv]
    exact hp'
  rw [hp''] at hd
  have abx := hd.trans (by simpa only [smul_eq_mul, mul_one] using
    (mfderiv                (𝓘(ℝ, ℝ)) (𝓡 n) γ (a * 0 + b)).map_smul a (1 : ℝ))
  rw [abx]
  simp only [cV, map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  exact congrArg (fun t : ℝ =>
    a * g.cV (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1))
    (by ring : a * 0 + b = b)
theorem pi5
    (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (f : Qa ℝ (Fin n) → ℝ) (V : Set (Qa ℝ (Fin n)))
    (afR : ∀ (γ : ℝ → Qa ℝ (Fin n)) (ε : ℝ), 0 < ε →
      g.og γ (Ioo (-ε) (1 + ε)) → MapsTo γ (Icc (0 : ℝ) 1) V →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist (γ 0) (γ 1)) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        f (γ t) = (1 - t) * f (γ 0) + t * f (γ 1) - t * (1 - t) *
          (g.edist (γ 0) (γ 1)).toReal ^ 2 / 2)
    {γ : ℝ → Qa ℝ (Fin n)} {ε : ℝ} (hε : 0 < ε)
    (hγ : g.og γ (Ioo (-ε) (1 + ε)))
    (hγV : MapsTo γ (Ioo (-ε) (1 + ε)) V) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      f (γ t) = (1 - t) * f (γ 0) + t * f (γ 1) - t * (1 - t) *
        g.cV (γ 0) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ 0 1) ^ 2 / 2 := by
  let J := Ioo (-ε) (1 + ε)
  have hI : Icc (0 : ℝ) 1 ⊆ J := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨C, hC⟩ := hγ.bxo (by linarith)
  rw [hC 0 (hI (by simp))]
  apply Poincare.air.alU.oPX
    isOpen_Ioo (convex_Ioo _ _).isPreconnected hI
  intro t₀ ht₀
  obtain ⟨δ, hδ, hsub, hη, bRU⟩ :=
    hγ.iaW isOpen_Ioo ht₀
  let a := 2 * δ
  let b := t₀ - δ
  let η := fun t => γ (a * t + b)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : b ∈ J := hsub ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  have oM : g.cV (η 0)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) η 0 1) = a * C :=
    (wqJ ha.le (hγ.contMDiffAt hb)).trans (congrArg (a * ·) (hC b hb))
  have hη' : g.og η (Ioo (-1 : ℝ) (1 + 1)) := by
    simpa only [one_add_one_eq_two] using hη
  have hηV : MapsTo η (Icc (0 : ℝ) 1) V := by
    intro t ht
    apply hγV
    apply hsub
    dsimp [a, b]
    constructor <;> nlinarith [ht.1, ht.2]
  have hdist : (g.edist (η 0) (η 1)).toReal = a * C :=
    (wqI (by norm_num) hη' bRU).symm.trans oM
  have oA := afR η 1 (by norm_num) hη' hηV bRU
  rw [hdist] at oA
  let A := f (η 0)
  let D := f (η 1)
  refine ⟨A - b * (D - A) / a + b * (a + b) * (C : ℝ) ^ 2 / 2,
    (D - A) / a - (a + 2 * b) * (C : ℝ) ^ 2 / 2, ?_⟩
  filter_upwards [Ioo_mem_nhds (by linarith : t₀ - δ < t₀)
    (by linarith : t₀ < t₀ + δ)] with t ht
  have hu : (t - b) / a ∈ Icc (0 : ℝ) 1 := by
    constructor
    · apply div_nonneg _ ha.le
      dsimp [b]
      linarith [ht.1]
    · apply (div_le_one ha).mpr
      dsimp [a, b]
      linarith [ht.2]
  have harg : a * ((t - b) / a) + b = t := by field_simp; ring
  have hh := oA ((t - b) / a) hu
  change f (γ (a * ((t - b) / a) + b)) =
    (1 - (t - b) / a) * A + (t - b) / a * D -
      (t - b) / a * (1 - (t - b) / a) * (a * C) ^ 2 / 2 at hh
  rw [harg] at hh
  rw [hh]
  field_simp
  ring
end PoincareMT.RiemannianMetric
namespace Poincare.air.alU
theorem pi6
    {n : ℕ} (U : Opens (Qa ℝ (Fin n)))
    {ρ : ℝ} (hU : (U : Set (Qa ℝ (Fin n))) ⊆ Metric.ball 0 ρ)
    (f : Qa ℝ (Fin n) → ℝ) {C : ℝ≥0}
    (zO : Qs C f (Metric.closedBall 0 ρ)) :
    ∀ p : U, ∃ V ∈ 𝓝 (extChartAt (𝓡 n) p p), ∃ D : ℝ≥0,
      Qs D
        ((fun x : U => f x) ∘ (extChartAt (𝓡 n) p).symm) V := by
  intro p
  let c := extChartAt (𝓡 n) p
  have hsub : c.target ⊆ Metric.closedBall 0 ρ := by
    intro y hy
    have hval : (c.symm y : Qa ℝ (Fin n)) = y := c.right_inv hy
    rw [← hval]
    exact Metric.ball_subset_closedBall (hU (c.symm y).property)
  refine ⟨c.target, (isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds
    (mem_extChartAt_target p), C, ?_⟩
  intro x hx y hy
  change edist (f (c.symm x : EuclideanSpace ℝ (Fin n)))
    (f (c.symm y : Qa ℝ (Fin n))) ≤ C * edist x y
  rw [show (c.symm x : EuclideanSpace ℝ (Fin n)) = x from c.right_inv hx,
    show (c.symm y : EuclideanSpace ℝ (Fin n)) = y from c.right_inv hy]
  exact zO (hsub hx) (hsub hy)
end Poincare.air.alU
namespace PoincareMT.bY
private theorem wqK
    {n : ℕ} {V U : Opens (Qa ℝ (Fin n))} (hVU : V ≤ U) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (Opens.inclusion hVU : V → U) := by
  intro x
  let : Nonempty V := ⟨x⟩
  have he : Topology.IsOpenEmbedding (Opens.inclusion hVU : V → U) :=
    Topology.IsOpenEmbedding.inclusion hVU (V.isOpen.preimage continuous_subtype_val)
  let e := he.toOpenPartialHomeomorph
  let d : Qi (𝓡 n) (𝓡 n) V U ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := (contMDiff_inclusion (I := 𝓡 n) hVU).contMDiffOn
      contMDiffOn_invFun := by
        intro y hy
        apply (ContMDiffWithinAt.subtypeVal_comp_iff V e.symm e.target y).mp
        apply (contMDiff_subtype_val (I := 𝓡 n) (n := ∞) y).contMDiffWithinAt.congr
        · intro z hz
          exact congrArg Subtype.val (e.right_inv hz)
        · exact congrArg Subtype.val (e.right_inv hy) }
  exact ⟨d, mem_univ x, fun _ _ => rfl⟩
private theorem wqL
    {n : ℕ} {V U : Opens (Qa ℝ (Fin n))} (hVU : V ≤ U) (x : V) :
    mfderiv (𝓡 n) (𝓡 n) (Opens.inclusion hVU : V → U) x =
      ContinuousLinearMap.id ℝ (Qa ℝ (Fin n)) := by
  have hval : MDifferentiable (𝓡 n) (𝓡 n)
      (Subtype.val : U → Qa ℝ (Fin n)) :=
    (contMDiff_subtype_val (I := 𝓡 n) (n := ∞)).mdifferentiable (by simp)
  have hinc := (contMDiff_inclusion (I := 𝓡 n) (n := ∞) hVU).mdifferentiable (by simp)
  have hh := mfderiv_comp x (hval (Opens.inclusion hVU x)) (hinc x)
  change mfderiv (𝓡 n) (𝓡 n) (Subtype.val : V → EuclideanSpace ℝ (Fin n)) x =
    (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → Qa ℝ (Fin n))
      (Opens.inclusion hVU x)).comp
      (mfderiv (𝓡 n) (𝓡 n) (Opens.inclusion hVU : V → U) x) at hh
  rw [Poincare.Geometry.Manifold.ahV.a6g,
    Poincare.Geometry.Manifold.ahV.a6g] at hh
  ext v
  exact (congrArg (fun A => A v) hh).symm
theorem wqM
    {n : ℕ} (hC : ai0.{u})
    {U : Opens (Qa ℝ (Fin n))} (F : bY n U (Iic 0))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (d7 : ∀ (x : U) (v w : Qa ℝ (Fin n)),
      (F.metric 0).inner x v w = g.inner (x : Qa ℝ (Fin n)) v w)
    (f : Qa ℝ (Fin n) → ℝ) {ρ : ℝ}
    (hU : (U : Set (Qa ℝ (Fin n))) ⊆ Metric.ball 0 ρ)
    {C : ℝ≥0} (zO : Qs C f (Metric.closedBall 0 ρ))
    (afR : ∀ (γ : ℝ → Qa ℝ (Fin n)) (ε : ℝ), 0 < ε →
      g.og γ (Ioo (-ε) (1 + ε)) → MapsTo γ (Icc (0 : ℝ) 1) U →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist (γ 0) (γ 1)) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        f (γ t) = (1 - t) * f (γ 0) + t * f (γ 1) - t * (1 - t) *
          (g.edist (γ 0) (γ 1)).toReal ^ 2 / 2) :
    ∀ x, (F.connection 0).iQ x = 0 := by
  have pi7 : ∀ (γ : ℝ → U) (ε : ℝ), 0 < ε →
      (F.metric 0).og γ (Ioo (-ε) (1 + ε)) → ∀ t ∈ Icc (0 : ℝ) 1,
      f (γ t) = (1 - t) * f (γ 0) + t * f (γ 1) - t * (1 - t) *
        (F.metric 0).cV (γ 0) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ 0 1) ^ 2 / 2 := by
    intro γ ε hε hγ t ht
    have hγE := hγ.pi3 d7 isOpen_Ioo
    have hh := g.pi5 f U afR hε hγE
      (fun s _ => (γ s).property) t ht
    have h0 : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
    have hs := RiemannianMetric.pi4 d7
      ((hγ.contMDiffAt h0).mdifferentiableAt one_ne_zero)
    rw [← hs] at hh
    exact hh
  have k8T :=
    Poincare.air.alU.pi6 U hU f zO
  have hf := (F.metric 0).jBt
    (fun x : U => f x) k8T pi7
  obtain ⟨hsmooth, oR⟩ :=
    (F.connection 0).oPL hf pi7
  apply wqN hC F yZ
    ((F.connection 0).gradient (fun x : U => f x)) hsmooth (c := 1) (by norm_num)
  intro x v
  simpa only [one_smul] using oR x v
theorem wqO
    {n : ℕ} (hC : ai0.{u})
    {U : Opens (Qa ℝ (Fin n))} (F : bY n U (Iic 0))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (V : Opens (Qa ℝ (Fin n))) (hVU : V ≤ U)
    (d7 : ∀ (x : U), (x : Qa ℝ (Fin n)) ∈ V →
      ∀ v w : Qa ℝ (Fin n),
        (F.metric 0).inner x v w = g.inner (x : Qa ℝ (Fin n)) v w)
    (f : Qa ℝ (Fin n) → ℝ) {ρ : ℝ}
    (hV : (V : Set (Qa ℝ (Fin n))) ⊆ Metric.ball 0 ρ)
    {C : ℝ≥0} (zO : Qs C f (Metric.closedBall 0 ρ))
    (afR : ∀ (γ : ℝ → Qa ℝ (Fin n)) (ε : ℝ), 0 < ε →
      g.og γ (Ioo (-ε) (1 + ε)) → MapsTo γ (Icc (0 : ℝ) 1) V →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist (γ 0) (γ 1)) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        f (γ t) = (1 - t) * f (γ 0) + t * f (γ 1) - t * (1 - t) *
          (g.edist (γ 0) (γ 1)).toReal ^ 2 / 2) :
    ∀ x : U, (x : Qa ℝ (Fin n)) ∈ V →
      (F.connection 0).iQ x = 0 := by
  let e : V → U := Opens.inclusion hVU
  have he : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ e :=
    wqK hVU
  let G := F.caM e he (fun t =>
    ((F.metric t).atF e he).abj)
  have cBA (t : ℝ) (x : V) (v w : Qa ℝ (Fin n)) :
      (G.metric t).inner x v w = (F.metric t).inner (e x) v w := by
    change (F.metric t).inner (e x)
      (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w) = _
    rw [wqL hVU x]
    rfl
  have dTv : ∀ t ≤ 0, ∀ x, (G.connection t).aaO x := by
    intro t ht x
    exact ((G.connection t).bOd
      (F.connection t) isOpen_univ he.contMDiff.contMDiffOn
      (fun _ _ _ _ => rfl) (mem_univ x)).2 (yZ t ht (e x))
  have faf (x : V) (v w : Qa ℝ (Fin n)) :
      (G.metric 0).inner x v w = g.inner (x : Qa ℝ (Fin n)) v w :=
    (cBA 0 x v w).trans (d7 (e x) x.property v w)
  have hflat := G.wqM hC
    dTv g faf f hV zO afR
  intro x hx
  let y : V := ⟨x, hx⟩
  have hnat := (G.connection 0).bj7
    (F.connection 0) isOpen_univ he.contMDiff.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ y)
  have hpoint : e y = x := Subtype.ext rfl
  rw [hpoint] at hnat
  exact hnat.symm.trans (hflat y)
theorem wpZ
    {n : ℕ} (hC : ai0.{u})
    {U : Opens (Qa ℝ (Fin n))} (F : bY n U (Iic 0))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (V : Opens (Qa ℝ (Fin n))) (hVU : V ≤ U)
    (d7 : ∀ (x : U), (x : Qa ℝ (Fin n)) ∈ V →
      ∀ v w : Qa ℝ (Fin n),
        (F.metric 0).inner x v w = g.inner (x : Qa ℝ (Fin n)) v w)
    (f : Qa ℝ (Fin n) → ℝ) {ρ : ℝ}
    (hV : (V : Set (Qa ℝ (Fin n))) ⊆ Metric.ball 0 ρ)
    {C : ℝ≥0} (zO : Qs C f (Metric.closedBall 0 ρ))
    (afR : ∀ (γ : ℝ → Qa ℝ (Fin n)) (ε : ℝ), 0 < ε →
      g.og γ (Ioo (-ε) (1 + ε)) → MapsTo γ (Icc (0 : ℝ) 1) V →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist (γ 0) (γ 1)) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        f (γ t) = (1 - t) * f (γ 0) + t * f (γ 1) - t * (1 - t) *
          (g.edist (γ 0) (γ 1)).toReal ^ 2 / 2)
    (x : U) (hx : (x : Qa ℝ (Fin n)) ∈ V)
    (hscalar : (F.connection 0).aF x = 1) : False := by
  have hflat := F.wqO
    hC yZ g V hVU d7 f hV zO afR x hx
  have hh := (F.connection 0).bkD x
  rw [hflat, hscalar] at hh
  norm_num at hh
end PoincareMT.bY
end
end
section
noncomputable section
open Set TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
open RiemannianMetric
theorem wxK
    {n : ℕ} (hn : 0 < n) {M : Type u}
    [TopologicalSpace M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
    [IsManifold (𝓡 (n + 1)) ∞ M]
    (hC : ai0.{u}) (F : bY (n + 1) M (Iic 0))
    (hc : ∀ t ≤ 0, mC (F.metric t))
    (hop : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {f : M → ℝ} (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hu : ∀ t ≤ 0, aJ6 (F.connection t) f)
    (hz : ∀ t ≤ 0, aIC (F.connection t) f)
    (p : M) (hscalar : 0 < (F.connection 0).aF p)
    (z9 : 0 < (F.metric 0).aEt p) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf (⊤ : Opens M)
      (fun x _ => awM (hu 0 le_rfl) x) n 0
    letI := alx hf (⊤ : Opens M)
      (fun x _ => awM (hu 0 le_rfl) x) n 0
    let H := F.dSr hf (show (0 : ℝ) ∈ Iic 0 by simp) hu hz
    let κ := (F.metric 0).aEt p / 2 ^ (n + 2)
    0 < κ ∧ Nonempty (aty f) ∧ ConnectedSpace (aty f) ∧
      NoncompactSpace (aty f) ∧
      (∀ t ≤ 0, mC (H.metric t)) ∧
      (∀ t ≤ 0, ∀ y, (H.connection t).aaO y) ∧
      (∀ t ≤ 0, ∀ y, (H.connection t).iQ y ≤ K) ∧
      (∃ y, 0 < (H.connection 0).aF y ∧
        0 < (H.metric 0).aEt y) ∧
      (∀ t ≤ 0, ∀ y, ∀ r : ℝ, 0 < r →
        ENNReal.ofReal (κ * r ^ n) ≤ (H.metric t).e6 ((H.metric t).ball y r)) ∧
      (∀ t ≤ 0, ∀ y, ∀ r : ℝ, 0 < r →
        (∀ s ∈ Icc (t - r ^ 2) t, ∀ z ∈ (H.metric t).ball y r,
          (H.connection s).iQ z ≤ r⁻¹ ^ 2) →
        ENNReal.ofReal (κ * r ^ n) ≤ (H.metric t).e6 ((H.metric t).ball y r)) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun x (_ : x ∈ (⊤ : Opens M)) => awM (hu 0 le_rfl) x
  let := ahu hf (⊤ : Opens M) hreg n 0
  let := alx hf (⊤ : Opens M) hreg n 0
  let H := F.dSr hf (show (0 : ℝ) ∈ Iic 0 by simp) hu hz
  let κ := (F.metric 0).aEt p / 2 ^ (n + 2)
  have hκ : 0 < κ := div_pos z9 (by positivity)
  have m5 (t : ℝ) (ht : t ≤ 0) (x : M) (v : TangentSpace (𝓡 (n + 1)) x) :
      0 ≤ (F.connection t).e4 x v v :=
    ((F.connection t).aH9
      (hC.acO (n + 1) M (F.metric t) (F.connection t)) x (hop t ht x) v).1
  obtain ⟨hne, hconn, hcomplete, yZ, hnorm, aBm⟩ :=
    F.ij8 hf (show (0 : ℝ) ∈ Iic 0 by simp)
      hu hz hc hop hbound
  have amp := wxL hn
    (hc 0 le_rfl) (m5 0 le_rfl) hf (hu 0 le_rfl) (hz 0 le_rfl) p z9
  have jMM := wxM hn
    (hc 0 le_rfl) (m5 0 le_rfl) hf (hu 0 le_rfl) (hz 0 le_rfl) p z9
  have ahJ : ∀ t ≤ 0, ∀ y, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (κ * r ^ n) ≤ (H.metric t).e6 ((H.metric t).ball y r) := by
    intro t ht
    have ha := F.plB
      hC hn hc hop hK hbound p z9 t ht
    have hb := plC hn
      (hc t ht) (m5 t ht) hf (hu t ht) (hz t ht)
      (div_pos z9 (by positivity : 0 < (2 : ℝ) ^ (n + 1))) ha
    have heq : ((F.metric 0).aEt p / 2 ^ (n + 1)) / 2 = κ := by
      dsimp only [κ]
      simp only [div_div, show n + 2 = (n + 1) + 1 by omega, pow_succ]
    intro y r hr
    simpa only [heq, H, dSr] using hb.2.1 y r hr
  refine ⟨hκ, hne, hconn, amp, hcomplete, yZ, hnorm, ?_, ahJ, ?_⟩
  · obtain ⟨y, hy⟩ := aBm 0 (by simp) p hscalar
    exact ⟨y, hy, jMM.2.2.2 y⟩
  · intro t ht y r hr _
    exact ahJ t ht y r hr
end PoincareMT.bY
end
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {S : Type u} [Qc S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
  {g : RiemannianMetric 2 S}
theorem plA
    (D : aO g) (x : S) (v : Qb (𝓡 2) x)
    (hv : v ≠ 0)
    (aag : ∀ a b : Qb (𝓡 2) x, D.curvature x a b v = 0) :
    D.aF x = 0 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 2) : S → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hd : Module.finrank ℝ (Qb (𝓡 2) x) = 2 := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin 2)), finrank_euclideanSpace]
    simp
  let b : OrthonormalBasis (Fin 2) ℝ (Qb (𝓡 2) x) :=
    (g.orthonormalBasis x).reindex (finCongr hd)
  have hb (i : Fin 2) : g.inner x (b i) (b i) = 1 := by
    exact b.inner_eq_ite i i |>.trans (if_pos rfl)
  have hnorm : g.inner x v v =
      (g.inner x (b 0) v) ^ 2 + (g.inner x (b 1) v) ^ 2 := by
    change inner ℝ v v = (inner ℝ (b 0) v) ^ 2 + (inner ℝ (b 1) v) ^ 2
    simpa only [Fin.sum_univ_two, real_inner_comm v (b 0),
      real_inner_comm v (b 1), pow_two] using (b.sum_inner_mul_inner v v).symm
  have hzero (i : Fin 2) :
      D.aF x / 2 * (g.inner x v v - (g.inner x (b i) v) ^ 2) = 0 := by
    have h : D.jW x (b i) v (b i) v = 0 := by
      simp only [jW, aag, map_zero, zero_apply]
    rw [D.cYp, hb, one_mul,
      g.symm x v (b i), ← pow_two] at h
    exact h
  have hprod : D.aF x * g.inner x v v = 0 := by
    have h0 := hzero 0
    have h1 := hzero 1
    rw [hnorm] at h0 h1 ⊢
    nlinarith
  exact (mul_eq_zero.mp hprod).resolve_right (ne_of_gt (g.pos x v hv))
theorem wxJ
    (D : aO g) (x : S) (v : Qb (𝓡 2) x)
    (hv : v ≠ 0)
    (aag : ∀ a b : Qb (𝓡 2) x, D.curvature x a b v = 0)
    (a b c d : Qb (𝓡 2) x) :
    D.jW x a b c d = 0 := by
  rw [D.cYp,
    D.plA x v hv aag]
  simp
end PoincareMT.aO
open Set
namespace PoincareMT.bY
end PoincareMT.bY
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology Bundle ENNReal BigOperators
universe u
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
  normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
private theorem wo7
    {E E' : Type*} [Qf E] [Qh ℝ E]
    [Qf E'] [Qh ℝ E'] [Nontrivial E']
    (L : E' ≃L[ℝ] E) (T : E →L[ℝ] E →L[ℝ] ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hT : ∀ v, a * ‖v‖ ^ 2 ≤ T v v ∧ T v v ≤ b * ‖v‖ ^ 2)
    (v : E') :
    (a / ‖L.symm.toContinuousLinearMap‖ ^ 2) * ‖v‖ ^ 2 ≤
        RiemannianMetric.bCb L T v v ∧
      RiemannianMetric.bCb L T v v ≤
        (b * ‖L.toContinuousLinearMap‖ ^ 2) * ‖v‖ ^ 2 := by
  have hinv : 0 < ‖L.symm.toContinuousLinearMap‖ := L.norm_symm_pos
  have ioN : ‖v‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖L v‖ := by
    simpa using L.symm.toContinuousLinearMap.le_opNorm (L v)
  have lHq : ‖v‖ ^ 2 ≤ ‖L.symm.toContinuousLinearMap‖ ^ 2 * ‖L v‖ ^ 2 := by
    simpa only [mul_pow] using
      (sq_le_sq₀ (norm_nonneg v) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ioN
  have lHr : ‖L v‖ ^ 2 ≤ ‖L.toContinuousLinearMap‖ ^ 2 * ‖v‖ ^ 2 := by
    simpa only [mul_pow] using
      (sq_le_sq₀ (norm_nonneg (L v)) (mul_nonneg (norm_nonneg _) (norm_nonneg v))).mpr
        (L.toContinuousLinearMap.le_opNorm v)
  simp only [RiemannianMetric.dkD]
  constructor
  · apply le_trans _ (hT (L v)).1
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos hinv)).mpr
    nlinarith [mul_le_mul_of_nonneg_left lHq ha.le]
  · exact (hT (L v)).2.trans ((mul_le_mul_of_nonneg_left lHr hb).trans_eq (by ring))
theorem wo8
    {m : ℕ} (hC : kD.{u}) (hm : 0 < m)
    {E : Type*} [Qf E] [Qh ℝ E]
    (L : Qa ℝ (Fin (m + 1)) ≃L[ℝ] E)
    (d : ℕ) (Z : ℕ → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (M : Type u) [Qc M] [T3Space M] [SecondCountableTopology M]
        [Qd (Qa ℝ (Fin (m + 1))) M]
        [Qe (𝓡 (m + 1)) ∞ M]
        (J : Set ℝ), IsOpen J → ∀ F : bY (m + 1) M J,
        Icc (-2 : ℝ) 0 ⊆ J →
        (∀ t ∈ Icc (-2 : ℝ) 0, mC (F.metric t)) →
        (∀ t ∈ Icc (-2 : ℝ) 0, ∀ y : M,
          (F.connection t).aaO y) →
        ∀ p : M,
        (∀ t ∈ Icc (-2 : ℝ) 0,
          ∀ y ∈ (F.metric 0).ball p (64 * (((m + 1 : ℕ) : ℝ) + 8)),
            (F.connection t).aF y ≤ 4) →
        ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
        ∀ {U : Set E}, IsOpen U →
        ∀ {e : E → M},
          Qg 𝓘(ℝ, E) (𝓡 (m + 1)) ∞ e U →
          (∀ y ∈ U, (mfderiv 𝓘(ℝ, E) (𝓡 (m + 1)) e y).IsInvertible) →
        ∀ {x : E}, x ∈ U →
        (F.metric 0).edist p (e x) ≤
          ENNReal.ofReal (16 * (((m + 1 : ℕ) : ℝ) + 8)) →
        (∀ v, a * ‖v‖ ^ 2 ≤ (F.metric (-δ)).aiY e x v v ∧
          (F.metric (-δ)).aiY e x v v ≤ b * ‖v‖ ^ 2) →
        (∀ j ≤ d,
          ‖iteratedFDeriv ℝ j ((F.metric (-δ)).aiY e) x‖ ≤ Z j) →
        ∀ j ≤ d, ∀ s ∈ Icc (-δ) 0, ∀ t ∈ Icc (-δ) 0,
          ‖iteratedFDeriv ℝ j ((F.metric t).aiY e) x -
            iteratedFDeriv ℝ j ((F.metric s).aiY e) x‖ ≤ B * |t - s| := by
  classical
  have lHs : 0 < ‖L.symm.toContinuousLinearMap‖ := L.norm_symm_pos
  let Z' := fun j => ‖L.toContinuousLinearMap‖ ^ (j + 2) * Z j
  obtain ⟨B₀, hB₀, hbound⟩ :=
    wo9 hC hm d Z'
      (a := a / ‖L.symm.toContinuousLinearMap‖ ^ 2)
      (b := b * ‖L.toContinuousLinearMap‖ ^ 2) (by positivity) (by positivity)
  let D : ℝ := ∑ j ∈ Finset.range (d + 1), ‖L.symm.toContinuousLinearMap‖ ^ (j + 2)
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => pow_nonneg (norm_nonneg _) _
  refine ⟨D * B₀, mul_nonneg hD hB₀, ?_⟩
  intro M _ _ _ _ _ J hJ F hsub hcomplete yZ p hscalar
    δ hδ aBe U hU e he hi x hx hdist hell oC j hj s hs t ht
  have hU' : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have he' := RiemannianMetric.nZE L he
  have hi' : ∀ y ∈ L ⁻¹' U,
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (e ∘ L) y).IsInvertible :=
    fun y hy => (RiemannianMetric.nZF L e y).mpr
      (hi (L y) hy)
  have hx' : L.symm x ∈ L ⁻¹' U := by simpa using hx
  have be0 : (F.metric 0).edist p ((e ∘ L) (L.symm x)) ≤
      ENNReal.ofReal (16 * (((m + 1 : ℕ) : ℝ) + 8)) := by
    simpa only [Function.comp_apply, L.apply_symm_apply] using hdist
  have hcoeff :
      (F.metric (-δ)).c7 (e ∘ L) (L.symm x) =
        RiemannianMetric.bCb L
          ((F.metric (-δ)).aiY e x) := by
    change (F.metric (-δ)).aiY (e ∘ L) (L.symm x) = _
    simp only [RiemannianMetric.gor, L.apply_symm_apply]
  have fd7 : ∀ v,
      (a / ‖L.symm.toContinuousLinearMap‖ ^ 2) * ‖v‖ ^ 2 ≤
        (F.metric (-δ)).c7 (e ∘ L) (L.symm x) v v ∧
      (F.metric (-δ)).c7 (e ∘ L) (L.symm x) v v ≤
        (b * ‖L.toContinuousLinearMap‖ ^ 2) * ‖v‖ ^ 2 := by
    intro v
    rw [hcoeff]
    exact wo7 L _ ha hb hell v
  have cRi : ∀ l ≤ d,
      ‖iteratedFDeriv ℝ l ((F.metric (-δ)).c7 (e ∘ L))
        (L.symm x)‖ ≤ Z' l := by
    intro l hl
    have h := (F.metric (-δ)).nZC
      L e l (L.symm x)
    simp only [L.apply_symm_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_left (oC l hl) (pow_nonneg (norm_nonneg _) _))
  have fCt := hbound M J hJ F hsub hcomplete yZ p hscalar
    hδ aBe hU' he' hi' hx' be0 fd7 cRi j hj s hs t ht
  have aqe := RiemannianMetric.nZD
    (F.metric t) (F.metric s) L e j (L.symm x)
  simp only [L.apply_symm_apply] at aqe
  have hjD : ‖L.symm.toContinuousLinearMap‖ ^ (j + 2) ≤ D :=
    Finset.single_le_sum
      (fun l _ => pow_nonneg (norm_nonneg L.symm.toContinuousLinearMap) (l + 2))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact aqe.trans ((mul_le_mul_of_nonneg_left fCt
    (pow_nonneg (norm_nonneg _) _)).trans
      ((mul_le_mul_of_nonneg_right hjD (mul_nonneg hB₀ (abs_nonneg _))).trans_eq (by ring)))
theorem wj3
    {m : ℕ} (hC : kD.{u}) (hm : 0 < m)
    {E : Type*} [Qf E] [Qh ℝ E]
    (L : Qa ℝ (Fin (m + 1)) ≃L[ℝ] E)
    (d : ℕ) (Z : ℕ → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (C : ℕ → d5.{u} (m + 1)) (J : ℕ → Set ℝ)
        (F : ∀ k, bY (m + 1) (C k).carrier (J k))
        (p : ∀ k, (C k).carrier) (A radius : ℕ → ℝ),
        Tendsto A atTop atTop → Tendsto radius atTop atTop →
        (∀ k, IsOpen (J k)) →
        (∀ k, Icc (-A k) 0 ⊆ interior (J k)) →
        (∀ k, ∀ t ∈ Icc (-A k) 0, mC ((F k).metric t)) →
        (∀ k, ∀ t ∈ Icc (-A k) 0, ∀ y : (C k).carrier,
          ((F k).connection t).aaO y) →
        (∀ k, ∀ t ∈ Icc (-A k) 0,
          ∀ y ∈ ((F k).metric 0).ball (p k) (radius k),
            ((F k).connection t).aF y ≤ 4) →
        ∀ R : ℝ, 0 ≤ R → ∀ᶠ k in atTop,
          ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
          ∀ {U : Set E}, IsOpen U →
          ∀ {e : E → (C k).carrier}, Qg 𝓘(ℝ, E) (𝓡 (m + 1)) ∞ e U →
            (∀ y ∈ U, (mfderiv 𝓘(ℝ, E) (𝓡 (m + 1)) e y).IsInvertible) →
          ∀ {x : E}, x ∈ U →
          ((F k).metric 0).edist (p k) (e x) ≤ ENNReal.ofReal R →
          (∀ v, a * ‖v‖ ^ 2 ≤
              ((F k).metric (-δ)).aiY e x v v ∧
            ((F k).metric (-δ)).aiY e x v v ≤ b * ‖v‖ ^ 2) →
          (∀ j ≤ d,
            ‖iteratedFDeriv ℝ j (((F k).metric (-δ)).aiY e) x‖ ≤ Z j) →
          ∀ j ≤ d,
            ‖iteratedFDeriv ℝ j (((F k).metric 0).aiY e) x -
              iteratedFDeriv ℝ j (((F k).metric (-δ)).aiY e) x‖ ≤ B * δ := by
  obtain ⟨B, hB, hbound⟩ :=
    wo8 hC hm L d Z ha hb
  refine ⟨B, hB, ?_⟩
  intro C J F p A radius hA aao hopen hJ hcomplete yZ hscalar R hR
  let r : ℝ := 64 * (((m + 1 : ℕ) : ℝ) + 8)
  have hr : 0 < r := by dsimp [r]; positivity
  filter_upwards [hA.eventually_ge_atTop 2, aao.eventually_ge_atTop (R + r + 1)]
    with k hkA hkL
  intro δ hδ aBe U hU e he hi x hx hdist hell oC j hj
  let : Bundle.RiemannianBundle (Qb (𝓡 (m + 1)) : (C k).carrier → Type _) :=
    ⟨((F k).metric 0).toRiemannianMetric⟩
  have hsub : Icc (-2 : ℝ) 0 ⊆ Icc (-A k) 0 := Icc_subset_Icc (by linarith) le_rfl
  have hlocal : ∀ t ∈ Icc (-2 : ℝ) 0,
      ∀ y ∈ ((F k).metric 0).ball (e x) r,
        ((F k).connection t).aF y ≤ 4 := by
    intro t ht y hy
    apply hscalar k t (hsub ht) y
    have htri : ((F k).metric 0).edist (p k) y ≤
        ((F k).metric 0).edist (p k) (e x) +
          ((F k).metric 0).edist (e x) y :=
      Manifold.riemannianEDist_triangle
    have hsum : ((F k).metric 0).edist (p k) y ≤ ENNReal.ofReal (R + r) := by
      rw [ENNReal.ofReal_add hR hr.le]
      exact htri.trans (add_le_add hdist hy.le)
    have o8 : ENNReal.ofReal (R + r) < ENNReal.ofReal (R + r + 1) :=
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr (by linarith)
    exact (hsum.trans_lt o8).trans_le
      (ENNReal.ofReal_le_ofReal (by linarith [hkL]))
  have h := hbound (C k).carrier (J k) (hopen k) (F k)
    (fun _ ht => interior_subset (hJ k (hsub ht)))
    (fun t ht => hcomplete k t (hsub ht))
    (fun t ht => yZ k t (hsub ht)) (e x) hlocal hδ aBe hU he hi hx
    (by change Manifold.riemannianEDist (𝓡 (m + 1)) (e x) (e x) ≤ _
        rw [Manifold.riemannianEDist_self]; exact bot_le) hell oC j hj
    (-δ) ⟨le_rfl, by linarith⟩ 0 ⟨by linarith, le_rfl⟩
  simpa only [zero_sub, neg_neg, abs_of_pos hδ] using h
end PoincareMT.bY
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.abd
theorem wpd
    {m : ℕ} (hC : kD.{u}) (hm : 0 < m) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (C : ℕ → d5.{u} (m + 1)) (J : ℕ → Set ℝ)
        (F : ∀ k, bY (m + 1) (C k).carrier (J k))
        (p : ∀ k, (C k).carrier) (A L : ℕ → ℝ)
        (hA : Tendsto A atTop atTop) (hL : Tendsto L atTop atTop)
        (hJ : ∀ k, Icc (-A k) 0 ⊆ interior (J k))
        (hcomplete : ∀ k, ∀ t ∈ Icc (-A k) 0, mC ((F k).metric t))
        (yZ : ∀ k, ∀ t ∈ Icc (-A k) 0, ∀ x : (C k).carrier,
          ((F k).connection t).aaO x)
        (hscalar : ∀ k, ∀ t ∈ Icc (-A k) 0,
          ∀ x ∈ ((F k).metric 0).ball (p k) (L k),
            ((F k).connection t).aF x ≤ 4),
        ∀ᶠ k in atTop, ∀ t ∈ Icc (-1 : ℝ) 0,
          ((F k).connection 0).aF (p k) -
            ((F k).connection t).aF (p k) ≤ D * (0 - t) := by
  obtain ⟨D, hD, hbound⟩ := pit hC hm
  refine ⟨D, hD, ?_⟩
  intro C J F p A L hA hL hJ hcomplete yZ hscalar
  filter_upwards [hA.eventually_ge_atTop 2,
    hL.eventually_ge_atTop (64 * (((m + 1 : ℕ) : ℝ) + 8))] with k hkA hkL
  have hsub : Icc (-2 : ℝ) 0 ⊆ Icc (-A k) 0 :=
    Icc_subset_Icc (by linarith) le_rfl
  exact hbound (C k).carrier (J k) (F k) (fun _ ht => hJ k (hsub ht))
    (fun t ht => hcomplete k t (hsub ht))
    (fun t ht => yZ k t (hsub ht)) (p k)
    (fun t ht x hx => hscalar k t (hsub ht) x
      (hx.trans_le (ENNReal.ofReal_le_ofReal hkL)))
end PoincareMT.bY
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
theorem PoincareMT.bY.pis
    {m : ℕ} (hC : PoincareMT.ai0.{u}) (hm : 0 < m) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ (M : Type u) [Qc M] [T3Space M] [SecondCountableTopology M]
        [Qd (Qa ℝ (Fin (m + 1))) M]
        [Qe (𝓡 (m + 1)) ∞ M] (J : Set ℝ)
        (F : PoincareMT.bY (m + 1) M J),
        Icc (-2 : ℝ) 0 ⊆ interior J →
        (∀ t ∈ Icc (-2 : ℝ) 0, PoincareMT.mC (F.metric t)) →
        (∀ t ∈ Icc (-2 : ℝ) 0, ∀ x : M,
          (F.connection t).aaO x) →
        ∀ p : M,
          (∀ t ∈ Icc (-2 : ℝ) 0,
            ∀ x ∈ (F.metric 0).ball p (64 * (((m + 1 : ℕ) : ℝ) + 8)),
              (F.connection t).aF x ≤ 4) →
          (F.connection 0).aF p = 1 →
          ∀ t ∈ Icc (-δ) 0, (1 : ℝ) / 2 ≤ (F.connection t).aF p := by
  obtain ⟨D, hD, htime⟩ := pit hC hm
  let δ := min (1 / 2 : ℝ) (1 / (2 * D))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have aqE : δ ≤ 1 / 2 := min_le_left _ _
  have hδD : D * δ ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * D)).mp
      (show δ ≤ 1 / (2 * D) from min_le_right _ _)
    nlinarith
  refine ⟨δ, hδ, by linarith, ?_⟩
  intro M _ _ _ _ _ J F hJ hcomplete yZ p hscalar aC5 t ht
  have ht' : t ∈ Icc (-1 : ℝ) 0 := ⟨by linarith [ht.1], ht.2⟩
  have acM := htime M J F hJ hcomplete yZ p hscalar t ht'
  rw [aC5] at acM
  have aI4 : D * (0 - t) ≤ D * δ :=
    mul_le_mul_of_nonneg_left (by linarith [ht.1]) hD.le
  linarith
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.ccf
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
theorem ayr (hC : kD.{u})
    (L : ccf 3) (t : ℝ) :
    Continuous (L.flow.connection t).aF := by
  let : Qd (Qa ℝ (Fin 3)) (ULift.{u} L.carrier.carrier) :=
    Poincare.Manifold.aMS _ L.carrier.carrier
  let : Qe (𝓡 3) ∞ (ULift.{u} L.carrier.carrier) :=
    Poincare.Manifold.aTa (𝓡 3) L.carrier.carrier
  let G : bY 3 (ULift.{u} L.carrier.carrier) (Iio 0) := L.flow.ulift
  have hc := (hC.acO 3 _ (G.metric t) (G.connection t)).atH.continuous
  have hup : Continuous (ULift.up : L.carrier.carrier → ULift.{u} L.carrier.carrier) :=
    Homeomorph.ulift.symm.continuous
  simpa only [Function.comp_def, G, L.flow.bWR] using hc.comp hup
theorem mmT
    (hC : kD.{u}) (L : ccf 3)
    (t : ℝ) (ht : t < 0) :
    BddAbove (range (L.flow.connection t).aF) ↔
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x : L.carrier.carrier,
        |(L.flow.connection t).iQ x| ≤ B := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨9 * max B 0, by positivity, fun x => ?_⟩
    have hnonneg : 0 ≤ (L.flow.connection t).iQ x := Real.sqrt_nonneg _
    rw [abs_of_nonneg hnonneg]
    apply (L.b1X hC t ht x).trans
    exact mul_le_mul_of_nonneg_left
      ((hB (mem_range_self x)).trans (le_max_left B 0)) (by norm_num)
  · rintro ⟨B, _, hbound⟩
    refine ⟨3 * B, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hs := (L.flow.connection t).b82 x
    norm_num at hs
    have hn := (le_abs_self ((L.flow.connection t).iQ x)).trans (hbound x)
    linarith
theorem qiV (hC : kD.{u})
    (L : ccf 3) [CompactSpace L.carrier.carrier]
    (t : ℝ) (ht : t < 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : L.carrier.carrier,
      |(L.flow.connection t).iQ x| ≤ B := by
  apply (L.mmT hC t ht).mp
  simpa only [image_univ] using
    isCompact_univ.bddAbove_image (L.ayr hC t).continuousOn
theorem zgC
    (hC : kD.{u}) (L : ccf 3)
    (aYO : ∀ t : ℝ, t < 0 → ∀ x : L.carrier.carrier,
      ∃ dR : ℝ, HasDerivWithinAt
        (fun s => (L.flow.connection s).aF x) dR (Iio 0) t ∧ 0 ≤ dR)
    {τ : ℝ} (hτ : τ < 0)
    (hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : L.carrier.carrier,
      |(L.flow.connection τ).iQ x| ≤ B) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≤ τ, ∀ x : L.carrier.carrier,
      |(L.flow.connection t).iQ x| ≤ B := by
  obtain ⟨B, hB, hbound⟩ := hbound
  refine ⟨27 * B, mul_nonneg (by norm_num) hB, ?_⟩
  intro t ht x
  have ht0 : t < 0 := lt_of_le_of_lt ht hτ
  have hnonneg : 0 ≤ (L.flow.connection t).iQ x := Real.sqrt_nonneg _
  rw [abs_of_nonneg hnonneg]
  have hmono := L.eXR aYO x ht0 hτ ht
  have hscalar := (L.flow.connection τ).b82 x
  have hnorm := (le_abs_self ((L.flow.connection τ).iQ x)).trans (hbound x)
  have acM := L.b1X hC t ht0 x
  norm_num at hscalar
  linarith
end PoincareMT.ccf
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.awI
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qj M] [Qo M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qn M]
  {K : oz 3 M} {S : afq K}
theorem f2j (L : awI S)
    (t : ℝ) (ht : t < 0) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => L.potential (x, t)) := by
  have sO : ContMDiff (𝓡 3) ((𝓡 3).prod (𝓘(ℝ, ℝ))) ∞
      (fun x : L.convergence.limit.carrier.carrier => (x, t)) :=
    contMDiff_id.prodMk contMDiff_const
  have h := L.dVB.comp sO.contMDiffOn
    (show MapsTo (fun x : L.convergence.limit.carrier.carrier => (x, t))
      univ (univ ×ˢ Iio 0) from fun x _ => ⟨mem_univ x, ht⟩)
  exact contMDiffOn_univ.mp h
noncomputable def qiU
    (hC : kD.{u}) (L : awI S)
    (hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : L.convergence.limit.carrier.carrier,
      |(L.convergence.limit.flow.connection (-1)).iQ x| ≤ B) :
    letI : ConnectedSpace L.convergence.limit.carrier.carrier :=
      connectedSpace_iff_univ.mpr L.convergence.limit.carrier.connected
    akq 3 L.convergence.limit.carrier.carrier := by
  letI : ConnectedSpace L.convergence.limit.carrier.carrier :=
    connectedSpace_iff_univ.mpr L.convergence.limit.carrier.connected
  refine
    { metric := L.convergence.limit.flow.metric (-1)
      connection := L.convergence.limit.flow.connection (-1)
      dimension := Or.inr rfl
      complete := L.convergence.limit.complete (-1) (by norm_num)
      a6N := L.fS6 (-1) (by norm_num)
      cUe := L.convergence.limit.au2 (-1) (by norm_num)
      a72 := hbound
      kappa := K.kappa / 729
      aqS := div_pos K.aqS (by norm_num)
      dFW := L.convergence.limit.j3F
        hC K.aqS L.dFW L.dFX
        (by norm_num)
      potential := fun x => L.potential (x, -1)
      b2G := ?_
      bMT := ?_ }
  · exact (L.f2j (-1) (by norm_num)).of_le (by norm_cast)
  · intro x v w
    have h := L.bMT (-1) (by norm_num) x v w
    norm_num at h
    linarith
end PoincareMT.awI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.je
noncomputable def aTJ (S : afB.{u})
    (B : aG5.{u} S.setup.C) : ℝ :=
  max 1 (max (2 * S.setup.C) (max S.aiz.cnL.dER
    (max S.aiz.cnL.dUE B.constant)))
theorem dqy (S : afB.{u})
    (B : aG5.{u} S.setup.C) : 0 < aTJ S B :=
  zero_lt_one.trans_le (le_max_left _ _)
theorem xEJ
    (S : afB.{u})
    (B : aG5.{u} S.setup.C) (F : kW.{u})
    (awR : F.n5 = S.setup.n5)
    (aPY : F.aj5 = S.constants) (hC : F.parameters.C = S.setup.C)
    (t Q : ℝ) (x : (F.slice t).carrier)
    (hQ : (F.connection t).aF x = Q)
    (aAE : B.bo6 ≤ Q)
    (cho : Icc (t - B.duration / Q) t ⊆ F.vO)
    (awX : ∀ s ∈ Icc (t - B.duration / Q) t,
      aUJ (F.connection s) s)
    (auz : ∀ s ∈ Ico (t - B.duration / Q) t, ∀ y : (F.slice s).carrier,
      Q ≤ (F.connection s).aF y →
        ajR F s y F.parameters.epsilon S.setup.C)
    (aOs : ∀ T ∈ Icc (t - B.duration / Q) t, T ∈ F.lG →
      F.parameters.delta T ≤ B.delta S.setup.n5 S.constants)
    {epsilon C : ℝ} (bm6 : epsilon ≤ 1 / 200) (iwW : C ≤ 2 * S.setup.C)
    (dUM : ajR F t x epsilon C) :
    bhI (F.metric t) (F.connection t) x
      (aTJ S B) := by
  have exm : C ≤ aTJ S B :=
    iwW.trans ((le_max_left _ _).trans (le_max_right _ _))
  have xEK : S.aiz.cnL.dER ≤ aTJ S B :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have iwX : S.aiz.cnL.dUE ≤
      aTJ S B :=
    (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have lZC : B.constant ≤ aTJ S B :=
    (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have mono {a : ℝ} (ha : a ≤ aTJ S B)
      (h : bhI (F.metric t) (F.connection t) x a) :
      bhI (F.metric t) (F.connection t) x
        (aTJ S B) :=
    ⟨h.1,
      h.2.1.trans (mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg h.1.le _)),
      h.2.2.trans (mul_le_mul_of_nonneg_right ha (sq_nonneg _))⟩
  cases dUM with
  | b9 N hcenter =>
      have h := S.aiz.cnL.b9 (F.metric t) (F.connection t)
        N.b9 (N.aaX.le.trans bm6)
      rw [hcenter] at h
      exact mono xEK h
  | cap N _ hconstant aeS hx =>
      have bDp : x ∈ N.carrier := by
        rw [N.ar6] at hx
        have hclosed := interior_subset hx
        rw [N.al8] at hclosed
        exact hclosed.1
      have hR := N.ahx x bDp
      obtain ⟨pEs, e8B, oR⟩ := N.aND
      obtain ⟨pEt, eTO, aoC⟩ := N.aUC
      have hg := oR x bDp
      have he := aoC x bDp
      rw [aeS] at hR hg he
      exact ⟨hR,
        hg.trans (mul_le_mul_of_nonneg_right
          ((e8B.le.trans hconstant).trans exm) (Real.rpow_nonneg hR.le _)),
        he.trans (mul_le_mul_of_nonneg_right
          ((eTO.le.trans hconstant).trans exm) (sq_nonneg _))⟩
  | component N hx =>
      exact mono lZC
        (B.estimate S.setup.n5 S.constants F awR aPY hC
          F.parameters.a3g t Q x hQ aAE cho awX auz aOs
          (pIC N iwW) hx)
  | round N hx =>
      exact mono iwX (S.aiz.cnL.round
        (F.metric t) (F.connection t) epsilon N bm6 x hx)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
open aaI aaI.Bootstrap
local notation "E" => cZ
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
noncomputable local instance afeG :
    Qf (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afeH : Qh ℝ (aaT 3) :=
  ContinuousLinearMap.toNormedSpace
theorem pJC
    {M : Type*} [Qc M] [Qd E M]
    [Qe (𝓡 3) ∞ M] [T2Space M]
    (g : RiemannianMetric 3 M) (D : aO g)
    {f : E → M} {U : Set E} (hU : IsOpen U)
    (hf : Qg (𝓡 3) (𝓡 3) ∞ f U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y))
    {Q : ℝ} (hQ : 0 < Q) {x : E} (hx : x ∈ U) :
    nD.cbV 3 (ah6 4
      (fun z : ℝ × E => Q • g.c7 f z.2) (0, x)) =
      (D.aF (f x) / Q,
        aje g D (f x) / Q ^ (3 / 2 : ℝ),
        (D.laplacian D.aF (f x) + 2 * D.z6 (f x)) / Q ^ 2) := by
  let gQ := aEY g Q hQ
  obtain ⟨gE, DE, V, hV, hxV, hVU, d7⟩ :=
    gQ.eT0 f hU hx hf hinj
  have heq : gE.jd =ᶠ[𝓝 x]
      (fun y => Q • g.c7 f y) := by
    filter_upwards [hV.mem_nhds hxV] with y hy
    exact d7 y hy
  have nQ : ah6 4 (fun z : ℝ × E => gE.jd z.2) (0, x) =
      ah6 4 (fun z : ℝ × E => Q • g.c7 f z.2) (0, x) := by
    funext j
    exact (heq.iteratedFDeriv ℝ j).self_of_nhds
  rw [← nQ, nD.ire DE, ← dEm]
  have fmV (y : E) (hy : y ∈ V) (v w : Qb (𝓡 3) y) :
      gE.inner y v w = Q * g.inner (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y v) (mfderiv (𝓡 3) (𝓡 3) f y w) :=
    congrArg (fun B : aaT 3 => B v w) (d7 y hy)
  exact Prod.ext
    (DE.dEn D hQ hV (hf.mono hVU) fmV hxV)
    (Prod.ext (gFJ DE D hQ hV
      (hf.mono hVU) fmV hxV)
      (DE.fU7 D hQ hV
        (hf.mono hVU) fmV hxV))
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open aaI Proofs.wI
noncomputable local instance affp : Qf (aaT 3) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance affq : Qh ℝ (aaT 3) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance affr : Qf (afh 3) :=
  Prod.normedAddCommGroup
noncomputable local instance affs : Qh ℝ (afh 3) :=
  Prod.normedSpace
theorem xGv {g0 : k5}
    (standard : agj g0) {theta A : ℝ}
    (aWv : 0 ≤ theta) (lX : theta < 1) (hA : 0 < A) :
    ∃ Z adu : ℝ, 0 < Z ∧ 0 < adu ∧ adu ≤ 1 / 2 ∧
      ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
        (S : anL F.n5),
      HEq S standard.flow →
      ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t hT).w6) (J : Set ℝ) (U : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
        (initial : asT F t hT i A)
        (eta : ℝ), 0 < eta → eta ≤ adu →
      atT F S A eta e initial.chart →
      ∀ G : rH.a6X e (aVT initial),
      ∀ p : (⟨(aVT initial).target,
        (aVT initial).open_target⟩ : Opens (F.slice t).carrier),
      0 ∈ J → ∀ x ∈ F.n5.metric.ball 0 A,
        ‖(G.flow.metric 0).c7
          (rH.atK (aVT initial) p) x‖ ≤ Z := by
  obtain ⟨C, hC, htwo⟩ := jUh.{u} standard lX hA
  obtain ⟨alpha, _halpha, B, oq⟩ := rH.iq0
    standard.flow.base (by simpa only [standard.aNY] using lX)
    (M36.byJ g0 hA.le) 0
  let Z : ℝ := max B 0 + 2
  let adu : ℝ := min (1 / 2) (1 / C)
  have hZ : 0 < Z := by dsimp [Z]; linarith only [le_max_right B 0]
  have aqQ : 0 < adu := lt_min (by norm_num) (one_div_pos.mpr hC)
  refine ⟨Z, adu, hZ, aqQ, min_le_left _ _, ?_⟩
  intro F z5 S hS t hT hn i J U e initial eta jh auU comparison G p hzero x hx
  have a5R : eta ≤ 1 / 2 := auU.trans (min_le_left _ _)
  have iwT : C * eta ≤ 1 := by
    have := (le_div_iff₀ hC).mp (auU.trans (min_le_right _ _))
    nlinarith
  have iJ := (htwo F z5 S hS t hT hn i J U e initial eta jh a5R comparison
    0 hzero aWv x hx).trans iwT
  have hmap : (aVT initial).target ⊆ U := by
    change initial.chart '' F.n5.metric.ball 0 A ⊆ U
    rw [comparison.choose_spec.2.2.2.1]
  rw [← pKi e initial G hmap p 0 hzero hx] at iJ
  have hclosed : x ∈ {y | g0.metric.edist 0 y ≤ ENNReal.ofReal A} := by
    rw [← z5]
    change F.n5.metric.edist 0 x ≤ ENNReal.ofReal A
    change F.n5.metric.edist 0 x < ENNReal.ofReal A at hx
    exact le_of_lt hx
  have hb : ‖(S.metric 0).jd x‖ ≤ B := by
    cases z5
    cases hS
    simpa only [anL.metric, norm_iteratedFDeriv_zero] using
      (oq 0 ⟨le_rfl, aWv⟩ x hclosed).2 0 le_rfl
  have hdiff : ‖(G.flow.metric 0).c7
      (rH.atK (aVT initial) p) x -
        (S.metric 0).jd x‖ ≤ 1 :=
    (norm_fst_le _).trans iJ
  calc
    _ ≤ ‖(G.flow.metric 0).c7
        (rH.atK (aVT initial) p) x -
          (S.metric 0).jd x‖ +
        ‖(S.metric 0).jd x‖ := norm_le_norm_sub_add _ _
    _ ≤ 1 + B := add_le_add hdiff hb
    _ ≤ Z := by dsimp [Z]; linarith only [le_max_left B 0]
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
open M36
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qc M]
  [Qd E M] [Qe (𝓡 3) ∞ M]
  [T3Space M] [SecondCountableTopology M] [Qj M] [Qo M]
  {g : RiemannianMetric 3 M}
theorem pIE (N : d9 g) (q : aZ) {z r : ℝ}
    (hz : -N.epsilon⁻¹ < z) (hright : z + 1 < N.epsilon⁻¹)
    (hr : 0 < r) (bn5 : r ≤ 2 * N.scale) :
    ENNReal.ofReal (r ^ 3 / 432) ≤
      m7 g (g.ball (N.cO (q, z)) r) := by
  have jg := N.iO
  let a := r / (6 * N.scale)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have dTb : a ≤ 1 / 3 := by
    apply (div_le_iff₀ (by positivity : 0 < 6 * N.scale)).mpr
    linarith
  let e := fnd N q z
  have hsource : ew9 a ⊆ e.source := by
    intro p hp
    exact pIZ N hz hright ha dTb hp (right_mem_segment ℝ 0 p)
  have hC : 0 < 2 / N.scale := by positivity
  have z9 := nD.irX
    (RiemannianMetric.aFI 3) g e.toOpenPartialHomeomorph
    (e.contMDiffOn_toFun.of_le (by simp))
    (e.contMDiffOn_invFun.of_le (by simp)) hC
    (fun p hp v => by
      rw [RiemannianMetric.dMG]
      exact xEO N q z hp v)
    (xzY a).measurableSet hsource
  rw [xzZ ha] at z9
  have lZD : (e.toOpenPartialHomeomorph : E → M) = (e : E → M) := rfl
  rw [lZD] at z9
  have hC3 : 0 < (2 / N.scale) ^ 3 := by positivity
  have b8K : (4 * a ^ 3) / (2 / N.scale) ^ 3 = r ^ 3 / 432 := by
    dsimp [a]
    field_simp
    ring
  calc
    ENNReal.ofReal (r ^ 3 / 432) =
        ENNReal.ofReal (4 * a ^ 3) / ENNReal.ofReal ((2 / N.scale) ^ 3) := by
      rw [← ENNReal.ofReal_div_of_pos hC3, b8K]
    _ ≤ m7 g (e '' ew9 a) := by
      apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hC3).ne'
        ENNReal.ofReal_ne_top).mpr
      rw [ENNReal.ofReal_pow hC.le]
      simpa only [mul_comm] using z9
    _ ≤ m7 g (g.ball (N.cO (q, z)) r) :=
      measure_mono (xzF N q hz hright hr bn5)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open Proofs.wI
local notation "E" => cZ
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
noncomputable local instance affw : Qf Bilin :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance affx : Qh ℝ Bilin :=
  ContinuousLinearMap.toNormedSpace
theorem xDE
    (P : aqZ.{u})
    {F : kW.{u}} (ab5 : ai7 F)
    (S : anL F.n5)
    {t : ℝ} {ahL : t ∈ F.lG} [Nonempty (F.slice t).carrier]
    {i : Fin (F.event t ahL).w6} {A eta c d : ℝ}
    (hA : 0 < A) (hc : 0 < c) (hcd : c < d) (hc1 : c < 1)
    {U : Set (F.slice t).carrier}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) (Ico 0 c) U)
    (e' : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) (Ico 0 d) U)
    (initial : asT F t ahL i A)
    (same : ∀ s (hs : s ∈ Ico 0 c) (hs' : s ∈ Ico 0 d) x,
      e'.forward s hs' x = e.forward s hs x)
    (comparison : atT F S A eta e initial.chart) :
    ∃ closed : rJ F (F.slice t) t
        ((F.parameters.h t)⁻¹ ^ 2) (Icc 0 c) U,
      (∀ s (hs : s ∈ Icc 0 c) (hs' : s ∈ Ico 0 d) x,
        closed.forward s hs x = e'.forward s hs' x) ∧
      atT F S A eta closed initial.chart := by
  rcases comparison with ⟨bound, hbound, bMt, _htime, himage, yJ⟩
  let q := aVT initial
  have htarget : q.target = U := himage
  have hmap : q.target ⊆ U := le_of_eq htarget
  have hU : IsOpen U := htarget ▸ q.open_target
  obtain ⟨G⟩ := rH.jNH P ab5 e' hU (hc.trans hcd) q hmap
  have hzero : (0 : E) ∈ q.source := by
    change F.n5.metric.edist 0 0 < ENNReal.ofReal A
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr hA
  let p : (⟨q.target, q.open_target⟩ : Opens (F.slice t).carrier) :=
    ⟨q 0, q.map_source hzero⟩
  let chart := rH.atK q p
  let B : ℝ × E → Bilin := fun z => (G.flow.metric z.1).c7 chart z.2
  let energy : ℝ → E → ℝ := fun s x => aYV
    (S.metric s) (S.connection s) (fun y v => B (s, y) (v 0) (v 1)) ⌊eta⁻¹⌋₊ x
  have pLF (s : ℝ) (hs : s ∈ Ico 0 c) (x : E)
      (hx : x ∈ F.n5.metric.ball 0 A) : energy s x ≤ bound := by
    have hs' : s ∈ Ico 0 d := ⟨hs.1, hs.2.trans hcd⟩
    have yI : e'.forward s hs' = e.forward s hs := funext (same s hs hs')
    have yA := G.poL hmap p s hs' hx
      (S.metric s) (S.connection s) ⌊eta⁻¹⌋₊
    change energy s x = aYV (S.metric s) (S.connection s)
      (fun y v => e'.abL s hs' (initial.chart y)
        (mfderiv (𝓡 3) (𝓡 3) initial.chart y (v 0))
        (mfderiv (𝓡 3) (𝓡 3) initial.chart y (v 1))) ⌊eta⁻¹⌋₊ x at yA
    rw [yA]
    have hinner : e'.abL s hs' = e.abL s hs := by
      funext y v w
      unfold rJ.abL
      rw [yI]
    rw [hinner]
    exact yJ s hs x hx
  have xHZ (x : E) (hx : x ∈ F.n5.metric.ball 0 A) :
      energy c x ≤ bound := by
    have hcont : ContinuousAt (fun s => energy s x) c :=
      xGl S G.flow hc hcd (by rwa [bMt])
        q.open_source chart (rH.ebk q p) ⌊eta⁻¹⌋₊ hx
    apply le_of_tendsto (x := 𝓝[<] c) (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsLT hc] with s hs
    exact pLF s ⟨hs.1.le, hs.2⟩ x hx
  have hclosed : Icc 0 c ⊆ Ico 0 d := fun _ hs => ⟨hs.1, hs.2.trans_lt hcd⟩
  let closed := e'.restrict hclosed ordConnected_Icc (Subset.rfl : U ⊆ U)
  refine ⟨closed, fun _ _ _ _ => rfl, ?_⟩
  apply rH.wJn S closed initial.chart
    q.open_source (Subset.rfl : F.n5.metric.ball 0 A ⊆ q.source)
    B bound hbound bMt
  · intro s hs
    rw [bMt]
    exact ⟨hs.1, hs.2.trans_lt hc1⟩
  · exact himage
  · intro s hs y hy v w
    exact G.lL6 hmap p s (hclosed hs) hy v w
  · intro s hs x hx
    change energy s x ≤ bound
    rcases hs.2.eq_or_lt with hsc | hsc
    · subst s
      exact xHZ x hx
    · exact pLF s ⟨hs.1, hsc⟩ x hx
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem xGy
    (P : aqZ.{u})
    {F : kW.{u}} (ab5 : ai7 F)
    {t : ℝ} {J : Set ℝ} {U : Set (F.slice t).carrier}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
    (hU : IsOpen U)
    (f : Qi (𝓡 3) (𝓡 3) cZ (F.slice t).carrier ∞)
    (hmap : f.target ⊆ U) (G : rH.a6X e f)
    (cQ : (F.parameters.h t) ^ 2 ≤ 1) {K : ℝ}
    (hscalar : ∀ s (hs : s ∈ J) x, x ∈ U →
      (F.parameters.h t) ^ 2 *
        (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
          (e.forward s hs x) ≤ K) :
    ∀ s ∈ J, ∀ y, (G.flow.connection s).iQ y ≤
      13 * max K (Real.exp 4) := by
  intro s hs y
  have htime : t + s / ((F.parameters.h t)⁻¹ ^ 2) ∈ F.vO :=
    e.afN (mem_image_of_mem _ hs)
  have hbound := ab5.wKk P htime cQ
    (rH.a4x e f s hs y) (hscalar s hs y.1 (hmap y.2))
  rw [G.dyg hU hmap s hs y]
  simpa only [inv_pow, div_inv_eq_mul, mul_comm] using hbound
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped BigOperators
namespace PoincareMT.je
local notation "Mat" => EuclideanSpace ℝ (Fin 3 × Fin 3)
local notation "Arr" => EuclideanSpace ℝ (Fin 4 → Fin 3)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
private def pKB : (Fin 4 → Fin 3) ≃ ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) where
  toFun a := ((a 0, a 1), (a 2, a 3))
  invFun p := ![p.1.1, p.1.2, p.2.1, p.2.2]
  left_inv a := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨⟨i, j⟩, ⟨k, l⟩⟩; rfl
private noncomputable def dFb (K L : Mat) (sigma : Equiv.Perm (Fin 4)) : Arr :=
  WithLp.toLp 2 (fun a => K (a (sigma 0), a (sigma 1)) * L (a (sigma 2), a (sigma 3)))
private theorem pKC (K L : Mat) (sigma : Equiv.Perm (Fin 4)) :
    ‖dFb K L sigma‖ = ‖K‖ * ‖L‖ := by
  let e := (Equiv.arrowCongr sigma.symm (Equiv.refl (Fin 3))).trans pKB
  have h := fm9 e (fun p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) =>
    K p.1 * L p.2)
  have hn := xye (fun p => K p) (fun p => L p)
  exact h.trans hn
private theorem lZx (K L : Mat) (sigma : Equiv.Perm (Fin 4)) :
    ‖dFb K K sigma - dFb L L sigma‖ ≤
      ‖K - L‖ * (‖K‖ + ‖L‖) := by
  have heq : dFb K K sigma - dFb L L sigma =
      dFb (K - L) K sigma + dFb L (K - L) sigma := by
    ext a
    simp only [dFb, PiLp.sub_apply, PiLp.add_apply]
    ring
  rw [heq]
  calc
    _ ≤ ‖dFb (K - L) K sigma‖ +
        ‖dFb L (K - L) sigma‖ := norm_add_le _ _
    _ = _ := by rw [pKC, pKC]; ring
private def jUi : Equiv.Perm (Fin 4) where
  toFun i := ![0, 3, 1, 2] i
  invFun i := ![0, 2, 3, 1] i
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
noncomputable def cnH (K : Mat) : Arr :=
  WithLp.toLp 2 (fun a =>
    (K (a 0, a 3) * K (a 1, a 2) + K (a 0, a 2) * K (a 1, a 3)) / 2 -
      K (a 0, a 1) * K (a 2, a 3))
theorem xEi (K L : Mat) :
    ‖cnH K - cnH L‖ ≤
      2 * ‖K - L‖ * (‖K‖ + ‖L‖) := by
  let D (sigma : Equiv.Perm (Fin 4)) :=
    dFb K K sigma - dFb L L sigma
  have heq : cnH K - cnH L =
      (1 / 2 : ℝ) • D jUi +
        (1 / 2 : ℝ) • D (Equiv.swap 1 2) - D (Equiv.refl _) := by
    ext a
    simp only [cnH, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, D, dFb]
    norm_num [jUi, Equiv.swap_apply_def, Matrix.cons_val_two,
      Matrix.cons_val_three, Fin.ext_iff]
    ring
  rw [heq]
  have h1 := lZx K L jUi
  have h2 := lZx K L (Equiv.swap 1 2)
  have h3 := lZx K L (Equiv.refl _)
  have hn := (norm_sub_le ((1 / 2 : ℝ) • D jUi +
      (1 / 2 : ℝ) • D (Equiv.swap 1 2)) (D (Equiv.refl _))).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hn
  dsimp only [D] at hn
  linarith
set_option maxRecDepth 4096 in
theorem xEj :
    ‖cnH (a1X (ContinuousLinearMap.id ℝ E₃))‖ = 3 := by
  let T := cnH (a1X (ContinuousLinearMap.id ℝ E₃))
  have hI (i j : Fin 3) :
      a1X (ContinuousLinearMap.id ℝ E₃) (i, j) =
        if i = j then 1 else 0 := by
    simp [a1X, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]
  have hT (i j k l : Fin 3) : T ![i, j, k, l] =
      ((if i = l then 1 else 0) * (if j = k then 1 else 0) +
        (if i = k then 1 else 0) * (if j = l then 1 else 0)) / 2 -
      (if i = j then 1 else 0) * (if k = l then 1 else 0) := by
    simp only [T, cnH, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, hI]
    rfl
  have hs : ‖T‖ ^ 2 = 9 := by
    change ‖(WithLp.toLp 2 (fun a => T a) : Arr)‖ ^ 2 = 9
    rw [dqG]
    calc
      _ = ∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (T ![p.1.1, p.1.2, p.2.1, p.2.2]) ^ 2 := by
        symm
        exact pKB.symm.sum_comp (fun a => T a ^ 2)
      _ = 9 := by
        simp only [Fintype.sum_prod_type, hT]
        have h02 : (0 : Fin 3) ≠ 2 := by decide
        have h12 : (1 : Fin 3) ≠ 2 := by decide
        have h21 : (2 : Fin 3) ≠ 1 := by decide
        norm_num [Fin.sum_univ_succ, h02, h12, h21]
  change ‖T‖ = 3
  nlinarith [norm_nonneg T]
theorem xEk (K : Mat) :
    ‖cnH K‖ ≤ 3 +
      2 * ‖K - a1X (ContinuousLinearMap.id ℝ E₃)‖ *
        (‖K‖ + Real.sqrt 3) := by
  have h := xEi K
    (a1X (ContinuousLinearMap.id ℝ E₃))
  rw [xyh] at h
  have ht := norm_le_insert' (cnH K)
    (cnH (a1X (ContinuousLinearMap.id ℝ E₃)))
  rw [xEj] at ht
  linarith
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
private theorem pLh (v : E₃) :
    Qg (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞
      (fun x : E₃ => Bundle.TotalSpace.mk' E₃ x (E := Qb (𝓡 3)) v) univ := by
  intro x _
  apply ContMDiffAt.contMDiffWithinAt
  rw [Bundle.contMDiffAt_totalSpace]
  exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := v)⟩
private theorem xGQ {r : ℕ}
    (T : r6 3 E₃ r) (hT : vX T)
    (x : E₃) (a : Fin r → Fin 3) (i : Fin r) (v : E₃) :
    T x (Function.update (fun j => EuclideanSpace.basisFun (Fin 3) ℝ (a j)) i v) =
      ∑ k, v k * T x (fun j => EuclideanSpace.basisFun (Fin 3) ℝ
        (Function.update a i k j)) := by
  classical
  obtain ⟨A, hA⟩ := hT.1 x
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hrec : (∑ k, v k • b k) = v := by
    simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr v
  rw [hA]
  conv_lhs => rw [← hrec]
  rw [A.map_update_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [A.map_update_smul]
  simp only [smul_eq_mul]
  congr 1
  rw [hA]
  congr 1
  funext j
  by_cases hji : j = i <;> simp [hji, b]
theorem xGR
    {g : RiemannianMetric 3 E₃} (D : aO g) {r : ℕ}
    (T : r6 3 E₃ r) (hT : vX T)
    (x : E₃) (a : Fin (r + 1) → Fin 3) :
    D.j7 T x (fun j => EuclideanSpace.basisFun (Fin 3) ℝ (a j)) =
      fderiv ℝ (fun y => T y (fun j => EuclideanSpace.basisFun (Fin 3) ℝ (a j.succ)))
        x (EuclideanSpace.basisFun (Fin 3) ℝ (a 0)) -
      ∑ i : Fin r, ∑ k : Fin 3,
        (D.aeZ (EuclideanSpace.basisFun (Fin 3) ℝ (a 0))
          (EuclideanSpace.basisFun (Fin 3) ℝ (a i.succ)) x) k *
        T x (fun j => EuclideanSpace.basisFun (Fin 3) ℝ
          (Function.update (fun l => a l.succ) i k j)) := by
  let X : Fin (r + 1) → (y : E₃) → Qb (𝓡 3) y :=
    fun j _ => EuclideanSpace.basisFun (Fin 3) ℝ (a j)
  have hX : ∀ j, Qg (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ (T% (X j)) univ :=
    fun j => pLh _
  have h := M04.bWh D hT isOpen_univ hX (mem_univ x)
  rw [← h]
  unfold M04.aHm
  simp only [X, mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact xGQ T hT x (fun j => a j.succ) i _
theorem xGS
    (u : ℝ) (hu : u < 1) (D : aO (lN.ayN u hu))
    (q : aZ) {r : ℕ}
    (T : r6 3 E₃ r) (hT : vX T)
    (x : E₃) (a : Fin (r + 1) → Fin 3) :
    D.j7 T x (fun j => EuclideanSpace.basisFun (Fin 3) ℝ (a j)) =
      fderiv ℝ (fun y => T y (fun j => EuclideanSpace.basisFun (Fin 3) ℝ (a j.succ)))
        x (EuclideanSpace.basisFun (Fin 3) ℝ (a 0)) -
      ∑ i : Fin r, ∑ k : Fin 3,
        akc u (chartAt (Qa ℝ (Fin 2)) q)
          (lN.wP x) k (a 0) (a i.succ) *
        T x (fun j => EuclideanSpace.basisFun (Fin 3) ℝ
          (Function.update (fun l => a l.succ) i k j)) := by
  rw [xGR D T hT]
  simp only [lN.lRV u hu D q]
theorem pJ0
    (u : ℝ) (hu : u < 1) (D : aO (lN.ayN u hu))
    (q : aZ) {r : ℕ}
    (T : r6 3 E₃ r) (hT : vX T)
    (x : E₃) (a : Fin (r + 1) → Fin 3) :
    D.j7 T x (fun j => EuclideanSpace.basisFun (Fin 3) ℝ (a j)) =
      awk u (chartAt (Qa ℝ (Fin 2)) q)
        (fun p b => T (lN.wP.symm p)
          (fun j => EuclideanSpace.basisFun (Fin 3) ℝ (b j)))
        (lN.wP x) a := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let f : E₃ → ℝ := fun y => T y (fun j => b (a j.succ))
  have hf : DifferentiableAt ℝ f x := by
    have hs := hT.2 univ isOpen_univ (fun j _ => b (a j.succ))
      (fun j => pLh _)
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((hs.contMDiffAt (by simp)).mdifferentiableAt (by simp))
  have hfc : DifferentiableAt ℝ f
      (lN.wP.symm (lN.wP x)) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hf
  have hc := hfc.hasFDerivAt.comp (lN.wP x)
    lN.wP.symm.hasFDerivAt
  have hd := congrArg (fun L : n6 →L[ℝ] ℝ =>
    L (lN.wP (b (a 0)))) hc.fderiv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] at hd
  have hder :
      fderiv ℝ (fun p => f (lN.wP.symm p))
        (lN.wP x) (oK (a 0)) =
      fderiv ℝ f x (b (a 0)) := by
    simpa only [b, Function.comp_def, lN.cTh] using hd
  rw [xGS u hu D q T hT]
  unfold awk
  dsimp only
  rw [hder]
  simp only [f, b]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  exact (congrArg (fun y : E₃ => T y (fun j => EuclideanSpace.basisFun (Fin 3) ℝ
    (Function.update (fun l => a l.succ) i k j)))
    (lN.wP.symm_apply_apply x)).symm
theorem lZw
    {g : RiemannianMetric 3 E₃} (D : aO g) {r : ℕ}
    (T : r6 3 E₃ r) (hT : vX T)
    (k : ℕ) : vX (D.aaC T k) := by
  induction k with
  | zero => exact hT
  | succ k ih => exact M04.aBA D ih
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped BigOperators
namespace PoincareMT.je
local notation "V" => EuclideanSpace ℝ (Fin 3)
theorem pLb (L : V →L[ℝ] V) :
    ‖a1X (ContinuousLinearMap.adjoint L)‖ =
      ‖a1X L‖ := by
  have heq : a1X (ContinuousLinearMap.adjoint L) =
      WithLp.toLp 2 (fun p : Fin 3 × Fin 3 => a1X L (p.2, p.1)) := by
    ext p
    simp only [a1X, WithLp.ofLp_toLp,
      ContinuousLinearMap.adjoint_inner_right]
    exact real_inner_comm _ _
  rw [heq]
  exact fm9 (Equiv.prodComm (Fin 3) (Fin 3)) (a1X L)
theorem xGm (K L : V →L[ℝ] V) :
    ‖a1X (K.comp L)‖ ≤ ‖L‖ * ‖a1X K‖ := by
  rw [← pLb (K.comp L), ContinuousLinearMap.adjoint_comp]
  calc
    _ ≤ ‖ContinuousLinearMap.adjoint L‖ *
        ‖a1X (ContinuousLinearMap.adjoint K)‖ :=
      lX9 _ _
    _ = _ := by rw [LinearIsometryEquiv.norm_map, pLb]
theorem xCJ
    {A : V → (V →L[ℝ] V)} {x v : V}
    (hA : DifferentiableAt ℝ A x) (hi : (A x).IsInvertible) :
    ‖a1X (fderiv ℝ (fun y => (A y).inverse) x v)‖ ≤
      ‖(A x).inverse‖ ^ 2 * ‖a1X (fderiv ℝ A x v)‖ := by
  rw [iv7 A hA hi v, pIz, norm_neg]
  calc
    _ ≤ ‖(A x).inverse‖ *
        ‖a1X ((fderiv ℝ A x v).comp (A x).inverse)‖ :=
      lX9 _ _
    _ ≤ ‖(A x).inverse‖ *
        (‖(A x).inverse‖ * ‖a1X (fderiv ℝ A x v)‖) :=
      mul_le_mul_of_nonneg_left (xGm _ _)
        (norm_nonneg _)
    _ = _ := by ring
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open aaI Proofs.wI
noncomputable local instance afeV :
    Qf (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afeW : Qh ℝ (aaT 3) :=
  ContinuousLinearMap.toNormedSpace
theorem lXl {g0 : k5}
    (standard : agj g0) {theta A : ℝ}
    (lX : theta < 1) (hA : 0 < A) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
        (S : anL F.n5),
      HEq S standard.flow →
      ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t hT).w6) (J : Set ℝ) (U : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
        (initial : asT F t hT i A)
        (eta : ℝ), 0 < eta → eta ≤ 1 / ((m : ℝ) + 1) →
      atT F S A eta e initial.chart →
      ∀ (s : ℝ) (hs : s ∈ J), s ≤ theta →
      ∀ x ∈ F.n5.metric.ball 0 A, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (a6Z e initial.chart s hs) x -
          iteratedFDeriv ℝ j (S.metric s).jd x‖ ≤ C * eta := by
  obtain ⟨C, hC, hbound⟩ := xES standard.flow
    (by simpa only [standard.aNY] using lX)
    (M36.byJ g0 hA.le) m
  refine ⟨C, hC, ?_⟩
  intro F z5 S hS t hT hn i J U e initial eta jh eVc comparison s hs hst x hx j hj
  have htime : s ∈ Icc 0 theta := ⟨(comparison.choose_spec.2.2.1 s hs).1, hst⟩
  have nQ : m ≤ ⌊eta⁻¹⌋₊ := by
    apply Nat.le_floor
    have ad7 := (le_div_iff₀ (by positivity : 0 < (m : ℝ) + 1)).mp eVc
    have h := (le_div_iff₀ jh).mpr (show (m : ℝ) * eta ≤ 1 by nlinarith)
    simpa only [one_div] using h
  have hV : IsOpen (F.n5.metric.ball 0 A) :=
    (aVT initial).open_source
  have himage : initial.chart '' F.n5.metric.ball 0 A = U :=
    comparison.choose_spec.2.2.2.1
  have hU : IsOpen U := himage ▸ (aVT initial).open_target
  have hmap : MapsTo initial.chart (F.n5.metric.ball 0 A) U := by
    intro y hy
    exact himage ▸ mem_image_of_mem initial.chart hy
  have hsmooth := ivP e hU hV initial.a4n hmap s hs
  have hclosed : x ∈ {y | g0.metric.edist 0 y ≤ ENNReal.ofReal A} := by
    rw [← z5]
    change F.n5.metric.edist 0 x ≤ ENNReal.ofReal A
    change F.n5.metric.edist 0 x < ENNReal.ofReal A at hx
    exact hx.le
  have hnorm (k : ℕ) (hk : k ≤ m) :=
    (lZE e initial.chart comparison jh s hs hx
      (hk.trans nQ)).le
  cases z5
  cases hS
  exact hbound s htime _ hV _ hsmooth x hclosed hx eta jh.le hnorm j hj
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open aaI Proofs.wI
noncomputable local instance affl : Qf (aaT 3) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance affm : Qh ℝ (aaT 3) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance affn : Qf (afh 3) :=
  Prod.normedAddCommGroup
noncomputable local instance affo : Qh ℝ (afh 3) :=
  Prod.normedSpace
theorem xGt {g0 : k5}
    (standard : agj g0) {theta : ℝ}
    (aWv : 0 ≤ theta) (lX : theta < 1) (A0 : ℝ) :
    ∃ A : ℝ, 0 < A ∧ A0 < A ∧ ∃ length : ℝ, ∃ center : cZ,
      ∃ N : ah5 length center, ∃ delta : ℝ, 0 < delta ∧
        (∀ z : aZ, rH.ah5.azv N z ∈ g0.metric.ball 0 A) ∧
        ∀ s ∈ Icc 0 theta, ∀ z : aZ, ∀ J : afh 3,
          ‖J - aax (standard.flow.metric s).jd
            (rH.ah5.azv N z)‖ ≤ delta →
          (z, J) ∈ rH.dpQ
            (rH.ah5.azv N) (1 / 4) := by
  obtain ⟨length, center, N, delta, hdelta, aby⟩ :=
    rH.jNQ standard aWv lX
  obtain ⟨A, hA, hA0, hball⟩ := rH.ah5.wH3 N g0 A0
  exact ⟨A, hA, hA0, length, center, N, delta, hdelta, hball, aby⟩
theorem xGw {g0 : k5}
    (standard : agj g0) {theta A : ℝ}
    (lX : theta < 1) (hA : 0 < A)
    {length : ℝ} {center : cZ} (N : ah5 length center)
    (hball : ∀ z : aZ, rH.ah5.azv N z ∈ g0.metric.ball 0 A)
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ adu : ℝ, 0 < adu ∧ adu ≤ 1 / 2 ∧
      ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
        (S : anL F.n5),
      HEq S standard.flow →
      ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t hT).w6) (c : ℝ), 0 < c → c ≤ theta →
      ∀ (U : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) (Ico 0 c) U)
        (initial : asT F t hT i A)
        (eta : ℝ), 0 < eta → eta ≤ adu →
      atT F S A eta e initial.chart →
      ∀ G : rH.a6X e (aVT initial),
      ∀ p : (⟨(aVT initial).target,
        (aVT initial).open_target⟩ : Opens (F.slice t).carrier),
      ∃ s0 : ℝ, s0 < c ∧ ∀ s ∈ Ico 0 c, s0 ≤ s → ∀ z : aZ,
        ‖aax ((G.flow.metric s).c7
            (rH.atK (aVT initial) p))
            (rH.ah5.azv N z) -
          aax (S.metric c).jd
            (rH.ah5.azv N z)‖ ≤ delta := by
  obtain ⟨C, hC, htwo⟩ := jUh.{u} standard lX hA
  let adu : ℝ := min (1 / 2) (delta / (2 * C))
  have aqQ : 0 < adu := lt_min (by norm_num) (div_pos hdelta (by positivity))
  refine ⟨adu, aqQ, min_le_left _ _, ?_⟩
  intro F z5 S hS t hT hn i c hc bBR U e initial eta jh auU comparison G p
  have a5R : eta ≤ 1 / 2 := auU.trans (min_le_left _ _)
  have iwT : C * eta ≤ delta / 2 := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp
      (auU.trans (min_le_right _ _))
    nlinarith
  have hmap : (aVT initial).target ⊆ U := by
    change initial.chart '' F.n5.metric.ball 0 A ⊆ U
    rw [comparison.choose_spec.2.2.2.1]
  have iJ (s : ℝ) (hs : s ∈ Ico 0 c) (z : aZ) :
      ‖aax ((G.flow.metric s).c7
          (rH.atK (aVT initial) p))
          (rH.ah5.azv N z) -
        aax (S.metric s).jd
          (rH.ah5.azv N z)‖ ≤ delta / 2 := by
    have hz : rH.ah5.azv N z ∈ F.n5.metric.ball 0 A := by
      rw [z5]
      exact hball z
    rw [pKi e initial G hmap p s hs hz]
    exact (htwo F z5 S hS t hT hn i (Ico 0 c) U e initial eta jh a5R comparison
      s hs (hs.2.le.trans bBR) _ hz).trans iwT
  cases z5
  cases hS
  exact rH.poJ standard lX N hdelta hc bBR
    (fun s => (G.flow.metric s).c7
      (rH.atK (aVT initial) p)) iJ
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped BigOperators
namespace PoincareMT.je
variable {ι : Type*} [Fintype ι]
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem pKR (f : ι → E₃) :
    ‖(WithLp.toLp 2 (fun p : ι × Fin 3 => f p.1 p.2) :
      Qa ℝ (ι × Fin 3))‖ ^ 2 = ∑ i, ‖f i‖ ^ 2 := by
  rw [dqG, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  exact (dqG (fun j => f i j)).symm
theorem xDY (L : E₃ →L[ℝ] E₃) (f : ι → E₃) :
    ‖(WithLp.toLp 2 (fun p : ι × Fin 3 => L (f p.1) p.2) :
      Qa ℝ (ι × Fin 3))‖ ≤
      ‖L‖ * ‖(WithLp.toLp 2 (fun p : ι × Fin 3 => f p.1 p.2) :
        Qa ℝ (ι × Fin 3))‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, pKR (fun i => L (f i)),
    pKR f, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg L) (norm_nonneg (f i)))).mpr (L.le_opNorm (f i))
  simpa only [mul_pow] using h
theorem jTY (f g : ι → ℝ) :
    |∑ i, f i * g i| ≤
      ‖(WithLp.toLp 2 f : Qa ℝ ι)‖ *
        ‖(WithLp.toLp 2 g : Qa ℝ ι)‖ := by
  simpa only [PiLp.inner_apply, Real.inner_apply] using
    abs_real_inner_le_norm (WithLp.toLp 2 f : Qa ℝ ι)
      (WithLp.toLp 2 g : Qa ℝ ι)
theorem xCY (T : ι → Fin 3 → Fin 3 → ℝ) :
    ‖(WithLp.toLp 2 (fun a => ∑ i, T a i i) : Qa ℝ ι)‖ ≤
      Real.sqrt 3 * ‖(WithLp.toLp 2 (fun p : ι × (Fin 3 × Fin 3) => T p.1 p.2.1 p.2.2) :
        Qa ℝ (ι × (Fin 3 × Fin 3)))‖ := by
  classical
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    dqG, dqG]
  simp only [Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin 3 => (1 : ℝ)) (fun i => T a i i)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, mul_one] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 3))
  apply Finset.sum_le_sum
  intro i _
  exact Finset.single_le_sum (fun j _ => sq_nonneg (T a i j)) (Finset.mem_univ i)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.je
theorem xBC
    (h04 : kD.{u})
    {F : kW.{u}} {W : al9 F}
    (H : apc W) {t : ℝ} (ht : t ∈ H.generalized.interval)
    {x : (H.generalized.slice t).carrier} {A : ℝ}
    (h : bhI (F.metric t) (F.connection t)
      (H.history.forward t ht x) A) :
    bhI (H.generalized.metric t)
      (H.generalized.connection t) x A := by
  have hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (H.history.forward t ht) := by
    intro y
    exact (lVw H t ht).isLocalDiffeomorphAt
      (𝓡 3) (𝓡 3) ∞ (mem_univ y)
  exact aKp.pES
    (H.generalized.connection t) (F.connection t)
    (h04.acO 3 (F.slice t).carrier (F.metric t) (F.connection t)) hf
    (fun y v w => (H.history.amg t ht y v w).symm) h
noncomputable def xBD (G : uO.{u})
    (b : G.alS) (t : ℝ) (ht : t ∈ (G.box b).interval) :
    Qi (𝓡 3) (𝓡 3)
      (G.box b).carrier.carrier (G.slice t).carrier ∞ where
  toFun := (G.box b).forward t ht
  invFun := (G.box b).inverse t ht
  source := univ
  target := range ((G.box b).forward t ht)
  map_source' x _ := mem_range_self x
  map_target' _ _ := mem_univ _
  left_inv' x _ := (G.box b).tA t ht x
  right_inv' _ hx := (G.box b).z7 t ht hx
  open_source := isOpen_univ
  open_target := ((G.box b).az5 t ht).isOpen_range
  contMDiffOn_toFun := ((G.box b).aa6 t ht).contMDiffOn
  contMDiffOn_invFun := (G.box b).yF t ht
theorem xBE (G : uO.{u})
    (b : G.alS) (t : ℝ) (ht : t ∈ (G.box b).interval)
    (x : (G.box b).carrier.carrier) :
    ((G.box b).flow.connection t).aF x =
      G.scalar ⟨t, (G.box b).forward t ht x⟩ := by
  exact ((G.box b).flow.connection t).av9
    (G.connection t) isOpen_univ ((G.box b).aa6 t ht).contMDiffOn
    (fun y _hy v w => ((G.box b).amg t ht y v w).symm) (mem_univ x)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem xAK
    {F : kW.{u}} {C : l5.{u}}
    {T origin Q q b : ℝ} {U V : Set C.carrier}
    (E : rJ F C origin Q (Icc b 0) U)
    (old : rJ F C T q (Ioo (-1 : ℝ) 0) V)
    (hb : b ≤ 0) (hUV : U ⊆ V)
    (lB : ∀ s : ℝ, origin + s / Q = T + (-1 / 2 + s / (Q / q)) / q)
    (yP : ∀ x ∈ U,
      (⟨origin + 0 / Q, E.forward 0 ⟨hb, le_rfl⟩ x⟩ : Σ t, (F.slice t).carrier) =
        ⟨T + (-1 / 2) / q, old.forward (-1 / 2) (by norm_num) x⟩) :
    let H := Q / q
    let left := -1 / 2 + b / H
    let psi := fun v : ℝ => H * (v + 1 / 2)
    ∃ hmem : MapsTo psi (Icc left (-1 / 2)) (Icc b 0),
      ∃ D : rJ F C T q (Icc left (-1 / 2)) U,
        (∀ v (hv : v ∈ Icc left (-1 / 2)) (x : C.carrier),
          (⟨T + v / q, D.forward v hv x⟩ : Σ t, (F.slice t).carrier) =
            ⟨origin + psi v / Q, E.forward (psi v) (hmem hv) x⟩) ∧
        ∀ v (hv : v ∈ Icc left (-1 / 2)) (z8 : v ∈ Ioo (-1 : ℝ) 0),
          ∀ x ∈ U, D.forward v hv x = old.forward v z8 x := by
  let H := Q / q
  let left := -1 / 2 + b / H
  let psi := fun v : ℝ => H * (v + 1 / 2)
  have hH : 0 < H := div_pos E.iO old.iO
  have hleft : left ≤ -1 / 2 := by
    dsimp only [left]
    exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hb hH.le)
  have xAL : psi left = b := by
    dsimp only [psi, left]
    field_simp [hH.ne']
    ring
  have jvF : psi (-1 / 2) = 0 := by dsimp only [psi]; ring
  have hmono : StrictMono psi := by
    intro s t hst
    exact mul_lt_mul_of_pos_left (by linarith only [hst]) hH
  have hmem : MapsTo psi (Icc left (-1 / 2)) (Icc b 0) := by
    intro v hv
    constructor
    · simpa only [xAL] using hmono.monotone hv.1
    · simpa only [jvF] using hmono.monotone hv.2
  have lYP : ∀ v ∈ Icc left (-1 / 2),
      T + v / q = origin + psi v / Q := by
    intro v _hv
    rw [lB]
    have u7 : -1 / 2 + psi v / (Q / q) = v := by
      change -1 / 2 + psi v / H = v
      dsimp only [psi]
      rw [mul_div_cancel_left₀ _ hH.ne']
      ring
    rw [u7]
  let D := Proofs.je.bm9 E old.iO ordConnected_Icc
    psi hmem (hmono.strictMonoOn _) lYP
  have yA (v : ℝ) (hv : v ∈ Icc left (-1 / 2)) (x : C.carrier) :
      (⟨T + v / q, D.forward v hv x⟩ : Σ t, (F.slice t).carrier) =
        ⟨origin + psi v / Q, E.forward (psi v) (hmem hv) x⟩ := by
    apply Sigma.ext (lYP v hv)
    exact Proofs.je.bo7 E old.iO ordConnected_Icc
      psi hmem (hmono.strictMonoOn _) lYP v hv x
  have htop : (-1 / 2 : ℝ) ∈ Icc left (-1 / 2) := ⟨hleft, le_rfl⟩
  have xAM (x : C.carrier) (hx : x ∈ U) :
      D.forward (-1 / 2) htop x = old.forward (-1 / 2) (by norm_num) x := by
    have h := yA (-1 / 2) htop x
    have hzero : ∀ r (hr : r ∈ Icc b 0), r = 0 →
        (⟨origin + r / Q, E.forward r hr x⟩ : Σ t, (F.slice t).carrier) =
          ⟨origin + 0 / Q, E.forward 0 ⟨hb, le_rfl⟩ x⟩ := by
      intro r hr hr0
      subst r
      rfl
    exact eq_of_heq (Sigma.mk.inj
      (h.trans ((hzero _ _ jvF).trans (yP x hx)))).2
  refine ⟨hmem, D, yA, ?_⟩
  intro v hv z8 x hx
  have hD : Icc v (-1 / 2) ⊆ Icc left (-1 / 2) :=
    fun _ ht => ⟨hv.1.trans ht.1, ht.2⟩
  have aFd : Icc v (-1 / 2) ⊆ Ioo (-1 : ℝ) 0 :=
    fun _ ht => ⟨z8.1.trans_le ht.1, ht.2.trans_lt (by norm_num)⟩
  exact lYQ D old hv.2 hD aFd
    x hx x (hUV hx) (xAM x hx)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open aaI
local notation "E" => cZ
local notation "J2" => afh 3
noncomputable local instance afeX : Qf (aaT 3) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afeY : Qh ℝ (aaT 3) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance afeZ : Qf J2 := Prod.normedAddCommGroup
noncomputable local instance afe0 : Qh ℝ J2 := Prod.normedSpace
theorem xFR
    {K : Set J2} (hK : Ql K) (hinv : ∀ J ∈ K, J.1.IsInvertible)
    {mu alpha : ℝ} (aal : 0 < alpha)
    (aby : ∀ J ∈ K, ∀ v : E,
      alpha * ‖v‖ ^ 2 ≤ (rH.bGa J - mu • J.1) v v) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ J ∈ K, ∀ J' : J2, ‖J' - J‖ ≤ delta →
      J'.1.IsInvertible ∧ ∀ v : E,
        mu * J'.1 v v ≤ rH.bGa J' v v := by
  let : FiniteDimensional ℝ (aaT 3) := by infer_instance
  let : FiniteDimensional ℝ (E →L[ℝ] aaT 3) := by infer_instance
  let : FiniteDimensional ℝ (E →L[ℝ] E →L[ℝ] aaT 3) := by infer_instance
  let : FiniteDimensional ℝ J2 := by infer_instance
  let : ProperSpace J2 := FiniteDimensional.proper ℝ J2
  let U : Set J2 := {J | J.1.IsInvertible}
  let F : J2 → aaT 3 := fun J => rH.bGa J - mu • J.1
  have hU : IsOpen U := ebl 3
  have hcont : Qk F U := by
    intro J hJ
    have asQ : ContinuousAt (@rH.bGa 3) J :=
      (rH.fUH hJ).continuousAt
    have d7 : ContinuousAt (fun L : J2 => mu • L.1) J :=
      (continuousAt_fst : ContinuousAt (fun L : J2 => L.1) J).const_smul mu
    exact (asQ.sub d7).continuousWithinAt
  obtain ⟨radius, aao, lU⟩ := hK.exists_cthickening_subset_open hU hinv
  have hcompact : Ql (Metric.cthickening radius K) := hK.cthickening
  have huniform := hcompact.uniformContinuousOn_of_continuous (hcont.mono lU)
  obtain ⟨delta, hdelta, lZ⟩ :=
    Metric.uniformContinuousOn_iff_le.mp huniform (alpha / 2) (by positivity)
  refine ⟨min radius delta, lt_min aao hdelta, ?_⟩
  intro J hJ J' iJ
  have hdist : dist J' J ≤ min radius delta := by simpa only [dist_eq_norm] using iJ
  have hJ' : J' ∈ Metric.cthickening radius K :=
    Metric.mem_cthickening_of_dist_le J' J radius K hJ (hdist.trans (min_le_left _ _))
  have hJK : J ∈ Metric.cthickening radius K :=
    Metric.mem_cthickening_of_dist_le J J radius K hJ (by simpa only [dist_self] using aao.le)
  have hnorm : ‖F J' - F J‖ ≤ alpha / 2 := by
    simpa only [dist_eq_norm] using lZ J' hJ' J hJK (hdist.trans (min_le_right _ _))
  refine ⟨lU hJ', ?_⟩
  intro v
  have zL : |(F J' - F J) v v| ≤ (alpha / 2) * ‖v‖ ^ 2 := by
    calc
      _ ≤ ‖F J' - F J‖ * ‖v‖ * ‖v‖ := (F J' - F J).le_opNorm₂ v v
      _ ≤ (alpha / 2) * ‖v‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  have jG := (abs_le.mp zL).1
  change -((alpha / 2) * ‖v‖ ^ 2) ≤ F J' v v - F J v v at jG
  have oq : alpha * ‖v‖ ^ 2 ≤ F J v v := aby J hJ v
  have mo : 0 ≤ F J' v v := by
    nlinarith only [jG, oq, mul_nonneg aal.le (sq_nonneg ‖v‖)]
  change 0 ≤ rH.bGa J' v v - mu * J'.1 v v at mo
  exact sub_nonneg.mp mo
theorem xDS {g0 : k5}
    (P : bTO.{u} g0) {theta : ℝ} (lX : theta < 1) :
    ∃ mu : ℝ, 0 < mu ∧ ∃ delta : ℝ, 0 < delta ∧
      ∀ s ∈ Icc (0 : ℝ) theta, ∀ J : J2,
        ‖J - aax (P.agW.flow.metric s).jd 0‖ ≤ delta →
        J.1.IsInvertible ∧ ∀ v : E, mu * J.1 v v ≤ rH.bGa J v v := by
  obtain ⟨c, hc, asQ⟩ := xFS P
  have htime : theta < P.agW.flow.base.lifetime := by
    simpa only [P.agW.aNY] using lX
  obtain ⟨ell, hell, B, dSX⟩ :=
    rH.iq0 P.agW.flow.base
      htime (isCompact_singleton (x := (0 : E))) 2
  let mu := c / 12
  let alpha := c * ell / 4
  let jet : ℝ × E → J2 := fun p =>
    aax (P.agW.flow.metric p.1).jd p.2
  let K := jet '' (Icc (0 : ℝ) theta ×ˢ ({0} : Set E))
  have hsub : Icc (0 : ℝ) theta ⊆ Ico 0 P.agW.flow.base.lifetime :=
    fun _ hs => ⟨hs.1, hs.2.trans_lt htime⟩
  have hcont : Qk jet (Icc (0 : ℝ) theta ×ˢ ({0} : Set E)) :=
    (rH.iqV
      (uniqueDiffOn_Ico 0 P.agW.flow.base.lifetime)
      P.agW.flow.base.flow).mono (prod_mono hsub (subset_univ _))
  have hcompact : Ql K :=
    (isCompact_Icc.prod isCompact_singleton).image_of_continuousOn hcont
  have hinv : ∀ J ∈ K, J.1.IsInvertible := by
    rintro _ ⟨p, _hp, rfl⟩
    exact (P.agW.flow.metric p.1).akx p.2
  have aby : ∀ J ∈ K, ∀ v : E,
      alpha * ‖v‖ ^ 2 ≤ (rH.bGa J - mu • J.1) v v := by
    rintro _ ⟨⟨s, x⟩, hs, rfl⟩ v
    have hx : x = 0 := hs.2
    subst x
    have hr := asQ s (hsub hs.1) v
    have he := (dSX s hs.1 0 (mem_singleton 0)).1 v
    change ell * ‖v‖ ^ 2 ≤ (P.agW.flow.metric s).inner 0 v v at he
    change alpha * ‖v‖ ^ 2 ≤
      (rH.bGa (aax
        (P.agW.flow.metric s).jd 0) -
          mu • (P.agW.flow.metric s).jd 0) v v
    rw [rH.iqH (P.agW.flow.connection s)]
    change alpha * ‖v‖ ^ 2 ≤ (P.agW.flow.connection s).e4 0 v v -
      mu * (P.agW.flow.metric s).inner 0 v v
    dsimp only [alpha, mu]
    nlinarith only [hr, mul_le_mul_of_nonneg_left he hc.le]
  obtain ⟨delta, hdelta, hbound⟩ := xFR
    hcompact hinv (show 0 < alpha by dsimp only [alpha]; positivity) aby
  refine ⟨mu, by dsimp only [mu]; positivity, delta, hdelta, ?_⟩
  intro s hs J iJ
  exact hbound (jet (s, 0)) (mem_image_of_mem jet ⟨hs, mem_singleton 0⟩) J iJ
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option synthInstance.maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qj M] [Qo M] [T3Space M] [CompactSpace M]
theorem xud
    (hC : kD.{u}) {a b : ℝ} (F : bY 3 M (Icc a b))
    (t : Icc a b) {C : ℝ}
    (N : aBD (F.metric t.val) (F.connection t.val) C) :
    ∀ᶠ s : Icc a b in 𝓝 t,
      ∃ N' : aBD (F.metric s.val) (F.connection s.val) C,
        N'.carrier = N.carrier ∧ N'.basepoint = N.basepoint := by
  filter_upwards [xue hC F t N,
    xt8 hC F t N] with s b1Q bs4
  exact ⟨{
    an2 := N.an2
    basepoint := N.basepoint
    carrier := N.carrier
    arX := N.arX
    compact := N.compact
    topology := N.topology
    bPk := b1Q.1
    a6h := b1Q.2
    bIJ := bs4.1
    bvH := bs4.2 }, rfl, rfl⟩
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.Proofs.je
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qj M] [Qo M] [T3Space M]
theorem pHh {g : RiemannianMetric 3 M} (N : nJ g) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ y ∈ N.core, B⁻¹ ≤ N.ajj y ∧ N.ajj y ≤ B := by
  obtain ⟨m, hm, b, _, _, jG, hratio⟩ := gHD N
  obtain ⟨o, ho⟩ := N.aA1
  have hoc : o ∈ N.carrier := N.ebs ho
  let B := max 1 (max (b * N.connection.aF o) m⁻¹)
  have hB1 : 1 ≤ B := le_max_left _ _
  have am1 : 0 < B := zero_lt_one.trans_le hB1
  have jDJ : b * N.connection.aF o ≤ B :=
    (le_max_left _ _).trans (le_max_right _ _)
  have xuM : m⁻¹ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hBm : B⁻¹ ≤ m := by
    have h := (inv_le_inv₀ am1 (inv_pos.mpr hm)).mpr xuM
    simpa only [inv_inv] using h
  refine ⟨B, hB1, ?_⟩
  intro y hy
  apply g.lOs N.connection y (N.aOC y hy) hB1
    (N.a28 y hy)
  intro z hz
  have ca6 := N.aZP y hy (subset_closure hz)
  exact ⟨hBm.trans (jG z ca6), (hratio o hoc z ca6).trans jDJ⟩
theorem xuN [CompactSpace M] [SecondCountableTopology M]
    (hC : kD.{u}) {a b : ℝ} (F : bY 3 M (Icc a b))
    (t : Icc a b) (N : nJ (F.metric t.val))
    (aeS : N.connection = F.connection t.val) :
    ∃ b' : ℝ, N.aan⁻¹ < b' ∧
      ∀ᶠ s : Icc a b in 𝓝 t, ∀ y ∈ N.core, ∀ r : ℝ, 0 < r →
        aem (F.metric s.val) (F.connection s.val)
          ((F.metric s.val).ball y r) = r⁻¹ ^ 2 →
        ENNReal.ofReal (b' * r ^ 3) ≤
          m7 (F.metric s.val) ((F.metric s.val).ball y r) := by
  obtain ⟨B, hB1, hrange⟩ := pHh N
  have am1 : 0 < B := zero_lt_one.trans_le hB1
  obtain ⟨b0, hb0, z9⟩ := N.bkV
  have aHi : 0 < N.aan⁻¹ := inv_pos.mpr N.axN
  have fXp : 0 < b0 := aHi.trans hb0
  let b' := (N.aan⁻¹ + b0) / 2
  have hb' : N.aan⁻¹ < b' := by dsimp [b']; linarith
  have lXh : 0 < b' := aHi.trans hb'
  have lXi : b' < b0 := by dsimp [b']; linarith
  let q := b' / b0
  have hq : 0 < q := div_pos lXh fXp
  have hq1 : q < 1 := (div_lt_one fXp).mpr lXi
  have hqb : q * b0 = b' := div_mul_cancel₀ b' fXp.ne'
  obtain ⟨K, hK, m5⟩ := pG6 F
  obtain ⟨Lambda, aA9, oq⟩ := xur
    (b := B) hK.le (inv_pos.mpr am1) hq hq1
  have alq : 0 < Lambda := zero_lt_one.trans aA9
  have bLB := xun hC F t N aeS aA9
  obtain ⟨L, _, acM⟩ := ivE F
  have hE : Continuous (fun s : Icc a b => Real.exp (L * |s.val - t.val|)) :=
    Real.continuous_exp.comp
      (continuous_const.mul ((continuous_subtype_val.sub continuous_const).abs))
  have d7 : ∀ᶠ s : Icc a b in 𝓝 t, Real.exp (L * |s.val - t.val|) < Lambda :=
    hE.continuousAt.eventually (Iio_mem_nhds (by
      simpa only [sub_self, abs_zero, mul_zero, Real.exp_zero] using aA9))
  refine ⟨b', hb', ?_⟩
  filter_upwards [bLB, d7] with s hs dbq
  intro y hy r hr hnorm
  obtain ⟨jTA, xuO⟩ := hs y hy r hr hnorm
  let R := N.ajj y
  have hR : 0 < R := N.aOC y hy
  let u := R / Lambda ^ 2
  have hu : 0 < u := div_pos hR (sq_pos_of_pos alq)
  have huR : u ≤ R := by
    apply (div_le_iff₀ (sq_pos_of_pos alq)).mpr
    have bOR : 1 ≤ Lambda ^ 2 := one_le_pow₀ aA9.le
    nlinarith
  have ahJ : (F.metric t.val).ball y u ⊆ (F.metric s.val).ball y r := by
    intro z hz
    have hdist := ((acM t.val t.property s.val s.property).2.1 y z).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal dbq.le) le_rfl)
    have hstrict := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr alq).ne'
      ENNReal.ofReal_ne_top (show (F.metric t.val).edist y z < ENNReal.ofReal u from hz)
    have ad7 : ENNReal.ofReal Lambda * ENNReal.ofReal u = ENNReal.ofReal (R / Lambda) := by
      rw [← ENNReal.ofReal_mul alq.le]
      congr 1
      dsimp [u]
      field_simp [alq.ne']
    rw [ad7] at hstrict
    have cQ : R / Lambda ≤ r := (div_le_iff₀ alq).mpr (by
      simpa only [R, mul_comm] using xuO)
    exact hdist.trans_lt (hstrict.trans_le (ENNReal.ofReal_le_ofReal cQ))
  have xuP : ∀ z ∈ (F.metric t.val).ball y R, ∀ v : Qb (𝓡 3) z,
      -(((3 : ℝ) - 1) * K) * (F.metric t.val).inner z v v ≤ (F.connection t.val).e4 z v v := by
    intro z _ v
    have hinner : 0 ≤ (F.metric t.val).inner z v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact ((F.metric t.val).pos z v hv).le
    have jG := (abs_le.mp (m5 t.val t.property z v)).1
    nlinarith [mul_nonneg hK.le hinner]
  have hBG := wI.lXj (F.metric t.val) y
    (by norm_num : 1 ≤ 3) hK.le hu huR (N.boL y hy)
    (F.connection t.val) xuP
  rw [← M15.auP (F.metric t.val)] at hBG
  have hden : 0 < RiemannianMetric.akE 3 K R :=
    RiemannianMetric.bl1 (by norm_num : 1 ≤ 3) hK.le hR
  have hnum : 0 < RiemannianMetric.akE 3 K u :=
    RiemannianMetric.bl1 (by norm_num : 1 ≤ 3) hK.le hu
  have hratio := oq R (hrange y hy)
  have xuQ : ENNReal.ofReal (q * Lambda ^ 6 * b0 * R ^ 3) ≤
      m7 (F.metric t.val) ((F.metric t.val).ball y u) := by
    apply (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hratio.le fXp.le)
        (pow_nonneg hR.le 3))).trans
    rw [mul_assoc _ b0 (R ^ 3),
      ENNReal.ofReal_mul (div_pos hnum hden).le, ENNReal.ofReal_div_of_pos hden]
    exact (mul_le_mul' le_rfl (z9 y hy)).trans hBG
  have xuR : m7 (F.metric t.val) ((F.metric t.val).ball y u) ≤
      ENNReal.ofReal Lambda ^ 3 * m7 (F.metric s.val)
        ((F.metric s.val).ball y r) := by
    have h := (acM s.val s.property t.val t.property).2.2 ((F.metric t.val).ball y u)
    rw [abs_sub_comm t.val s.val] at h
    apply h.trans
    exact mul_le_mul' (ENNReal.pow_le_pow_left (ENNReal.ofReal_le_ofReal dbq.le))
      (measure_mono ahJ)
  have aqO := xuQ.trans xuR
  rw [← ENNReal.ofReal_pow alq.le] at aqO
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (pow_pos alq 3)).ne'
    ENNReal.ofReal_ne_top).mp
  have bav : r ^ 3 ≤ Lambda ^ 3 * R ^ 3 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hr.le jTA 3
  have hreal : Lambda ^ 3 * (b' * r ^ 3) ≤ q * Lambda ^ 6 * b0 * R ^ 3 := by
    calc
      _ ≤ Lambda ^ 3 * (b' * (Lambda ^ 3 * R ^ 3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bav lXh.le)
          (pow_nonneg alq.le 3)
      _ = _ := by rw [← hqb]; ring
  calc
    ENNReal.ofReal (Lambda ^ 3) * ENNReal.ofReal (b' * r ^ 3) =
        ENNReal.ofReal (Lambda ^ 3 * (b' * r ^ 3)) :=
      (ENNReal.ofReal_mul (pow_nonneg alq.le 3)).symm
    _ ≤ ENNReal.ofReal (q * Lambda ^ 6 * b0 * R ^ 3) := ENNReal.ofReal_le_ofReal hreal
    _ ≤ _ := aqO
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.Proofs.je
variable {n : ℕ} {M : Type u} {X : Type v} [Qc M] [Qc X]
  [Qd (Qa ℝ (Fin n)) M]
  [Qd (Qa ℝ (Fin n)) X]
  [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ X]
  {J : Set ℝ} {U : Set X}
theorem xt6 (F : bY n M J)
    {f : X → M} (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f)
    (hU : IsOpen U) (Y : Fin 2 → (y : X) → Qb (𝓡 n) y)
    (hY : ∀ i, Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (Y i)) U) :
    Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × X ↦ (F.metric p.1).inner (f p.2)
        (mfderiv (𝓡 n) (𝓡 n) f p.2 (Y 0 p.2))
        (mfderiv (𝓡 n) (𝓡 n) f p.2 (Y 1 p.2))) (J ×ˢ U) := by
  let E := Qa ℝ (Fin n)
  have hZ (i : Fin 2) : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun y ↦ Bundle.TotalSpace.mk' E (f y)
        (mfderiv (𝓡 n) (𝓡 n) f y (Y i y))) U := by
    intro y hy
    exact (((hf y).mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates
      ((hY i).contMDiffAt (hU.mem_nhds hy)) (hf y)).contMDiffWithinAt
  have gsw (i : Fin 2) : Qg (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × X ↦ Bundle.TotalSpace.mk' E (f p.2)
        (mfderiv (𝓡 n) (𝓡 n) f p.2 (Y i p.2))) (J ×ˢ U) :=
    (hZ i).comp contMDiffOn_snd (fun _ hp ↦ hp.2)
  have hmap : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun p : ℝ × X ↦ (p.1, f p.2)) :=
    contMDiff_fst.prodMk (hf.comp contMDiff_snd)
  have hm := F.smooth.comp hmap.contMDiffOn (fun p (hp : p ∈ J ×ˢ U) ↦
    ⟨hp.1, mem_univ (f p.2)⟩)
  intro p hp
  have he : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × X ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (f q.2)
        ((F.metric q.1).inner (f q.2)
          (mfderiv (𝓡 n) (𝓡 n) f q.2 (Y 0 q.2))
          (mfderiv (𝓡 n) (𝓡 n) f q.2 (Y 1 q.2)))) (J ×ˢ U) p :=
    (hm p hp).clm_bundle_apply₂ (gsw 0 p hp) (gsw 1 p hp)
  exact (Bundle.contMDiffWithinAt_totalSpace.mp he).2
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
open wI
theorem lXI
    {F : kW.{u}} {t : ℝ} {hT : t ∈ F.lG}
    [Nonempty (F.slice t).carrier] {i : Fin (F.event t hT).w6}
    {S : anL F.n5} {A eta : ℝ}
    (hA : 0 < A) {J : Set ℝ}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J
      ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)))
    (initial : asT F t hT i A)
    (comparison : atT F S A eta e initial.chart)
    (hzero : (0 : ℝ) ∈ J)
    (hbase : ∀ y ∈ (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t),
      HEq (e.forward 0 hzero y) y)
    (hh : 0 < F.parameters.h t) (jh : 0 < eta) (auU : eta ≤ 1 / 1000)
    {z : cZ} (hz : z ∈ F.n5.metric.ball 0 A) :
    (F.n5.metric.edist 0 z).toReal ≤
      (101 / 100 : ℝ) * (F.parameters.h t)⁻¹ *
        ((F.metric t).edist ((F.event t hT).caps i).tip (initial.chart z)).toReal := by
  let Q := (F.parameters.h t)⁻¹ ^ 2
  have hQ : 0 < Q := sq_pos_of_pos (inv_pos.mpr hh)
  let gQ : RiemannianMetric 3 (F.slice t).carrier := M13.ado (F.metric t) Q hQ
  let q := aVT initial
  have yT : Real.sqrt Q = (F.parameters.h t)⁻¹ := Real.sqrt_sq (inv_pos.mpr hh).le
  have hball : gQ.ball (q 0) A =
      (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t) := by
    have hrad : Real.sqrt Q * (A * F.parameters.h t) = A := by
      rw [yT]
      field_simp
    have h := M13.flW (F.metric t) Q hQ (q 0)
      (A * F.parameters.h t)
    rw [hrad] at h
    exact h.trans (congrArg (fun x => (F.metric t).ball x (A * F.parameters.h t))
      initial.dEb)
  have bmh : (0 : cZ) ∈ q.source := by
    change F.n5.metric.edist 0 0 < ENNReal.ofReal A
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr hA
  have hcover : gQ.ball (q 0) A ⊆ q.target := by
    rw [hball]
    change (F.metric t).ball _ _ ⊆ initial.chart '' F.n5.metric.ball 0 A
    rw [comparison.choose_spec.2.2.2.1]
  have himage : q z ∈ gQ.ball (q 0) A := by
    rw [hball, ← comparison.choose_spec.2.2.2.1]
    exact mem_image_of_mem initial.chart hz
  have hbound (x : cZ) (hx : x ∈ q.source)
      (v : Qb (𝓡 3) x) :
      F.n5.metric.cV x v ≤ (101 / 100 : ℝ) *
        gQ.cV (q x) (mfderiv (𝓡 3) (𝓡 3) q x v) :=
    (xwg e initial comparison hzero hbase hh jh auU
      hx v).2
  have hd := PoincareMT.je.pHJ
    F.n5.metric gQ q.toOpenPartialHomeomorph
    (q.contMDiffOn_toFun.of_le (by simp)) (q.contMDiffOn_invFun.of_le (by simp))
    bmh (by norm_num : (0 : ℝ) < 101 / 100) hcover hbound hz himage
  have jg := M13.b0d (F.metric t) gQ
    (Diffeomorph.refl (𝓡 3) (F.slice t).carrier ∞) Q hQ
    (M13.aNS (F.metric t) Q hQ) (q 0) (q z)
  change gQ.edist (q.toOpenPartialHomeomorph 0)
      (q.toOpenPartialHomeomorph z) = _ at jg
  rw [jg, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), yT] at hd
  have htip : q 0 = ((F.event t hT).caps i).tip := initial.dEb
  rw [htip] at hd
  have hqz : q z = initial.chart z := rfl
  rw [hqz] at hd
  simpa only [mul_assoc] using hd
theorem xwh
    {g0 : k5} (E : agj g0)
    {s : ℝ} (hs : s ∈ Ico 0 E.flow.base.lifetime) (z : cZ) :
    ((E.flow.metric s).edist 0 z).toReal ≤ (g0.metric.edist 0 z).toReal := by
  have hsub : Icc 0 s ⊆ Ico 0 E.flow.base.lifetime :=
    fun _ ht => ⟨ht.1, ht.2.trans_lt hs.2⟩
  have d7 (x : cZ) (v : Qb (𝓡 3) x) :
      (E.flow.metric s).inner x v v ≤ (E.flow.metric 0).inner x v v := by
    have hmono := E.flow.base.flow.irG
      (convex_Icc (0 : ℝ) s) hsub x v (fun t ht =>
        M04.c0D (E.flow.connection t) x
          (E.bk5 t (hsub ht) x) v)
    exact hmono ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
  have hdist := (E.flow.metric 0).bSm
    (E.flow.metric s) contMDiff_id zero_lt_one (fun x v => by
      simpa only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply, one_pow, one_mul]
        using d7 x v) 0 z
  simp only [id_eq, ENNReal.ofReal_one, one_mul] at hdist
  have z5 : E.flow.metric 0 = g0.metric := E.flow.base.aPW
  rw [z5] at hdist
  exact ENNReal.toReal_mono (g0.metric.edist_ne_top 0 z) hdist
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.je
theorem xw1
    {F : kW.{u}} {C : l5.{u}}
    {origin a l : ℝ} {U : Set C.carrier}
    (e : rJ F C origin 1 (Icc a 0) U)
    (ha : a < 0) (hU : IsOpen U) (hne : U.Nonempty)
    (hl : l < origin + a) (hJ : Icc l origin ⊆ F.vO) :
    (∃ d : ℝ, d < a ∧ l ≤ origin + d ∧
      ∃ E : rJ F C origin 1 (Icc d 0) U,
        ∀ s (hs : s ∈ Icc a 0) (hs' : s ∈ Icc d 0) x,
          E.forward s hs' x = e.forward s hs x) ∨
      ∃ hT : origin + a / 1 ∈ F.lG,
        ∀ [Nonempty (F.slice (origin + a / 1)).carrier],
          ∃ i : Fin (F.event (origin + a / 1) hT).w6,
            (e.forward a ⟨le_rfl, ha.le⟩ '' U ∩
              ((F.event (origin + a / 1) hT).caps i).carrier).Nonempty := by
  classical
  have acR : origin + a ∈ F.vO := hJ ⟨hl.le, by linarith only [ha]⟩
  by_cases hT : origin + a / 1 ∈ F.lG
  · obtain ⟨x0, _hx0⟩ := hne
    let : Nonempty (F.slice (origin + a / 1)).carrier :=
      ⟨e.forward a ⟨le_rfl, ha.le⟩ x0⟩
    let event := F.event (origin + a / 1) hT
    by_cases kS : ∃ i : Fin event.w6,
        (e.forward a ⟨le_rfl, ha.le⟩ '' U ∩ (event.caps i).carrier).Nonempty
    · exact Or.inr ⟨hT, fun [_] => kS⟩
    · let chart := (rH.aWD e hU a ⟨le_rfl, ha.le⟩).toOpenPartialHomeomorph
      have hopen : IsOpen (e.forward a ⟨le_rfl, ha.le⟩ '' U) :=
        chart.isOpen_image_of_subset_source hU (Subset.refl U)
      have hret : e.forward a ⟨le_rfl, ha.le⟩ '' U ⊆ interior event.at5 := by
        apply hopen.subset_interior_iff.mpr
        intro z hz
        have hcover : z ∈ event.at5 ∪ (⋃ i, (event.caps i).carrier) := by
          rw [event.b13]
          exact mem_univ z
        apply hcover.resolve_right
        intro hcap
        obtain ⟨i, hi⟩ := mem_iUnion.mp hcap
        exact kS ⟨i, z, hz, hi⟩
      let d := max (l - origin) (event.kQ - origin)
      have hda : d < a := by
        apply max_lt
        · linarith only [hl]
        · have h := event.ag9
          simp only [div_one] at h
          linarith only [h]
      have hld : l ≤ origin + d := by
        have h := le_max_left (l - origin) (event.kQ - origin)
        dsimp only [d]
        linarith only [h]
      have hpre : event.kQ ≤ origin + d / 1 := by
        have h := le_max_right (l - origin) (event.kQ - origin)
        simp only [div_one]
        dsimp only [d]
        linarith only [h]
      obtain ⟨E, hE⟩ := PoincareMT.je.gHc
        e hU ha.le hda hT hpre hret
      exact Or.inl ⟨d, hda, hld, E, hE⟩
  · have hnot : origin + a ∉ F.lG := by simpa only [div_one] using hT
    obtain ⟨c, b, hlc, hca, hab, _hbt, hfree⟩ :=
      rH.gEE F acR hl
        (show origin + a < origin by linarith only [ha]) hnot
    let d := c - origin
    have hda : d < a := by dsimp only [d]; linarith only [hca]
    have hld : l ≤ origin + d := by simpa only [d, add_sub_cancel] using hlc.le
    have htime : Icc (origin + d / 1) (origin + a / 1) ⊆ F.vO := by
      simpa only [div_one, d, add_sub_cancel] using
        (Icc_subset_Icc hlc.le (show origin + a ≤ origin by linarith only [ha])).trans hJ
    have aGM : Disjoint F.lG
        (Ioc (origin + d / 1) (origin + a / 1)) := by
      apply hfree.mono_right
      simp only [div_one, d, add_sub_cancel]
      exact fun _ ht => ⟨ht.1.le, ht.2.trans hab.le⟩
    obtain ⟨E, hE⟩ := wI.fmO
      e hU ha.le hda htime aGM
    exact Or.inl ⟨d, hda, hld, E, hE⟩
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.Proofs.je
variable {M : Type u} {X : Type v} [Qc M] [Qc X]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qd (Qa ℝ (Fin 3)) X]
  [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ X]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 X}
theorem xwP (N : d9 g)
    (f : Qi (𝓡 3) (𝓡 3) M X ∞)
    (hsource : N.carrier ⊆ f.source)
    (d7 : ∀ x ∈ f.source, ∀ v w : Qb (𝓡 3) x,
      g.inner x v w = h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x w)) :
    acF N.epsilon 0 (fun z v w => N.scale⁻¹ ^ 2 *
      oP h (f ∘ N.cO) z v w) := by
  apply N.aj0.close.congr_cylinder
  intro z hz v w
  have bWP : N.cO z ∈ f.source :=
    hsource (N.cCb.map_source ⟨mem_univ _, hz⟩)
  have hNd := ((N.acz z ⟨mem_univ _, hz⟩).contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)).mdifferentiableAt (by simp)
  have hfd := ((f.contMDiffOn _ bWP).contMDiffAt
    (f.open_source.mem_nhds bWP)).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp z hfd hNd
  congr 1
  simp only [oP, hchain, ContinuousLinearMap.comp_apply, Function.comp_apply]
  exact d7 _ bWP _ _
theorem xwQ (N : d9 g)
    (f : Qi (𝓡 3) (𝓡 3) M X ∞)
    (hsource : N.carrier ⊆ f.source)
    (d7 : ∀ x ∈ f.source, ∀ v w : Qb (𝓡 3) x,
      g.inner x v w = h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x w))
    (D : aO h) :
    ∃ E : d9 h, E.epsilon = N.epsilon ∧ E.scale = N.scale ∧
      E.center = f N.center ∧ E.connection = D ∧ E.carrier = f '' N.carrier ∧
      E.lK = f '' N.lK ∧ E.cO = f ∘ N.cO ∧
      ∀ a b : ℝ, -N.epsilon⁻¹ ≤ a → b ≤ N.epsilon⁻¹ →
        E.region a b = f '' N.region a b := by
  have xwR : N.center ∈ N.carrier :=
    N.abQ N.aay
  have iv3 : N.connection.aF N.center = D.aF (f N.center) :=
    N.connection.av9 D f.open_source f.contMDiffOn
      d7 (hsource xwR)
  have hc : N.center ∈ N.cO '' (univ ×ˢ ({0} : Set ℝ)) := by
    rw [← N.amF]
    exact N.aay
  obtain ⟨⟨q, s⟩, ⟨_, hs⟩, hcenter⟩ := hc
  have hs0 : s = 0 := hs
  subst s
  let ep := f.toOpenPartialHomeomorph
  have hep : (ep : M → X) = f := rfl
  have hdom : Ioo (-N.epsilon⁻¹ + (0 : ℝ)) (N.epsilon⁻¹ + 0) ⊆
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by simp only [add_zero, Subset.rfl]
  have wD : N.region (-N.epsilon⁻¹ + (0 : ℝ)) (N.epsilon⁻¹ + 0) ⊆ ep.source :=
    fun _ hx => hsource hx.1
  have hscalar : 0 < D.aF (ep (N.cO (q, 0))) := by
    change 0 < D.aF (f (N.cO (q, 0)))
    rw [hcenter, ← iv3]
    exact N.aiy
  have jg : N.scale = D.aF (ep (N.cO (q, 0))) ^
      (-1 / 2 : ℝ) := by
    change N.scale = D.aF (f (N.cO (q, 0))) ^ (-1 / 2 : ℝ)
    rw [hcenter, ← iv3]
    exact N.aye
  have lZ : acF N.epsilon 0 (fun z v w => N.scale⁻¹ ^ 2 *
      oP h (fun z => ep (N.cO (z.1, z.2 + 0))) z v w) := by
    simpa only [hep, add_zero, Prod.mk.eta, Function.comp_def] using
      xwP N f hsource d7
  let E := N.flX ep f.contMDiffOn f.symm.contMDiffOn
    N.epsilon_pos N.aiJ hdom wD D q N.iO hscalar jg lZ
  have aKF := N.jPR ep f.contMDiffOn f.symm.contMDiffOn
    N.epsilon_pos N.aiJ hdom wD D q N.iO hscalar jg lZ rfl rfl
  refine ⟨E, rfl, rfl, congrArg f hcenter, rfl, aKF.1, aKF.2, ?_, ?_⟩
  · funext z
    change f (N.cO (z.1, z.2 + 0)) = (f ∘ N.cO) z
    simp only [add_zero, Prod.mk.eta, Function.comp_apply]
  · intro a b ha hb
    simpa only [hep, add_zero] using N.jPJ ep f.contMDiffOn f.symm.contMDiffOn
      N.epsilon_pos N.aiJ hdom wD D q N.iO hscalar jg lZ a b ha hb
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem pEz
    {F : kW.{u}}
    {origin a : ℝ} (ha : a ≤ 0)
    (hJ : Icc (origin + a) origin ⊆ F.vO)
    (U : Set (F.slice origin).carrier) (hU : IsOpen U) (hne : U.Nonempty)
    (initial : rJ F (F.slice origin) origin 1 (Icc 0 0) U)
    (z5 : ∀ h x, x ∈ U → HEq (initial.forward 0 h x) x)
    (afW : ∀ c (hc : c ∈ Ioc a 0)
      (e : rJ F (F.slice origin) origin 1 (Icc c 0) U),
      (∀ h x, x ∈ U → HEq (e.forward 0 h x) x) →
      ∀ (hT : origin + c / 1 ∈ F.lG)
        [Nonempty (F.slice (origin + c / 1)).carrier],
        e.forward c ⟨le_rfl, hc.2⟩ '' U ⊆
          interior (F.event (origin + c / 1) hT).at5) :
    ∃ e : rJ F (F.slice origin) origin 1 (Icc a 0) U,
      ∀ h x, x ∈ U → HEq (e.forward 0 h x) x := by
  classical
  let events : Set ℝ := (fun s : ℝ => origin + s / 1) ⁻¹' F.lG
  let Q : ℝ → Prop := fun c =>
    ∃ e : rJ F (F.slice origin) origin 1 (Icc c 0) U,
      ∀ h x, x ∈ U → HEq (e.forward 0 h x) x
  have htime : Icc (origin + a / 1) (origin + 0 / 1) ⊆ F.vO := by
    simpa only [div_one, add_zero] using hJ
  have lB : StrictMono (fun s : ℝ => origin + s / 1) := by
    intro s t hst
    simpa only [div_one, add_comm] using add_lt_add_left hst origin
  have hfinite : (events ∩ Ioc a 0).Finite := by
    have hf := F.chl isCompact_Icc htime
    apply (hf.preimage lB.injective.injOn).subset
    intro s hs
    exact ⟨hs.1, lB.monotone hs.2.1.le, lB.monotone hs.2.2⟩
  apply Proofs.wI.fWW ha hfinite Q ⟨initial, z5⟩
  · intro s hs t ht hst hfree hQt
    rcases lt_or_eq_of_le hst with hst | rfl
    · obtain ⟨e, he⟩ := hQt
      have cQ : Icc (origin + s / 1) (origin + t / 1) ⊆ F.vO := by
        intro z hz
        exact htime ⟨(lB.monotone hs.1).trans hz.1,
          hz.2.trans (lB.monotone ht.2)⟩
      have aGM : Disjoint F.lG
          (Ioc (origin + s / 1) (origin + t / 1)) := by
        apply Set.disjoint_left.mpr
        intro z hz hzI
        have hze : z - origin ∈ events := by
          simpa only [events, mem_preimage, div_one, add_sub_cancel] using hz
        exact Set.disjoint_left.mp hfree hze
          (by simp only [div_one] at hzI; constructor <;> linarith [hzI.1, hzI.2])
      obtain ⟨E, hE⟩ := Proofs.wI.fmO e hU ht.2
        hst cQ aGM
      refine ⟨E, ?_⟩
      intro h x hx
      rw [hE 0 ⟨ht.2, le_rfl⟩ h x]
      exact he _ x hx
    · exact hQt
  · intro c hc hQc
    obtain ⟨e, he⟩ := hQc
    obtain ⟨x, hx⟩ := hne
    let : Nonempty (F.slice (origin + c / 1)).carrier :=
      ⟨e.forward c ⟨le_rfl, hc.2.2⟩ x⟩
    have hT : origin + c / 1 ∈ F.lG := hc.1
    let event := F.event (origin + c / 1) hT
    let d := max a (event.kQ - origin)
    have had : a ≤ d := le_max_left _ _
    have hdc : d < c := by
      apply max_lt hc.2.1
      have ht := event.ag9
      simp only [div_one] at ht
      linarith
    have hd : event.kQ ≤ origin + d / 1 := by
      have h := le_max_right a (event.kQ - origin)
      dsimp only [d]
      simpa only [div_one] using (show event.kQ ≤ origin +
        max a (event.kQ - origin) by linarith)
    obtain ⟨E, hE⟩ := gHc e hU
      hc.2.2 hdc hT hd (afW c hc.2 e he hT)
    refine ⟨d, ⟨had, hdc.le⟩, hdc, E, ?_⟩
    intro h y hy
    rw [hE 0 ⟨hc.2.2, le_rfl⟩ h y]
    exact he _ y hy
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.je
theorem pEA
    {g₀ : k5} {K : agd}
    {P : aEX} {slice : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
    (E : amG g₀ K P slice metric T) (D : aO (metric T))
    (i : Fin E.w6) (y : (E.ah7 i).output.carrier) :
    (E.ah7 i).connection.aF y = D.aF (E.atJ i y) :=
  (E.ah7 i).connection.av9 D isOpen_univ
    (E.bJh i).contMDiffOn
    (fun z _ v w => (E.chj i z v w).symm) (mem_univ y)
theorem xmn
    (g₀ : k5) (K : agd) (Db : ℝ) (hDb : 0 < Db) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (P : aEX) (slice : ℝ → l5.{u})
        (metric : ∀ t, RiemannianMetric 3 (slice t).carrier) (T : ℝ)
        (E : amG g₀ K P slice metric T) (D : aO (metric T)),
        P.delta T ≤ delta → ∀ H : ℝ, 0 < H → ∀ x : (slice T).carrier,
        (∀ z ∈ connectedComponent x, D.aF z ≤ H) →
        aog (metric T) (connectedComponent x) <
          ENNReal.ofReal (Db / Real.sqrt H) →
        ∀ i, Disjoint (connectedComponent x) (E.caps i).carrier := by
  obtain ⟨ecc, lVH, _heta₀small, htip⟩ := xmp.{u} g₀
  let rho := 4 * (Db + 1)
  have jD : 0 < rho := by dsimp only [rho]; positivity
  let eta := min ecc (min (1 / 2 : ℝ) (1 / (rho + 1)))
  have jh : 0 < eta := lt_min lVH (lt_min (by norm_num) (by positivity))
  have lVI : eta ≤ ecc := min_le_left _ _
  have a5R : eta ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have xmq : eta ≤ 1 / (rho + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have adr : rho < eta⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ jh]
    have he := (le_div_iff₀ (by positivity : 0 < rho + 1)).mp xmq
    nlinarith
  refine ⟨K.cBN eta, K.iq3 eta jh, ?_⟩
  intro P slice metric T E D hdelta H hH x j4 hdiam i
  apply Set.disjoint_left.mpr
  intro y hy hcap
  have xmr : (E.caps i).tip ∈ connectedComponent x := by
    have xms := pEv E i hcap
    have heq : connectedComponent x = connectedComponent (E.caps i).tip :=
      (connectedComponent_eq hy).trans (connectedComponent_eq xms).symm
    rw [heq]
    exact mem_connectedComponent
  obtain ⟨Q⟩ := (E.ah7 i).jOw eta jh
    (by simpa only [E.bTL i] using hdelta)
  have xmt := htip (E.ah7 i).output (E.ah7 i).metric
    (E.ah7 i).connection (E.ah7 i).tip (E.vP i).b9.scale eta Q lVI
  have pEB := pEA E D i (E.ah7 i).tip
  rw [E.cSN i] at pEB
  have xmu : (E.ah7 i).connection.aF (E.ah7 i).tip ≤ H :=
    pEB.trans_le (j4 (E.caps i).tip xmr)
  let h := (E.vP i).b9.scale
  have hh : 0 < h := Q.iO
  have abK : (3 / 4 : ℝ) < h ^ 2 * H :=
    xmt.trans_le (mul_le_mul_of_nonneg_left xmu (sq_nonneg h))
  have yT : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH
  have aek : (h * Real.sqrt H) ^ 2 = h ^ 2 * H := by
    rw [mul_pow, Real.sq_sqrt hH.le]
  have xmv : (1 / 2 : ℝ) < h * Real.sqrt H := by
    have hpos := mul_pos hh yT
    nlinarith
  have xmw : h / 2 ≤ Real.sqrt (h ^ 2 * (1 - eta)) := by
    apply (Real.le_sqrt (by positivity)
      (mul_nonneg (sq_nonneg h) (by linarith : 0 ≤ 1 - eta))).mpr
    nlinarith [sq_nonneg h]
  have ad7 : Db < Real.sqrt (h ^ 2 * (1 - eta)) * rho * Real.sqrt H := by
    have abo := mul_lt_mul_of_pos_right xmv (half_pos jD)
    have acM := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right xmw jD.le) yT.le
    dsimp only [rho] at abo
    nlinarith
  have aao : Db / Real.sqrt H ≤ Real.sqrt (h ^ 2 * (1 - eta)) * rho :=
    ((div_lt_iff₀ yT).mpr ad7).le
  have hdisjoint := xma E i x Q
    (by linarith) jD adr
    (hdiam.trans_le (ENNReal.ofReal_le_ofReal aao))
  exact Set.disjoint_left.mp hdisjoint hy hcap
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem xmN
    {f : ℝ → ℝ} {s t H : ℝ} (hst : s ≤ t)
    (hf : Qk f (Icc s t)) (hs : H ≤ f s) (ht : f t < H) :
    ∃ c ∈ Ico s t, f c = H ∧ (∀ u ∈ Icc c t, f u ≤ H) ∧
      ∀ u ∈ Ioc c t, f u < H := by
  have hclosed : IsClosed (Icc s t ∩ f ⁻¹' Ici H) :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  obtain ⟨c, hc, hmax⟩ :=
    (isCompact_Icc.of_isClosed_subset hclosed inter_subset_left).exists_isGreatest
      ⟨s, ⟨⟨le_rfl, hst⟩, hs⟩⟩
  have hct : c < t := by
    apply lt_of_le_of_ne hc.1.2
    intro heq
    have h := hc.2
    rw [heq] at h
    exact not_le_of_gt ht h
  have hvalue : f c = H := by
    obtain ⟨v, hv, hfv⟩ := intermediate_value_Icc' hct.le
      (hf.mono (Icc_subset_Icc hc.1.1 le_rfl)) ⟨ht.le, hc.2⟩
    have hvc : v ≤ c := hmax ⟨⟨hc.1.1.trans hv.1, hv.2⟩, hfv.ge⟩
    simpa only [le_antisymm hvc hv.1] using hfv
  have hstrict : ∀ u ∈ Ioc c t, f u < H := by
    intro u hu
    apply lt_of_not_ge
    intro hHu
    exact not_le_of_gt hu.1 (hmax ⟨⟨hc.1.1.trans hu.1.le, hu.2⟩, hHu⟩)
  refine ⟨c, ⟨hc.1.1, hct⟩, hvalue, ?_, hstrict⟩
  intro u hu
  rcases lt_or_eq_of_le hu.1 with hcu | rfl
  · exact (hstrict u ⟨hcu, hu.2⟩).le
  · exact hvalue.le
theorem xmK
    (P : cnA.{u})
    (rescale : avd.{u} 3)
    (K B : ℝ) (hK : 0 < K) (hB : 0 < B) :
    ∃ tau : ℝ, 0 < tau ∧ tau ≤ 1 ∧
      ∀ (M : Type u) [Qc M]
        [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [T2Space M] [SecondCountableTopology M] [CompactSpace M],
      ∀ (s t H : ℝ), s < t → 0 < H →
      ∀ F : bY 3 M (Icc s t),
        (∀ u ∈ Icc s t, ∀ x : M, (F.connection u).iQ x ≤ K * H) →
        (∀ u ∈ Icc s t, ∀ x : M, -H ≤ (F.connection u).aF x) →
        (∀ x : M, (F.connection s).aF x ≤ H) →
        (∀ x : M, 3 * H / 4 ≤ (F.connection s).aF x →
          ∀ v : Qb (𝓡 3) x, (F.metric s).inner x v v = 1 →
            |mvfderiv (𝓡 3) (F.connection s).aF x v| ≤
              B * (F.connection s).aF x ^ (3 / 2 : ℝ)) →
        H * (t - s) ≤ tau →
        (∀ x : M, (F.connection t).aF x < H / 4) →
        ∀ p : M, (F.connection s).aF p ≠ H := by
  have ha : 0 < 1 / (8 * B) := by positivity
  obtain ⟨tau, kB, btj, aSc⟩ :=
    xmb P rescale K (1 / (8 * B)) hK ha
  refine ⟨tau, kB, btj, ?_⟩
  intro M _ _ _ _ _ _ s t H hst hH F acn hfloor j4 oR tO yP p hp
  have amm := xmV (F.metric s) (F.connection s)
    (nD.atH (F.connection s)) hB hH p hp
    (fun x _hx => j4 x) (fun x _hx => oR x)
  have aao : (Real.sqrt H)⁻¹ / (8 * B) = (1 / (8 * B)) / Real.sqrt H := by
    simp only [div_eq_mul_inv, one_mul]
    ring
  rw [aao] at amm
  have hfinal := aSc M s t H hst hH F p isClosed_closure.isCompact
    (fun u hu x _hx => acn u hu x) (fun u hu x _hx => hfloor u hu x)
    amm tO
  exact not_le_of_gt (yP p) hfinal
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
theorem xl4
    (P : alX.{u}) (PA : ecb.{u})
    {F : kW.{u}} {origin a K : ℝ} (ha : a < 0) (hK : 0 ≤ K)
    (U : TopologicalSpace.Opens (F.slice origin).carrier)
    (hne : (U : Set (F.slice origin).carrier).Nonempty)
    (e : rJ F (F.slice origin) origin 1 (Icc a 0) U)
    (he : ∀ hs x, x ∈ U → HEq (e.forward 0 hs x) x)
    (tO : 6 * K * (-a) ≤ 1 / 2)
    (acn : ∀ s : ℝ, ∀ hs : s ∈ Ioc a 0, ∀ x ∈ U,
      (F.connection (origin + s / 1)).iQ
        (e.forward s ⟨hs.1.le, hs.2⟩ x) ≤ K) :
    ∀ s : ℝ, ∀ hs : s ∈ Icc a 0, ∀ x ∈ U, ∀ v : Qb (𝓡 3) x,
      e.abL s hs x v v ≤ 2 * (F.metric origin).inner x v v := by
  obtain ⟨G, yA⟩ := jSQ P ha U hne e
  have yP (z : U) (v w : Qb (𝓡 3) z) :
      (G.metric origin).inner z v w = (F.metric origin).inner z.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice origin).carrier) z v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice origin).carrier) z w) := by
    have bDo :
        (⟨origin + 0 / 1, fun y : U => e.forward 0 ⟨ha.le, le_rfl⟩ y.val⟩ :
          (t : ℝ) × (U → (F.slice t).carrier)) =
            ⟨origin, (Subtype.val : U → (F.slice origin).carrier)⟩ := by
      apply Sigma.ext (by simp)
      apply Function.hfunext rfl
      intro y y' hyy
      cases hyy
      exact he _ y.val y.property
    have hpull := congrArg (fun p : (t : ℝ) × (U → (F.slice t).carrier) =>
      (F.metric p.1).inner (p.2 z)
        (mfderiv (𝓡 3) (𝓡 3) p.2 z v) (mfderiv (𝓡 3) (𝓡 3) p.2 z w)) bDo
    exact (congrArg (fun t => (G.metric t).inner z v w)
      (show origin + 0 / 1 = origin by simp)).symm.trans
        ((((yA 0 ⟨ha, le_rfl⟩ z).1 v w).symm).trans hpull)
  have hstrict (s : ℝ) (hs : s ∈ Ioc a 0) (x : (F.slice origin).carrier) (hx : x ∈ U)
      (v : Qb (𝓡 3) x) :
      e.abL s ⟨hs.1.le, hs.2⟩ x v v ≤ 2 * (F.metric origin).inner x v v := by
    have hstart : origin + s / 1 ∈ Ioc (origin + a) origin := by
      simp only [div_one]
      constructor <;> linarith [hs.1, hs.2]
    have j6 : origin ∈ Ioc (origin + a) origin := ⟨by linarith, le_rfl⟩
    have htime : origin + s / 1 ≤ origin := hstart.2
    have hbound : ∀ t ∈ Icc (origin + s / 1) origin, ∀ z : U,
        (G.connection t).iQ z ≤ K := by
      intro t ht z
      have u7 : t - origin ∈ Ioc a 0 := by
        simp only [div_one] at ht
        constructor <;> linarith [ht.1, ht.2, hs.1]
      have hc : origin + (t - origin) / 1 = t := by simp only [div_one, add_sub_cancel]
      have hnorm : (G.connection t).iQ z =
          (F.connection (origin + (t - origin) / 1)).iQ
            (e.forward (t - origin) ⟨u7.1.le, u7.2⟩ z.val) :=
        (congrArg (fun u => (G.connection u).iQ z) hc).symm.trans
          (yA (t - origin) u7 z).2.2
      exact hnorm.trans_le (acn (t - origin) u7 z.val z.property)
    let z : U := ⟨x, hx⟩
    obtain ⟨w, hw⟩ := ((G.metric origin).aXJ
      (F.metric origin) z (fun v w => (yP z v w).symm)).2 v
    have mK := (PA.aj0 U (Ioc (origin + a) origin) G
      (origin + s / 1) origin K hstart j6 htime hK hbound z w).1
    let lambda := 6 * K * (origin - (origin + s / 1))
    have aaY : lambda ≤ 1 / 2 := by
      have h := mul_le_mul_of_nonneg_left (show -s ≤ -a by linarith [hs.1])
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hK)
      dsimp only [lambda]
      simp only [div_one]
      nlinarith [tO]
    have hexp : Real.exp lambda ≤ 2 := by
      apply (Real.exp_le_exp.mpr aaY).trans
      have h := Real.exp_bound_div_one_sub_of_interval (x := (1 : ℝ) / 2)
        (by norm_num) (by norm_num)
      norm_num at h ⊢
      exact h
    have hcancel : Real.exp lambda *
        Real.exp (-2 * (3 : ℝ) * K * (origin - (origin + s / 1))) = 1 := by
      rw [← Real.exp_add]
      rw [show lambda + -2 * (3 : ℝ) * K * (origin - (origin + s / 1)) = 0 by
        dsimp only [lambda]; ring, Real.exp_zero]
    have wL := mul_le_mul_of_nonneg_left mK (Real.exp_pos lambda).le
    rw [← mul_assoc, hcancel, one_mul] at wL
    have hnonneg : 0 ≤ (G.metric origin).inner z w w := by
      by_cases hw0 : w = 0
      · simp [hw0]
      · exact ((G.metric origin).pos z w hw0).le
    have a1t := wL.trans (mul_le_mul_of_nonneg_right hexp hnonneg)
    have hf := ((e.aa6 s ⟨hs.1.le, hs.2⟩ x hx).contMDiffAt
      (U.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
    have hd := mfderiv_comp z hf
      ((contMDiff_subtype_val (n := ∞) z).mdifferentiableAt (by simp))
    change mfderiv (𝓡 3) (𝓡 3)
      (fun y : U => e.forward s ⟨hs.1.le, hs.2⟩ y.val) z = _ at hd
    have hpull := (yA s hs z).1 w w
    rw [hd] at hpull
    simp only [ContinuousLinearMap.comp_apply] at hpull
    rw [hw] at hpull
    have lVn : (G.metric origin).inner z w w = (F.metric origin).inner x v v := by
      rw [yP, hw]
    have lVo : e.abL s ⟨hs.1.le, hs.2⟩ x v v =
        (G.metric (origin + s / 1)).inner z w w := by
      simpa only [rJ.abL, one_mul] using hpull
    exact lVo.trans_le (a1t.trans_eq (congrArg (fun r : ℝ => 2 * r) lVn))
  intro s hs x hx v
  rcases lt_or_eq_of_le hs.1 with has | rfl
  · exact hstrict s ⟨has, hs.2⟩ x hx v
  · exact xl5 e U.isOpen ha hx v
      (fun r hr => hstrict r hr x hx v)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
theorem xmB
    (P : alX.{u}) {F : kW.{u}} {origin d Q L : ℝ}
    (hd : 0 < d) (hQ : 0 < Q) (dES : Real.exp 4 ≤ Q) (hL : 1 ≤ L)
    (U : TopologicalSpace.Opens (F.slice origin).carrier)
    (hne : (U : Set (F.slice origin).carrier).Nonempty)
    (e : rJ F (F.slice origin) origin 1 (Icc (-d / Q) 0) U)
    (he : ∀ hs x, x ∈ U → HEq (e.forward 0 hs x) x)
    (hscalar : ∀ s : ℝ, ∀ hs : s ∈ Ioc (-d / Q) 0, ∀ x : U,
      (F.connection (origin + s / 1)).aF
        (e.forward s ⟨hs.1.le, hs.2⟩ x.val) ≤ L * Q)
    (ab5 : ∀ t ∈ Icc (origin - d / Q) origin, aUJ (F.connection t) t) :
    ∃ G : bY 3 U (Icc 0 (d / 2)),
      (∀ t ∈ Icc 0 (d / 2), ∀ x : U, (G.connection t).iQ x ≤ 13 * L) ∧
      ∀ (x : U) (v w : Qb (𝓡 3) x),
        (G.metric (d / 2)).inner x v w = Q * (F.metric origin).inner x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice origin).carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice origin).carrier) x w) := by
  have ha : -d / Q < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hd) hQ
  obtain ⟨G0, yA⟩ := jSQ P ha U hne e
  have yP (x : U) (v w : Qb (𝓡 3) x) :
      (G0.metric origin).inner x v w = (F.metric origin).inner x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice origin).carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice origin).carrier) x w) := by
    have bDo :
        (⟨origin + 0 / 1, fun y : U => e.forward 0 ⟨ha.le, le_rfl⟩ y.val⟩ :
          (t : ℝ) × (U → (F.slice t).carrier)) =
            ⟨origin, (Subtype.val : U → (F.slice origin).carrier)⟩ := by
      apply Sigma.ext (by simp)
      apply Function.hfunext rfl
      intro y y' hyy
      cases hyy
      exact he _ y.val y.property
    have hpull := congrArg (fun p : (t : ℝ) × (U → (F.slice t).carrier) =>
      (F.metric p.1).inner (p.2 x)
        (mfderiv (𝓡 3) (𝓡 3) p.2 x v) (mfderiv (𝓡 3) (𝓡 3) p.2 x w)) bDo
    exact (congrArg (fun t => (G0.metric t).inner x v w)
      (show origin + 0 / 1 = origin by simp)).symm.trans
        ((((yA 0 ⟨ha, le_rfl⟩ x).1 v w).symm).trans hpull)
  let T := d / 2
  let start := origin - T / Q
  have hT : 0 < T := half_pos hd
  have kF : T / Q = (d / Q) / 2 := by dsimp only [T]; ring
  have hstart : origin + (-d / Q) < start := by
    dsimp only [start]
    rw [kF, neg_div]
    linarith [div_pos hd hQ]
  have lVM : start < origin := by dsimp only [start]; linarith [div_pos hT hQ]
  have hsub : Icc start origin ⊆ Ioc (origin + (-d / Q)) origin := by
    intro t ht
    exact ⟨hstart.trans_le ht.1, ht.2⟩
  let I : mO := {
    domain := Icc start origin
    ordConnected := ordConnected_Icc
    nontrivial := ⟨start, ⟨le_rfl, lVM.le⟩,
      origin, ⟨lVM.le, le_rfl⟩, lVM.ne⟩
  }
  let G1 : bY 3 U I.domain := {
    metric := G0.metric
    connection := G0.connection
    interval := ordConnected_Icc
    nontrivial := I.nontrivial
    smooth := G0.smooth.mono (Set.prod_mono hsub Subset.rfl)
    equation := fun t ht x v w => (G0.equation t (hsub ht) x v w).mono hsub
  }
  obtain ⟨R⟩ := P.m13.a4h U I G1 Q hQ start
  have lB (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      am6 Q start s ∈ I.domain := by
    change start + s / Q ∈ Icc start origin
    have hsQ : s / Q ≤ T / Q := div_le_div_of_nonneg_right hs.2 hQ.le
    constructor
    · linarith [div_nonneg hs.1 hQ.le]
    · dsimp only [start]
      linarith
  have aiA : Icc (0 : ℝ) T ⊆ (alD Q hQ start I).domain := by
    intro s hs
    exact (a4i Q hQ start I s).2 (lB s hs)
  let G : bY 3 U (Icc 0 T) := {
    metric := R.flow.metric
    connection := R.flow.connection
    interval := ordConnected_Icc
    nontrivial := ⟨0, ⟨le_rfl, hT.le⟩, T, ⟨hT.le, le_rfl⟩, hT.ne⟩
    smooth := R.flow.smooth.mono (Set.prod_mono aiA Subset.rfl)
    equation := fun t ht x v w => (R.flow.equation t (aiA ht) x v w).mono aiA
  }
  refine ⟨G, ?_, ?_⟩
  · intro s hs x
    have hnorm : (G.connection s).iQ x =
        (G1.connection (am6 Q start s)).iQ x / Q := by
      simpa only [Diffeomorph.coe_refl, id_eq] using
        M13.b4W _ _ (Diffeomorph.refl (𝓡 3) U ∞)
          Q hQ (R.bkE s) (G1.connection _) (R.flow.connection s) x
    rw [hnorm]
    apply (div_le_iff₀ hQ).2
    let t := am6 Q start s
    have ht : t ∈ Ioc (origin + (-d / Q)) origin := hsub (lB s hs)
    have u7 : t - origin ∈ Ioc (-d / Q) 0 := by
      constructor <;> linarith [ht.1, ht.2]
    have hc : origin + (t - origin) / 1 = t := by simp only [div_one, add_sub_cancel]
    have xmD : (G0.connection t).iQ x =
        (F.connection (origin + (t - origin) / 1)).iQ
          (e.forward (t - origin) ⟨u7.1.le, u7.2⟩ x.val) :=
      (congrArg (fun r => (G0.connection r).iQ x) hc).symm.trans
        (yA (t - origin) u7 x).2.2
    have ko : origin + (t - origin) / 1 ∈ Icc (origin - d / Q) origin := by
      rw [hc]
      constructor
      · simpa only [neg_div, sub_eq_add_neg] using ht.1.le
      · exact ht.2
    have hbound := lVG P (ab5 _ ko) dES hL
      (mem_univ _) (hscalar (t - origin) u7 x)
    change (G0.connection t).iQ x ≤ _
    rw [xmD]
    nlinarith [hbound]
  · intro x v w
    have j6 : am6 Q start T = origin := by
      dsimp only [am6, start]
      ring
    have hm := R.ahN T x v w
    rw [j6] at hm
    exact hm.trans (congrArg (fun r : ℝ => Q * r) (yP x v w))
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
variable {F : kW.{u}} {W : al9 F}
  (H : apc W) {t : ℝ} (ht : t ∈ H.generalized.interval)
noncomputable def xlB
    (N : d9 (F.metric t)) (aeS : N.connection = F.connection t)
    (hU : N.carrier ⊆ range (H.history.forward t ht)) :
    d9 (H.generalized.metric t) := by
  let f := H.history.forward t ht
  let i := H.history.inverse t ht
  let E := xlG H ht N.carrier hU
  have hcenter : N.center ∈ N.carrier :=
    N.abQ N.aay
  have hscalar : (H.generalized.connection t).aF (i N.center) =
      N.connection.aF N.center := by
    rw [← H.aBH t ht, H.history.z7 t ht (hU hcenter), aeS]
  have hmaps : MapsTo N.cO (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
      (range f) := fun _ hz => hU (N.cCb.map_source hz)
  refine {
    epsilon := N.epsilon
    epsilon_pos := N.epsilon_pos
    aiJ := N.aiJ
    scale := N.scale
    iO := N.iO
    center := i N.center
    connection := H.generalized.connection t
    aiy := hscalar.symm ▸ N.aiy
    aye := hscalar.symm ▸ N.aye
    carrier := f ⁻¹' N.carrier
    rO := N.rO.preimage (H.history.aa6 t ht).continuous
    coordinate := N.coordinate.trans E.symm
    cO := i ∘ N.cO
    cO_eq := ?_
    acz := (H.history.yF t ht).comp N.acz hmaps
    dD := N.dD ∘ f
    aa3 := fun x hx => N.aa3 (f x) hx
    dD_left := ?_
    dD_right := ?_
    afX := N.afX.comp
      (H.history.aa6 t ht).contMDiffOn (fun _ hx => hx)
    lK := i '' N.lK
    amF := by rw [image_comp, N.amF]
    aay := mem_image_of_mem i N.aay
    abQ := ?_
    aj0 := ?_
  }
  · intro z
    change i (N.coordinate z).val = i (N.cO (z.1, z.2.val))
    exact congrArg i (N.cO_eq z)
  · intro z
    change N.dD (f (i (N.coordinate z).val)) = (z.1, z.2.val)
    dsimp only [f, i]
    rw [H.history.z7 t ht (hU (N.coordinate z).property)]
    exact N.dD_left z
  · intro x hx
    apply Subtype.ext
    change i (N.coordinate ((N.dD (f x)).1,
      ⟨(N.dD (f x)).2, (N.aa3 (f x) hx).2⟩)).val = x
    rw [N.dD_right (f x) hx]
    exact H.history.tA t ht x
  · rintro _ ⟨y, hy, rfl⟩
    change f (i y) ∈ N.carrier
    dsimp only [f, i]
    rw [H.history.z7 t ht (hU (N.abQ hy))]
    exact N.abQ hy
  · have heq : ∀ z : e8, z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
        ∀ v w, N.scale⁻¹ ^ 2 * oP (F.metric t) N.cO z v w =
          N.scale⁻¹ ^ 2 * oP (H.generalized.metric t)
            (i ∘ N.cO) z v w := by
      intro z hz v w
      rw [xlH H ht (isOpen_univ.prod isOpen_Ioo)
        N.cO N.acz hmaps z ⟨mem_univ _, hz⟩ v w]
    obtain ⟨hsmooth, B, hB, hbound⟩ := N.aj0.close
    refine ⟨lN.lR1 heq hsmooth, B, hB, ?_⟩
    intro z hz
    rw [← lN.lR0 heq 0 _ z hz]
    exact hbound z hz
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
theorem xMG
    {u : ℝ → ℝ} {a b A L : ℝ} (hab : a ≤ b) (hA : 0 ≤ A) (hL : 0 < L)
    (hu : Qk u (Icc a b)) (z5 : u a ≤ L)
    (hderiv : ∀ w ∈ Ioo a b, L < u w →
      ∃ z : ℝ, HasDerivAt u z w ∧ |z| ≤ A * u w ^ 2)
    (tO : A * L * (b - a) ≤ 1 / 4) :
    ∀ s ∈ Icc a b, u s ≤ 4 * L / 3 := by
  have hmap : MapsTo (fun s : ℝ => a + b - s) (Icc a b) (Icc a b) := by
    intro s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hcont : Qk (fun s => u (a + b - s)) (Icc a b) :=
    hu.comp (continuous_const.sub continuous_id).continuousOn hmap
  have hbound := lYR
    (u := fun s => u (a + b - s)) hab hA hL hcont
    (by simpa only [add_sub_cancel_right] using z5) (fun w hw tW => ?_) tO
  · intro s hs
    have h := hbound (a + b - s) (hmap hs)
    simpa only [show a + b - (a + b - s) = s by ring] using h
  · obtain ⟨z, hz, aWf⟩ := hderiv (a + b - w)
      ⟨by linarith [hw.2], by linarith [hw.1]⟩ tW
    refine ⟨-z, ?_, by simpa only [abs_neg] using aWf⟩
    simpa only [zero_sub, mul_neg_one, Function.comp_def] using
      hz.comp w ((hasDerivAt_const w (a + b)).sub (hasDerivAt_id w))
theorem xMB
    (P : cnA.{u})
    {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {J : Set ℝ} (F : bY 3 M J) {a b A L : ℝ} (q : M)
    (hab : a ≤ b) (hJ : Icc a b ⊆ J) (hA : 0 ≤ A) (hL : 0 < L)
    (z5 : (F.connection a).aF q ≤ L)
    (aWf : ∀ s ∈ Ioo a b, L < (F.connection s).aF q →
      |(F.connection s).laplacian (F.connection s).aF q +
          2 * (F.connection s).z6 q| ≤
        A * (F.connection s).aF q ^ 2)
    (tO : A * L * (b - a) ≤ 1 / 4) :
    ∀ s ∈ Icc a b, (F.connection s).aF q ≤ 4 * L / 3 := by
  have hcont : Qk (fun s => (F.connection s).aF q) (Icc a b) := by
    intro s hs
    exact (P.ay4 M J F s (hJ hs) q).continuousWithinAt.mono hJ
  apply xMG
    (u := fun s => (F.connection s).aF q) (a := a) (b := b) (A := A) (L := L)
    hab hA hL hcont z5 ?_ tO
  intro s hs tW
  refine ⟨(F.connection s).laplacian (F.connection s).aF q +
    2 * (F.connection s).z6 q, ?_, aWf s hs tW⟩
  exact (P.ay4 M J F s (hJ (Ioo_subset_Icc_self hs)) q).hasDerivAt
    (Filter.mem_of_superset (Icc_mem_nhds hs.1 hs.2) hJ)
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.je
theorem l01 (C : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ C ≤ A ∧
      ∀ (F : kW.{u}) (s : ℝ) (p q : (F.slice s).carrier),
        p ∈ connectedComponent q →
        (C / 6) * (F.connection s).aF p ≤
          (F.connection s).aF q →
        ajR F s q F.parameters.epsilon C →
        bhI (F.metric s) (F.connection s) q A := by
  obtain ⟨B, _hB, oq⟩ := pEq.{u} C
  let A := max 1 (max C B)
  have hBA : B ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro F s p q hp o8 ae8
  have h := oq F s q p q hp mem_connectedComponent o8 ae8
  exact ⟨h.1,
    h.2.1.trans (mul_le_mul_of_nonneg_right hBA (Real.rpow_nonneg h.1.le _)),
    h.2.2.trans (mul_le_mul_of_nonneg_right hBA (sq_nonneg _))⟩
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.je
theorem xMq
    (jo : kD.{u})
    {n : ℕ} {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {J : Set ℝ} (F : bY n M J) (g : RiemannianMetric n M)
    (T d v K r : ℝ) (hd : 0 < d) (hv : 0 < v) (hvd : v < d)
    (hK : 0 ≤ K) (hr : 0 ≤ r) (ko : Icc (T - d) T ⊆ J)
    (gamma : ℝ → M) (kN : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 n) ∞ gamma)
    {U : Set M} (hmap : MapsTo gamma (Icc (0 : ℝ) 1) U)
    (oM : ∀ s ∈ Icc (0 : ℝ) 1, g.cV (gamma s) (jV (n := n) gamma s) ≤ r)
    (j4 : ∀ t ∈ Icc (T - d) (T - d + v), ∀ x ∈ U, ∀ w : Qb (𝓡 n) x,
      (F.metric t).inner x w w ≤ g.inner x w w)
    (hscalar : ∀ t ∈ Icc (T - d) (T - d + v), ∀ x ∈ U,
      (F.connection t).aF x ≤ K) :
    (∫ s in Real.sqrt (d - v)..Real.sqrt (d - v / 2),
      Proofs.M09.aM7 F T
        (fun z => gamma (2 * (z ^ 2 - (d - v)) / v)) s) ≤
      (K * v / 2 + 2 * r ^ 2 / v) * Real.sqrt d := by
  let beta (s : ℝ) := gamma (2 * (s ^ 2 - (d - v)) / v)
  let W := K + 4 * r ^ 2 / v ^ 2
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have lX : 0 < d - v / 2 := by linarith
  have hstart : 0 < d - v := sub_pos.mpr hvd
  have hroots : Real.sqrt (d - v) ≤ Real.sqrt (d - v / 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have l1Q : Icc (T - (d - v / 2)) T ⊆ J := by
    exact (Icc_subset_Icc (by linarith : T - d ≤ T - (d - v / 2)) le_rfl).trans ko
  have aam := pNu gamma kN d v
  have kL := jU5 (F := F) jo T (d - v / 2)
    lX l1Q beta isOpen_univ (subset_univ _) aam.contMDiffOn
  have hint : Qm (Proofs.M09.aM7 F T beta) volume
      (Real.sqrt (d - v)) (Real.sqrt (d - v / 2)) := kL.mono_set (by
    rw [uIcc_of_le hroots, uIcc_of_le (Real.sqrt_nonneg _)]
    exact Icc_subset_Icc (Real.sqrt_nonneg _) le_rfl)
  have aj7 : Qm (fun s : ℝ => (2 * W * Real.sqrt d) * s) volume
      (Real.sqrt (d - v)) (Real.sqrt (d - v / 2)) :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have mK := intervalIntegral.integral_mono_on hroots hint aj7 (fun s hs => by
    obtain ⟨agR, bkN, btx, apA⟩ := xL4 hv hvd hs
    have htime : T - s ^ 2 ∈ Icc (T - d) (T - d + v) :=
      ⟨by linarith, by linarith⟩
    have hx : beta s ∈ U := hmap apA
    have hR := hscalar (T - s ^ 2) htime (beta s) hx
    have aZq := xL6 g gamma kN hr
      (oM _ apA)
    have zQ : (F.metric (T - s ^ 2)).inner (beta s)
        (jV (n := n) beta s) (jV (n := n) beta s) ≤ (4 * s / v) ^ 2 * r ^ 2 :=
      (j4 (T - s ^ 2) htime (beta s) hx _).trans aZq
    have hdensity : Proofs.M09.aM7 F T beta s ≤ 2 * s ^ 2 * W := by
      change 2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (beta s) +
        (1 / 2 : ℝ) * (F.metric (T - s ^ 2)).inner (beta s)
          (jV (n := n) beta s) (jV (n := n) beta s) ≤ _
      calc
        _ ≤ 2 * s ^ 2 * K + (1 / 2 : ℝ) * ((4 * s / v) ^ 2 * r ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hR (by positivity))
            (mul_le_mul_of_nonneg_left zQ (by norm_num))
        _ = _ := by dsimp only [W]; field_simp; ring
    have hroot : s ≤ Real.sqrt d := hs.2.trans (Real.sqrt_le_sqrt (by linarith))
    have hmul := mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ 2 * W * s)
    nlinarith)
  have hvalue : (∫ s in Real.sqrt (d - v)..Real.sqrt (d - v / 2),
      (2 * W * Real.sqrt d) * s) = (K * v / 2 + 2 * r ^ 2 / v) * Real.sqrt d := by
    rw [intervalIntegral.integral_const_mul, integral_id,
      Real.sq_sqrt lX.le, Real.sq_sqrt hstart.le]
    dsimp only [W]
    field_simp
    ring
  exact mK.trans_eq hvalue
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem xQR
    (h04 : kD.{u}) (S : afB.{u})
    {V : aew.{u}}
    (G : ab9 V (acV ⊤))
    (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (V.flow i) (F i))
    {kappa : ℝ} (aaS : 0 < kappa)
    (hnc : cCy G.limit kappa) :
    letI : ConnectedSpace G.limit.rS.carrier := G.limit.connectedSpace
    let K : oz 3 G.limit.rS.carrier :=
      (exB h04 G.limit kappa aaS hnc).certificate.solution
    c1U K 0 G.limit.base S.setup.epsilon S.aiz.dU1 ∧
      S.aiz.dU1 ≤ S.setup.C := by
  let : ConnectedSpace G.limit.rS.carrier := G.limit.connectedSpace
  let K : oz 3 G.limit.rS.carrier :=
    (exB h04 G.limit kappa aaS hnc).certificate.solution
  have hnot : ¬ Nonempty (bvY K) :=
    xNK G F R K
  refine ⟨S.aiz.pOE K hnot _ (Or.inl rfl) 0 le_rfl G.limit.base, ?_⟩
  rw [S.aiz.ivI]
  exact le_max_left _ _
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
open M04 rH aaI
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance afj3 :
    Qf (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afj4 :
    Qh ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
noncomputable local instance componentPlaneCoefficientNormedGroup :
    Qf (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afj5 :
    Qh ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
variable {M : Type u} [Qc M] [Qd E M]
  [Qe (𝓡 3) ∞ M] [T2Space M]
omit [Qe (𝓡 3) ∞ M] [T2Space M] in
private theorem iyi
    (f : Qi (𝓡 3) (𝓡 3) E M ∞) {x : E} (hx : x ∈ f.source) :
    (mfderiv (𝓡 3) (𝓡 3) f x).IsInvertible :=
  ⟨(f.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hx).mfderivToContinuousLinearEquiv
    (by simp), rfl⟩
private theorem xQ1 {p : E × E} (hp : p ∈ a7S 3) :
    LinearIndependent ℝ ![p.1, p.2] := by
  have horth : Orthonormal ℝ (![p.1, p.2] : Fin 2 → E) := by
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
theorem xQl
    {g : RiemannianMetric 3 M} (D : aO g)
    (f : Qi (𝓡 3) (𝓡 3) E M ∞)
    {x : E} (hx : x ∈ f.source) (a : ℝ)
    (hsec : ∀ u v : Qb (𝓡 3) (f x),
      aO.afl g (f x) u v → a < D.oH (f x) u v)
    (p : E × E) (hp : p ∈ a7S 3) :
    aax (g.c7 f) x ∈ cS1 a p.1 p.2 := by
  let L := mfderiv (𝓡 3) (𝓡 3) f x
  have hinv := iyi f hx
  have hlin : LinearIndependent ℝ ![L p.1, L p.2] := by
    have h := (xQ1 hp).map' L.toLinearMap
      (LinearMap.ker_eq_bot.mpr hinv.injective)
    convert! h using 1
    funext i
    fin_cases i <;> rfl
  have acN : 0 < aj1 g (f x) (L p.1) (L p.2) :=
    cAr g (f x) _ _ hlin
  have hbound := Proofs.je.pG1 D (f x) a hsec
    (L p.1) (L p.2) hlin
  refine ⟨g.aVi hinv.injective, acN, ?_⟩
  rw [iqU g D f.open_source f.contMDiffOn_toFun
    (fun y hy => iyi f hy) hx]
  exact (lt_div_iff₀ acN).mp hbound
omit [T2Space M] in
theorem pOG
    {g : RiemannianMetric 3 M} (D : aO g)
    (f : Qi (𝓡 3) (𝓡 3) E M ∞)
    {x : E} (hx : x ∈ f.source) (a : ℝ)
    (hJ : ∀ p ∈ a7S 3,
      aax (g.c7 f) x ∈ cS1 a p.1 p.2) :
    ∀ u v : Qb (𝓡 3) (f x),
      a * aj1 g (f x) u v ≤ D.jW (f x) u v u v := by
  obtain ⟨gE, DE, W, hW, hxW, cu3, hcoeff⟩ :=
    g.eT0 f f.open_source hx f.contMDiffOn_toFun
      (fun y hy => (iyi f hy).injective)
  have acP : gE.jd =ᶠ[𝓝 x] g.c7 f :=
    eventually_of_mem (hW.mem_nhds hxW) hcoeff
  have htwo : aax gE.jd x =
      aax (g.c7 f) x := by
    simp only [aax, acP.eq_of_nhds, acP.fderiv_eq,
      (acP.fderiv (𝕜 := ℝ)).fderiv_eq]
  have baO (p : E × E) (hp : p ∈ a7S 3) :
      a * aj1 gE x p.1 p.2 ≤ DE.jW x p.1 p.2 p.1 p.2 := by
    have h := (hJ p hp).2.2.le
    rw [← htwo, dBT DE] at h
    exact h
  have hall (u v : E) : a * aj1 gE x u v ≤ DE.jW x u v u v := by
    apply Proofs.wI.l2v DE x x ?_ a ?_ u v
    · rw [TangentBundle.trivializationAt_baseSet]
      exact mem_chart_source E x
    · intro p hp
      simp only [TangentBundle.symmL_model_space]
      exact baO p hp
  have d7 (y : E) (hy : y ∈ W) (u v : E) :
      gE.inner y u v = g.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y u)
        (mfderiv (𝓡 3) (𝓡 3) f y v) :=
    congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ => B u v) (hcoeff y hy)
  have kq (u w v z : E) := DE.bdj D hW
    (f.contMDiffOn_toFun.mono cu3) d7 hxW u w v z
  intro u v
  obtain ⟨u', rfl⟩ := (iyi f hx).surjective u
  obtain ⟨v', rfl⟩ := (iyi f hx).surjective v
  have h := hall u' v'
  rw [kq] at h
  simpa only [aj1, d7 x hxW] using h
omit [T2Space M] in
theorem xQ2
    {g : RiemannianMetric 3 M} (D : aO g)
    (f : Qi (𝓡 3) (𝓡 3) E M ∞)
    {x : E} (hx : x ∈ f.source) (a : ℝ)
    (hJ : ∀ p ∈ a7S 3,
      aax (g.c7 f) x ∈ cS1 a p.1 p.2) :
    (∀ u v : Qb (𝓡 3) (f x),
      aO.afl g (f x) u v → a ≤ D.oH (f x) u v) ∧
      6 * a ≤ D.aF (f x) := by
  have hall := pOG D f hx a hJ
  refine ⟨?_, Proofs.wI.lVY D (f x) a hall⟩
  intro u v huv
  have h := hall u v
  simpa only [aO.oH, aj1, huv.1, huv.2.1,
    huv.2.2, one_mul, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_one, div_one] using h
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
open M04
variable {M : Type u} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
private theorem pOI (D : aO g)
    (x : M) (A : ℝ)
    (hA : ∀ u v : Qb (𝓡 3) x,
      aO.afl g x u v → A < D.oH x u v)
    (u v : Qb (𝓡 3) x) (acN : 0 < aj1 g x u v) :
    A < D.oH x u v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨p, q, hp, hq, hpq, hvalue⟩ :=
    rH.jNV (M13.crx D x)
      (fun a b c d => D.awa x a b c d)
      (fun a b c d => D.ayW x a b c d) u v acN
  change g.inner x p p = 1 at hp
  change g.inner x q q = 1 at hq
  change g.inner x p q = 0 at hpq
  change D.jW x p q p q = D.oH x u v at hvalue
  have h := hA p q ⟨hp, hq, hpq⟩
  simpa only [aO.oH, hp, hq, hpq, one_mul,
    zero_pow (by decide : 2 ≠ 0), sub_zero, div_one, hvalue] using h
noncomputable def xQv (D : aO g)
    (Q : ℝ) (hQ : 0 < Q) {C : ℝ}
    (N : aBD (M13.ado g Q hQ)
      (M13.aol D Q hQ) C) : aBD g D C := by
  let DQ := M13.aol D Q hQ
  have adi (x : M) (u v : Qb (𝓡 3) x) :
      DQ.oH x u v = D.oH x u v / Q := by
    simpa only [Diffeomorph.coe_refl, mfderiv_id, ContinuousLinearMap.id_apply, id_eq] using
      M13.dkO g (M13.ado g Q hQ)
        (Diffeomorph.refl (𝓡 3) M ∞) Q hQ (M13.aNS g Q hQ) D DQ x u v
  have acN (x : M) (u v : Qb (𝓡 3) x)
      (huv : aO.afl g x u v) :
      0 < aj1 (M13.ado g Q hQ) x u v := by
    simpa only [aj1, M13.bHZ, huv.1, huv.2.1, huv.2.2,
      mul_one, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] using mul_pos hQ hQ
  have hpos (x : M) (hx : x ∈ N.carrier) : 0 < D.aF x := by
    have h := fWT N hx
    rw [M13.dEp] at h
    exact (div_pos_iff_of_pos_right hQ).mp h
  have aao (x : N.carrier) : DQ.aF x.val ^ (-1 / 2 : ℝ) =
      Real.sqrt Q * D.aF x.val ^ (-1 / 2 : ℝ) := by
    rw [M13.dEp,
      Real.div_rpow (hpos x.val x.property).le hQ.le]
    have aoK : Q ^ (-1 / 2 : ℝ) = (Real.sqrt Q)⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hQ.le,
        ← Real.sqrt_eq_rpow]
    rw [aoK, div_inv_eq_mul, mul_comm]
  have hsup : sSup (range (fun x : N.carrier => DQ.aF x.val ^ (-1 / 2 : ℝ))) =
      Real.sqrt Q * sSup (range (fun x : N.carrier => D.aF x.val ^ (-1 / 2 : ℝ))) := by
    change (⨆ x : N.carrier, DQ.aF x.val ^ (-1 / 2 : ℝ)) =
      Real.sqrt Q * ⨆ x : N.carrier, D.aF x.val ^ (-1 / 2 : ℝ)
    simp_rw [aao]
    exact (Real.smul_iSup_of_nonneg (Real.sqrt_nonneg Q)
      (fun x : N.carrier => D.aF x.val ^ (-1 / 2 : ℝ))).symm
  have hinf : sInf (range (fun x : N.carrier => DQ.aF x.val ^ (-1 / 2 : ℝ))) =
      Real.sqrt Q * sInf (range (fun x : N.carrier => D.aF x.val ^ (-1 / 2 : ℝ))) := by
    change (⨅ x : N.carrier, DQ.aF x.val ^ (-1 / 2 : ℝ)) =
      Real.sqrt Q * ⨅ x : N.carrier, D.aF x.val ^ (-1 / 2 : ℝ)
    simp_rw [aao]
    exact (Real.smul_iInf_of_nonneg (Real.sqrt_nonneg Q)
      (fun x : N.carrier => D.aF x.val ^ (-1 / 2 : ℝ))).symm
  have hc0 : ENNReal.ofReal (Real.sqrt Q) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hQ)).ne'
  refine {
    an2 := N.an2
    basepoint := N.basepoint
    carrier := N.carrier
    arX := N.arX
    compact := N.compact
    topology := N.topology
    bPk := ?_
    a6h := ?_
    bIJ := ?_
    bvH := ?_
  }
  · intro x hx u v huv
    have h := pOI DQ x 0 (N.bPk x hx)
      u v (acN x u v huv)
    rw [adi] at h
    exact (div_pos_iff_of_pos_right hQ).mp h
  · intro x hx u v huv
    have h := pOI DQ x
      (C⁻¹ * aem (M13.ado g Q hQ) DQ N.carrier)
      (N.a6h x hx) u v (acN x u v huv)
    rw [adi, M13.lOa, ← mul_div_assoc] at h
    exact (div_lt_div_iff_of_pos_right hQ).mp h
  · have h := N.bIJ
    rw [hsup, M13.lOr, mul_left_comm C⁻¹,
      ENNReal.ofReal_mul (Real.sqrt_nonneg Q)] at h
    exact (ENNReal.mul_lt_mul_iff_right hc0 ENNReal.ofReal_ne_top).mp h
  · have h := N.bvH
    rw [hinf, M13.lOr, mul_left_comm C,
      ENNReal.ofReal_mul (Real.sqrt_nonneg Q)] at h
    exact (ENNReal.mul_lt_mul_iff_right hc0 ENNReal.ofReal_ne_top).mp h
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
private theorem xRp
    {C D : l5.{u}}
    (g : RiemannianMetric 3 C.carrier) (h : RiemannianMetric 3 D.carrier)
    (x : C.carrier) (y : D.carrier)
    (v : Qb (𝓡 3) x) (w : Qb (𝓡 3) y)
    {Q B : ℝ} (hQ : 0 < Q) (hB : 0 ≤ B)
    (hbound : Q * h.inner y w w ≤ B * g.inner x v v) :
    h.cV y w ≤ (Real.sqrt B / Real.sqrt Q) * g.cV x v := by
  have hg : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
  change Real.sqrt (h.inner y w w) ≤
    (Real.sqrt B / Real.sqrt Q) * Real.sqrt (g.inner x v v)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, div_pow, Real.sq_sqrt hB, Real.sq_sqrt hQ.le, Real.sq_sqrt hg,
    div_mul_eq_mul_div]
  exact (le_div_iff₀ hQ).mpr (by nlinarith only [hbound])
theorem pN2
    (P : aqZ.{u}) {F : kW.{u}}
    {C : l5.{u}} (ab5 : ai7 F)
    (g : RiemannianMetric 3 C.carrier) (o : C.carrier)
    {base Q a T K R : ℝ} (hR : 0 < R) (hK : 0 ≤ K) (ha : a ∈ Icc (-T) 0)
    (e : rJ F C base Q (Icc a 0) (g.ball o R))
    (hRm : ∀ s (hs : s ∈ Icc a 0), ∀ x ∈ g.ball o R,
      (F.connection (base + s / Q)).iQ (e.forward s hs x) ≤ K * Q)
    (yP : ∀ x ∈ g.ball o R, ∀ v : Qb (𝓡 3) x,
      e.abL 0 ⟨ha.2, le_rfl⟩ x v v ≤ 2 * g.inner x v v) :
    ∀ contact ∈ g.ball o R, ∀ x ∈ g.ball o R,
      (F.metric (base + a / Q)).edist
        (e.forward a ⟨le_rfl, ha.2⟩ contact) (e.forward a ⟨le_rfl, ha.2⟩ x) ≤
        ENNReal.ofReal ((2 * Real.sqrt (2 * Real.exp (6 * K * T)) * R) / Real.sqrt Q) := by
  let h := F.metric (base + a / Q)
  let bottom : a ∈ Icc a 0 := ⟨le_rfl, ha.2⟩
  let L := Real.sqrt (2 * Real.exp (6 * K * T))
  have hQ := e.iO
  have hL : 0 < L := Real.sqrt_pos.mpr (by positivity)
  have xg : 0 < L / Real.sqrt Q := div_pos hL (Real.sqrt_pos.mpr hQ)
  have hU : IsOpen (g.ball o R) := M04.bcl g o R
  have afR (x : C.carrier) (hx : x ∈ g.ball o R) (v : Qb (𝓡 3) x) :
      e.abL a bottom x v v ≤ 2 * Real.exp (6 * K * T) * g.inner x v v := by
    calc
      _ ≤ Real.exp (6 * K * T) * e.abL 0 ⟨ha.2, le_rfl⟩ x v v :=
        xRn P ab5 e hU ha hK hRm a bottom x hx v
      _ ≤ Real.exp (6 * K * T) * (2 * g.inner x v v) :=
        mul_le_mul_of_nonneg_left (yP x hx v) (Real.exp_pos _).le
      _ = _ := by ring
  have hnorm (x : C.carrier) (hx : x ∈ g.ball o R) (v : Qb (𝓡 3) x) :
      h.cV (e.forward a bottom x)
        (mfderiv (𝓡 3) (𝓡 3) (e.forward a bottom) x v) ≤
          (L / Real.sqrt Q) * g.cV x v :=
    xRp (D := F.slice (base + a / Q)) g h x
      (e.forward a bottom x) v (mfderiv (𝓡 3) (𝓡 3) (e.forward a bottom) x v)
      hQ (by positivity) (afR x hx v)
  have himage := g.ir7 h
    (e.forward a bottom) hU ((e.aa6 a bottom).of_le (by simp)) xg
      hnorm (Subset.refl (g.ball o R)) (le_rfl : (L / Real.sqrt Q) * R ≤ _)
  intro contact kS x hx
  have hc := himage (mem_image_of_mem _ kS)
  have hx' := himage (mem_image_of_mem _ hx)
  change h.edist (e.forward a bottom o) (e.forward a bottom contact) <
    ENNReal.ofReal ((L / Real.sqrt Q) * R) at hc
  change h.edist (e.forward a bottom o) (e.forward a bottom x) <
    ENNReal.ofReal ((L / Real.sqrt Q) * R) at hx'
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : (F.slice (base + a / Q)).carrier →
      Type _) := ⟨h.toRiemannianMetric⟩
  have ano : h.edist (e.forward a bottom contact) (e.forward a bottom o) =
      h.edist (e.forward a bottom o) (e.forward a bottom contact) :=
    Manifold.riemannianEDist_comm
  calc
    _ ≤ h.edist (e.forward a bottom contact) (e.forward a bottom o) +
        h.edist (e.forward a bottom o) (e.forward a bottom x) :=
      Manifold.riemannianEDist_triangle
    _ ≤ ENNReal.ofReal ((L / Real.sqrt Q) * R) +
        ENNReal.ofReal ((L / Real.sqrt Q) * R) := by
      rw [ano]
      exact add_le_add hc.le hx'.le
    _ = ENNReal.ofReal ((2 * L * R) / Real.sqrt Q) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem l10
    {F : kW.{u}} {C : l5.{u}}
    {origin Q a : ℝ} {I J : Set ℝ} {U V : Set C.carrier}
    (e : rJ F C origin Q I U)
    (f : rJ F C origin Q J V)
    (hU : IsOpen U) (hV : IsOpen V) (ha : a ≤ 0)
    (hI : Icc a 0 ⊆ I) (hJ : Icc a 0 ⊆ J)
    (hzero : ∀ x ∈ U ∩ V,
      e.forward 0 (hI ⟨ha, le_rfl⟩) x = f.forward 0 (hJ ⟨ha, le_rfl⟩) x)
    {x : C.carrier} (hx : x ∈ U ∩ V) (v w : Qb (𝓡 3) x) :
    e.abL a (hI ⟨le_rfl, ha⟩) x v w =
      f.abL a (hJ ⟨le_rfl, ha⟩) x v w := by
  have heq : e.forward a (hI ⟨le_rfl, ha⟩) =ᶠ[𝓝 x]
      f.forward a (hJ ⟨le_rfl, ha⟩) := by
    filter_upwards [(hU.inter hV).mem_nhds hx] with y hy
    exact ivo e f ha hI hJ
      y hy.1 y hy.2 (hzero y hy)
  unfold rJ.abL
  rw [heq.self_of_nhds, heq.mfderiv_eq]
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.je
private local instance {J : Set ℝ} (L : akC.{u} J) :
    Qc L.carrier.carrier := L.carrier.topologicalSpace
private local instance {J : Set ℝ} (L : akC.{u} J) :
    Qd (Qa ℝ (Fin 3)) L.carrier.carrier := L.carrier.chartedSpace
private local instance {J : Set ℝ} (L : akC.{u} J) :
    Qe (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
private local instance {J : Set ℝ} (L : akC.{u} J) :
    T3Space L.carrier.carrier := L.carrier.t3Space
private local instance {J : Set ℝ} (L : akC.{u} J) :
    Qn L.carrier.carrier := L.connectedSpace
private theorem pNG {J : Set ℝ} (L : akC.{u} J)
    (s : ℝ) (x y : L.carrier.carrier) :
    let r := ((L.flow.metric s).edist x y).toReal + 1
    x ∈ (L.flow.metric s).ball x r ∧ y ∈ (L.flow.metric s).ball x r := by
  dsimp only
  constructor
  · change (L.flow.metric s).edist x x < _
    simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_self] using
      (ENNReal.ofReal_pos.mpr (by positivity :
        0 < ((L.flow.metric s).edist x y).toReal + 1))
  · change (L.flow.metric s).edist x y < _
    conv_lhs => rw [← ENNReal.ofReal_toReal ((L.flow.metric s).edist_ne_top x y)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
theorem pNH (h04 : kD.{u})
    {H : ℝ≥0∞} (hH : 0 < H) (hfinite : H ≠ ⊤)
    (L : akC.{u} (acV H)) {Q : ℝ} (hQ : 0 < Q)
    (hQ0 : ∀ x : L.carrier.carrier, (L.flow.connection 0).aF x ≤ Q)
    {s t : ℝ} (hs : s ∈ Icc (-H.toReal / 2) 0) (ht : t ∈ Icc (-H.toReal / 2) 0)
    (x y : L.carrier.carrier) :
    ((L.flow.metric t).edist x y).toReal ≤ Real.exp (2 * Q * |t - s|) *
      ((L.flow.metric s).edist x y).toReal := by
  have hT := ecM hH hfinite
  have hsub : Icc (-H.toReal / 2) 0 ⊆ acV H := by
    rw [chS hfinite]
    exact fun _ hu => ⟨by linarith [hu.1], hu.2⟩
  have hcoef : Q * H.toReal / (-H.toReal / 2 + H.toReal) = 2 * Q := by
    apply (div_eq_iff (by linarith : -H.toReal / 2 + H.toReal ≠ 0)).mpr
    ring
  have m5 (τ : ℝ) (hτ : τ ∈ Icc (-H.toReal / 2) 0)
      (z : L.carrier.carrier) (v : Qb (𝓡 3) z) :
      |(L.flow.connection τ).e4 z v v| ≤ 2 * Q * (L.flow.metric τ).inner z v v := by
    have h := pNI h04 hH hfinite L hQ hQ0
      (by linarith : -H.toReal < -H.toReal / 2) (le_refl 0) τ hτ z v
    simpa only [abs_of_nonneg h.1, hcoef] using h.2
  let r := ((L.flow.metric s).edist x y).toReal + 1
  have hr : 0 < r := by dsimp only [r]; positivity
  have hp := pNG L s x y
  have h := L.flow.er3 (convex_Icc _ _) hsub
    x r (2 * Q) hr hs ht (fun τ hτ z _ v => m5 τ hτ z v) hp.1 hp.2
  have hfin : ENNReal.ofReal (Real.exp (2 * Q * |t - s|)) *
      (L.flow.metric s).edist x y ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((L.flow.metric s).edist_ne_top x y)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
    ENNReal.toReal_mono hfin h
theorem pNJ (h04 : kD.{u})
    {H : ℝ≥0∞} (hH : 0 < H) (hfinite : H ≠ ⊤)
    (L : akC.{u} (acV H)) {Q : ℝ} (hQ : 0 < Q)
    (hQ0 : ∀ x : L.carrier.carrier, (L.flow.connection 0).aF x ≤ Q)
    (x y : L.carrier.carrier) :
    Tendsto (fun t => ((L.flow.metric t).edist x y).toReal)
      (𝓝[acV H] 0) (𝓝 (((L.flow.metric 0).edist x y).toReal)) := by
  have hT := ecM hH hfinite
  let d := ((L.flow.metric 0).edist x y).toReal
  have h0 : (0 : ℝ) ∈ Icc (-H.toReal / 2) 0 := ⟨by linarith, le_rfl⟩
  have hI : ∀ᶠ s in 𝓝[acV H] 0, s ∈ Icc (-H.toReal / 2) 0 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (by linarith : -H.toReal / 2 < 0)).filter_mono
        nhdsWithin_le_nhds] with s hs hs'
    exact ⟨hs'.le, hs.1⟩
  have hl : Tendsto (fun s : ℝ => Real.exp (-2 * Q * |s|) * d)
      (𝓝[acV H] 0) (𝓝 d) := by
    have hc : Continuous (fun s : ℝ => Real.exp (-2 * Q * |s|) * d) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := acV H))
  have hu : Tendsto (fun s : ℝ => Real.exp (2 * Q * |s|) * d)
      (𝓝[acV H] 0) (𝓝 d) := by
    have hc : Continuous (fun s : ℝ => Real.exp (2 * Q * |s|) * d) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := acV H))
  apply hl.squeeze' hu
  · filter_upwards [hI] with s hs
    have h := pNH h04 hH hfinite L hQ hQ0 hs h0 x y
    simp only [zero_sub, abs_neg] at h
    calc
      Real.exp (-2 * Q * |s|) * d = d / Real.exp (2 * Q * |s|) := by
        rw [show -2 * Q * |s| = -(2 * Q * |s|) by ring, Real.exp_neg]
        ring
      _ ≤ ((L.flow.metric s).edist x y).toReal :=
        (div_le_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using h)
  · filter_upwards [hI] with s hs
    simpa only [sub_zero] using
      pNH h04 hH hfinite L hQ hQ0 h0 hs x y
theorem pNK (h04 : kD.{u})
    {H : ℝ≥0∞} (hfinite : H ≠ ⊤)
    (L : akC.{u} (acV H))
    {s t : ℝ} (hs : -H.toReal < s) (ht : t < 0) (hst : s ≤ t)
    (x y : L.carrier.carrier) :
    ((L.flow.metric t).edist x y).toReal ≤ ((L.flow.metric s).edist x y).toReal := by
  have hJ : Icc s t ⊆ interior (acV H) := by
    rw [pNL hfinite]
    exact fun _ hτ => ⟨hs.trans_le hτ.1, hτ.2.trans_lt ht⟩
  let r := ((L.flow.metric s).edist x y).toReal + 1
  have hp := pNG L s x y
  have h := RiemannianMetric.fDc
    (L.flow.metric s) (L.flow.metric t) x r 1 (by dsimp only [r]; positivity)
    zero_lt_one (fun z _ v => by
      simpa only [one_mul] using L.flow.ph2 hJ z v
        (fun τ hτ => (jVb h04 L τ (interior_subset (hJ hτ)) z v).1)
        (show s ∈ Icc s t from ⟨le_rfl, hst⟩)
        (show t ∈ Icc s t from ⟨hst, le_rfl⟩) hst) hp.1 hp.2
  simp only [ENNReal.ofReal_one, one_mul] at h
  exact ENNReal.toReal_mono ((L.flow.metric s).edist_ne_top x y) h
theorem pNM (h04 : kD.{u})
    {H : ℝ≥0∞} (hH : 0 < H) (hfinite : H ≠ ⊤)
    (L : akC.{u} (acV H)) {Q : ℝ} (hQ : 0 < Q)
    (hQ0 : ∀ x : L.carrier.carrier, (L.flow.connection 0).aF x ≤ Q)
    {s t : ℝ} (hs : s ∈ acV H)
    (ht : t ∈ acV H) (hst : s ≤ t) (x y : L.carrier.carrier) :
    ((L.flow.metric t).edist x y).toReal ≤ ((L.flow.metric s).edist x y).toReal := by
  have hs' : -H.toReal < s := ((chS hfinite ▸ hs) : s ∈ Ioc _ _).1
  rcases lt_or_eq_of_le ht.1 with aOw | rfl
  · exact pNK h04 hfinite L hs' aOw hst x y
  rcases lt_or_eq_of_le hst with bLj | rfl
  · have hzero : (0 : ℝ) ∈ closure (Ioo s 0) := by
      rw [closure_Ioo bLj.ne]
      exact ⟨bLj.le, le_rfl⟩
    have hsub : Ioo s 0 ⊆ acV H := by
      rw [chS hfinite]
      exact fun _ hτ => ⟨hs'.trans hτ.1, hτ.2.le⟩
    have hc : ContinuousWithinAt (fun τ => ((L.flow.metric τ).edist x y).toReal)
        (acV H) 0 :=
      pNJ h04 hH hfinite L hQ hQ0 x y
    exact ContinuousWithinAt.closure_le hzero (hc.mono hsub) continuousWithinAt_const
      (fun τ hτ => pNK h04 hfinite L hs' hτ.2 hτ.1.le x y)
  · exact le_rfl
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aKp
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem xnG (D : aO g)
    (hD : D.adt) (x : M)
    (adi : ∀ u v : Qb (𝓡 3) x,
      aO.afl g x u v → 0 ≤ D.jW x u v u v) :
    D.iQ x ≤ D.aF x := by
  let S : Set ℝ := {k | ∃ u v : Qb (𝓡 3) x,
    aO.afl g x u v ∧ k = D.jW x u v u v}
  have asM : 0 ≤ D.a1j x := by
    change 0 ≤ sInf S
    by_cases hS : S.Nonempty
    · apply le_csInf hS
      rintro k ⟨u, v, huv, rfl⟩
      exact adi u v huv
    · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sInf_empty]
  obtain ⟨a, b, c, hab, hbc, hmin, hscalar, hnorm⟩ :=
    D.eHK hD x
  have hc : 0 ≤ c := hmin ▸ asM
  have hb : 0 ≤ b := hc.trans hbc
  have ha : 0 ≤ a := hb.trans hab
  have hR : 0 ≤ D.aF x := by rw [hscalar]; positivity
  have hN : 0 ≤ D.iQ x := Real.sqrt_nonneg _
  apply (sq_le_sq₀ hN hR).mp
  rw [hnorm, hscalar]
  nlinarith only [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]
theorem xnH
    [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    (hC : kD.{u}) {T : ℝ} (hT : 0 < T)
    (F : bY 3 M (Ico 0 T))
    (hpos : ∀ x : M, ∀ v w : Qb (𝓡 3) x,
      aO.afl (F.metric 0) x v w →
        0 < (F.connection 0).oH x v w) :
    ∀ t ∈ Ico 0 T, ∀ x : M,
      (F.connection t).iQ x ≤ (F.connection t).aF x := by
  obtain ⟨m, hm, oC⟩ := PoincareMT.Proofs.wI.gHf
    F ⟨le_rfl, hT⟩ isClosed_univ (fun x _ => hpos x)
  intro t ht x
  have hpres : ∀ u v : Qb (𝓡 3) x,
      m * M04.aj1 (F.metric t) x u v ≤ (F.connection t).jW x u v u v := by
    rcases eq_or_lt_of_le ht.1 with heq | htime
    · subst t
      exact oC x (mem_univ x)
    · exact PoincareMT.Proofs.wI.jST F htime hm.le
        (fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩) isOpen_univ isClosed_univ
        oC t ⟨ht.1, le_rfl⟩ x (mem_univ x)
  apply xnG (F.connection t)
    (hC.acO 3 M (F.metric t) (F.connection t)) x
  intro u v huv
  have h := hpres u v
  have xnI : m ≤ (F.connection t).jW x u v u v := by
    simpa only [M04.aj1, huv.1, huv.2.1, huv.2.2,
      one_mul, zero_pow (by norm_num : 2 ≠ 0), sub_zero, mul_one] using h
  exact hm.le.trans xnI
end PoincareMT.aKp
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aKp
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M] [SecondCountableTopology M]
theorem xnT
    (hC : kD.{u}) {T : ℝ} (hT : 0 < T)
    (F : bY 3 M (Ico 0 T))
    (hpos : ∀ x : M, ∀ v w : Qb (𝓡 3) x,
      aO.afl (F.metric 0) x v w →
        0 < (F.connection 0).oH x v w) :
    ∃ epsilon C : ℝ, 0 < epsilon ∧ epsilon ≤ 1 ∧ 0 < C ∧
      ∀ t ∈ Ico 0 T, ∀ x : M,
        ((F.connection t).z6 x - (F.connection t).aF x ^ 2 / 3) /
          (F.connection t).aF x ^ (2 - epsilon) ≤ C := by
  obtain ⟨delta, hdelta, _, ab5⟩ := lVX hC hT F hpos
  obtain ⟨r, hr, jG⟩ := jSV hT F hpos
  have hR (t : ℝ) (ht : t ∈ Ico 0 T) (x : M) :
      0 < (F.connection t).aF x := hr.trans_le (jG t ht x)
  let epsilon := min (delta ^ 2) (1 / 2 : ℝ)
  have hepsilon : 0 < epsilon := lt_min (sq_pos_of_pos hdelta) (by norm_num)
  have dmH : epsilon ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have xnV : epsilon ≤ 2 * delta ^ 2 := by
    have h := min_le_left (delta ^ 2) (1 / 2 : ℝ)
    dsimp only [epsilon]
    nlinarith [sq_nonneg delta]
  let p := 2 - epsilon
  have hp : 1 ≤ p := by dsimp only [p]; linarith
  have hp' : p ≤ 2 := by dsimp only [p]; linarith
  let q := fun t x =>
    ((F.connection t).z6 x - (F.connection t).aF x ^ 2 / 3) /
      (F.connection t).aF x ^ p
  have hq0 : Continuous (q 0) :=
    (lVU (F.connection 0)
      (hC.acO 3 M (F.metric 0) (F.connection 0))
      (hR 0 ⟨le_rfl, hT⟩) p).continuous
  obtain ⟨C0, hC0⟩ := isCompact_univ.bddAbove_image hq0.continuousOn
  let C := max 1 C0
  have hCpos : 0 < C := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)
  have oC (x : M) : q 0 x ≤ C :=
    (hC0 ⟨x, mem_univ x, rfl⟩).trans (le_max_right _ _)
  have eRi := (hC.azp 3 M (Ico 0 T) F).continuousOn
  have dO7 := aaH.dMY F
  have fcO : Qk (fun z : ℝ × M => q z.1 z.2) (Ico 0 T ×ˢ univ) := by
    exact (dO7.sub ((eRi.pow 2).div_const 3)).div
      (eRi.rpow_const (fun z hz => Or.inl (hR z.1 hz.1 z.2).ne'))
      (fun z hz => (Real.rpow_pos_of_pos (hR z.1 hz.1 z.2) p).ne')
  refine ⟨epsilon, C, hepsilon, dmH, hCpos, ?_⟩
  intro t ht x
  let W := fun y s => q s y - C
  let W' := fun y s => deriv (fun a => q a y) s
  have htime (s : ℝ) (hs : s ∈ Icc 0 t) : s ∈ Ico 0 T :=
    ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hinterior (s : ℝ) (hs : s ∈ Ioc 0 t) : s ∈ interior (Ico 0 T) := by
    rw [interior_Ico]
    exact ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hW : Qk (Function.uncurry W) (univ ×ˢ Icc 0 t) := by
    exact (fcO.comp (continuous_snd.prodMk continuous_fst).continuousOn
      (fun z hz => ⟨htime z.2 hz.2, mem_univ z.1⟩)).sub continuousOn_const
  have hderiv : ∀ y s, s ∈ Ioc 0 t →
      HasDerivWithinAt (W y) (W' y s) (Icc 0 t) s := by
    intro y s hs
    have hd := xna hC F (hinterior s hs) y
      (hR s (htime s ⟨hs.1.le, hs.2⟩) y) p
    exact (hd.hasDerivAt.sub_const C).hasDerivWithinAt
  have hmax : ∀ y s, s ∈ Ioc 0 t → 0 < W y s →
      (∀ z, W z s ≤ W y s) → W' y s ≤ 0 * W y s := by
    intro y s hs _ hbound
    have hs' := htime s ⟨hs.1.le, hs.2⟩
    have hD := hC.acO 3 M (F.metric s) (F.connection s)
    obtain ⟨a, b, c, _, _, _, hscalar, hnorm, _⟩ :=
      lV0 (F.connection s) hD y (ab5 s hs' y)
    have aDz : 0 ≤ (F.connection s).z6 y -
        (F.connection s).aF y ^ 2 / 3 := by
      rw [hscalar, hnorm]
      exact Poincare.cJQ.fmP a b c
    have a2z := pEU (F.connection s) hD y hdelta.le
      (hR s hs' y) (ab5 s hs' y) xnV
    have gsr : IsLocalMax (q s) y := Filter.Eventually.of_forall (fun z => by
      have hz := hbound z
      dsimp only [W] at hz
      linarith only [hz])
    have h := xnb hC F (hinterior s hs)
      (hR s hs') hp hp' aDz (by
        dsimp only
        rwa [show 2 - p = epsilon by dsimp only [p]; ring]) gsr
    simpa only [zero_mul] using h
  have hcomp := Poincare.acI.dyL hW hderiv hmax
    (fun y => sub_nonpos.mpr (oC y))
  exact sub_nonpos.mp (hcomp x t ⟨ht.1, le_rfl⟩)
theorem xns
    (hC : kD.{u}) {T : ℝ} (hT : 0 < T)
    (F : bY 3 M (Ico 0 T))
    (hpos : ∀ x : M, ∀ v w : Qb (𝓡 3) x,
      aO.afl (F.metric 0) x v w →
        0 < (F.connection 0).oH x v w) :
    ∃ epsilon C : ℝ, 0 < epsilon ∧ epsilon ≤ 1 ∧ 0 < C ∧
      ∀ t ∈ Ico 0 T, ∀ x : M,
        ((F.connection t).z6 x - (F.connection t).aF x ^ 2 / 3) /
          (F.connection t).aF x ^ 2 ≤
            C / (F.connection t).aF x ^ epsilon := by
  obtain ⟨epsilon, C, hepsilon, dmH, hCpos, hbound⟩ :=
    xnT hC hT F hpos
  obtain ⟨r, hr, jG⟩ := jSV hT F hpos
  refine ⟨epsilon, C, hepsilon, dmH, hCpos, ?_⟩
  intro t ht x
  have hR := hr.trans_le (jG t ht x)
  have hquot :
      ((F.connection t).z6 x - (F.connection t).aF x ^ 2 / 3) /
          (F.connection t).aF x ^ 2 =
        (((F.connection t).z6 x - (F.connection t).aF x ^ 2 / 3) /
          (F.connection t).aF x ^ (2 - epsilon)) /
            (F.connection t).aF x ^ epsilon := by
    rw [div_div, ← Real.rpow_add hR, show (2 - epsilon) + epsilon = 2 by ring,
      Real.rpow_two]
  rw [hquot]
  exact div_le_div_of_nonneg_right (hbound t ht x) (Real.rpow_nonneg hR.le epsilon)
end PoincareMT.aKp
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xLz (g0 : k5)
    {bhH aZH : ℝ} (htip : 0 < bhH) (hmax : 0 < aZH) :
    ∃ k : ℝ, 0 < k ∧
      ∀ (M : Type u) [Qc M]
        [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qj M] [Qo M] [T3Space M] [SecondCountableTopology M],
      ∀ (g : RiemannianMetric 3 M) (e : Qr cZ M),
        Qg (𝓡 3) (𝓡 3) 1 e e.source →
        Qg (𝓡 3) (𝓡 3) 1 e.symm e.target →
        ∀ A : ℝ, 2 * bhH + aZH ≤ A → e.source = g0.metric.ball 0 A →
          (∀ x ∈ e.source, ∀ v : Qb (𝓡 3) x,
            g.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) ≤
              2 * g0.metric.cV x v) →
          (∀ x ∈ e.source, ∀ v : Qb (𝓡 3) x,
            g0.metric.cV x v ≤
              2 * g.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v)) →
          g.ball (e 0) bhH ⊆ e.target →
          ∀ z ∈ g.ball (e 0) bhH, ∀ r : ℝ, 0 < r → r ≤ aZH →
            ENNReal.ofReal (k * r ^ 3) ≤ m7 g (g.ball z r) := by
  obtain ⟨k, hk, hdensity⟩ := xLx g0
    (by positivity : 0 < 2 * bhH) hmax
  refine ⟨k, hk, ?_⟩
  intro M _ _ _ _ _ _ _ g e hf hi A hA hsource j4 jG hcover z hz r hr ck0
  have hzero : (0 : cZ) ∈ e.source := by
    rw [hsource]
    change g0.metric.edist 0 0 < ENNReal.ofReal A
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr (by linarith only [hA, htip, hmax])
  have w7 := g0.metric.jPF
    g e hf hi hzero (by norm_num : (0 : ℝ) < 2) hcover
    (fun x hx _ => jG x hx)
  obtain ⟨x, hx, rfl⟩ := w7 hz
  exact hdensity M g e hf hi A hA hsource j4 jG x hx.1 r hr ck0
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xJj {f : ℝ → ℝ} {H : ℝ}
    (hf : Qk f (Icc 0 1)) (hzero : f 0 ≤ H) (hone : H ≤ f 1) :
    ∃ b ∈ Icc (0 : ℝ) 1, f b = H ∧ ∀ s ∈ Icc 0 b, f s ≤ H := by
  have hclosed : IsClosed (Icc (0 : ℝ) 1 ∩ f ⁻¹' Ici H) :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  obtain ⟨b, hb, fO⟩ :=
    (isCompact_Icc.of_isClosed_subset hclosed inter_subset_left).exists_isLeast
      ⟨1, ⟨⟨zero_le_one, le_rfl⟩, hone⟩⟩
  have hvalue : f b = H := by
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hb.1.1
      (hf.mono (Icc_subset_Icc le_rfl hb.1.2)) ⟨hzero, hb.2⟩
    have hbs : b ≤ s := fO ⟨⟨hs.1, hs.2.trans hb.1.2⟩, hfs.ge⟩
    simpa only [le_antisymm hbs hs.2] using hfs
  refine ⟨b, hb.1, hvalue, ?_⟩
  intro s hs
  by_cases hsb : s = b
  · exact hsb ▸ hvalue.le
  · by_contra tW
    exact (not_le_of_gt (lt_of_le_of_ne hs.2 hsb))
      (fO ⟨⟨hs.1, hs.2.trans hb.1.2⟩, (lt_of_not_ge tW).le⟩)
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem xJk
    (g : RiemannianMetric 3 M) (D : aO g)
    (gamma : ℝ → M) (kN : Qk gamma (Icc 0 1))
    {H L : ℝ} (hL : 0 ≤ L)
    (nW : D.aF (gamma 0) ≤ H)
    (tW : H ≤ D.aF (gamma 1))
    (oM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      g.edist (gamma s) (gamma v) ≤ ENNReal.ofReal (L * |s - v|)) :
    ∃ delta : ℝ → M, delta 1 = gamma 0 ∧
      delta 0 ∈ connectedComponent (gamma 0) ∧
      D.aF (delta 0) = H ∧ ContinuousOn delta (Icc 0 1) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, D.aF (delta v) ≤ H) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
        g.edist (delta s) (delta v) ≤ ENNReal.ofReal (L * |s - v|) := by
  obtain ⟨b, hb, hvalue, aeP⟩ := xJj
    ((nD.atH D).continuous.comp_continuousOn kN) nW tW
  let f : ℝ → ℝ := fun v => b * (1 - v)
  have hmem (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : f v ∈ Icc 0 b := by
    dsimp only [f]
    exact ⟨mul_nonneg hb.1 (sub_nonneg.mpr hv.2), by nlinarith [mul_nonneg hb.1 hv.1]⟩
  have hmaps : MapsTo f (Icc 0 1) (Icc 0 1) :=
    fun v hv => ⟨(hmem v hv).1, (hmem v hv).2.trans hb.2⟩
  let delta := gamma ∘ f
  have hzero : delta 0 = gamma b := by simp only [delta, Function.comp_apply, f, sub_zero, mul_one]
  have hone : delta 1 = gamma 0 := by simp only [delta, Function.comp_apply, f, sub_self, mul_zero]
  have xO : gamma b ∈ connectedComponent (gamma 0) :=
    (isPreconnected_Icc.image gamma kN).subset_connectedComponent
      ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ⟨b, hb, rfl⟩
  refine ⟨delta, hone, hzero ▸ xO, ?_, ?_, ?_, ?_⟩
  · rw [hzero]
    exact hvalue
  · exact kN.comp (by fun_prop : ContinuousOn f (Icc 0 1)) hmaps
  · intro v hv
    exact aeP _ (hmem v hv)
  · intro s hs v hv
    have h := oM _ (hmaps hs) _ (hmaps hv)
    have hdiff : |f s - f v| = b * |s - v| := by
      have heq : f s - f v = b * (v - s) := by dsimp only [f]; ring
      rw [heq, abs_mul, abs_of_nonneg hb.1, abs_sub_comm]
    rw [hdiff] at h
    exact h.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hb.2) hL))
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
variable {M : Type u} [Qc M] [T3Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qj M] [Qo M] [SecondCountableTopology M]
theorem xKt
    (g h : RiemannianMetric 3 M) (q : M) {R k : ℝ} (hR : 0 < R)
    (j4 : ∀ x : M, ∀ w : Qb (𝓡 3) x,
      h.inner x w w ≤ g.inner x w w)
    (jG : ∀ x ∈ closure (g.ball q R), ∀ w : Qb (𝓡 3) x,
      Real.exp (-1 / 4 : ℝ) * g.inner x w w ≤ h.inner x w w)
    (z9 : ENNReal.ofReal (k * (R / 2) ^ 3) ≤
      m7 g (g.ball q (R / 2))) :
    ENNReal.ofReal ((k / 8) * (R / 2) ^ 3) ≤
      m7 h (h.ball q (R / 2)) := by
  have hopen (r : ℝ) : IsOpen (g.ball q r) := by
    let : PseudoEMetricSpace M := g.btQ
    exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
  let e := OpenPartialHomeomorph.ofSet (g.ball q R) (hopen R)
  have hnorm : ∀ x ∈ e.source, ∀ w : Qb (𝓡 3) x,
      g.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x w) ≤ 2 * h.cV x w := by
    intro x hx w
    change g.cV x (mfderiv (𝓡 3) (𝓡 3) id x w) ≤ _
    rw [mfderiv_id, ContinuousLinearMap.id_apply]
    exact PoincareMT.je.pMQ g h x w
      (jG x (subset_closure hx) w)
  have hsub : g.ball q (R / 2) ⊆ e.source := by
    intro x hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith : R / 2 ≤ R))
  have hvol := nD.dEt h g e
    (show ContMDiffOn (𝓡 3) (𝓡 3) 1 e e.source from contMDiffOn_id)
    (by norm_num : (0 : ℝ) < 2) hnorm (hopen (R / 2)).measurableSet hsub
  change m7 g (id '' g.ball q (R / 2)) ≤ _ at hvol
  simp only [image_id] at hvol
  norm_num at hvol
  have hball := (PoincareMT.je.pMR g h q hR j4 jG).1
  have hbound := z9.trans (hvol.trans (mul_le_mul' le_rfl (measure_mono hball)))
  calc
    ENNReal.ofReal ((k / 8) * (R / 2) ^ 3) =
        ENNReal.ofReal (1 / 8 : ℝ) * ENNReal.ofReal (k * (R / 2) ^ 3) := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (1 / 8 : ℝ) *
        (8 * m7 h (h.ball q (R / 2))) := mul_le_mul_right hbound _
    _ = m7 h (h.ball q (R / 2)) := by
      rw [← mul_assoc]
      have hcancel : ENNReal.ofReal (1 / 8 : ℝ) * 8 = 1 := by
        rw [← show ENNReal.ofReal (8 : ℝ) = (8 : ℝ≥0∞) by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)]
        norm_num
      rw [hcancel, one_mul]
theorem xKu {J : Set ℝ} (F : bY 3 M J)
    {b v A L R k : ℝ} (q : M) (hR : 0 < R) (hA : 1 ≤ A) (hL : 0 < L)
    (hv : 0 ≤ v) (hJ : Icc b (b + v) ⊆ J)
    (hsec : ∀ s ∈ Icc b (b + v), ∀ x : M, ∀ w z : Qb (𝓡 3) x,
      0 ≤ (F.connection s).jW x w z w z)
    (hscalar : ∀ x ∈ closure ((F.metric b).ball q R), ∀ s ∈ Icc b (b + v),
      (F.connection s).aF x ≤ 8 * L)
    (aed : A * L * v ≤ 1 / 64)
    (z9 : ENNReal.ofReal (k * (R / 2) ^ 3) ≤
      m7 (F.metric b) ((F.metric b).ball q (R / 2))) :
    ENNReal.ofReal ((k / 8) * (R / 2) ^ 3) ≤
      m7 (F.metric (b + v / 2))
        ((F.metric (b + v / 2)).ball q (R / 2)) := by
  have ht : b + v / 2 ∈ Icc b (b + v) := ⟨by linarith, by linarith⟩
  have d7 := PoincareMT.je.pMS F hA hL hv hJ
    hsec hscalar aed
  apply xKt (F.metric b) (F.metric (b + v / 2)) q hR
    (fun x w => PoincareMT.je.jU0 F ht.1
      ((Icc_subset_Icc le_rfl ht.2).trans hJ)
      (fun s hs => hsec s ((Icc_subset_Icc le_rfl ht.2) hs)) x w)
    (fun x hx w => (d7 _ ht x hx w).1) z9
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.je
open Proofs.wI
theorem xIl (P : aBn.{u})
    {K : agd} (p : afC K)
    {F : kW.{u}} (ab5 : ai7 F)
    {T r : ℝ} {hT : 0 < T} {hTF : T ∈ F.vO}
    {x : (F.slice T).carrier} (H : cJ5 T hT hTF x r)
    (bT7 : wO p.i ≤ T)
    (bo9 : T ≤ wO (p.i + 1))
    (bnb : blj H.e9.geometry.toacL
      T (wO (p.i - 1))
      ((H.e9.geometry.ag2 T).identification H.center).val)
    (M : dUS H.e9.geometry.toacL
      T (wO (p.i - 1))
      ((H.e9.geometry.ag2 T).identification H.center).val
      bnb) :
    ∃ endpoint : H.e9.geometry.toacL.Point,
      ∃ path : zH H.e9.geometry.toacL T 0
        (T - wO (p.i - 1))
        ((H.e9.geometry.ag2 T).identification H.center).val
        endpoint,
        ajV path ∧
        ag5 H.e9.geometry.toacL path ≤
          3 * Real.sqrt (T - wO (p.i - 1)) ∧
        ∃ tau : ℝ,
          tau ∈ Icc (max (p.setup.epsilon ^ 2) (T - wO p.i))
            (T - wO (p.i - 1) - p.setup.epsilon ^ 2) ∧
          T - tau ≤ wO p.i - wO (p.i - 1) / 4 ∧
          afA H.e9.geometry.toacL.wC
            (path.curve tau) < (p.r (Fin.last p.i))⁻¹ ^ 2 := by
  obtain ⟨hS, _, aCV⟩ := gIk p bT7 bo9
  have hstart : wO (p.i - 1) < T := by linarith
  obtain ⟨endpoint, path, hmin, afT, _⟩ := M.pLY hstart
  have ko :
      Icc (T - (T - wO (p.i - 1))) T ⊆
        H.e9.history.generalized.interval := by
    rw [H.e9.history.aPg]
    intro t ht
    exact ⟨by linarith [ht.1, bro (p.i - 1)], ht.2⟩
  have hscalar := l0p P ab5 H.e9 path ko
  obtain ⟨tau, kB, nW⟩ := pLZ path (sq_nonneg _)
    (pL0 p hS) hscalar afT
  obtain ⟨l0y, _⟩ := pL1 p bT7 bo9 kB
  refine ⟨endpoint, path, hmin, afT, tau, l0y, ?_, nW⟩
  rw [gIl p]
  linarith [kB.1]
theorem xIm {K : agd}
    (p : afC K) {T tau iw6 b : ℝ}
    (aby : T - tau ≤ wO p.i - wO (p.i - 1) / 4)
    (aOs : iw6 ≤ wO (p.i - 1) / 2)
    (ahL : wO p.i - iw6 / 2 < b) :
    T - tau < b := by
  linarith
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.je
open Proofs.wI
private theorem xIH
    {F : kW.{u}} {s t : ℝ} (hst : s = t)
    {x : (F.slice s).carrier} {y : (F.slice t).carrier} (hxy : HEq x y)
    (hpos : auT F s x) : auT F t y := by
  subst t
  rw [← eq_of_heq hxy]
  exact hpos
theorem xII
    {F : kW.{u}} {W : al9 F}
    (R : cnN W) {T b a S : ℝ}
    (U : TopologicalSpace.Opens (F.slice T).carrier)
    (hcompact : Ql (U : Set (F.slice T).carrier))
    (e : rJ F (F.slice T) T 1 (Icc b 0) U)
    (ahM : Icc (T + b) T ⊆ R.history.generalized.interval)
    (agZ : ∀ h z, z ∈ U → HEq (e.forward 0 h z) z)
    (hT : T ∈ R.history.generalized.interval)
    (center : (R.history.generalized.slice T).carrier) (x0 : U)
    (hcenter : R.history.history.forward T hT center = x0.val)
    (ha : a ∈ Ioc b 0)
    (hnot : ∀ z : U, ¬ auT F (T + a / 1)
      (e.forward a ⟨ha.1.le, ha.2⟩ z.val))
    {endpoint : R.geometry.toacL.Point}
    (path : zH R.geometry.toacL T 0 S
      ((R.geometry.ag2 T).identification center).val endpoint)
    {tau : ℝ} (kB : tau ∈ Ioc 0 S) (aeP : T - tau < T + a / 1) :
    ¬ cJ7 R.history.history (path.curve tau) := by
  intro mo
  let sigma := -a
  have oO : sigma ∈ Icc 0 S := by
    simp only [div_one] at aeP
    exact ⟨neg_nonneg.mpr ha.2, by dsimp [sigma]; linarith [kB.2]⟩
  have xIK : sigma ≤ tau := by
    simp only [div_one] at aeP
    dsimp [sigma]
    linarith
  have lB : (path.curve sigma).1 = T + a / 1 := by
    have h : (path.curve sigma).1 = T - sigma := path.ay6 sigma oO
    simpa only [sigma, sub_neg_eq_add, div_one] using h
  have htime : (path.curve sigma).1 ∈ R.history.generalized.interval := by
    rw [lB]
    apply ahM
    simp only [div_one]
    constructor <;> linarith [ha.1, ha.2]
  have aw7 : b < -sigma := by simpa only [sigma, neg_neg] using ha.1
  obtain ⟨s, hs, z, hsa, aar⟩ := pLX R U hcompact e
    ahM agZ hT center x0 hcenter path oO aw7 htime
  have heq : s = a := by simpa only [sigma, neg_neg] using hsa
  clear hsa
  subst s
  have hp := l0o R path oO ⟨kB.1.le, kB.2⟩
    xIK mo
  exact hnot z (xIH lB aar (hp htime))
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
theorem xIL
    (j5 : aaM.{u} 3)
    (acC : avd.{u} 3)
    (bPo : cAx.{u} 3)
    (cH9 : b1b.{u} 3)
    {auO l0 V epsilon age : ℝ} (Q : bvJ.{u} 3 auO l0 V)
    (hepsilon : 0 < epsilon) (aoM : 0 < age)
    {F : kW.{u}} {origin a tau r : ℝ} (ha : a < 0)
    (U : TopologicalSpace.Opens (F.slice origin).carrier)
    [CompactSpace U] [Qn U]
    (e : rJ F (F.slice origin) origin 1 (Icc a 0) U)
    (he : ∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y)
    (G : bY 3 U (Icc (origin + a) origin))
    (d7 : ∀ s (hs : s ∈ Icc a 0) (y : U) (v w : Qb (𝓡 3) y),
      (F.metric (origin + s / 1)).inner (e.forward s hs y.val)
        (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y v)
        (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y w) =
          (G.metric (origin + s / 1)).inner y v w)
    (hnorm : ∀ s (hs : s ∈ Icc a 0) (y : U),
      (G.connection (origin + s / 1)).iQ y =
        (F.connection (origin + s / 1)).iQ (e.forward s hs y.val))
    (x : U) (exu : tau < -a) (ecE : tau ≤ auO) (jUK : age ≤ tau)
    (A : Set U) (hA : IsOpen A)
    (cb4 : ∀ y ∈ A, aat G origin x y tau ≤ l0)
    (z9 : ENNReal.ofReal V ≤ m7 (G.metric (origin - tau)) A)
    (hr : 0 < r) (byH : r ≤ epsilon)
    (test : rJ F (F.slice origin) origin 1 (Icc (-r ^ 2) 0)
      ((F.metric origin).ball x.val r))
    (agZ : ∀ hs y, y ∈ (F.metric origin).ball x.val r →
      HEq (test.forward 0 hs y) y)
    (kq : ∀ s (hs : s ∈ Icc (-r ^ 2) 0),
      ∀ y ∈ (F.metric origin).ball x.val r,
        (F.connection (origin + s / 1)).iQ (test.forward s hs y) ≤ r⁻¹ ^ 2) :
    ENNReal.ofReal ((Q.kappa * Proofs.je.ew7 epsilon age ^ 3) * r ^ 3) ≤
      m7 (F.metric origin) ((F.metric origin).ball x.val r) := by
  have yP (y : U) (v w : Qb (𝓡 3) y) :
      (G.metric origin).inner y v w = (F.metric origin).inner y.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice origin).carrier) y v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → (F.slice origin).carrier) y w) := by
    have bDo :
        (⟨origin + 0 / 1, fun z : U => e.forward 0 ⟨ha.le, le_rfl⟩ z.val⟩ :
          (t : ℝ) × (U → (F.slice t).carrier)) =
            ⟨origin, (Subtype.val : U → (F.slice origin).carrier)⟩ := by
      apply Sigma.ext (by simp)
      apply Function.hfunext rfl
      intro z z' hzz
      cases hzz
      exact he _ z.val z.property
    have hpull := congrArg (fun p : (t : ℝ) × (U → (F.slice t).carrier) =>
      (F.metric p.1).inner (p.2 y)
        (mfderiv (𝓡 3) (𝓡 3) p.2 y v) (mfderiv (𝓡 3) (𝓡 3) p.2 y w)) bDo
    exact (congrArg (fun t => (G.metric t).inner y v w)
      (show origin + 0 / 1 = origin by simp)).symm.trans
        ((d7 0 ⟨ha.le, le_rfl⟩ y v w).symm.trans hpull)
  have hball := pL2 U (G.metric origin) (F.metric origin) yP x r
  have fTG : ∀ t ∈ Icc (origin + a) origin, origin - r ^ 2 ≤ t →
      ∀ y ∈ (G.metric origin).ball x r, (G.connection t).iQ y ≤ r⁻¹ ^ 2 := by
    intro t ht htr y hy
    have hs : t - origin ∈ Icc a 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have fYj : t - origin ∈ Icc (-r ^ 2) 0 := ⟨by linarith, hs.2⟩
    have hI : Icc (t - origin) 0 ⊆ Icc a 0 := Icc_subset_Icc hs.1 le_rfl
    have hJ : Icc (t - origin) 0 ⊆ Icc (-r ^ 2) 0 := Icc_subset_Icc fYj.1 le_rfl
    have fYk : y.val ∈ (F.metric origin).ball x.val r := hball ⟨y, hy, rfl⟩
    have hagree : e.forward (t - origin) hs y.val =
        test.forward (t - origin) fYj y.val :=
      fXl e test hs.2 hI hJ y.val y.property y.val fYk
        (eq_of_heq ((he _ y.val y.property).trans (agZ _ y.val fYk).symm))
    have hc : origin + (t - origin) / 1 = t := by simp only [div_one, add_sub_cancel]
    have hn : (G.connection t).iQ y =
        (F.connection (origin + (t - origin) / 1)).iQ
          (e.forward (t - origin) hs y.val) :=
      (congrArg (fun s => (G.connection s).iQ y) hc).symm.trans
        (hnorm (t - origin) hs y)
    rw [hn, hagree]
    exact kq (t - origin) fYj y.val fYk
  have hvol := xIM j5 acC bPo cH9 Q hepsilon aoM
    (by linarith : origin + a < origin) G x (by linarith) ecE jUK
    A hA cb4 z9 hr byH fTG
  exact hvol.trans
    (pL3 U (G.metric origin) (F.metric origin) yP x r)
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xJm
    (j5 : aaM.{u} 3)
    (acC : avd.{u} 3)
    (bPo : cAx.{u} 3)
    (cH9 : b1b.{u} 3)
    {l0 V : ℝ} (U : bvJ.{u} 3 1 l0 V)
    {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [T3Space M] [SecondCountableTopology M] [Qj M] [Qo M]
    [CompactSpace M] [Qn M]
    {b T tau r : ℝ} (hbt : b < T) (F : bY 3 M (Icc b T)) (x : M)
    (exu : tau < T - b) (hlo : 3 * (T - b) / 4 ≤ tau)
    (E : Set M) (hE : IsOpen E)
    (cb4 : ∀ y ∈ E, aat F T x y tau ≤ l0)
    (z9 : ENNReal.ofReal (V * Real.sqrt (T - b) ^ 3) ≤
      m7 (F.metric (T - tau)) E)
    (hr : 0 < r) (hsize : r ^ 2 ≤ 8 * (T - b))
    (kq : ∀ s ∈ Icc b T, T - r ^ 2 ≤ s → ∀ y ∈ (F.metric T).ball x r,
      (F.connection s).iQ y ≤ r⁻¹ ^ 2) :
    ENNReal.ofReal ((U.kappa / 64) * r ^ 3) ≤
      m7 (F.metric T) ((F.metric T).ball x r) := by
  have hd : 0 < T - b := sub_pos.mpr hbt
  have azm : 0 < r / 4 := div_pos hr (by norm_num)
  have fYf : (r / 4) ^ 2 ≤ tau := by nlinarith
  have ahJ : (F.metric T).ball x (r / 4) ⊆ (F.metric T).ball x r := by
    intro y hy
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have xJn : ∀ s ∈ Icc (T - (r / 4) ^ 2) T,
      ∀ y ∈ (F.metric T).ball x (r / 4),
        (F.connection s).iQ y ≤ (r / 4)⁻¹ ^ 2 := by
    intro s hs y hy
    have hsI : s ∈ Icc b T := ⟨by linarith [hs.1], hs.2⟩
    apply (kq s hsI (by nlinarith [hs.1]) y (ahJ hy)).trans
    apply (sq_le_sq₀ (inv_nonneg.mpr hr.le) (inv_nonneg.mpr azm.le)).mpr
    exact (inv_le_inv₀ hr azm).mpr (by linarith)
  have hv := xJo j5 acC bPo cH9 U hbt F x
    (by linarith) exu E hE cb4 z9 azm fYf xJn
  have hv' := pIu (F.metric T) x (kappa := U.kappa) hr.le
    (by norm_num : (1 / 4 : ℝ) ≤ 1)
    (by simpa only [one_div, mul_comm, div_eq_mul_inv, one_mul] using hv)
  convert hv' using 1
  congr 1
  ring
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Proofs.je
theorem pMC
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (compatible : S.avL p)
    {F : kW.{u}} {O : adG F}
    (old : apF p F O) (ab5 : ai7 F)
    {origin c H B : ℝ} {U : Set (F.slice origin).carrier}
    (e : rJ F (F.slice origin) origin 1 (Icc c 0) U)
    (hc : c ≤ 0) (hH : 0 < H) (oW : (p.r (Fin.last p.i))⁻¹ ^ 2 ≤ H)
    (hB : wI.bcJ S ≤ B)
    (hbase : ∀ h x, x ∈ U → HEq (e.forward 0 h x) x)
    (z5 : ∀ x ∈ U, (F.connection origin).aF x ≤ 2 * H)
    (hold : ∀ s ∈ Ioo c 0,
      origin + s / 1 ∈ abg O ∩ cu7 p)
    (fYu : ∀ s (hs : s ∈ Ioo c 0), ∀ x ∈ U,
      ¬ auT F (origin + s / 1)
        (e.forward s (Ioo_subset_Icc_self hs) x))
    (tO : 64 * B * H * (-c) ≤ 1) :
    ∀ s (hs : s ∈ Icc c 0), ∀ x ∈ U,
      (F.connection (origin + s / 1)).aF (e.forward s hs x) ≤ 4 * H ∧
      (F.connection (origin + s / 1)).iQ (e.forward s hs x) ≤
        13 * max (4 * H) (Real.exp 4) := by
  let P44 : aqZ.{u} := ⟨P.m04, P.m13.a4h⟩
  let r := (Real.sqrt H)⁻¹
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hH)
  have hrH : r⁻¹ ^ 2 = H := by
    dsimp only [r]
    rw [inv_inv, Real.sq_sqrt hH.le]
  have am1 : 0 < B := (wI.exy S).trans_le hB
  have hzero : 0 ∈ Icc c 0 := ⟨hc, le_rfl⟩
  have w8 (x : (F.slice origin).carrier) (hx : x ∈ U) :
      ∀ s ∈ Icc c 0, wI.aUQ e x s ≤ 4 * H := by
    have hstart : wI.aUQ e x 0 ≤ 2 * r⁻¹ ^ 2 := by
      rw [wI.byR e x 0 hzero, hrH]
      have hp : (⟨origin + 0 / 1, e.forward 0 hzero x⟩ :
          (t : ℝ) × (F.slice t).carrier) = ⟨origin, x⟩ := by
        apply Sigma.ext (by simp)
        exact hbase hzero x hx
      have heq := congrArg (fun q : (t : ℝ) × (F.slice t).carrier =>
        (F.connection q.1).aF q.2) hp
      exact heq ▸ z5 x hx
    have apU : ∀ s ∈ Ioo c 0, origin + s / 1 ∉ F.lG →
        r⁻¹ ^ 2 ≤ wI.aUQ e x s →
          |wI.cvb e x s| ≤ B * wI.aUQ e x s ^ 2 := by
      intro s hs _hregular tW
      have b8Y : H ≤ (F.connection (origin + s / 1)).aF
          (e.forward s (Ioo_subset_Icc_self hs) x) := by
        simpa only [hrH, wI.byR e x s (Ioo_subset_Icc_self hs)] using tW
      have c2S := iwc S p compatible old (hold s hs)
        (e.forward s (Ioo_subset_Icc_self hs) x) (oW.trans b8Y)
      have aVy := wI.jUY S F (origin + s / 1)
        (e.forward s (Ioo_subset_Icc_self hs) x) c2S (fYu s hs x hx)
      classical
      simpa only [wI.aUQ, wI.cvb,
        dif_pos (Ioo_subset_Icc_self hs)] using
        aVy.2.2.trans (mul_le_mul_of_nonneg_right hB (sq_nonneg _))
    have h := wI.gH2 P44 ab5 e hx hc am1 hr
      hstart apU (by simpa only [hrH] using tO)
    simpa only [hrH] using h
  intro s hs x hx
  have hscalar : (F.connection (origin + s / 1)).aF
      (e.forward s hs x) ≤ 4 * H := by
    simpa only [wI.byR e x s hs] using w8 x hx s hs
  have ht := e.afN (mem_image_of_mem _ hs)
  exact ⟨hscalar, (wI.gHb P.towI (ab5 _ ht)
    (mem_univ (e.forward s hs x))).trans
      (mul_le_mul_of_nonneg_left (max_le_max_right _ hscalar) (by norm_num))⟩
theorem ixz
    (P : alX.{u}) {F : kW.{u}}
    (ab5 : ai7 F) {origin c K : ℝ}
    {U : Set (F.slice origin).carrier}
    (e : rJ F (F.slice origin) origin 1 (Icc c 0) U)
    (hU : IsOpen U) (hK : 0 ≤ K)
    (hbase : ∀ h x, x ∈ U → HEq (e.forward 0 h x) x)
    (hRm : ∀ s (hs : s ∈ Icc c 0), ∀ x ∈ U,
      (F.connection (origin + s / 1)).iQ (e.forward s hs x) ≤ K)
    (tO : 6 * K * (-c) ≤ 1 / 2) :
    ∀ s (hs : s ∈ Icc c 0), ∀ x ∈ U, ∀ v : Qb (𝓡 3) x,
      (F.metric origin).inner x v v ≤
          2 * (F.metric (origin + s / 1)).inner (e.forward s hs x)
            (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v)
            (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v) ∧
        (F.metric (origin + s / 1)).inner (e.forward s hs x)
            (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v)
            (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v) ≤
          2 * (F.metric origin).inner x v v := by
  intro s hs x hx v
  apply wI.gHY ⟨P.m04, P.m13.a4h⟩
    ab5 e hU hbase hx v hs ?_ (fun t ht => hRm t ht x hx)
  exact (mul_le_mul_of_nonneg_left (neg_le_neg hs.1) (mul_nonneg (by norm_num) hK)).trans tO
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xxP (P : alX.{u})
    (S : afB.{u})
    (p : afC S.constants) (compatible : S.avL p)
    (H L k0 : ℝ) (oW : (p.r (Fin.last p.i))⁻¹ ^ 2 ≤ H) (hk0 : 0 < k0) :
    ∃ d k : ℝ, 0 < d ∧ 0 < k ∧ d ≤ (Real.sqrt H)⁻¹ ∧
      ∀ (F : kW.{u}) (O : adG F),
        apF p F O →
        ∀ t ∈ abg O ∩ cu7 p,
          ∀ gamma : ℝ → (F.slice t).carrier,
            Qk gamma (Icc 0 1) →
            ¬ auT F t (gamma 0) →
            (∀ v ∈ Icc (0 : ℝ) 1,
              (F.connection t).aF (gamma v) ≤ H) →
            (∀ v ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
              (F.metric t).edist (gamma v) (gamma w) ≤
                ENNReal.ofReal (L * |v - w|)) →
            ENNReal.ofReal (k0 * d ^ 3) ≤ m7 (F.metric t)
              ((F.metric t).ball (gamma 0) d) →
            ENNReal.ofReal (k * d ^ 3) ≤ m7 (F.metric t)
              ((F.metric t).ball (gamma 1) d) := by
  have hH : 0 < H :=
    (pow_pos (inv_pos.mpr (p.r_pos (Fin.last p.i))) 2).trans_le oW
  let B := max 1 (wI.bcJ S)
  have hB1 : (1 : ℝ) ≤ B := le_max_left _ _
  have hB : wI.bcJ S ≤ B := le_max_right _ _
  let s := (Real.sqrt H)⁻¹
  have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hH)
  let iG := s / (8 * B)
  have ajU : 0 < iG := xLl S hH hB
  have eSb : iG ≤ s := div_le_self hs.le (by linarith)
  let d := iG / 4
  have hd : 0 < d := div_pos ajU (by norm_num)
  have xLm : 2 * d ≤ iG := by dsimp only [d]; linarith
  have hds : d ≤ s := (by dsimp only [d]; linarith : d ≤ iG).trans eSb
  let K := 13 * max (2 * H) (Real.exp 4)
  have hK : 0 < K := mul_pos (by norm_num)
    ((Real.exp_pos 4).trans_le (le_max_right _ _))
  let A := 2 * d * Real.sqrt K
  have hA : 0 < A := mul_pos (mul_pos (by norm_num) hd) (Real.sqrt_pos.mpr hK)
  have bBT : (A / (2 * d)) ^ 2 = K := by
    dsimp only [A]
    rw [mul_div_cancel_left₀ _ (show 2 * d ≠ 0 by positivity), Real.sq_sqrt hK.le]
  let k := fnw A ^ fnv L d * k0
  have hk : 0 < k := mul_pos (pow_pos (pM0 A).1 _) hk0
  refine ⟨d, k, hd, hk, hds, ?_⟩
  intro F O old t ht gamma kN mo hscalar oM z9
  let : CompactSpace (F.slice t).carrier :=
    isCompact_univ_iff.mp (F.aLV t (O.adn ht.1))
  have xLn := xLo P S F t hH oW hB
    (iwc S p compatible old ht)
    (old.amQ t ht.1 (O.adn ht.1)) gamma kN mo hscalar
  have kq : ∀ v ∈ Icc (0 : ℝ) 1, ∀ z ∈ (F.metric t).ball (gamma v) (2 * d),
      (F.connection t).iQ z ≤ (A / (2 * d)) ^ 2 := by
    intro v hv z hz
    rw [bBT]
    exact (xLn v hv z (hz.trans_le (ENNReal.ofReal_le_ofReal xLm))).2
  exact xIh (F.metric t) (F.connection t) gamma hA hd hk0
    oM (fun _ _ => isClosed_closure.isCompact) kq z9
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.je
variable {M : Type*} [Qc M] [Qj M] [Qo M] [T3Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem pE8 (N : nJ g)
    {C H : ℝ} (hC : N.aan ≤ C) (hH : 0 < H)
    {x : M} (hx : x ∈ N.core) (hscalar : H ≤ N.connection.aF x) :
    N.carrier ⊆ g.ball x (C * H ^ (-1 / 2 : ℝ)) := by
  have hxN := N.ebs hx
  obtain ⟨b, _, hratio⟩ := N.aKj
  have hbounded : BddAbove (range (fun z : N.carrier => N.connection.aF z)) :=
    ⟨b * N.connection.aF x, by
      rintro _ ⟨z, rfl⟩
      exact hratio x hxN z z.2⟩
  have hsup : H ≤ aem g N.connection N.carrier :=
    hscalar.trans (le_csSup hbounded ⟨⟨x, hxN⟩, rfl⟩)
  have hpow := Real.rpow_le_rpow_of_nonpos hH hsup (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  have aao : N.aan * aem g N.connection N.carrier ^
      (-1 / 2 : ℝ) ≤ C * H ^ (-1 / 2 : ℝ) :=
    (mul_le_mul_of_nonneg_left hpow N.axN.le).trans
      (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hH.le _))
  intro z hz
  change g.edist x z < ENNReal.ofReal (C * H ^ (-1 / 2 : ℝ))
  exact ((bqQ N.carrier x z).trans
    (gFt hxN hz)).trans_lt
      (N.aPT.trans_le (ENNReal.ofReal_le_ofReal aao))
theorem xou (N : nJ g)
    {C H J : ℝ} (hC : N.aan ≤ C) {x : M} (hx : x ∈ N.core)
    (hlo : H ≤ N.connection.aF x) (hhi : N.connection.aF x ≤ J) :
    H / C ≤ N.connection.aF N.j9.center ∧
      N.connection.aF N.j9.center ≤ C * J := by
  have hCpos := N.axN.trans_le hC
  have hxN := N.ebs hx
  have j6 : N.j9.center ∈ N.carrier :=
    N.aoh (N.j9.abQ N.j9.aay)
  have hRc := N.ahx _ j6
  have hRx := N.ahx _ hxN
  have acM := pE9 N hx
  rw [N.baK] at acM
  constructor
  · apply (div_le_iff₀ hCpos).mpr
    exact hlo.trans (acM.trans (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hC hRc.le))
  · obtain ⟨b, hb, hratio⟩ := N.aKj
    calc
      _ ≤ b * N.connection.aF x := hratio _ hxN _ j6
      _ ≤ C * N.connection.aF x :=
        mul_le_mul_of_nonneg_right (hb.le.trans hC) hRx.le
      _ ≤ C * J := mul_le_mul_of_nonneg_left hhi hCpos.le
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.je
theorem xpT
    {cQE epsilon A H : ℝ} (ive : fW9.{u} cQE)
    (hepsilon : 0 < epsilon) (cQ : epsilon ≤ cQE) (hA : 0 < A)
    {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [Qj M] [Qo M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [Qn M]
    {g : RiemannianMetric 3 M} (D : aO g)
    (hD : D.adt) (hcomplete : mC g)
    (yZ : ∀ x, D.aaO x)
    (mo : ∀ x (v w : Qb (𝓡 3) x),
      aO.afl g x v w → 0 < D.oH x v w)
    (a0E : ∀ x, H ≤ D.aF x →
      (∃ N : d9 g, N.connection = D ∧ N.epsilon = epsilon ∧
        D.aF x ≤ A * D.aF N.center) ∨ Ql (univ : Set M)) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, D.iQ x ≤ B := by
  by_cases hcompact : Ql (univ : Set M)
  · exact pFf D hcompact
  obtain ⟨iva, cmb, jg⟩ := ive g D hcomplete mo epsilon hepsilon cQ
  let B := max 1 (max H (A * iva⁻¹ ^ 2))
  refine ⟨B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x
  apply (D.cq0 hD x (yZ x)).trans
  by_cases hx : H ≤ D.aF x
  · rcases a0E x hx with ⟨N, hN, he, hR⟩ | hc
    · have hcenter := xpt N cmb (jg N hN he)
      rw [hN] at hcenter
      exact (hR.trans (mul_le_mul_of_nonneg_left hcenter hA.le)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · exact (hcompact hc).elim
  · exact (le_of_not_ge hx).trans ((le_max_left _ _).trans (le_max_right _ _))
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.je
theorem xoV
    {M A : Type*} [Qc M] [Qc A]
    [T3Space M] [Qn M] [CompactSpace A] [Nonempty A]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qd (Qa ℝ (Fin 2)) A]
    [Qe (𝓡 3) ∞ M] [Qe (𝓡 2) ∞ A]
    {g : RiemannianMetric 3 M} (D : aO g)
    (hD : D.adt) (hg : mC g)
    (hsec : D.ahW)
    (V : (x : M) → Qb (𝓡 3) x)
    (hV : ContMDiff (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ (T% V))
    (hunit : ∀ x, g.inner x (V x) (V x) = 1)
    (aum : ∀ x v, D.connection V x v = 0)
    (aag : ∀ x, D.e4 x (V x) (V x) = 0)
    (F : A → M) (hF : ContMDiff (𝓡 2) (𝓡 3) ∞ F)
    (adH : ∀ z, ∃ a b : Qb (𝓡 2) z,
      0 < D.jW (F z)
        (mfderiv (𝓡 2) (𝓡 3) F z a) (mfderiv (𝓡 2) (𝓡 3) F z b)
        (mfderiv (𝓡 2) (𝓡 3) F z a) (mfderiv (𝓡 2) (𝓡 3) F z b)) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, D.iQ x ≤ B := by
  obtain ⟨dQ, hzero, aaV, aak, hadd⟩ :=
    xoH g hg V hV hunit
  have a95 (z : A) :
      Function.Injective (mfderiv (𝓡 2) (𝓡 3) F z) ∧
        V (F z) ∉ range (mfderiv (𝓡 2) (𝓡 3) F z) := by
    apply xoU D hD (F z) (hsec (F z))
      (mfderiv (𝓡 2) (𝓡 3) F z).toLinearMap (V (F z))
    · intro hz
      have hu := hunit (F z)
      simp [hz] at hu
    · exact aag (F z)
    · exact adH z
  exact xoW D hV aum aaV aak
    hzero hadd (isCompact_range hF.continuous) (range_nonempty F)
    (xoX V dQ hzero aaV aak hadd F hF a95)
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type*} [Qc M] [Qd E M]
  [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
private theorem pFs (N : d9 g) :
    N.scale ^ 2 * N.connection.aF N.center = 1 := by
  rw [N.aye, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg N.aiy.le, ← Real.sqrt_eq_rpow, inv_pow,
    Real.sq_sqrt N.aiy.le, inv_mul_cancel₀ N.aiy.ne']
theorem xon
    (N : d9 g) {L H : ℝ} (hL : 0 < L)
    (hlo : L ≤ N.connection.aF N.center)
    (hhi : N.connection.aF N.center ≤ H) :
    L ≤ N.scale⁻¹ ^ 2 ∧ N.scale⁻¹ ^ 2 ≤ H ∧ N.scale ^ 2 ≤ L⁻¹ := by
  have hnormal := pFs N
  have heq : N.scale⁻¹ ^ 2 = N.connection.aF N.center := by
    apply (mul_left_cancel₀ (sq_pos_of_pos N.iO).ne')
    rw [hnormal, ← mul_pow, mul_inv_cancel₀ N.iO.ne', one_pow]
  refine ⟨heq ▸ hlo, heq ▸ hhi, ?_⟩
  rw [inv_eq_one_div]
  apply (le_div_iff₀ hL).mpr
  calc
    N.scale ^ 2 * L ≤ N.scale ^ 2 * N.connection.aF N.center :=
      mul_le_mul_of_nonneg_left hlo (sq_nonneg _)
    _ = 1 := hnormal
theorem xos
    (N : d9 g) {L sigma R : ℝ} (oO : 0 ≤ sigma)
    (hlo : L ≤ N.connection.aF N.center)
    (yJ : |R - N.connection.aF N.center| ≤ sigma * L) :
    |N.scale ^ 2 * R - 1| ≤ sigma := by
  have hnormal := pFs N
  have hfloor : N.scale ^ 2 * L ≤ 1 := by
    calc
      _ ≤ N.scale ^ 2 * N.connection.aF N.center :=
        mul_le_mul_of_nonneg_left hlo (sq_nonneg _)
      _ = 1 := hnormal
  calc
    |N.scale ^ 2 * R - 1| = |N.scale ^ 2 * (R - N.connection.aF N.center)| := by
      congr 1
      rw [mul_sub, hnormal]
    _ = N.scale ^ 2 * |R - N.connection.aF N.center| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    _ ≤ N.scale ^ 2 * (sigma * L) := mul_le_mul_of_nonneg_left yJ (sq_nonneg _)
    _ = sigma * (N.scale ^ 2 * L) := by ring
    _ ≤ sigma * 1 := mul_le_mul_of_nonneg_left hfloor oO
    _ = sigma := mul_one _
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem pGr
    {F : kW.{u}} {C : l5.{u}}
    {origin Q : ℝ} {I : Set ℝ} (U : Opens C.carrier)
    (e : rJ F C origin Q I U) (s : ℝ) (hs : s ∈ I)
    (gU : RiemannianMetric 3 U)
    (d7 : ∀ (y : U) (v w : Qb (𝓡 3) y),
      gU.inner y v w = e.abL s hs y.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) y v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) y w))
    {W : Set E} (hW : IsOpen W) (p : E → U)
    (hp : Qg (𝓡 3) (𝓡 3) ∞ p W)
    {x : E} (hx : x ∈ W) (v w : E) :
    gU.c7 p x v w =
      Q * (F.metric (origin + s / Q)).c7
        (fun y => e.forward s hs (p y).val) x v w := by
  have hp' := hp.contMDiffAt (hW.mem_nhds hx)
  have hi : Qp (𝓡 3) (𝓡 3) ∞
      (Subtype.val : U → C.carrier) (p x) := contMDiff_subtype_val.contMDiffAt
  have he := (e.aa6 s hs).contMDiffAt (U.isOpen.mem_nhds (p x).property)
  have hdU := mfderiv_comp x (hi.mdifferentiableAt (by simp))
    (hp'.mdifferentiableAt (by simp))
  have hdE := mfderiv_comp x (he.mdifferentiableAt (by simp))
    ((hi.comp x hp').mdifferentiableAt (by simp))
  change gU.inner (p x) (mfderiv (𝓡 3) (𝓡 3) p x v)
      (mfderiv (𝓡 3) (𝓡 3) p x w) =
    Q * (F.metric (origin + s / Q)).inner (e.forward s hs (p x).val)
      (mfderiv (𝓡 3) (𝓡 3)
        (e.forward s hs ∘ ((Subtype.val : U → C.carrier) ∘ p)) x v)
      (mfderiv (𝓡 3) (𝓡 3)
        (e.forward s hs ∘ ((Subtype.val : U → C.carrier) ∘ p)) x w)
  rw [hdE, hdU, d7]
  rfl
theorem xst
    {F : kW.{u}} {C D : l5.{u}}
    {origin Q a : ℝ} {I J : Set ℝ} (U : Opens C.carrier) (V : Opens D.carrier)
    (e : rJ F C origin Q I U)
    (f : rJ F D origin Q J V)
    (ha : a ≤ 0) (hI : Icc a 0 ⊆ I) (hJ : Icc a 0 ⊆ J)
    (gU : RiemannianMetric 3 U) (gV : RiemannianMetric 3 V)
    (cOm : ∀ (y : U) (v w : Qb (𝓡 3) y),
      gU.inner y v w = e.abL a (hI ⟨le_rfl, ha⟩) y.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) y v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) y w))
    (cOe : ∀ (y : V) (v w : Qb (𝓡 3) y),
      gV.inner y v w = f.abL a (hJ ⟨le_rfl, ha⟩) y.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V → D.carrier) y v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V → D.carrier) y w))
    {W Z : Set E} (hW : IsOpen W) (hZ : IsOpen Z)
    (p : E → U) (q : E → V) (T : E → E)
    (hp : Qg (𝓡 3) (𝓡 3) ∞ p W)
    (hq : Qg (𝓡 3) (𝓡 3) ∞ q Z)
    (hT : ContDiffOn ℝ ∞ T W) (hTZ : MapsTo T W Z)
    (yP : ∀ x ∈ W,
      e.forward 0 (hI ⟨ha, le_rfl⟩) (p x).val =
        f.forward 0 (hJ ⟨ha, le_rfl⟩) (q (T x)).val)
    {x : E} (hx : x ∈ W) (v w : E) :
    gV.c7 q (T x) (fderiv ℝ T x v) (fderiv ℝ T x w) =
      gU.c7 p x v w := by
  let P : E → (F.slice (origin + a / Q)).carrier :=
    fun y => e.forward a (hI ⟨le_rfl, ha⟩) (p y).val
  let R : E → (F.slice (origin + a / Q)).carrier :=
    fun y => f.forward a (hJ ⟨le_rfl, ha⟩) (q y).val
  have hq' := hq.contMDiffAt (hZ.mem_nhds (hTZ hx))
  have hi : Qp (𝓡 3) (𝓡 3) ∞
      (Subtype.val : V → D.carrier) (q (T x)) := contMDiff_subtype_val.contMDiffAt
  have hf := (f.aa6 a (hJ ⟨le_rfl, ha⟩)).contMDiffAt
    (V.isOpen.mem_nhds (q (T x)).property)
  have hR : Qp (𝓡 3) (𝓡 3) ∞ R (T x) :=
    hf.comp (T x) (hi.comp (T x) hq')
  have hTx := (hT x hx).contDiffAt (hW.mem_nhds hx)
  have heq : R ∘ T =ᶠ[𝓝 x] P := by
    filter_upwards [hW.mem_nhds hx] with y hy
    exact (ivo e f ha hI hJ
      (p y).val (p y).property (q (T y)).val (q (T y)).property (yP y hy)).symm
  rw [pGr V f a (hJ ⟨le_rfl, ha⟩)
      gV cOe hZ q hq (hTZ hx),
    pGr U e a (hI ⟨le_rfl, ha⟩)
      gU cOm hW p hp hx]
  exact congrArg (fun z : ℝ => Q * z)
    ((F.metric (origin + a / Q)).c7r
      (hR.mdifferentiableAt (by simp)) (hTx.differentiableAt (by simp)) heq v w)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bTN
local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {A C : l5.{u}}
theorem pnX
    (g : RiemannianMetric 3 A.carrier)
    {f h : V3 → A.carrier} {x : V3} (heq : f =ᶠ[𝓝 x] h) :
    g.c7 f x = g.c7 h x := by
  ext v w
  change g.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
      (mfderiv (𝓡 3) (𝓡 3) f x w) =
    g.inner (h x) (mfderiv (𝓡 3) (𝓡 3) h x v)
      (mfderiv (𝓡 3) (𝓡 3) h x w)
  rw [heq.eq_of_nhds, heq.mfderiv_eq]
theorem eO6
    (g : RiemannianMetric 3 A.carrier)
    {f : V3 → A.carrier} {a : V3 → V3} {x : V3}
    (hf : Qp (𝓡 3) (𝓡 3) ∞ f (a x))
    (ha : ContDiffAt ℝ ∞ a x) :
    g.c7 (f ∘ a) x =
      (g.c7 f (a x)).bilinearComp
        (fderiv ℝ a x) (fderiv ℝ a x) := by
  have hderiv := mfderiv_comp x (hf.mdifferentiableAt (by simp))
    ((contMDiffAt_iff_contDiffAt.mpr ha).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hderiv
  ext v w
  change g.inner (f (a x)) (mfderiv (𝓡 3) (𝓡 3) (f ∘ a) x v)
      (mfderiv (𝓡 3) (𝓡 3) (f ∘ a) x w) =
    g.inner (f (a x))
      (mfderiv (𝓡 3) (𝓡 3) f (a x) (fderiv ℝ a x v))
      (mfderiv (𝓡 3) (𝓡 3) f (a x) (fderiv ℝ a x w))
  rw [hderiv]
  rfl
theorem pnW
    (q : A.carrier) {h : V3 → A.carrier} {x : V3}
    (hh : ContinuousAt h x) (hx : h x ∈ (extChartAt (𝓡 3) q).source) :
    ((extChartAt (𝓡 3) q).symm ∘ ((extChartAt (𝓡 3) q) ∘ h)) =ᶠ[𝓝 x] h := by
  filter_upwards [hh.eventually ((isOpen_extChartAt_source (I := 𝓡 3) q).mem_nhds hx)]
    with y hy
  exact (extChartAt (𝓡 3) q).left_inv hy
end PoincareMT.bTN
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
universe u
namespace PoincareMT.kW
theorem jM2 (F : kW.{u})
    (H13 : avd.{u} 3) : jM3 F := by
  intro T hT _ hzero
  exact (F.event T hT).wBq hzero
    (F.wA4 H13 hT)
end PoincareMT.kW
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Bundle Topology ENNReal BoundedContinuousFunction
universe u
namespace PoincareMT.Proofs.wI
private theorem yoj {A Z : Type*}
    [Qc A] [CompactSpace A] [EMetricSpace Z]
    (f : ℕ → A → Z) (hf : Equicontinuous f) {K : Set Z} (hK : Ql K)
    (hfK : ∀ k s, f k s ∈ K) :
    ∃ g : C(A, Z), ∃ phi : ℕ → ℕ, StrictMono phi ∧
      TendstoUniformly (fun k => f (phi k)) g atTop := by
  classical
  let : MetricSpace Z := UniformSpace.metricSpace Z
  have hf' : Equicontinuous f := by
    with_reducible_and_instances exact hf
  let F : ℕ → A →ᵇ Z := fun k =>
    BoundedContinuousFunction.mkOfCompact ⟨f k, hf.continuous k⟩
  have hF : Equicontinuous (fun g : range F => (g.val : A → Z)) := by
    have h := hf'.comp (fun g : range F => Classical.choose g.property)
    convert h using 1
    funext g s
    have hg := congrArg (fun q : A →ᵇ Z => q s) (Classical.choose_spec g.property)
    exact hg.symm
  have hcompact := BoundedContinuousFunction.arzela_ascoli K hK (range F)
    (by rintro _ s ⟨k, rfl⟩; exact hfK k s) hF
  obtain ⟨g, _, phi, jw, hlim⟩ := hcompact.tendsto_subseq
    (fun k => subset_closure (mem_range_self k))
  exact ⟨g.toContinuousMap, phi, jw,
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim⟩
variable {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
  {T tau : ℝ} {x y : G.Point}
theorem yok
    (p : ℕ → zH G T 0 tau x y) {D : ℝ} (hD : 0 ≤ D)
    (zQ : ∀ k, IntervalIntegrable (k6.aFz (p k)) volume 0 (Real.sqrt tau) ∧
      (∫ s in 0..Real.sqrt tau, k6.aFz (p k) s) ≤ D)
    {K : Set G.Point} (hK : IsCompact K)
    (arf : ∀ k, MapsTo (p k).curve (Icc 0 tau) K) :
    let : Bundle.RiemannianBundle (TangentSpace (gI 3) : G.Point → Type _) :=
      ⟨(k6.bCY G.e9).toRiemannianMetric⟩
    let : EMetricSpace G.Point := .ofRiemannianMetric (gI 3) G.Point
    ∃ (alpha : C(Icc 0 (Real.sqrt tau), G.Point)) (phi : ℕ → ℕ), StrictMono phi ∧
      TendstoUniformly (fun k (s : Icc 0 (Real.sqrt tau)) =>
        (p (phi k)).curve (s.val ^ 2)) alpha atTop ∧
      (∀ s, alpha s ∈ K) ∧
      (∀ s, G.e9.rW (alpha s) = T - s.val ^ 2) ∧
      alpha ⟨0, ⟨le_rfl, Real.sqrt_nonneg tau⟩⟩ = x ∧
      alpha ⟨Real.sqrt tau, ⟨Real.sqrt_nonneg tau, le_rfl⟩⟩ = y := by
  let : Bundle.RiemannianBundle (TangentSpace (gI 3) : G.Point → Type _) :=
    ⟨(k6.bCY G.e9).toRiemannianMetric⟩
  let : EMetricSpace G.Point := .ofRiemannianMetric (gI 3) G.Point
  have hmem (k : ℕ) (s : Icc 0 (Real.sqrt tau)) : s.val ^ 2 ∈ Icc 0 tau :=
    k6.c1y (p k)
      (by simpa only [nU, Real.sqrt_zero] using s.property)
  obtain ⟨alpha, phi, jw, hlim⟩ := yoj
    (fun k (s : Icc 0 (Real.sqrt tau)) => (p k).curve (s.val ^ 2))
    (yoh p hD zQ) hK
    (fun k s => arf k (hmem k s))
  refine ⟨alpha, phi, jw, hlim, ?_, ?_, ?_, ?_⟩
  · intro s
    exact hK.isClosed.mem_of_tendsto (hlim.tendsto_at s)
      (Eventually.of_forall (fun k => arf (phi k) (hmem (phi k) s)))
  · intro s
    have htime : Continuous (fun q : G.Point => G.e9.rW q) :=
      (show ContMDiff (gI 3) 𝓘(ℝ) ∞
        (fun q : G.Point => G.e9.rW q) from G.e9.bdJ).continuous
    have ht := htime.continuousAt.tendsto.comp (hlim.tendsto_at s)
    have hconst : Tendsto (fun k => G.e9.rW ((p (phi k)).curve (s.val ^ 2)))
        atTop (𝓝 (T - s.val ^ 2)) := by
      convert tendsto_const_nhds (x := T - s.val ^ 2) using 1
      funext k
      exact (p (phi k)).ay6 _ (hmem (phi k) s)
    exact tendsto_nhds_unique ht hconst
  · have ht := hlim.tendsto_at ⟨0, ⟨le_rfl, Real.sqrt_nonneg tau⟩⟩
    have hconst : Tendsto (fun k => (p (phi k)).curve ((0 : ℝ) ^ 2)) atTop (𝓝 x) := by
      simpa only [zero_pow (by norm_num : 2 ≠ 0), zH.aTy]
        using (tendsto_const_nhds (x := x) : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))
    exact tendsto_nhds_unique ht hconst
  · have ht := hlim.tendsto_at ⟨Real.sqrt tau, ⟨Real.sqrt_nonneg tau, le_rfl⟩⟩
    have hconst : Tendsto (fun k => (p (phi k)).curve (Real.sqrt tau ^ 2)) atTop (𝓝 y) := by
      simpa only [Real.sq_sqrt (p 0).ad4.le, zH.aQy]
        using (tendsto_const_nhds (x := y) : Tendsto (fun _ : ℕ => y) atTop (𝓝 y))
    exact tendsto_nhds_unique ht hconst
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Function
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
noncomputable def cJ6 (a : ℝ) (ha : 0 < a) : mO where
  domain := Icc (-a) 0
  ordConnected := ordConnected_Icc
  nontrivial := ⟨-a, ⟨le_rfl, by linarith⟩, 0, ⟨by linarith, le_rfl⟩, by linarith⟩
structure l9a
    {F : kW.{u}} {O : adG F}
    {D : bcN F O} (H : ccb D) (rho a : ℝ) (ha : 0 < a) where
  source : TopologicalSpace.Opens (F.slice D.time).carrier
  source_eq : (source : Set (F.slice D.time).carrier) =
    (F.metric D.time).ball D.center (rho / 2)
  aCc : D.center ∈ source
  cylinder : abI H.e9.history.generalized (F.slice D.time)
    D.time 1 (cJ6 a ha).domain source
  afN : (ap5 D.time 1 cylinder.iO
    (cJ6 a ha)).domain ⊆ H.e9.history.generalized.interval
  dUQ : (ap5 D.time 1 cylinder.iO
    (cJ6 a ha)).domain = Icc (D.time - a) D.time
  based : ∀ hzero, cylinder.aaF 0 hzero D.center =
    ((H.e9.geometry.ag2 D.time).identification H.center).val
  exo : ∀ s hs (z : source) (v : Qb (𝓡 3) z.val),
    (1 / 2 : ℝ) * (F.metric D.time).inner z.val v v ≤ cylinder.abL s hs z.val v v
  iw9 : ∀ w : (H.e9.geometry.realization.oZ.interval
      (ap5 D.time 1 cylinder.iO (cJ6 a ha))).Point ×
        source,
    afA H.e9.geometry.toacL.wC
      (ato H.e9.geometry.realization cylinder w) ≤ 9 * rho⁻¹ ^ 2
private theorem yiy {F : kW.{u}}
    {G : uO.{u}} (H : aG8 G F)
    {s t : ℝ} (hs : s ∈ G.interval) (ht : t ∈ G.interval)
    {x : (G.slice s).carrier} {y : (G.slice t).carrier} (hst : s = t)
    (h : HEq (H.forward s hs x) (H.forward t ht y)) : HEq x y := by
  subst t
  exact heq_of_eq ((H.az5 s hs).injective (eq_of_heq h))
theorem yiz
    (P : aBn.{u}) (P44 : aqZ.{u})
    {F : kW.{u}} {O : adG F}
    (D : bcN F O) (H : ccb D) (ab5 : ai7 F)
    {rho a : ℝ} (jD : 0 < rho) (aao : rho ≤ D.radius) (ha : 0 < a)
    (dOG : a ≤ rho ^ 2 / 4) (l0m : a ≤ rho ^ 2 / 12) :
    Nonempty (l9a H rho a ha) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : (F.slice D.time).carrier → Type _) :=
    ⟨(F.metric D.time).toRiemannianMetric⟩
  let : EMetricSpace (F.slice D.time).carrier :=
    .ofRiemannianMetric (𝓡 3) (F.slice D.time).carrier
  have hUopen : IsOpen ((F.metric D.time).ball D.center (rho / 2)) := by
    change IsOpen {z | edist D.center z < ENNReal.ofReal (rho / 2)}
    exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
  let U : TopologicalSpace.Opens (F.slice D.time).carrier :=
    ⟨(F.metric D.time).ball D.center (rho / 2), hUopen⟩
  have hcenter : D.center ∈ U := by
    change edist D.center D.center < ENNReal.ofReal (rho / 2)
    simpa only [edist_self] using ENNReal.ofReal_pos.mpr (half_pos jD)
  have dzO : (U : Set (F.slice D.time).carrier) ⊆
      (F.metric D.time).ball D.center D.radius := by
    intro z hz
    exact hz.trans_le (ENNReal.ofReal_le_ofReal ((half_le_self jD.le).trans aao))
  have l0n : Icc (-a) 0 ⊆ Icc (-(rho / 2) ^ 2) 0 := by
    intro s hs
    refine ⟨?_, hs.2⟩
    nlinarith only [hs.1, dOG]
  have fYe : Icc (-a) 0 ⊆ Icc (-D.radius ^ 2) 0 := by
    intro s hs
    refine ⟨?_, hs.2⟩
    nlinarith [hs.1, sq_nonneg (D.radius - rho)]
  let e := D.cylinder.restrict fYe ordConnected_Icc dzO
  have htime : ∀ s ∈ Icc (-a) 0,
      D.time + s / 1 ∈ H.e9.history.generalized.interval := by
    intro s hs
    rw [H.e9.history.aPg]
    change D.time + s / 1 ∈ Icc 0 D.time
    exact ⟨F.ao7 (e.afN (mem_image_of_mem _ hs)),
      by simpa only [div_one] using add_le_of_nonpos_right hs.2⟩
  have hreg : ∀ s hs, e.forward s hs '' U ⊆ aUP F (D.time + s / 1) := by
    intro s hs
    rintro z ⟨y, hy, rfl⟩
    exact (D.cylinder.jUC (half_pos jD)
      ((half_lt_self jD).trans_le aao) (l0n hs)).choose_spec
        ⟨y, dzO hy, rfl⟩
  obtain ⟨d, forward, metric⟩ := H.e9.history.cJP
    (F.slice D.time) D.time 1 (Icc (-a) 0) U hUopen htime e hreg
  have kq : ∀ s hs z, z ∈ U →
      (F.connection (D.time + s / 1)).iQ (e.forward s hs z) ≤ rho⁻¹ ^ 2 := by
    intro s hs z hz
    apply (D.curvature s (fYe hs) z (dzO hz)).trans
    exact pow_le_pow_left₀ (inv_nonneg.mpr D.radius_pos.le)
      ((inv_le_inv₀ D.radius_pos jD).mpr aao) 2
  have hbase : ∀ hzero z, z ∈ U → HEq (e.forward 0 hzero z) z :=
    fun hzero z hz => D.based (fYe hzero) z (dzO hz)
  refine ⟨{
    source := U
    source_eq := rfl
    aCc := hcenter
    cylinder := d
    afN := ?_
    dUQ := ?_
    based := ?_
    exo := ?_
    iw9 := ?_
  }⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact htime s hs
  · ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      change D.time + s / 1 ∈ Icc (D.time - a) D.time
      constructor <;> simp only [div_one] <;> linarith [hs.1, hs.2]
    · intro ht
      refine ⟨t - D.time, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      simp only [am6, div_one, add_sub_cancel]
  · intro hzero
    rw [(H.e9.geometry.ag2 D.time).b5T]
    change d.aaF 0 hzero D.center =
      (⟨D.time, H.center⟩ : H.e9.history.generalized.point)
    apply Sigma.ext (by simp [abI.aaF])
    apply yiy H.e9.history.history (htime 0 hzero) H.agF (by simp)
    exact (heq_of_eq (forward 0 hzero D.center hcenter)).trans
      ((hbase hzero D.center hcenter).trans (heq_of_eq H.bfG.symm))
  · intro s hs z v
    rw [metric s hs z.val z.property v v]
    have tO : 6 * rho⁻¹ ^ 2 * (-s) ≤ 1 / 2 := by
      have h := mul_le_mul_of_nonneg_left (show -s ≤ rho ^ 2 / 12 by linarith [hs.1])
        (by positivity : 0 ≤ 6 * rho⁻¹ ^ 2)
      have hcancel : 6 * rho⁻¹ ^ 2 * (rho ^ 2 / 12) = 1 / 2 := by
        field_simp [jD.ne']
        ring
      rwa [hcancel] at h
    have h := (gHY P44 ab5 e hUopen hbase z.property v
      hs tO (fun r hr => kq r hr z.val z.property)).1
    change (1 / 2 : ℝ) * (F.metric D.time).inner z.val v v ≤
      1 * (F.metric (D.time + s / 1)).inner (e.forward s hs z.val)
        (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) z.val v)
        (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) z.val v)
    linarith
  · intro w
    let s := bCH D.time 1 d.iO (cJ6 a ha) w.1
    change afA H.e9.geometry.toacL.wC
      (d.aaF s.val s.property w.2.val) ≤ 9 * rho⁻¹ ^ 2
    rw [jUD H.e9.history H.e9.geometry P.m13
      e d Subset.rfl htime forward s.property w.2.property]
    have h := rH.iqZ
      (F.connection (D.time + s.val / 1)) (e.forward s.val s.property w.2.val)
    norm_num only [Nat.cast_ofNat, Nat.reducePow] at h
    exact (le_abs_self _).trans (h.trans
      (mul_le_mul_of_nonneg_left (kq s.val s.property w.2.val w.2.property) (by norm_num)))
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} (G : wN 3 X time I)
theorem pYE {K : Set G.Point} (hK : Ql K)
    {D H : ℝ} (hD : 0 ≤ D) (hH : 0 ≤ H) :
    ∃ N : Set G.Point, Ql N ∧ K ⊆ interior N ∧
      ∃ delta : ℝ, 0 < delta ∧
        ∀ (T tau : ℝ) (x y : G.Point) (p : zH G T 0 tau x y),
          tau ≤ H →
          Qm (k6.aFz p) volume 0 (Real.sqrt tau) →
          (∫ s in 0..Real.sqrt tau, k6.aFz p s) ≤ D →
          ∀ a ∈ Icc 0 tau, ∀ b ∈ Icc 0 tau,
            |b - a| < delta → p.curve a ∈ K → p.curve b ∈ N := by
  let : Bundle.RiemannianBundle (Qb (gI 3) : G.Point → Type _) :=
    ⟨(k6.bCY G.e9).toRiemannianMetric⟩
  let : EMetricSpace G.Point := .ofRiemannianMetric (gI 3) G.Point
  let : LocallyCompactSpace G.Point :=
    Manifold.locallyCompact_of_finiteDimensional (M := G.Point) (gI 3)
  obtain ⟨N, hN, hKN⟩ := exists_compact_superset hK
  obtain ⟨epsilon, hepsilon, hball⟩ := lebesgue_number_lemma_of_emetric_nhds
    (c := fun _ : G.Point => N) hK (fun z hz =>
      mem_interior_iff_mem_nhds.mp (hKN hz))
  let Q := Real.sqrt (D + 4 * H * Real.sqrt H + 1)
  let modulus : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (Q * Real.sqrt |r|)
  have hcont : Continuous modulus :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul
      (Real.continuous_sqrt.comp continuous_abs))
  have hzero : modulus 0 = 0 := by simp [modulus]
  have iJ : modulus ⁻¹' Iio epsilon ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (hzero ▸ Iio_mem_nhds hepsilon)
  obtain ⟨d, hd, aYI⟩ := Metric.mem_nhds_iff.mp iJ
  have yT : UniformContinuousOn Real.sqrt (Icc (0 : ℝ) H) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_sqrt.continuousOn
  obtain ⟨delta, hdelta, yi8⟩ := Metric.uniformContinuousOn_iff.mp yT d hd
  refine ⟨N, hN, hKN, delta, hdelta, ?_⟩
  intro T tau x y p kB aOh zQ a ha b hb lZ hstart
  have haH : a ∈ Icc 0 H := ⟨ha.1, ha.2.trans kB⟩
  have hbH : b ∈ Icc 0 H := ⟨hb.1, hb.2.trans kB⟩
  have yi9 : |Real.sqrt b - Real.sqrt a| < d := by
    simpa only [Real.dist_eq] using yi8 b hbH a haH
      (by simpa only [Real.dist_eq] using lZ)
  have cQ : modulus (Real.sqrt b - Real.sqrt a) < epsilon := by
    apply aYI
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using yi9
  have hbound := pYK p hD aOh zQ
    ⟨Real.sqrt_nonneg a, Real.sqrt_le_sqrt ha.2⟩
    ⟨Real.sqrt_nonneg b, Real.sqrt_le_sqrt hb.2⟩
  rw [Real.sq_sqrt ha.1, Real.sq_sqrt hb.1] at hbound
  have hcoeff : Real.sqrt (D + 4 * tau * Real.sqrt tau + 1) ≤ Q := by
    apply Real.sqrt_le_sqrt
    have hprod : tau * Real.sqrt tau ≤ H * Real.sqrt H :=
      mul_le_mul kB (Real.sqrt_le_sqrt kB) (Real.sqrt_nonneg tau) hH
    linarith
  have hdist : edist (p.curve a) (p.curve b) < epsilon := by
    apply (hbound.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)))).trans_lt cQ
  obtain ⟨_, hsubset⟩ := hball (p.curve a) hstart
  apply hsubset
  change edist (p.curve b) (p.curve a) < epsilon
  rwa [edist_comm]
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.lN
private theorem w5M
    (B : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ)
    (v : Qa ℝ (Fin 3)) :
    B v v = ∑ i : Fin 3, ∑ j : Fin 3, v i * v j *
      B (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) := by
  have hv : ∑ i : Fin 3, v i • EuclideanSpace.basisFun (Fin 3) ℝ i = v := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  calc
    B v v = B (∑ i : Fin 3, v i • EuclideanSpace.basisFun (Fin 3) ℝ i)
      (∑ j : Fin 3, v j • EuclideanSpace.basisFun (Fin 3) ℝ j) := by rw [hv]
    _ = _ := by
      simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul,
        Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
theorem itS
    (B : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ)
    {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ i j : Fin 3,
      |B (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)| ≤ K)
    (v : Qa ℝ (Fin 3)) : |B v v| ≤ 3 * K * ‖v‖ ^ 2 := by
  have hCS : (∑ i : Fin 3, |v i|) ^ 2 ≤ 3 * ‖v‖ ^ 2 := by
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, sq_abs,
      EuclideanSpace.real_norm_sq_eq] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin 3 => |v i|))
  calc
    |B v v| = |∑ i : Fin 3, ∑ j : Fin 3, v i * v j *
      B (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)| :=
        congrArg abs (w5M B v)
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |v i * v j *
      B (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, K * |v i| * |v j| := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hB i j)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)
    _ = K * (∑ i : Fin 3, |v i|) ^ 2 := by
      simp only [sq, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ ≤ K * (3 * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hCS hK
    _ = 3 * K * ‖v‖ ^ 2 := by ring
theorem gGu {u : ℝ} (hu : u ≤ 0)
    (s : ℝ) (v : Qa ℝ (Fin 3)) :
    ‖v‖ ^ 2 ≤ bJw u (wP.symm (0, s)) v v := by
  have hsplit : ‖v‖ ^ 2 = ‖(wP v).1‖ ^ 2 +
      (wP v).2 ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two,
      itP, itQ]
    rfl
  rw [dEJ, ContinuousLinearEquiv.apply_symm_apply]
  simp only [norm_zero, real_inner_self_eq_norm_sq]
  norm_num
  have jg : 0 ≤ (2 * (1 - u) - 1) * ‖(wP v).1‖ ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith [hsplit]
end PoincareMT.lN
namespace PoincareMT.ah5
theorem w5N {epsilon u : ℝ} {x : cZ}
    (N : ah5 epsilon⁻¹ x) (g : RiemannianMetric 3 cZ)
    (he : 0 < epsilon) (aZV : epsilon ≤ 1 / 24) (hu : u ∈ Icc (-1) 0)
    (lZ : acF epsilon u (oP g N.coordinate))
    (q : aZ) (s : ℝ) (hs : s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (v : Qa ℝ (Fin 3)) :
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
      g.c7 (N.coordinate ∘ lN.ak1 q)
        (lN.wP.symm (0, s)) v v := by
  let p := lN.wP.symm (0, s)
  let B := g.c7 (N.coordinate ∘ lN.ak1 q) p
  let C := lN.bJw u p
  have hp : lN.wP p = (0, s) :=
    lN.wP.apply_symm_apply (0, s)
  have hdom : (lN.wP p).2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ := by
    simpa only [hp] using hs
  have bL1 : u < 1 := hu.2.trans_lt (by norm_num)
  have hB (i j : Fin 3) :
      |(B - C) (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j)| ≤ 4 * epsilon := by
    have hb := lZ.ewK he hu.1 bL1 (z := (q, s)) hs (Nat.zero_le _) ![i, j]
    dsimp only at hb
    rw [lN.aLa] at hb
    norm_num [abt] at hb
    have hC := lN.eUr u bL1 q p i j
    change C (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) = _ at hC
    change |B (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) -
      C (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)| ≤ _
    rw [hC, N.gGv g q hdom, hp]
    exact hb.le
  have zL := lN.itS (B - C) (by positivity) hB v
  change |B v v - C v v| ≤ 3 * (4 * epsilon) * ‖v‖ ^ 2 at zL
  have oq := lN.gGu hu.2 s v
  have cQ : 3 * (4 * epsilon) * ‖v‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  change (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ B v v
  have hlo := (abs_le.mp (zL.trans cQ)).1
  change ‖v‖ ^ 2 ≤ C v v at oq
  linarith
end PoincareMT.ah5
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
theorem ewH {J : Set ℝ}
    (F : bY 3 cZ J) (C : l5)
    (a Q : ℝ) (f : C.carrier → cZ) (q : C.carrier)
    (i j : Fin 3) (p : ℝ × Qa ℝ (Fin 3))
    (hp : p.2 ∈ (extChartAt (𝓡 3) q).target)
    (hf : Qp (𝓡 3) (𝓡 3) ∞ f ((extChartAt (𝓡 3) q).symm p.2)) :
    bGk F C a Q f q i j p =
      Q * (F.metric (a + p.1 / Q)).c7
        (f ∘ (extChartAt (𝓡 3) q).symm) p.2
        (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) := by
  have hc := (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds hp)
  have hd := mfderiv_comp p.2 (hf.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp))
  have hv (v : Qa ℝ (Fin 3)) :=
    congrArg (fun L : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) => L v) hd
  exact congrArg (fun r : ℝ => Q * r)
    (congrArg₂ (fun v w : Qa ℝ (Fin 3) =>
      (F.metric (a + p.1 / Q)).inner (f ((extChartAt (𝓡 3) q).symm p.2)) v w)
      (hv (EuclideanSpace.basisFun (Fin 3) ℝ i)).symm
      (hv (EuclideanSpace.basisFun (Fin 3) ℝ j)).symm)
theorem w6L {J : Set ℝ}
    (F : bY 3 cZ J) (C : l5)
    (a Q : ℝ) (f : C.carrier → cZ) (q : C.carrier)
    (i j : Fin 3) {U : Set C.carrier} (hU : IsOpen U)
    (hf : Qg (𝓡 3) (𝓡 3) ∞ f U) (u : ℝ) (p : Qa ℝ (Fin 3))
    (hp : p ∈ (extChartAt (𝓡 3) q).target)
    (hpU : (extChartAt (𝓡 3) q).symm p ∈ U) :
    ContDiffAt ℝ ∞ (fun y => bGk F C a Q f q i j (u, y)) p := by
  have hc := (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds hp)
  have u7 := (hf.contMDiffAt (hU.mem_nhds hpU)).comp p hc
  have d7 := (F.metric (a + u / Q)).aii u7
  have fO := d7.clm_apply (contDiffAt_const (c := EuclideanSpace.basisFun (Fin 3) ℝ i))
  have hs := fO.clm_apply (contDiffAt_const (c := EuclideanSpace.basisFun (Fin 3) ℝ j))
  apply ((contDiffAt_const (c := Q)).mul hs).congr_of_eventuallyEq
  have iJ := (continuousAt_extChartAt_symm'' hp).preimage_mem_nhds (hU.mem_nhds hpU)
  filter_upwards [(isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds hp, iJ] with y hy hyU
  exact ewH F C a Q f q i j (u, y) hy
    (hf.contMDiffAt (hU.mem_nhds hyU))
theorem w6W {J I : Set ℝ}
    (F : bY 3 cZ J) (C : l5)
    (a Q : ℝ) (f : C.carrier → cZ) (q : C.carrier)
    (i j : Fin 3) {U : Set C.carrier} (hU : IsOpen U)
    (hf : Qg (𝓡 3) (𝓡 3) ∞ f U)
    {V : Set (Qa ℝ (Fin 3))}
    (hV : V ⊆ (extChartAt (𝓡 3) q).target)
    (hVU : MapsTo (extChartAt (𝓡 3) q).symm V U)
    (htime : MapsTo (fun s : ℝ => a + s / Q) I J) :
    ContDiffOn ℝ ∞ (bGk F C a Q f q i j) (I ×ˢ V) := by
  have cmI (z : Qa ℝ (Fin 3)) (hz : z ∈ V) :
      Qp (𝓡 3) (𝓡 3) ∞ f ((extChartAt (𝓡 3) q).symm z) :=
    hf.contMDiffAt (hU.mem_nhds (hVU hz))
  have u7 (z : Qa ℝ (Fin 3)) (hz : z ∈ V) :
      Qp (𝓡 3) (𝓡 3) ∞ (f ∘ (extChartAt (𝓡 3) q).symm) z :=
    (cmI z hz).comp z ((contMDiffOn_extChartAt_symm q).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds (hV hz)))
  have hs := w6R F.smooth u7 a Q htime
  have fO := hs.clm_apply (contDiffOn_const (c := EuclideanSpace.basisFun (Fin 3) ℝ i))
  have hcoeff := fO.clm_apply (contDiffOn_const (c := EuclideanSpace.basisFun (Fin 3) ℝ j))
  apply hcoeff.congr
  intro p hp
  exact ewH F C a Q f q i j p
    (hV hp.2) (cmI p.2 hp.2)
theorem pzd {J I : Set ℝ}
    (F : bY 3 cZ J) (C : l5)
    (a Q : ℝ) (f : C.carrier → cZ) (q : C.carrier)
    (i j : Fin 3) {U : Set C.carrier} (hU : IsOpen U)
    (hf : Qg (𝓡 3) (𝓡 3) ∞ f U)
    (hI : UniqueDiffOn ℝ I) {u : ℝ} (hu : u ∈ I)
    (htime : MapsTo (fun s : ℝ => a + s / Q) I J)
    {p : Qa ℝ (Fin 3)} (hp : p ∈ (extChartAt (𝓡 3) q).target)
    (hpU : (extChartAt (𝓡 3) q).symm p ∈ U) (r : ℕ) :
    iteratedFDeriv ℝ r (fun z => bGk F C a Q f q i j (u, z)) p =
      (iteratedFDerivWithin ℝ r (bGk F C a Q f q i j)
        (I ×ˢ (extChartAt (𝓡 3) q).target) (u, p)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ ℝ (Qa ℝ (Fin 3))) := by
  let V := (extChartAt (𝓡 3) q).target ∩ (extChartAt (𝓡 3) q).symm ⁻¹' U
  have hV : IsOpen V := (continuousOn_extChartAt_symm q).isOpen_inter_preimage
    (isOpen_extChartAt_target q) hU
  have hpV : p ∈ V := ⟨hp, hpU⟩
  have hs := w6W (I := I) F C a Q f q i j hU hf (V := V)
    (fun _ hz => hz.1) (fun _ hz => hz.2) htime
  have ag1 := pxD hI hu hV hs hpV r
  have hset : I ×ˢ V =ᶠ[𝓝 (u, p)] I ×ˢ (extChartAt (𝓡 3) q).target := by
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hV.mem_nhds hpV)] with z hz
    exact propext ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, hz⟩⟩
  have nQ := iteratedFDerivWithin_congr_set (𝕜 := ℝ)
    (f := bGk F C a Q f q i j) hset r
  exact ag1.trans (congrArg (fun A => A.compContinuousLinearMap
    (fun _ => ContinuousLinearMap.inr ℝ ℝ (Qa ℝ (Fin 3)))) nQ)
theorem w6N {J I : Set ℝ}
    (F : bY 3 cZ J) (C : l5)
    (a Q : ℝ) (f : C.carrier → cZ) (q : C.carrier)
    (i j : Fin 3) {U : Set C.carrier} (hU : IsOpen U)
    (hf : Qg (𝓡 3) (𝓡 3) ∞ f U)
    (hI : UniqueDiffOn ℝ I) (hzero : (0 : ℝ) ∈ I)
    (htime : MapsTo (fun s : ℝ => a + s / Q) I J)
    {p : Qa ℝ (Fin 3)} (hp : p ∈ (extChartAt (𝓡 3) q).target)
    (hpU : (extChartAt (𝓡 3) q).symm p ∈ U) (r : ℕ) :
    iteratedFDeriv ℝ r (fun z => bGk F C a Q f q i j (0, z)) p =
      (iteratedFDerivWithin ℝ r (bGk F C a Q f q i j)
        (I ×ˢ (extChartAt (𝓡 3) q).target) (0, p)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ ℝ (Qa ℝ (Fin 3))) :=
  pzd F C a Q f q i j hU hf hI hzero htime hp hpU r
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
theorem jQS {r : ℕ}
    {F : ℕ → Qq ℝ (fun _ : Fin r => Qa ℝ (Fin 3)) ℝ}
    {G : Qq ℝ (fun _ : Fin r => Qa ℝ (Fin 3)) ℝ}
    (h : ∀ a : Fin r → Fin 3,
      Tendsto (fun n => F n (fun k => EuclideanSpace.basisFun (Fin 3) ℝ (a k))) atTop
        (𝓝 (G (fun k => EuclideanSpace.basisFun (Fin 3) ℝ (a k))))) :
    Tendsto F atTop (𝓝 G) := by
  let ev : Qq ℝ (fun _ : Fin r => Qa ℝ (Fin 3)) ℝ →ₗ[ℝ]
      ((Fin r → Fin 3) → ℝ) :=
    { toFun := fun A a => A (fun k => EuclideanSpace.basisFun (Fin 3) ℝ (a k))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ev := by
    intro A B hAB
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    exact Module.Basis.ext_multilinear (fun _ => (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
      (fun a => congrFun hAB a)
  let : FiniteDimensional ℝ
      (Qq ℝ (fun _ : Fin r => Qa ℝ (Fin 3)) ℝ) :=
    FiniteDimensional.of_injective ev hinj
  have hev := ev.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  apply hev.isInducing.tendsto_nhds_iff.mpr
  exact tendsto_pi_nhds.mpr h
theorem fmg
    (g : RiemannianMetric 3 (Qa ℝ (Fin 3)))
    (p v w : Qa ℝ (Fin 3)) :
    ContDiffAt ℝ ∞ (fun y => g.inner y v w) p := by
  let E := Qa ℝ (Fin 3)
  let : Qf (E →L[ℝ] ℝ) := inferInstance
  let : Qh ℝ (E →L[ℝ] ℝ) := inferInstance
  let : Qf (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let : Qh ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)
  exact ev.contDiff.contDiffAt.comp p (g.afL p)
theorem pzy
    (g : ℕ → RiemannianMetric 3 (Qa ℝ (Fin 3)))
    (D : ∀ n, aO (g n)) (epsilon : ℕ → ℝ)
    (B : ℕ → abl) (q : ℕ → aZ)
    (s u : ℕ → ℝ) (u' : ℝ) (hu' : u' < 1)
    (hs : ∀ n, s n ∈ Set.Ioo (-(epsilon n)⁻¹) (epsilon n)⁻¹)
    (hu : ∀ n, u n ∈ Set.Icc (-1) 0)
    (he : ∀ n, 0 < epsilon n) (hk : ∀ n, 2 ≤ ⌊(epsilon n)⁻¹⌋₊)
    (lZ : ∀ n, acF (epsilon n) (u n) (B n))
    (hlim : Tendsto epsilon atTop (𝓝 0))
    (htime : Tendsto u atTop (𝓝 u'))
    (hcoeff : ∀ n (i j : Fin 3),
      (fun p : Qa ℝ (Fin 3) => (g n).inner p
        (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)) =ᶠ[𝓝 0]
      (fun p => vh (B n)
        (chartAt (Qa ℝ (Fin 2)) (q n))
          (wP p + (0, s n)) i j)) :
    Tendsto (fun n => (D n).iQ 0) atTop (𝓝 (1 / (1 - u'))) := by
  let model := ayN u' hu'
  let cB7 := eUl u' hu'
  have bL1 (n : ℕ) : u n < 1 := (hu n).2.trans_lt (by norm_num)
  let varying (n : ℕ) := ayN (u n) (bL1 n)
  have nQ (r : ℕ) (hr : r ≤ 2) (i j : Fin 3) :
      Tendsto (fun n => iteratedFDeriv ℝ r (fun p : Qa ℝ (Fin 3) =>
        (g n).inner p (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (EuclideanSpace.basisFun (Fin 3) ℝ j)) 0) atTop
      (𝓝 (iteratedFDeriv ℝ r (fun p : Qa ℝ (Fin 3) => model.inner p
        (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)) 0)) := by
    let J (G : RiemannianMetric 3 (Qa ℝ (Fin 3))) :=
      iteratedFDeriv ℝ r (fun p : Qa ℝ (Fin 3) => G.inner p
        (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)) 0
    have zL : Tendsto (fun n => J (g n) - J (varying n)) atTop (𝓝 0) := by
      apply jQS
      intro a
      have hbound (n : ℕ) :
        ‖iteratedFDeriv ℝ r (fun p : Qa ℝ (Fin 3) => (g n).inner p
          (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j))
            0 (fun k => EuclideanSpace.basisFun (Fin 3) ℝ (a k)) -
          iteratedFDeriv ℝ r (fun p : Qa ℝ (Fin 3) => (varying n).inner p
            (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j))
            0 (fun k => EuclideanSpace.basisFun (Fin 3) ℝ (a k))‖ ≤ 52 * epsilon n := by
        have hr' : (r : ℕ∞ω) ≤ ∞ := by norm_cast; exact le_top
        have hsub := iteratedFDeriv_sub_apply
          ((fmg (g n) 0 (EuclideanSpace.basisFun (Fin 3) ℝ i)
            (EuclideanSpace.basisFun (Fin 3) ℝ j)).of_le hr')
          ((fmg (varying n) 0 (EuclideanSpace.basisFun (Fin 3) ℝ i)
            (EuclideanSpace.basisFun (Fin 3) ℝ j)).of_le hr')
        have hsv := congrArg (fun A => A (fun k => EuclideanSpace.basisFun (Fin 3) ℝ (a k))) hsub
        have hb := (lZ n).jRq
          (he n) (hu n).1 (bL1 n) (q n) (s n) (hs n) (hk n) (g n) i j (hcoeff n i j) hr a
        have hvalue := (congrArg abs hsv).symm.trans_lt hb
        exact hvalue.le
      exact squeeze_zero_norm hbound (by simpa only [mul_zero] using hlim.const_mul 52)
    have oq : Tendsto (fun n => J (varying n)) atTop (𝓝 (J model)) :=
      ((pyW r 0 (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j)).tendsto u').comp htime
    simpa only [sub_add_cancel, zero_add] using zL.add oq
  have hnorm := aO.e9j
    D cB7 0 (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis nQ
  have oq : cB7.iQ 0 = 1 / (1 - u') := by
    have h := lRi u' hu' cB7 (q 0) 0
    simpa only [← Prod.zero_eq_mk, map_zero] using h
  exact oq ▸ hnorm
theorem w7I
    (g : ℕ → RiemannianMetric 3 (Qa ℝ (Fin 3)))
    (D : ∀ n, aO (g n)) (epsilon : ℕ → ℝ)
    (B : ℕ → abl) (q : ℕ → aZ)
    (he : ∀ n, 0 < epsilon n) (hk : ∀ n, 2 ≤ ⌊(epsilon n)⁻¹⌋₊)
    (lZ : ∀ n, acF (epsilon n) 0 (B n))
    (hlim : Tendsto epsilon atTop (𝓝 0))
    (hcoeff : ∀ n (i j : Fin 3),
      (fun p : Qa ℝ (Fin 3) => (g n).inner p
        (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)) =ᶠ[𝓝 0]
      (fun p => vh (B n)
        (chartAt (Qa ℝ (Fin 2)) (q n)) (wP p) i j)) :
    Tendsto (fun n => (D n).iQ 0) atTop (𝓝 1) := by
  have hs (n : ℕ) : (0 : ℝ) ∈ Set.Ioo (-(epsilon n)⁻¹) (epsilon n)⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr (he n)), inv_pos.mpr (he n)⟩
  have h := pzy g D epsilon B q
    (fun _ => 0) (fun _ => 0) 0 (by norm_num) hs (fun _ => by constructor <;> norm_num)
    he hk lZ hlim tendsto_const_nhds
    (fun n i j => by simpa only [← Prod.zero_eq_mk, add_zero] using hcoeff n i j)
  simpa only [sub_zero, div_one] using h
end PoincareMT.lN
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem w7W
    (g : RiemannianMetric 3 (Qa ℝ (Fin 3))) (D : aO g)
    (p : Qa ℝ (Fin 3)) :
    ∃ (G : RiemannianMetric 3 (Qa ℝ (Fin 3))) (DG : aO G),
      (∀ y v w : Qa ℝ (Fin 3), G.inner y v w = g.inner (y + p) v w) ∧
      DG.iQ 0 = D.iQ p := by
  let E := Qa ℝ (Fin 3)
  let : Qf (E →L[ℝ] ℝ) := inferInstance
  let : Qh ℝ (E →L[ℝ] ℝ) := inferInstance
  let : Qf (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let : Qh ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let f : E → E := fun y => y + p
  have hf : ContDiff ℝ ∞ f := contDiff_id.add contDiff_const
  have hB : ContDiff ℝ ∞ (fun y => g.jd (f y)) :=
    (contDiff_iff_contDiffAt.mpr g.afL).comp hf
  let G := RiemannianMetric.cyF
    (fun y => g.jd (f y)) hB
    (fun y v w => g.symm (f y) v w) (fun y v hv => g.pos (f y) v hv)
  let DG := G.a6k
  have hd (y : E) : mfderiv (𝓡 3) (𝓡 3) f y = ContinuousLinearMap.id ℝ E := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id y).add_const p).fderiv
  have hinv : ∀ᶠ y in 𝓝 (0 : E), (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible := by
    apply Filter.Eventually.of_forall
    intro y
    rw [hd]
    exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  have d7 : ∀ᶠ y in 𝓝 (0 : E), ∀ v w : E,
      G.inner y v w = g.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y v)
        (mfderiv (𝓡 3) (𝓡 3) f y w) := by
    apply Filter.Eventually.of_forall
    intro y v w
    rw [hd]
    rfl
  refine ⟨G, DG, fun _ _ _ => rfl, ?_⟩
  have h := aO.em8
    (n := 3) (gE := G) (h := g) (f := f) (x := 0) DG D
    hf.contMDiff.contMDiffAt hinv d7
  simpa only [f, zero_add] using h
end PoincareMT.lN
namespace PoincareMT.ah5
theorem w7C {length : ℝ} {center : cZ}
    (N : ah5 length center)
    (g : RiemannianMetric 3 cZ) (D : aO g)
    (q : aZ) (s : ℝ) (hs : s ∈ Ioo (-length) length) :
    ∃ (G : RiemannianMetric 3 (Qa ℝ (Fin 3))) (DG : aO G),
      (∀ i j : Fin 3,
        (fun y : Qa ℝ (Fin 3) => G.inner y
          (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)) =ᶠ[𝓝 0]
        (fun y => vh (oP g N.coordinate)
          (chartAt (Qa ℝ (Fin 2)) q) (lN.wP y + (0, s)) i j)) ∧
      DG.iQ 0 = D.iQ (N.coordinate (q, s)) := by
  let p := lN.wP.symm (0, s)
  have hp : lN.wP p = (0, s) :=
    lN.wP.apply_symm_apply (0, s)
  have hdom : (lN.wP p).2 ∈ Ioo (-length) length := by
    simpa only [hp] using hs
  obtain ⟨G, DG, hG, hnorm⟩ := N.lRj g D q hdom
  obtain ⟨H, DH, hH, g66⟩ := lN.w7W G DG p
  have hshift : Tendsto (fun y : Qa ℝ (Fin 3) => y + p) (𝓝 0) (𝓝 p) := by
    have h : ContinuousAt (fun y : Qa ℝ (Fin 3) => y + p) 0 :=
      continuousAt_id.add continuousAt_const
    simpa only [ContinuousAt, zero_add] using h
  refine ⟨H, DH, ?_, ?_⟩
  · intro i j
    have hc := N.jQT g q hdom G hG i j
    filter_upwards [hc.comp_tendsto hshift] with y hy
    rw [hH]
    exact hy.trans (by simp only [Function.comp_apply, map_add, hp])
  · have hc : lN.ak1 q p = (q, s) := by
      change ((chartAt (EuclideanSpace ℝ (Fin 2)) q).symm
        (lN.wP p).1, (lN.wP p).2) = _
      rw [hp]
      apply Prod.ext
      · have h := (chartAt (Qa ℝ (Fin 2)) q).left_inv
          (mem_chart_source (Qa ℝ (Fin 2)) q)
        simpa only [lN.aLa] using h
      · rfl
    exact g66.trans (hnorm.trans
      (congrArg D.iQ (congrArg N.coordinate hc)))
end PoincareMT.ah5
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem w7R (N : d9 g) (q : aZ)
    {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    g.cV (N.cO (q, s))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (q, s) (0, 1)) ≤
        2 * N.scale := by
  have h := N.aj0.close.lR3 (by norm_num)
    (z := (q, s)) hs (Nat.zero_le _) ![(2 : Fin 3), 2]
  have hc : (chartAt (Qa ℝ (Fin 2)) q).symm
      (chartAt (Qa ℝ (Fin 2)) q q) = q :=
    (chartAt (Qa ℝ (Fin 2)) q).left_inv (mem_chart_source _ q)
  dsimp only at h
  rw [Fin.prod_univ_two] at h
  dsimp [abt, vh,
    ab6, ada, oK] at h
  simp only [one_mul, mul_one] at h
  let c := chartAt (Qa ℝ (Fin 2)) q
  let D : Qa ℝ (Fin 2) →L[ℝ] Qa ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) c.symm (c q)
  let L : Qa ℝ (Fin 2) →L[ℝ] Qa ℝ (Fin 3) :=
    mfderiv (𝓡 2) (𝓡 3) (fun x : aZ => x.val) (c.symm (c q))
  let B : e8 → n6 → n6 → ℝ :=
    oP g N.cO
  change (N.scale⁻¹ ^ 2 * B (c.symm (c q), s) (D 0, 1) (D 0, 1) -
    (2 * (1 - 0) * inner ℝ (L (D 0)) (L (D 0)) + 1)) ^ 2 < N.epsilon ^ 2 at h
  simp only [map_zero, inner_zero_left, mul_zero, zero_add] at h
  have hpoint : B (c.symm (c q), s) (0, 1) (0, 1) = B (q, s) (0, 1) (0, 1) :=
    congrArg (fun z => B (z, s) (0, 1) (0, 1)) hc
  rw [hpoint] at h
  let A := oP g N.cO (q, s) (0, 1) (0, 1)
  have hA : N.scale⁻¹ ^ 2 * A ≤ 2 := by
    change (N.scale⁻¹ ^ 2 * A - 1) ^ 2 < N.epsilon ^ 2 at h
    nlinarith [N.epsilon_pos, N.aiJ]
  have jg : 0 < N.scale ^ 2 := sq_pos_of_pos N.iO
  have hcancel : (N.scale⁻¹ ^ 2 * A) * N.scale ^ 2 = A := by
    field_simp [ne_of_gt N.iO]
  have hA' : A ≤ (2 * N.scale) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hA jg.le
    rw [hcancel] at hmul
    nlinarith
  exact (Real.sqrt_le_sqrt hA').trans_eq
    (Real.sqrt_sq (mul_nonneg (by norm_num) N.iO.le))
theorem w7S (N : d9 g) (q : aZ)
    {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    jV (fun r => N.cO (q, r)) s =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (q, s) (0, 1) := by
  have hN := (N.acz (q, s) ⟨mem_univ _, hs⟩).contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hs⟩)
  have hpair : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun r : ℝ => (q, r)) s := mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hchain := mfderiv_comp s (hN.mdifferentiableAt (by simp)) hpair
  have hderiv := mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) (I'' := 𝓘(ℝ, ℝ))
    (x := s) (mdifferentiableAt_const (c := q)) mdifferentiableAt_id
  have hvalue : mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun r : ℝ => (q, r)) s (1 : ℝ) = (0, 1) := by
    exact (congrArg (fun L : ℝ →L[ℝ] Qa ℝ (Fin 2) × ℝ => L 1) hderiv).trans
      (by simp only [mfderiv_const, mfderiv_id]; rfl)
  exact (congrArg (fun L : ℝ →L[ℝ] Qa ℝ (Fin 3) => L 1) hchain).trans
    (congrArg (fun v : Qa ℝ (Fin 2) × ℝ =>
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (q, s) v) hvalue)
theorem w7T [T3Space M] [ConnectedSpace M]
    (N : d9 g) (q : aZ)
    {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    letI : MetricSpace M := Proofs.M09.btR g
    dist (N.cO (q, 0)) (N.cO (q, s)) ≤ 2 * N.scale * |s| := by
  let : MetricSpace M := Proofs.M09.btR g
  have he : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞
      (fun r : ℝ => N.cO (q, r)) (Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :=
    N.acz.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ hr => ⟨mem_univ _, hr⟩)
  have oM (r : ℝ) (hr : r ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
      g.cV (N.cO (q, r))
        (jV (fun a => N.cO (q, a)) r) ≤ 2 * N.scale := by
    rw [w7S N q hr]
    exact N.w7R q hr
  rcases le_total 0 s with hpos | hneg
  · have hsub : Icc 0 s ⊆ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      intro r hr
      constructor <;> linarith [hr.1, hr.2, hs.2]
    have hbound := Proofs.M09.jQO g
      (fun r => N.cO (q, r)) 0 s (2 * N.scale) hpos
      (mul_nonneg (by norm_num) N.iO.le)
      ((hγ.mono hsub).of_le (by norm_num)) (fun r hr => oM r (hsub hr))
    simpa only [sub_zero, abs_of_nonneg hpos] using hbound
  · have hsub : Icc s 0 ⊆ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      intro r hr
      constructor <;> linarith [hr.1, hr.2, hs.1]
    have hbound := Proofs.M09.jQO g
      (fun r => N.cO (q, r)) s 0 (2 * N.scale) hneg
      (mul_nonneg (by norm_num) N.iO.le)
      ((hγ.mono hsub).of_le (by norm_num)) (fun r hr => oM r (hsub hr))
    simpa only [dist_comm, zero_sub, abs_of_nonpos hneg] using hbound
theorem w7U (N : d9 g) : Ql N.lK := by
  rw [N.amF]
  apply (isCompact_univ.prod isCompact_singleton).image_of_continuousOn
  apply N.acz.continuousOn.mono
  intro z hz
  refine ⟨mem_univ _, ?_⟩
  rw [mem_singleton_iff.mp hz.2]
  exact ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
theorem isCompact_closure [T3Space M] [Qn M]
    (N : d9 g) (hcomplete : mC g) : Ql (closure N.carrier) := by
  let : MetricSpace M := Proofs.M09.btR g
  have : ProperSpace M := Proofs.M09.fVd g hcomplete
  obtain ⟨R, hR⟩ := N.w7U.isBounded.subset_closedBall N.center
  have hsub : N.carrier ⊆ Metric.closedBall N.center (R + 2 * N.scale * N.epsilon⁻¹) := by
    intro y hy
    let z := N.dD y
    have hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := (N.aa3 y hy).2
    have hpoint : N.cO z = y := N.cCb.right_inv hy
    have agO : N.cO (z.1, 0) ∈ N.lK := by
      rw [N.amF]
      exact ⟨(z.1, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    have hdist := N.w7T z.1 hz
    have abK : 2 * N.scale * |z.2| ≤ 2 * N.scale * N.epsilon⁻¹ :=
      mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hz.1.le, hz.2.le⟩)
        (mul_nonneg (by norm_num) N.iO.le)
    change dist y N.center ≤ _
    calc
      dist y N.center ≤ dist y (N.cO (z.1, 0)) +
          dist (N.cO (z.1, 0)) N.center := dist_triangle _ _ _
      _ ≤ 2 * N.scale * N.epsilon⁻¹ + R := add_le_add
        (by rw [dist_comm, ← hpoint]; exact hdist.trans abK) (hR agO)
      _ = _ := add_comm _ _
  exact (isCompact_closedBall N.center (R + 2 * N.scale * N.epsilon⁻¹)).of_isClosed_subset
    isClosed_closure (closure_minimal hsub Metric.isClosed_closedBall)
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.lN
private theorem w7Y (i : Fin 3) : ‖oK i‖ = 1 := by
  fin_cases i <;> simp [oK, Prod.norm_def]
private theorem w7Z (ell : ℝ) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : aZ) (s : ℝ), s ∈ Icc (-ell) ell →
      ∀ a b d : Fin 3,
        ‖iteratedFDeriv ℝ r (fun y : n6 =>
          akc 0 (chartAt (Qa ℝ (Fin 2)) q) y a b d)
            (0, s)‖ ≤ C := by
  classical
  let q0 : aZ := ⟨EuclideanSpace.single 0 1, by simp⟩
  let K : Set n6 := {0} ×ˢ Icc (-ell) ell
  have hK : Ql K := isCompact_singleton.prod isCompact_Icc
  have hbound (i : Fin 3 × Fin 3 × Fin 3) : ∃ C : ℝ, ∀ p ∈ K,
      ‖iteratedFDeriv ℝ r (fun y : n6 =>
        akc 0 (chartAt (Qa ℝ (Fin 2)) q0)
          y i.1 i.2.1 i.2.2) p‖ ≤ C := by
    apply hK.exists_bound_of_continuousOn
    have h := bqS zero_lt_one q0 i.1 i.2.1 i.2.2
    exact (h.continuous_iteratedFDeriv
      (by exact_mod_cast le_top (a := (r : ℕ∞)))).continuousOn
  choose c hc using hbound
  refine ⟨∑ i, max (c i) 0, Finset.sum_nonneg (fun _ _ => le_max_right _ _), ?_⟩
  intro q s hs a b d
  have heq : (fun y : n6 =>
      akc 0 (chartAt (Qa ℝ (Fin 2)) q) y a b d) =
      (fun y : n6 =>
        akc 0 (chartAt (Qa ℝ (Fin 2)) q0) y a b d) := by
    funext y
    rw [ewI zero_lt_one, ewI zero_lt_one]
  rw [heq]
  exact (hc (a, b, d) (0, s) ⟨mem_singleton 0, hs⟩).trans
    ((le_max_left _ _).trans
      (Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ (a, b, d))))
theorem w70
    {epsilon : ℝ} {B : abl}
    (lZ : acF epsilon 0 B) (he : 0 < epsilon)
    (r n : ℕ) (hnr : n + r ≤ ⌊epsilon⁻¹⌋₊) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : aZ) (s : ℝ),
      s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ → ∀ a : Fin (2 + n) → Fin 3,
        ‖iteratedFDeriv ℝ r (fun y : n6 =>
          abt 0 (chartAt (Qa ℝ (Fin 2)) q)
            B n y a) (0, s)‖ ≤ C := by
  classical
  let T (n : ℕ) (q : aZ) (a : Fin (2 + n) → Fin 3)
      (y : n6) :=
    abt 0 (chartAt (Qa ℝ (Fin 2)) q) B n y a
  have hT (n : ℕ) (q : aZ) (s : ℝ)
      (hs : s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) (a : Fin (2 + n) → Fin 3) :
      ContDiffAt ℝ ∞ (T n q a) (0, s) :=
    fmp zero_lt_one q B (0, s)
      (fun i j => lZ.cGb q (0, s) hs i j) n a
  change ∃ C : ℝ, 0 ≤ C ∧ ∀ q s, s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
    ∀ a, ‖iteratedFDeriv ℝ r (T n q a) (0, s)‖ ≤ C
  induction r using Nat.strong_induction_on generalizing n with
  | h r ih =>
    cases r with
    | zero =>
      refine ⟨(2 : ℝ) ^ (2 + n) * epsilon, by positivity, ?_⟩
      intro q s hs a
      have h := lZ.ewK he (by norm_num) zero_lt_one
        (z := (q, s)) hs (by omega) a
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, T, aLa] using h.le
    | succ r =>
      obtain ⟨Cn, hCn, hnext⟩ := ih r (Nat.lt_succ_self r) (n + 1) (by omega)
      have b4o (m : Fin (r + 1)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q s,
          s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ → ∀ a,
            ‖iteratedFDeriv ℝ m.1 (T n q a) (0, s)‖ ≤ C :=
        ih m.1 m.2 n (by omega)
      choose c hc using b4o
      choose G hG using fun m : Fin (r + 1) => w7Z epsilon⁻¹ m.1
      let H : ℝ := ∑ m : Fin (r + 1),
        (r.choose m.1 : ℝ) * G m * c ⟨r - m.1, by omega⟩
      have hH : 0 ≤ H := Finset.sum_nonneg (fun m _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hG m).1) (hc _).1)
      let D := Cn + (2 + n) * 3 * H
      have hD : 0 ≤ D := add_nonneg hCn (mul_nonneg (by positivity) hH)
      obtain ⟨K, hK, bKL⟩ := w5Z (r + 1)
      refine ⟨K * D, mul_nonneg hK.le hD, ?_⟩
      intro q s hs a
      apply bKL _ D hD
      intro v
      let d := v (Fin.last r)
      let aa : Fin (2 + (n + 1)) → Fin 3 := Fin.cons d a
      let J (i : Fin (2 + n)) (j : Fin 3) (y : n6) :=
        akc 0 (chartAt (Qa ℝ (Fin 2)) q)
          y j d (a i) * T n q (Function.update a i j) y
      have hJ (i : Fin (2 + n)) (j : Fin 3) : ContDiffAt ℝ ∞ (J i j) (0, s) :=
        (bqS zero_lt_one q j d (a i)).contDiffAt.mul
          (hT n q s hs (Function.update a i j))
      have c7I (i : Fin (2 + n)) (j : Fin 3) :
          ‖iteratedFDeriv ℝ r (J i j) (0, s)‖ ≤ H := by
        apply (w50 r
          (bqS zero_lt_one q j d (a i)).contDiffAt
          (hT n q s hs (Function.update a i j))).trans
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_le_sum
        intro m _
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left ((hG m).2 q s ⟨hs.1.le, hs.2.le⟩ j d (a i))
            (Nat.cast_nonneg _))
          ((hc ⟨r - m.1, by omega⟩).2 q s hs (Function.update a i j))
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hG m).1)
      have hrec : (fun y => fderiv ℝ (T n q a) y (oK d)) =
          fun y => T (n + 1) q aa y + ∑ i : Fin (2 + n), ∑ j : Fin 3, J i j y := by
        funext y
        simp only [T, aa, abt, awk,
          Fin.cons_zero, Fin.cons_succ, J]
        exact (sub_add_cancel _ _).symm
      have hsum : ContDiffAt ℝ ∞
          (fun y => ∑ i : Fin (2 + n), ∑ j : Fin 3, J i j y) (0, s) :=
        ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun j _ => hJ i j))
      have hderiv : ‖iteratedFDeriv ℝ r
          (fun y => fderiv ℝ (T n q a) y (oK d)) (0, s)‖ ≤ D := by
        have hr : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
        rw [hrec, fun_iteratedFDeriv_add_apply ((hT (n + 1) q s hs aa).of_le hr)
          (hsum.of_le hr)]
        apply (norm_add_le _ _).trans
        apply add_le_add (hnext q s hs aa)
        rw [iteratedFDeriv_fun_sum_apply (fun i _ =>
          (ContDiffAt.sum (fun j _ => hJ i j)).of_le hr)]
        apply (norm_sum_le _ _).trans
        calc
          _ ≤ ∑ _i : Fin (2 + n), ∑ _j : Fin 3, H := by
            apply Finset.sum_le_sum
            intro i _
            rw [iteratedFDeriv_fun_sum_apply (fun j _ => (hJ i j).of_le hr)]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => c7I i j))
          _ = (2 + n) * 3 * H := by simp; ring
      rw [pyX r (hT n q s hs a)]
      have hnorm := (iteratedFDeriv ℝ r
        (fun y => fderiv ℝ (T n q a) y (oK d)) (0, s)).le_opNorm
          (Fin.init (fun j => oK (v j)))
      simp only [Fin.init_def, w7Y, Finset.prod_const_one, mul_one,
        Real.norm_eq_abs] at hnorm
      exact hnorm.trans hderiv
theorem w71
    {epsilon : ℝ} {B : abl}
    (lZ : acF epsilon 0 B) (he : 0 < epsilon)
    (r : ℕ) (hr : r ≤ ⌊epsilon⁻¹⌋₊) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : aZ) (s : ℝ),
      s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ → ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ r (fun y : n6 =>
          vh B (chartAt (Qa ℝ (Fin 2)) q) y a b -
            ab6 0 (chartAt (Qa ℝ (Fin 2)) q) y a b) (0, s)‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := w70 lZ he r 0 (by omega)
  refine ⟨C, hC, ?_⟩
  intro q s hs a b
  exact hbound q s hs ![a, b]
theorem pzH
    {epsilon : ℝ} {B : abl}
    (lZ : acF epsilon 0 B) (he : 0 < epsilon)
    (r : ℕ) (hr : r ≤ ⌊epsilon⁻¹⌋₊) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : aZ) (s : ℝ),
      s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ → ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ r (fun y : n6 =>
          vh B (chartAt (Qa ℝ (Fin 2)) q) y a b)
            (0, s)‖ ≤ C := by
  classical
  obtain ⟨Ce, hCe, yJ⟩ := w71 lZ he r hr
  let q0 : aZ := ⟨EuclideanSpace.single 0 1, by simp⟩
  let K : Set n6 := {0} ×ˢ Icc (-epsilon⁻¹) epsilon⁻¹
  have hK : Ql K := isCompact_singleton.prod isCompact_Icc
  have hbound (i : Fin 3 × Fin 3) : ∃ C : ℝ, ∀ p ∈ K,
      ‖iteratedFDeriv ℝ r (fun y : n6 =>
        ab6 0 (chartAt (Qa ℝ (Fin 2)) q0) y i.1 i.2) p‖ ≤ C := by
    apply hK.exists_bound_of_continuousOn
    have h := a22 0 q0 i.1 i.2
    exact (h.continuous_iteratedFDeriv
      (by exact_mod_cast le_top (a := (r : ℕ∞)))).continuousOn
  choose c hc using hbound
  let Cg := ∑ i, max (c i) 0
  have hCg : 0 ≤ Cg := Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  refine ⟨Ce + Cg, add_nonneg hCe hCg, ?_⟩
  intro q s hs a b
  let G (y : n6) :=
    ab6 0 (chartAt (Qa ℝ (Fin 2)) q) y a b
  have hG : ‖iteratedFDeriv ℝ r G (0, s)‖ ≤ Cg := by
    have heq : G = fun y : n6 =>
        ab6 0 (chartAt (Qa ℝ (Fin 2)) q0) y a b := by
      funext y
      dsimp only [G]
      rw [gGt, gGt]
    rw [heq]
    exact (hc (a, b) (0, s) ⟨mem_singleton 0, hs.1.le, hs.2.le⟩).trans
      ((le_max_left _ _).trans
        (Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ (a, b))))
  have hB := lZ.cGb q (0, s) hs a b
  have bZ8 := (a22 0 q a b).contDiffAt (x := (0, s))
  have hr' : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
  have zL := yJ q s hs a b
  rw [fun_iteratedFDeriv_sub_apply (hB.of_le hr') (bZ8.of_le hr')] at zL
  exact (norm_le_norm_sub_add _ _).trans (add_le_add zL hG)
end PoincareMT.lN
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 5
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.lN
local notation "E" => EuclideanSpace ℝ (Fin 3)
set_option backward.isDefEq.respectTransparency false in
theorem py3 (g : RiemannianMetric 3 E) (Q : ℝ) (hQ : 0 < Q)
    (x : E) (w : E →L[ℝ] ℝ) :
    ((M13.ado g Q hQ).inner x).inverse w = Q⁻¹ • (g.inner x).inverse w := by
  let G : RiemannianMetric 3 E := M13.ado g Q hQ
  apply (G.akx x).injective
  rw [(G.akx x).self_apply_inverse]
  ext v
  change w v = Q * (g.inner x (Q⁻¹ • (g.inner x).inverse w) v)
  rw [map_smul, smul_apply, (g.akx x).self_apply_inverse]
  change w v = Q * (Q⁻¹ * w v)
  rw [← mul_assoc, mul_inv_cancel₀ hQ.ne', one_mul]
theorem w6l {g : RiemannianMetric 3 E} (D : aO g)
    (Q : ℝ) (hQ : 0 < Q) (f : E → ℝ) (x : E) :
    (M13.aol D Q hQ).gradient f x = Q⁻¹ • D.gradient f x :=
  py3 g Q hQ x (mvfderiv (𝓡 3) f x)
set_option backward.isDefEq.respectTransparency false in
theorem w6m {g : RiemannianMetric 3 E} (D : aO g)
    (Q : ℝ) (hQ : 0 < Q) (x : E) :
    aje (M13.ado g Q hQ) (M13.aol D Q hQ) x =
      aje g D x / (Q * Real.sqrt Q) := by
  let DG := M13.aol D Q hQ
  have hscalar : DG.aF = fun y => Q⁻¹ * D.aF y := by
    funext y
    have h := M13.bgV g (M13.ado g Q hQ)
      (Diffeomorph.refl (𝓡 3) E ∞) Q hQ (M13.aNS g Q hQ) D DG y
    change DG.aF y = D.aF y / Q at h
    simpa only [div_eq_mul_inv, mul_comm] using h
  have oR : DG.gradient DG.aF x =
      (Q⁻¹ * Q⁻¹) • D.gradient D.aF x := by
    rw [hscalar, w6l]
    have hd : mvfderiv (𝓡 3) (fun y => Q⁻¹ * D.aF y) x =
        Q⁻¹ • mvfderiv (𝓡 3) D.aF x := by
      ext v
      exact bsq Q⁻¹ D.aF x v
    simp only [aO.gradient, hd, map_smul, smul_smul]
  have hnorm (c : ℝ) (v : E) : g.cV x (c • v) = |c| * g.cV x v := by
    let : Bundle.RiemannianBundle (Qb (𝓡 3) : E → Type _) :=
      ⟨g.toRiemannianMetric⟩
    exact norm_smul c (show TangentSpace (𝓡 3) x from v)
  rw [fWj, fWj]
  change RiemannianMetric.cV (M13.ado g Q hQ) x
    (DG.gradient DG.aF x) = _
  rw [M13.dkM, oR, hnorm,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hQ.le) (inv_nonneg.mpr hQ.le))]
  have hs : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  field_simp
  nlinarith [congrArg (fun a => a * g.cV x (D.gradient D.aF x))
    (Real.sq_sqrt hQ.le)]
set_option backward.isDefEq.respectTransparency false in
theorem w6n {g : RiemannianMetric 3 E} (D : aO g)
    (Q : ℝ) (hQ : 0 < Q) {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ ∞ f x) :
    (M13.aol D Q hQ).laplacian f x = Q⁻¹ * D.laplacian f x := by
  let DG := M13.aol D Q hQ
  rw [DG.jgP hf, D.jgP hf,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let u := EuclideanSpace.basisFun (Fin 3) ℝ i
  let v := (g.inner x).inverse (EuclideanSpace.proj i)
  calc
    DG.k8 f x u (((M13.ado g Q hQ).inner x).inverse
        (EuclideanSpace.proj i)) =
        fderiv ℝ (fderiv ℝ f) x u (((M13.ado g Q hQ).inner x).inverse
          (EuclideanSpace.proj i)) - fderiv ℝ f x
            (abq.aaZ g.jd x u
              (((M13.ado g Q hQ).inner x).inverse (EuclideanSpace.proj i))) :=
      D.cOA hf _ _
    _ = Q⁻¹ * (fderiv ℝ (fderiv ℝ f) x u v - fderiv ℝ f x
        (abq.aaZ g.jd x u v)) := by
      rw [py3 g Q hQ x (EuclideanSpace.proj i)]
      simp only [map_smul, smul_eq_mul, mul_sub, v]
    _ = Q⁻¹ * D.k8 f x u v :=
      congrArg (fun a : ℝ => Q⁻¹ * a) (D.cOA hf u v).symm
theorem w6o {g : RiemannianMetric 3 E} (D : aO g)
    (Q : ℝ) (hQ : 0 < Q) (x : E) :
    (M13.aol D Q hQ).laplacian
        (M13.aol D Q hQ).aF x =
      D.laplacian D.aF x / Q ^ 2 := by
  let DG := M13.aol D Q hQ
  have hscalar : DG.aF = fun y => Q⁻¹ * D.aF y := by
    funext y
    have h := M13.bgV g (M13.ado g Q hQ)
      (Diffeomorph.refl (𝓡 3) E ∞) Q hQ (M13.aNS g Q hQ) D DG y
    change DG.aF y = D.aF y / Q at h
    simpa only [div_eq_mul_inv, mul_comm] using h
  change DG.laplacian DG.aF x = _
  rw [hscalar, DG.beZ,
    w6n D Q hQ (lR6 D x)]
  ring
theorem w6p {M N : Type*} [Qc M] [Qc N]
    [Qd E M] [Qd E N] [Qe (𝓡 3) ∞ M]
    [Qe (𝓡 3) ∞ N] [T2Space M] [T2Space N]
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (f : Diffeomorph (𝓡 3) (𝓡 3) M N ∞) (Q : ℝ) (hQ : 0 < Q)
    (hf : ame g h f Q) (D : aO g) (D' : aO h) (x : M) :
    D'.z6 (f x) = D.z6 x / Q ^ 2 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 3) (f x)) :=
    VectorBundle.finiteDimensional ℝ E (Qb (𝓡 3) : N → Type _) (f x)
  let b := g.orthonormalBasis x
  let e := M13.cyQ g h f Q hQ hf x
  have aiA (u v : Qb (𝓡 3) x) :
      D'.e4 (f x) (e u) (e v) = D.e4 x u v / Q := by
    change M13.a9V D' (f x)
      ((Real.sqrt Q)⁻¹ • mfderiv (𝓡 3) (𝓡 3) f x u)
      ((Real.sqrt Q)⁻¹ • mfderiv (𝓡 3) (𝓡 3) f x v) = _
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, M13.cGF]
    rw [M13.cGE g h f Q hQ hf D D', ← mul_assoc,
      M13.dND Q hQ.le]
    ring
  have hnorm : D'.z6 (f x) =
      ∑ i, ∑ j, (D'.e4 (f x) (e (b i)) (e (b j))) ^ 2 :=
    M13.dkP (M13.a9V D' (f x))
      (h.orthonormalBasis (f x)) (b.map e)
  rw [hnorm]
  simp only [aiA, div_pow, aO.z6, Finset.sum_div, b]
theorem w6q {g : RiemannianMetric 3 E} (D : aO g)
    (Q : ℝ) (hQ : 0 < Q) (x : E) :
    (M13.aol D Q hQ).z6 x = D.z6 x / Q ^ 2 :=
  w6p g (M13.ado g Q hQ) (Diffeomorph.refl (𝓡 3) E ∞)
    Q hQ (M13.aNS g Q hQ) D (M13.aol D Q hQ) x
theorem w6r {g : RiemannianMetric 3 E} (D : aO g)
    (Q : ℝ) (hQ : 0 < Q) (x : E) :
    (M13.aol D Q hQ).laplacian
        (M13.aol D Q hQ).aF x +
        2 * (M13.aol D Q hQ).z6 x =
      (D.laplacian D.aF x + 2 * D.z6 x) / Q ^ 2 := by
  rw [w6o, w6q]
  ring
end PoincareMT.lN
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aRl
variable {M N : Type u} [Qc M] [Qc N]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qd (Qa ℝ (Fin 3)) N]
  [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ N]
noncomputable def transported {kind : bkU} {p : akp}
    {U : Set M} (C : aRl kind p U)
    (phi : Qi (𝓡 3) (𝓡 3) M N ∞) (hU : U ⊆ phi.source) :
    aRl kind p (phi '' U) := by
  let : Qc C.model := C.az6
  let : Qd (Qa ℝ (Fin 3)) C.model := C.aEV
  have : Qe (𝓡 3) ∞ C.model := C.aKT
  have himage : phi '' U ⊆ phi.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact phi.map_source (hU hx)
  have yQ : MapsTo phi.invFun (phi '' U) U := by
    rintro _ ⟨x, hx, rfl⟩
    have hleft : phi.invFun (phi x) = x := phi.left_inv (hU hx)
    exact hleft.symm ▸ hx
  refine {
    model := C.model
    az6 := C.az6
    aEV := C.aEV
    aKT := C.aKT
    aXi := C.aXi
    aZO := C.aZO
    forward := C.forward ∘ phi.invFun
    inverse := phi ∘ C.inverse
    auh := fun y => ⟨C.inverse y, C.auh y, rfl⟩
    tA := ?_
    z7 := ?_
    aa6 := C.aa6.comp
      (phi.contMDiffOn_invFun.mono himage) yQ
    yF := phi.contMDiffOn_toFun.comp C.yF
      (fun y _ => hU (C.auh y))
  }
  · rintro _ ⟨x, hx, rfl⟩
    change phi (C.inverse (C.forward (phi.invFun (phi x)))) = phi x
    have hleft : phi.invFun (phi x) = x := phi.left_inv (hU hx)
    rw [hleft, C.tA x hx]
  · intro y
    change C.forward (phi.invFun (phi (C.inverse y))) = y
    have hleft : phi.invFun (phi (C.inverse y)) = C.inverse y :=
      phi.left_inv (hU (C.auh y))
    rw [hleft, C.z7 y]
end PoincareMT.aRl
namespace PoincareMT.nJ
private theorem pzN {X Y : Type*} [Qc X]
    [Qc Y] (e : Qr X Y) {S : Set X}
    (hS : S ⊆ e.source) : e.IsImage S (e '' S) := by
  intro x hx
  constructor
  · rintro ⟨z, hz, heq⟩
    exact e.injOn (hS hz) hx heq ▸ hz
  · intro hs
    exact mem_image_of_mem e hs
private theorem image_interior {X Y : Type*} [Qc X]
    [Qc Y] (e : Qr X Y) {S : Set X}
    (hS : S ⊆ e.source) : e '' interior S = interior (e '' S) := by
  have htarget : e '' S ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hS hx)
  have h := (pzN e hS).interior.image_eq
  rwa [inter_eq_right.mpr (interior_subset.trans hS),
    inter_eq_right.mpr (interior_subset.trans htarget)] at h
private theorem w8i {X Y : Type*} [Qc X]
    [Qc Y] [T2Space X] [T2Space Y]
    (e : Qr X Y) {S : Set X}
    (hS : S ⊆ e.source) (hcompact : Ql S) :
    e '' frontier S = frontier (e '' S) := by
  have htarget : e '' S ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hS hx)
  have w8j := hcompact.image_of_continuousOn (e.continuousOn.mono hS)
  have hs : frontier S ⊆ S := hcompact.isClosed.frontier_subset
  have ht : frontier (e '' S) ⊆ e '' S := w8j.isClosed.frontier_subset
  have h := (pzN e hS).frontier.image_eq
  rwa [inter_eq_right.mpr (hs.trans hS), inter_eq_right.mpr (ht.trans htarget)] at h
theorem pzO
    {M N : Type u} [Qc M] [Qc N]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qd (Qa ℝ (Fin 3)) N]
    [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ N]
    [Qj M] [Qo M] [T2Space M] [T3Space M] [T2Space N]
    {g : RiemannianMetric 3 M} (C : nJ g)
    (phi : Qi (𝓡 3) (𝓡 3) M N ∞)
    (hU : C.carrier ⊆ phi.source) :
    IsOpen (phi '' C.carrier) ∧ Ql (phi '' C.vQ) ∧
      phi '' C.core = interior (phi '' C.vQ) ∧
      phi '' C.aa4 = frontier (phi '' C.vQ) ∧
      phi '' C.vQ = phi '' C.carrier \ phi '' C.j9.carrier := by
  have lP : C.vQ ⊆ C.carrier := by
    rw [C.al8]
    exact sdiff_subset
  refine ⟨phi.toOpenPartialHomeomorph.isOpen_image_of_subset_source C.rO hU,
    C.aCB.image_of_continuousOn
      (phi.contMDiffOn_toFun.continuousOn.mono (lP.trans hU)), ?_, ?_, ?_⟩
  · rw [C.ar6]
    exact image_interior phi.toOpenPartialHomeomorph (lP.trans hU)
  · rw [← C.aFw]
    exact w8i phi.toOpenPartialHomeomorph
      (lP.trans hU) C.aCB
  · rw [C.al8]
    exact (phi.toPartialEquiv.injOn.mono hU).image_sdiff_subset C.aoh
end PoincareMT.nJ
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle
noncomputable section
namespace PoincareMT.q6
private abbrev Plane := Qa ℝ (Fin 2)
theorem sOf (q : RiemannianMetric 2 aZ) :
    ∃ phi : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ, bEF q phi := by
  obtain ⟨F, c, -, hcp, d7⟩ := sNQ q
  obtain ⟨H, hHp, hH, hHs, hHi⟩ := sN7 F.symm
  have hs (p : aZ) (hp : p ≠ aF6) :
      Qp (𝓡 2) (𝓡 2) ∞ H p := hHs.contMDiffAt (isOpen_compl_singleton.mem_nhds hp)
  have hi (p : aZ) (hp : p ≠ H aF6) :
      Qp (𝓡 2) (𝓡 2) ∞ H.symm p :=
    hHi.contMDiffAt (isOpen_compl_singleton.mem_nhds (hHp ▸ hp))
  have hc (p : aZ) (hp : p ≠ aF6) : ∃ s : ℝ, 0 < s ∧ ∀ v w,
      q.inner (H p) (mfderiv (𝓡 2) (𝓡 2) H p v) (mfderiv (𝓡 2) (𝓡 2) H p w) =
        s * auC.inner p v w := by
    have hps : p ∈ arU.source := by simpa [arU] using hp
    obtain ⟨z, rfl⟩ : ∃ z, aeJ z = p :=
      ⟨arU p, arU.left_inv hps⟩
    have hEq : (H : _ → _) ∘ aeJ = aeJ ∘ F.symm := funext hH
    have hd := mfderiv_comp z ((hs _ hp).mdifferentiableAt (by simp))
      (bds.mdifferentiable (by simp) _)
    rw [hEq, mfderiv_comp z (bds.mdifferentiable (by simp) _)
        (F.symm.contMDiff.mdifferentiable (by simp) _), mfderiv_eq_fderiv] at hd
    have hchain (v : Plane) := congrArg (fun L => L v) hd.symm
    have hFi := fderiv_comp z
      ((contMDiff_iff_contDiff.mp F.contMDiff).differentiable (by simp) _)
      ((contMDiff_iff_contDiff.mp F.symm.contMDiff).differentiable (by simp) _)
    rw [show (F : _ → _) ∘ F.symm = id from funext F.apply_symm_apply,
      fderiv_id] at hFi
    have auc (v : Plane) : fderiv ℝ F (F.symm z) (fderiv ℝ F.symm z v) = v := by
      simpa only [ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply] using congrArg (fun L => L v) hFi.symm
    let t : ℝ := 16 / (‖z‖ ^ 2 + 4) ^ 2
    have ht : 0 < t := by dsimp [t]; positivity
    refine ⟨c (F.symm z) / t, div_pos (hcp _) ht, ?_⟩
    intro v w
    obtain ⟨v, rfl⟩ := (fEg z).surjective v
    obtain ⟨w, rfl⟩ := (fEg z).surjective w
    have hm := d7 (F.symm z) (fderiv ℝ F.symm z v) (fderiv ℝ F.symm z w)
    rw [auc v, auc w] at hm
    erw [hH z, hchain v, hchain w]
    change q.c7 aeJ (F.symm z)
      (fderiv ℝ F.symm z v) (fderiv ℝ F.symm z w) = _
    rw [hm, d3L, d3w]
    change _ = (c (F.symm z) / t) * (t * inner ℝ v w)
    rw [← mul_assoc, div_mul_cancel₀ _ ht.ne']
  obtain ⟨phi, jw⟩ := sOe
    auC q H aF6 hs hi hc
  refine ⟨phi, nUF q phi phi.contMDiff aF6 ?_⟩
  intro p hp
  obtain ⟨s, hsp, hsm⟩ := hc p hp
  refine ⟨s, hsp.le, ?_⟩
  rw [jw]
  simpa only [d3L] using hsm
end PoincareMT.q6
end
end
