/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyFinite
import PoincareCore.Part043
import PoincareCore.Part045
import PoincareCore.Part042
import PoincareCore.Part044
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => OpenPartialHomeomorph
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => NormedSpace
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => AffineBasis
local notation:max "Qh" => DecidableEq
local notation:max "Qi" => ContDiffOn
local notation:max "Qj" => ChartedSpace
local notation:max "Qk" => AffineIndependent
local notation:max "Ql" => IsCompact
local notation:max "Qm" => IsManifold
local notation:max "Qn" => AbstractSimplicialComplex
local notation:max "Qo" => ContMDiff
local notation:max "Qp" => ContDiff
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := Qa Real (Fin 2)
private abbrev S2 := sphere (0 : Qa Real (Fin 3)) 1
private theorem zSd
    {h : S2 → Real} (hh : Qo (𝓡 2) 𝓘(Real, Real) ∞ h)
    {K : Set S2} (hK : Ql K) {p : S2} (hp : p ∈ K) {b : Real}
    (hpb : h p < b) (fq : ∀ x ∈ frontier K, h x = b)
    (hunique : ∀ x ∈ K, mfderiv (𝓡 2) 𝓘(Real, Real) h x = 0 → x = p) :
    IsLocalMin h p ∧
      (∀ x ∈ K, h p ≤ h x ∧ h x ≤ b) ∧
      (∀ x ∈ K, x ≠ p → h p < h x) ∧
      ∀ x ∈ interior K, h x < b := by
  have hinterior (x : S2) (hx : x ∈ K) (hxb : h x ≠ b) : x ∈ interior K :=
    (mem_interior_iff_notMem_frontier hx).mpr (fun hxf => hxb (fq x hxf))
  obtain ⟨q, hq, aKC⟩ := hK.exists_isMinOn ⟨p, hp⟩ hh.continuous.continuousOn
  have hqb : h q < b := (aKC hp).trans_lt hpb
  have hqp : q = p := hunique q hq
    (Poincare.Geometry.Manifold.b8N hh
      (aKC.isLocalMin (mem_interior_iff_mem_nhds.mp (hinterior q hq hqb.ne))))
  subst q
  have hpmin : IsLocalMin h p :=
    aKC.isLocalMin (mem_interior_iff_mem_nhds.mp (hinterior p hp hpb.ne))
  have qyQ {x : S2} (hx : IsLocalMax h x) :
      mfderiv (𝓡 2) 𝓘(Real, Real) h x = 0 := by
    have hn := Poincare.Geometry.Manifold.b8N hh.neg hx.neg
    change mfderiv (𝓡 2) 𝓘(Real, Real) (-h) x = 0 at hn
    simpa only [mfderiv_neg, neg_eq_zero] using hn
  obtain ⟨q, hq, c7X⟩ := hK.exists_isMaxOn ⟨p, hp⟩ hh.continuous.continuousOn
  have hqle : h q ≤ b := by
    by_contra hqle
    have hqb : b < h q := lt_of_not_ge hqle
    have hqp : q = p := hunique q hq
      (qyQ (c7X.isLocalMax
        (mem_interior_iff_mem_nhds.mp (hinterior q hq hqb.ne'))))
    subst q
    linarith
  have hle (x : S2) (hx : x ∈ K) : h x ≤ b := (c7X hx).trans hqle
  refine ⟨hpmin, fun x hx => ⟨aKC hx, hle x hx⟩, ?_, ?_⟩
  · intro x hx hxp
    apply lt_of_le_of_ne (aKC hx)
    intro heq
    have kGb : IsMinOn h K x := by
      intro y hy
      rw [← heq]
      exact aKC hy
    exact hxp (hunique x hx (Poincare.Geometry.Manifold.b8N hh
      (kGb.isLocalMin (mem_interior_iff_mem_nhds.mp
        (hinterior x hx (by rw [← heq]; exact hpb.ne))))))
  · intro x hx
    apply lt_of_le_of_ne (hle x (interior_subset hx))
    intro hxb
    have kGc : IsMaxOn h K x := by intro y hy; rw [hxb]; exact hle y hy
    have hxp := hunique x (interior_subset hx)
      (qyQ (kGc.isLocalMax (mem_interior_iff_mem_nhds.mp hx)))
    subst x
    exact hpb.ne hxb
theorem eAs
    {h : S2 → Real} (hh : Qo (𝓡 2) 𝓘(Real, Real) ∞ h)
    (d : Qc E2 S2) (hds : closedBall 0 1 ⊆ d.source)
    {p : S2} (hp : p ∈ d '' closedBall 0 1) {b : Real} (hpb : h p < b)
    (fq : ∀ x ∈ sphere (0 : E2) 1, h (d x) = b)
    (hunique : ∀ x ∈ d '' closedBall 0 1,
      mfderiv (𝓡 2) 𝓘(Real, Real) h x = 0 → x = p) :
    IsLocalMin h p ∧
      (∀ x ∈ d '' closedBall 0 1, h p ≤ h x ∧ h x ≤ b) ∧
      (∀ x ∈ d '' closedBall 0 1, x ≠ p → h p < h x) ∧
      ∀ x ∈ d '' ball 0 1, h x < b := by
  have hK : Ql (d '' closedBall 0 1) :=
    (isCompact_closedBall 0 1).image_of_continuousOn (d.continuousOn.mono hds)
  have cW : ∀ x ∈ frontier (d '' closedBall 0 1), h x = b := by
    rw [← d.bF5 hds rfl]
    rintro _ ⟨x, hx, rfl⟩
    exact fq x hx
  obtain ⟨hmin, hbounds, hstrict, hinterior⟩ :=
    zSd hh hK hp hpb cW hunique
  exact ⟨hmin, hbounds, hstrict, by simpa only [d.cbD hds rfl] using hinterior⟩
private theorem zSe
    {h : S2 → Real} (hh : Continuous h) {K : Set S2} (hK : Ql K)
    {p : S2} (hstrict : ∀ x ∈ K, x ≠ p → h p < h x)
    {U : Set S2} (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ δ : Real, 0 < δ ∧ ∀ x ∈ K, h x ≤ h p + δ → x ∈ U := by
  by_cases hne : (K \ U).Nonempty
  · obtain ⟨q, hq, aKC⟩ := (hK.diff hU).exists_isMinOn hne hh.continuousOn
    have hqp : q ≠ p := by intro heq; exact hq.2 (heq ▸ hpU)
    have o8 := hstrict q hq.1 hqp
    refine ⟨(h q - h p) / 2, by linarith, ?_⟩
    intro x hx hxl
    by_contra hxU
    have : h q ≤ h x := aKC ⟨hx, hxU⟩
    linarith
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx _
    by_contra hxU
    exact hne ⟨x, hx, hxU⟩
theorem qyN
    {h : S2 → Real} (hh : Qo (𝓡 2) 𝓘(Real, Real) ∞ h)
    (d : Qc E2 S2) (hds : closedBall 0 1 ⊆ d.source)
    {p : S2} (hp : p ∈ d '' closedBall 0 1) {b : Real} (hpb : h p < b)
    (fq : ∀ x ∈ sphere (0 : E2) 1, h (d x) = b)
    (hunique : ∀ x ∈ d '' closedBall 0 1,
      mfderiv (𝓡 2) 𝓘(Real, Real) h x = 0 → x = p)
    (e : Qc E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (zF : ∀ x ∈ e.source, h (e x) = h p + ‖x‖ ^ 2) :
    ∃ R : Real, 0 < R ∧ h p + R ^ 2 < b ∧
      closedBall (0 : E2) R ⊆ e.source ∧
      e '' closedBall 0 R ⊆ d '' ball 0 1 ∧
      ∀ r ∈ Ioc (0 : Real) R,
        e '' closedBall 0 r = (d '' closedBall 0 1) ∩ h ⁻¹' Iic (h p + r ^ 2) ∧
        e '' ball 0 r = (d '' closedBall 0 1) ∩ h ⁻¹' Iio (h p + r ^ 2) ∧
        e '' sphere 0 r = (d '' closedBall 0 1) ∩ h ⁻¹' {h p + r ^ 2} := by
  let K := d '' closedBall (0 : E2) 1
  have hK : Ql K :=
    (isCompact_closedBall 0 1).image_of_continuousOn (d.continuousOn.mono hds)
  obtain ⟨_, hbounds, hstrict, _⟩ :=
    eAs hh d hds hp hpb fq hunique
  have aMk : p ∈ interior K := by
    apply (mem_interior_iff_notMem_frontier hp).mpr
    rw [← d.bF5 hds rfl]
    rintro ⟨x, hx, hxp⟩
    exact hpb.ne (hxp ▸ fq x hx)
  have hcont := e.continuousOn.continuousAt (e.open_source.mem_nhds he0)
  have htarget := hcont.preimage_mem_nhds (isOpen_interior.mem_nhds
    (show e 0 ∈ interior K by rw [hep]; exact aMk))
  obtain ⟨R₀, hR₀, gOY⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (e.open_source.mem_nhds he0) htarget)
  have mwk : closedBall (0 : E2) R₀ ⊆ e.source := fun x hx => (gOY hx).1
  let U := e '' ball (0 : E2) R₀
  have hU : IsOpen U := e.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans mwk)
  have hpU : p ∈ U := ⟨0, mem_ball_self hR₀, hep⟩
  obtain ⟨δ, hδ, hδU⟩ := zSe hh.continuous hK hstrict hU hpU
  let R := min R₀ (min (Real.sqrt δ) (Real.sqrt (b - h p))) / 2
  have hR : 0 < R := half_pos (lt_min hR₀ (lt_min
    (Real.sqrt_pos.mpr hδ) (Real.sqrt_pos.mpr (sub_pos.mpr hpb))))
  have d2T : R < R₀ := by dsimp [R]; linarith [min_le_left R₀ (min (Real.sqrt δ) (Real.sqrt (b - h p)))]
  have hRδ : R ^ 2 < δ := by
    have hle : R ≤ Real.sqrt δ / 2 := by
      dsimp [R]
      linarith [(min_le_right R₀ (min (Real.sqrt δ) (Real.sqrt (b - h p)))).trans
        (min_le_left (Real.sqrt δ) (Real.sqrt (b - h p)))]
    nlinarith [Real.sq_sqrt hδ.le, Real.sqrt_nonneg δ]
  have hRb : h p + R ^ 2 < b := by
    have hle : R ≤ Real.sqrt (b - h p) / 2 := by
      dsimp [R]
      linarith [(min_le_right R₀ (min (Real.sqrt δ) (Real.sqrt (b - h p)))).trans
        (min_le_right (Real.sqrt δ) (Real.sqrt (b - h p)))]
    nlinarith [Real.sq_sqrt (sub_pos.mpr hpb).le, Real.sqrt_nonneg (b - h p)]
  have hRs : closedBall (0 : E2) R ⊆ e.source :=
    (closedBall_subset_closedBall d2T.le).trans mwk
  have hRK : e '' closedBall (0 : E2) R ⊆ interior K := by
    rintro _ ⟨x, hx, rfl⟩
    exact (gOY (closedBall_subset_closedBall d2T.le hx)).2
  refine ⟨R, hR, hRb, hRs, ?_, ?_⟩
  · simpa only [d.cbD hds rfl] using hRK
  · intro r hr
    have hrs : closedBall (0 : E2) r ⊆ e.source :=
      (closedBall_subset_closedBall hr.2).trans hRs
    have hrK : e '' closedBall (0 : E2) r ⊆ K :=
      (image_mono (closedBall_subset_closedBall hr.2)).trans (hRK.trans interior_subset)
    have cQ (x : S2) (hx : x ∈ K) (hhx : h x ≤ h p + r ^ 2) : x ∈ e.target := by
      have hrδ : r ^ 2 ≤ δ :=
        ((sq_le_sq₀ hr.1.le hR.le).mpr hr.2).trans hRδ.le
      obtain ⟨y, hy, rfl⟩ := hδU x hx (by linarith)
      exact e.map_source (mwk (ball_subset_closedBall hy))
    have qyR (x : E2) : ‖x‖ ^ 2 ≤ r ^ 2 ↔ ‖x‖ ≤ r :=
      sq_le_sq₀ (norm_nonneg x) hr.1.le
    have qyS (x : E2) : ‖x‖ ^ 2 < r ^ 2 ↔ ‖x‖ < r :=
      sq_lt_sq₀ (norm_nonneg x) hr.1.le
    have j2X (x : E2) : ‖x‖ ^ 2 = r ^ 2 ↔ ‖x‖ = r :=
      sq_eq_sq₀ (norm_nonneg x) hr.1.le
    refine ⟨?_, ?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨hrK ⟨y, hy, rfl⟩, ?_⟩
        simpa only [mem_preimage, mem_Iic, zF y (hrs hy), add_le_add_iff_left,
          qyR, mem_closedBall_zero_iff] using hy
      · rintro ⟨hx, hhx⟩
        change h x ≤ h p + r ^ 2 at hhx
        have hxt := cQ x hx hhx
        refine ⟨e.symm x, ?_, e.right_inv hxt⟩
        have ju := zF (e.symm x) (e.map_target hxt)
        rw [e.right_inv hxt] at ju
        exact mem_closedBall_zero_iff.mpr ((qyR _).mp (by linarith))
    · ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨hrK ⟨y, ball_subset_closedBall hy, rfl⟩, ?_⟩
        simpa only [mem_preimage, mem_Iio, zF y (hrs (ball_subset_closedBall hy)),
          add_lt_add_iff_left, qyS, mem_ball_zero_iff] using hy
      · rintro ⟨hx, hhx⟩
        change h x < h p + r ^ 2 at hhx
        have hxt := cQ x hx (le_of_lt hhx)
        refine ⟨e.symm x, ?_, e.right_inv hxt⟩
        have ju := zF (e.symm x) (e.map_target hxt)
        rw [e.right_inv hxt] at ju
        exact mem_ball_zero_iff.mpr ((qyS _).mp (by linarith))
    · ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨hrK ⟨y, sphere_subset_closedBall hy, rfl⟩, ?_⟩
        simpa only [mem_preimage, mem_singleton_iff, zF y (hrs (sphere_subset_closedBall hy)),
          add_right_inj, j2X, mem_sphere_zero_iff_norm] using hy
      · rintro ⟨hx, hhx⟩
        change h x = h p + r ^ 2 at hhx
        have hxt := cQ x hx (le_of_eq hhx)
        refine ⟨e.symm x, ?_, e.right_inv hxt⟩
        have ju := zF (e.symm x) (e.map_target hxt)
        rw [e.right_inv hxt] at ju
        exact mem_sphere_zero_iff_norm.mpr ((j2X _).mp (by linarith))
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zCY :
    ∃ p : S2, 1 < height p ∧
      mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0 ∧
      ∃ e : Qc E2 S2,
        0 ∈ e.source ∧ e 0 = p ∧
        Qf (𝓡 2) (𝓡 2) ∞ e e.source ∧
        Qf (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
        ∀ x ∈ e.source, height (e x) = height p - (x 0)^2 + (x 1)^2 := by
  obtain ⟨p, hl, hu, hx, hy, hp, ju⟩ := quN
  let z := (p : E3) 2
  have hz : 0 < 1-z^2 := by dsimp [z]; nlinarith
  have hn : ((p : E3) 0)^2 + z^2 = 1 := by
    have hn := EuclideanSpace.norm_sq_eq (p : E3)
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hy] at hn
    nlinarith
  have hroot : (p : E3) 0 = -a0b z := by
    have hs := Real.sq_sqrt hz.le
    have hnonneg := Real.sqrt_nonneg (1-z^2)
    dsimp [a0b]
    nlinarith
  have aqb : a0b z * (2*z-1) = (3/10)*z := by
    have h := (c3K hp).2
    rw [hroot] at h
    change -a0b z * (2*z-1) + (3/10)*z = 0 at h
    nlinarith
  obtain ⟨Q, hQ0, hQzero, zJ4, hQ, hQi, zF⟩ :=
    zJ5 hl hu aqb
  let C := cUz z
  have hC0 : 0 ∈ C.source := quO hz
  have hCp : C 0 = p := by
    apply Subtype.ext
    rw [zJ6 hz]
    ext i
    fin_cases i <;> simp [hroot, hy, z]
  have hQC (x : E2) (hx : x ∈ Q.source) : Q x ∈ C.source := by
    rw [gOB]
    exact zJ4 hx
  let e := Q.trans C
  have hes (x : E2) (hx : x ∈ e.source) : x ∈ Q.source := hx.1
  have heq (x : E2) : e x = C (Q x) := rfl
  refine ⟨p, ju, hp, e, ⟨hQ0, by simpa [hQzero] using hC0⟩,
    by simpa [heq, hQzero] using hCp, ?_, ?_, ?_⟩
  · exact (mtS z).comp
      (hQ.contMDiffOn.mono inter_subset_left) (fun x hx => hQC x hx.1)
  · exact hQi.contMDiffOn.comp
      (mtT z).contMDiffOn (fun _ hx => hx.2)
  · intro x hx
    rw [heq, quP (hQC x hx.1), zF x hx.1]
    rw [← quP hC0, hCp]
end Poincare.Manifold.kG.Saddle.Nested
end
end
section
open Set
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qb E] [Qe ℝ E] {n : ℕ}
theorem j60 (p : Polygon E n) (X : E →L[ℝ] ℝ)
    (hX : Function.Surjective X) (c : ℝ) (aeu : ∀ i, c ≤ X (p i))
    {x : E} (hx : X x < c) : x ∈ aHy p := by
  have zFT : convexHull ℝ (range p) ⊆ {z | c ≤ X z} :=
    convexHull_min (by rintro _ ⟨i, rfl⟩; exact aeu i)
      ((convex_Ici (𝕜 := ℝ) c).linear_preimage X.toLinearMap)
  have hC : p.boundary ℝ ⊆ {z | c ≤ X z} :=
    (qsp p).trans zFT
  refine ⟨?_, zFS X hX c hC hx⟩
  intro hxC
  exact (not_lt_of_ge (show c ≤ X x from hC hxC)) hx
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E] {n m : ℕ} {p : Polygon E n} {q : Polygon E m}
theorem amq.zFK (hp : amq p)
    (hdim : Module.finrank ℝ E = 2) :
    closure (aHy p) = aHy p ∪ p.boundary ℝ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, cW⟩ := hp.cK2 hdim
  rw [closure_eq_self_union_frontier, cW]
theorem amq.qsP (hp : amq p)
    (hdim : Module.finrank ℝ E = 2) :
    awZ p = (closure (aHy p))ᶜ := by
  obtain ⟨_, _, _, _, hdis, hcover, _⟩ := hp.cK2 hdim
  rw [hp.zFK hdim]
  ext x
  constructor
  · intro hx hmem
    rcases hmem with xQ | hxB
    · exact Set.disjoint_left.mp hdis hx xQ
    · exact hx.1 hxB
  · intro hx
    have hxB : x ∉ p.boundary ℝ := fun hz => hx (Or.inr hz)
    have bci : x ∈ awZ p ∪ aHy p := hcover.symm ▸ hxB
    exact bci.resolve_right fun hz => hx (Or.inl hz)
theorem amq.qsQ
    (hp : amq p) (hq : amq q) (hdim : Module.finrank ℝ E = 2)
    (hB : q.boundary ℝ ⊆ closure (awZ p)) :
    aHy p ⊆ aHy q := by
  obtain ⟨_, _, _, hOp, _, _, _, hOb, _⟩ := hp.cK2 hdim
  obtain ⟨hIq, hOq, _, _, hdis, hcover, hIb, _⟩ := hq.cK2 hdim
  have kO : aHy p ⊆ awZ q ∪ aHy q := by
    rw [hcover]
    intro x hx hxB
    rw [hp.j6Z hdim] at hx
    exact hx (hB hxB)
  rcases hOp.isConnected.isPreconnected.subset_or_subset hIq hOq hdis kO with h | h
  · exact (hOb (hIb.subset h)).elim
  · exact h
theorem amq.msp
    (hp : amq p) (hq : amq q) (hdim : Module.finrank ℝ E = 2)
    (hB : q.boundary ℝ ⊆ closure (awZ p)) :
    awZ q ⊆ awZ p ∧
      closure (awZ q) ⊆ closure (awZ p) := by
  have hO := hp.qsQ hq hdim hB
  have hI : awZ q ⊆ awZ p := by
    rw [hq.qsP hdim,
      hp.qsP hdim]
    exact compl_subset_compl.mpr (closure_mono hO)
  exact ⟨hI, closure_mono hI⟩
end Poincare.Manifold.kG.Plane
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qb E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)]
theorem zuN
    (e : ℂ ≃ₗᵢ[ℝ] E) (o : Orientation ℝ E (Fin 2))
    (c : sphere (0 : E) 1 → E)
    (hc : _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ c) :
    ∃ n : ℕ, ∃ p : Polygon E (n + 3), amq p ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ ρ : ℝ → ℝ, Qp ℝ ∞ ρ →
        (∀ s, δ ≤ |s| → ρ s = |s|) →
        (∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ) →
        (∀ s, |deriv ρ s| ≤ 1) →
        ∃ F : E ≃ₘ[ℝ] E,
          (∃ K : Set E, Ql K ∧ ∀ x ∉ K, F x = x) ∧
          F '' range c = range (aL6 ρ p) := by
  let q0 := aSl e 0
  have acg : Qo (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × sphere (0 : E) 1 => c p.2) := hc.contMDiff.comp contMDiff_snd
  have hmi (q : sphere (0 : E) 1) : Injective (mfderiv (𝓡 1) 𝓘(ℝ, E) c q) :=
    (hc.isImmersion.isImmersionAt q).drR (by simp)
  obtain ⟨m, hm, w, hw, hw1, T, hs, he, hfwd, hInv⟩ :=
    qnM o q0 (fun _ => c) acg (a := 0) (b := 0) le_rfl
      (fun _ _ => hc.isEmbedding.injective) (fun _ _ q => hmi q)
  have hs' : T.source = Ioo (-m) m ×ˢ {x : E | |‖x‖ - 1| < w} := by simpa using hs
  have hx : ∀ y ∈ T.target, (T.symm y).2 ≠ 0 :=
    fun y hy => (mo2 o q0 (fun _ => c) T hw1 hs' he hy).1
  let γ : ℝ → E := fun s => c (aSl e s)
  have hγ : Qp ℝ ∞ (fun p : ℝ × ℝ => γ p.2) :=
    zu1 e (fun _ => c) acg
  have hper : Periodic γ (2 * Real.pi) := by
    intro s
    exact congrArg c (iGO e s)
  have jU (q : sphere (0 : E) 1) :
      (0, c q) ∈ T.target ∧ bUw q0 T (0, c q) = q ∧
        coa T (0, c q) = 0 := by
    simpa only [zero_smul, add_zero] using
      zu2 o q0 (fun _ => c) T hw1 hs' he 0
        ⟨neg_neg_of_pos hm, hm⟩ q (r := 0) (by simpa using hw)
  obtain ⟨N, hN, hstep, _, bFs, aeV⟩ :=
    zu3 e q0 T hInv hx (K := {0}) isCompact_singleton
      (fun _ => γ) hγ (fun _ => hper)
      (fun z hz s _ => by
        have hz0 : z = 0 := hz
        subst z
        exact (jU _).1)
      (fun z hz s => by
        have hz0 : z = 0 := hz
        subst z
        exact (jU _).2.1)
      (fun z hz s _ => by
        have hz0 : z = 0 := hz
        subst z
        exact (jU _).2.2)
      (A := w / 2) (ε := 1) (by positivity) zero_lt_one
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 3 := ⟨N - 3, by omega⟩
  let h : ℝ := 2 * Real.pi / (n + 3 : ℕ)
  let p := ezs γ (fun i : Fin (n + 3 + 1) => h * (i.val : ℝ))
  refine ⟨n, p, bFs 0 (by simp), ?_⟩
  intro δ hδ aqE ρ hρ htail hbound hder
  obtain ⟨hG, mo3, mo4⟩ := aeV δ hδ aqE ρ hρ htail hbound hder
  let G : ℝ → E := fun s => aFU ρ (fun j : ℤ => γ (h * (j : ℝ))) (s / h)
  have hG' : Qp ℝ ∞ G := hG.comp
    (f := fun s : ℝ => ((0 : ℝ), s)) (contDiff_const.prodMk contDiff_id)
  have zu4 : Periodic G (2 * Real.pi) := mo3 0
  obtain ⟨F, hK, hF⟩ := zu5
    e o q0 c T hw1 hs' he hfwd hInv (neg_neg_of_pos hm) hm
      (show w / 2 < w by linarith) G hG' zu4
      (fun s hs => (mo4 0 (by simp) s hs).1)
      (fun s hs => (mo4 0 (by simp) s hs).2.1)
      (fun s hs => (mo4 0 (by simp) s hs).2.2)
  refine ⟨F, hK, hF.trans ?_⟩
  have p8 : h * ((n + 3 : ℕ) : ℝ) = 2 * Real.pi :=
    div_mul_cancel₀ _ (by positivity)
  have u7 := qnL ρ γ h (p8.symm ▸ hper)
  change range G = range (aL6 ρ p)
  rw [show aL6 ρ p =
    aFU ρ (fun j : ℤ => γ (h * (j : ℝ))) from u7]
  apply Subset.antisymm
  · rintro y ⟨s, rfl⟩
    exact ⟨s / h, rfl⟩
  · rintro y ⟨s, rfl⟩
    refine ⟨s * h, ?_⟩
    change aFU ρ (fun j : ℤ => γ (h * (j : ℝ))) (s * h / h) = _
    rw [mul_div_cancel_right₀ s hstep.ne']
end Poincare.Manifold.kG.Plane
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold
namespace Poincare.Manifold.kG.Plane
theorem zvl {E F : Type*} [Qb E] [Qe ℝ E]
    [Qb F] [Qe ℝ F] (L : E →L[ℝ] F) (b : F)
    (ρ : ℝ → ℝ) (P : ℤ → E) (t : ℝ) :
    aFU ρ (fun j => L (P j) + b) t = L (aFU ρ P t) + b := by
  simp only [aFU, aIp, map_add, map_smul, map_sub]
  module
private theorem zvm {a b : Qa ℝ (Fin 2)}
    (h : dGI a b ≠ 0) :
    Injective (fun z : ℂ => z.re • a + z.im • b) := by
  suffices hz : ∀ z : ℂ, z.re • a + z.im • b = 0 → z = 0 by
    intro z w hzw
    change z.re • a + z.im • b = w.re • a + w.im • b at hzw
    apply sub_eq_zero.mp
    apply hz
    simp only [Complex.sub_re, Complex.sub_im, sub_smul]
    rw [show z.re • a - w.re • a + (z.im • b - w.im • b) =
      (z.re • a + z.im • b) - (w.re • a + w.im • b) by module, hzw, sub_self]
  intro z hz
  have h0 := congrArg (fun v : Qa ℝ (Fin 2) => v 0) hz
  have h1 := congrArg (fun v : Qa ℝ (Fin 2) => v 1) hz
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at h0 h1
  have hre : z.re * dGI a b = 0 := by
    dsimp [dGI]
    linear_combination b 1 * h0 - b 0 * h1
  have him : z.im * dGI a b = 0 := by
    dsimp [dGI]
    linear_combination a 0 * h1 - a 1 * h0
  apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im]
  · exact (mul_eq_zero.mp hre).resolve_right h
  · exact (mul_eq_zero.mp him).resolve_right h
theorem zvn
    (e : ℂ ≃ₗᵢ[ℝ] Qa ℝ (Fin 2))
    (p : Polygon (Qa ℝ (Fin 2)) 3)
    (hp : dGI (p 1 - p 0) (p 2 - p 1) ≠ 0) :
    ∃ F : ℂ ≃ₘ[ℝ] Qa ℝ (Fin 2),
      ∀ ρ : ℝ → ℝ, ∀ t : ℝ,
        F (aFU ρ aP2 t) = aL6 ρ p t := by
  let g := j5h p
  let a := p 0 - g
  let b := (Real.sqrt 3)⁻¹ • (p 1 - p 2)
  have yT : Real.sqrt (3 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hdet : dGI a b = (2 / (3 * Real.sqrt 3)) *
      dGI (p 1 - p 0) (p 2 - p 1) := by
    dsimp [a, b, g, j5h, dGI]
    field_simp
    ring
  have zvo : dGI a b ≠ 0 := by rw [hdet]; exact mul_ne_zero (by positivity) hp
  let L : ℂ →L[ℝ] Qa ℝ (Fin 2) :=
    Complex.reCLM.smulRight a + Complex.imCLM.smulRight b
  have hL (z : ℂ) : L z = z.re • a + z.im • b := rfl
  have hinj : Injective L := zvm zvo
  have hsurj : Surjective L := by
    have h := LinearMap.surjective_of_injective
      (f := L.toLinearMap.comp e.symm.toLinearEquiv.toLinearMap) (hinj.comp e.symm.injective)
    intro x
    obtain ⟨y, hy⟩ := h x
    exact ⟨e.symm y, hy⟩
  let C : ℂ ≃L[ℝ] Qa ℝ (Fin 2) :=
    (LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  let F : ℂ ≃ₘ[ℝ] Qa ℝ (Fin 2) :=
    { toEquiv :=
        { toFun := fun z => C z + g
          invFun := fun x => C.symm (x - g)
          left_inv := by intro z; simp
          right_inv := by intro x; simp }
      contMDiff_toFun := (C.contDiff.add contDiff_const).contMDiff
      contMDiff_invFun := (C.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff }
  have hF (z : ℂ) : F z = L z + g := rfl
  have hcoeff : (Real.sqrt 3 / 2) * (Real.sqrt 3)⁻¹ = (1 / 2 : ℝ) := by field_simp
  have agu (k : Fin 3) : F (aP2 (k.val : ℤ)) = p k := by
    fin_cases k
    · simp [hF, hL, aP2, a]
    · change F (aP2 1) = p 1
      rw [qn3, hF, hL]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im,
        mul_zero, mul_one, add_zero, zero_add, sub_zero]
      dsimp only [b]
      rw [smul_smul, hcoeff]
      dsimp [a, g, j5h]
      module
    · change F (aP2 2) = p 2
      have h2 : aP2 (2 : ℤ) = aP2 (-1) := by
        simpa using qn4 (-1)
      rw [h2, qn5, hF, hL]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.sub_im, Complex.mul_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_sub]
      dsimp only [b]
      rw [neg_smul, smul_smul, hcoeff]
      dsimp [a, g, j5h]
      module
  have hall (j : ℤ) : F (aP2 j) = p (aFV 3 j) := by
    have hmod : j - (j / 3) * 3 = j % 3 := by omega
    have hper := qn4.sub_int_mul_eq (j / 3) (x := j)
    simp only [Int.cast_id, hmod] at hper
    have hidx : ((aFV 3 j).val : ℤ) = j % 3 := by
      change ((j % 3).toNat : ℤ) = j % 3
      exact Int.toNat_of_nonneg (Int.emod_nonneg j (by norm_num : (3 : ℤ) ≠ 0))
    rw [← hper, ← hidx]
    exact agu _
  refine ⟨F, fun ρ t => ?_⟩
  rw [hF, ← zvl L g ρ aP2 t]
  change aFU ρ (fun j => F (aP2 j)) t = _
  simp only [hall, aL6]
end Poincare.Manifold.kG.Plane
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff
namespace Poincare.Manifold.kG.Plane
theorem zvu {γ : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hγ : HasDerivAt γ v t) (a : ℝ)
    (hdom : γ t * (Circle.exp (-(a * t)) : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (fun s => a * s + Complex.arg (γ s * (Circle.exp (-(a * s)) : ℂ)))
      (v / γ t).im t := by
  let e : ℂ := Circle.exp (-(a * t))
  have he : e ≠ 0 := Circle.coe_ne_zero _
  have hγ0 : γ t ≠ 0 := (mul_ne_zero_iff.mp (Complex.slitPlane_ne_zero hdom)).1
  have zW : HasDerivAt (fun s => (Circle.exp (-(a * s)) : ℂ))
      (e * (-(a : ℂ) * Complex.I)) t := by
    simpa only [Circle.coe_exp, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_one, mul_one, e, Pi.neg_apply, id_eq] using
      ((((hasDerivAt_id t).const_mul a).neg.ofReal_comp).mul_const Complex.I).cexp
  have hprod := hγ.mul zW
  have hlog := hprod.clog_real hdom
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog
  have hsum := ((hasDerivAt_id t).const_mul a).add him
  have hquot : (v * e + γ t * (e * (-(a : ℂ) * Complex.I))) / (γ t * e) =
      v / γ t - (a : ℂ) * Complex.I := by
    field_simp
    ring
  have hd : a + ((v * e + γ t * (e * (-(a : ℂ) * Complex.I))) / (γ t * e)).im =
      (v / γ t).im := by
    rw [hquot]
    simp
  convert! hsum using 1
  · funext s
    simp [Complex.log_im]
  · simpa only [Complex.imCLM_apply, Pi.mul_apply, mul_one] using hd.symm
theorem qn9 {ρ : ℝ → ℝ} {s : ℝ}
    (hρ : DifferentiableAt ℝ ρ s) :
    HasDerivAt (bYf ρ)
      (((-3 * deriv ρ s / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) s := by
  have hre := (((hρ.hasDerivAt.const_mul 3).div_const 2).const_sub 1).ofReal_comp
  have him := (((hasDerivAt_id s).const_mul (Real.sqrt 3)).div_const 2).ofReal_comp
  convert! hre.add (him.mul_const Complex.I) using 1
  push_cast
  ring
theorem zvv {ρ : ℝ → ℝ} {δ s : ℝ}
    (hδ : 0 < δ) (aqC : δ < 2 / 9)
    (htail : ∀ t, δ ≤ |t| → ρ t = |t|)
    (hbound : ∀ t, |t| ≤ ρ t ∧ ρ t ≤ |t| + δ)
    (hρ : DifferentiableAt ℝ ρ s) (hder : ∀ t, |deriv ρ t| ≤ 1)
    (hs : |s| ≤ 1 / 2) :
    0 < (deriv (bYf ρ) s / bYf ρ s).im := by
  have hreal := qoa (by linarith) htail hbound hs
  have hz : bYf ρ s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hreal
    exact (lt_irrefl 0) hreal
  have hn : 0 < Complex.normSq (bYf ρ s) := Complex.normSq_pos.mpr hz
  have xg := zu9 hδ aqC htail hbound hder s
  have yT : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  rw [(qn9 hρ).deriv, Complex.div_im, ← sub_div]
  apply div_pos _ hn
  simp only [bYf, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, Complex.I_re, Complex.add_re, Complex.mul_re,
    mul_zero, mul_one, add_zero, zero_add, sub_zero]
  nlinarith [mul_pos yT xg]
theorem zvw {ρ : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (aqC : δ < 2 / 9)
    (htail : ∀ t, δ ≤ |t| → ρ t = |t|)
    (hbound : ∀ t, |t| ≤ ρ t ∧ ρ t ≤ |t| + δ)
    (hρ : Differentiable ℝ ρ) (hder : ∀ t, |deriv ρ t| ≤ 1) (t : ℝ) :
    0 < deriv (deV ρ) t := by
  let j : ℤ := ⌊t + 1 / 2⌋
  have cku : (j : ℝ) ≤ t + 1 / 2 := Int.floor_le _
  have cGq : t + 1 / 2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have hs : |t - (j : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have adD := zva aP2 hδ (by linarith)
    htail hbound hρ t
  have hdom : aFU ρ aP2 t *
      (Circle.exp (-(2 * Real.pi / 3 * t)) : ℂ) ∈ Complex.slitPlane :=
    Or.inl (qob (by linarith) htail hbound t)
  have hangle := zvu adD.differentiableAt.hasDerivAt
    (2 * Real.pi / 3) hdom
  change HasDerivAt (deV ρ) _ t at hangle
  rw [hangle.deriv]
  have aij : aIp ρ (aP2 j)
      (aP2 j - aP2 (j - 1))
      (aP2 (j + 1) - aP2 j) =
      fun s => aP2 j * bYf ρ s :=
    funext (qoc ρ j)
  have agO := qn9 (hρ (t - j))
  have mpa := agO.congr_deriv agO.deriv.symm
  have aev : deriv (aFU ρ aP2) t =
      aP2 j * deriv (bYf ρ) (t - j) := by
    rw [adD.deriv]
    change deriv (aIp ρ (aP2 j)
      (aP2 j - aP2 (j - 1))
      (aP2 (j + 1) - aP2 j)) (t - j) = _
    rw [aij]
    exact (mpa.const_mul (aP2 j)).deriv
  rw [aev, mpb]
  change 0 < ((aP2 j * deriv (bYf ρ) (t - j)) /
    (aP2 j * bYf ρ (t - j))).im
  rw [mul_div_mul_left _ _ (show aP2 j ≠ 0 from Circle.coe_ne_zero _)]
  exact zvv hδ aqC htail hbound (hρ _) hder hs
theorem zvq {ρ : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (aqC : δ < 2 / 9)
    (htail : ∀ t, δ ≤ |t| → ρ t = |t|)
    (hbound : ∀ t, |t| ≤ ρ t ∧ ρ t ≤ |t| + δ)
    (hρ : Qp ℝ ∞ ρ) (hder : ∀ t, |deriv ρ t| ≤ 1) :
    ∃ β : ℝ → ℝ, Qp ℝ ∞ β ∧
      (∀ s, deV ρ (β s) = s) ∧
      (∀ t, β (deV ρ t) = t) ∧
      ∀ s, β (s + 2 * Real.pi) = β s + 3 := by
  let c : ℝ := 3 / (2 * Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  have hα := zvx hδ (by linarith) htail hbound hρ
  let F : ℝ × ℝ → ℝ := fun p => c * deV ρ p.2
  have hF : Qp ℝ ∞ F := contDiff_const.mul (hα.comp contDiff_snd)
  have hper (z t : ℝ) : F (z, t + 3) = F (z, t) + 3 := by
    dsimp only [F]
    rw [zvy]
    dsimp [c]
    field_simp
  have hpos (z t : ℝ) : 0 < deriv (fun s => F (z, s)) t := by
    have hd := ((hα.differentiable (by simp) t).hasDerivAt.const_mul c).deriv
    change deriv (fun s => c * deV ρ s) t = _ at hd
    change 0 < deriv (fun s => c * deV ρ s) t
    rw [hd]
    exact mul_pos hc (zvw hδ aqC htail hbound
      (hρ.differentiable (by simp)) hder t)
  obtain ⟨G, hG, hi⟩ := qod (by norm_num : (0 : ℝ) < 3)
    hF hper hpos
  let β : ℝ → ℝ := fun s => G (0, c * s)
  have hβ : Qp ℝ ∞ β := hG.comp (contDiff_const.prodMk (contDiff_const.mul contDiff_id))
  refine ⟨β, hβ, ?_, ?_, ?_⟩
  · intro s
    have h := (hi 0 (c * s)).1
    change c * deV ρ (β s) = c * s at h
    exact mul_left_cancel₀ hc.ne' h
  · intro t
    exact (hi 0 t).2.1
  · intro s
    have jg : c * (s + 2 * Real.pi) = c * s + 3 := by
      dsimp [c]
      field_simp
    change G (0, c * (s + 2 * Real.pi)) = G (0, c * s) + 3
    rw [jg]
    exact (hi 0 (c * s)).2.2
theorem zvs (z : ℂ) (a : ℝ) :
    (‖z‖ : ℂ) * (Circle.exp (a + Complex.arg (z * (Circle.exp (-a) : ℂ))) : ℂ) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I (z * (Circle.exp (-a) : ℂ))
  have hn : ‖z * (Circle.exp (-a) : ℂ)‖ = ‖z‖ := by rw [norm_mul, Circle.norm_coe, mul_one]
  rw [hn] at h
  change (‖z‖ : ℂ) * (Circle.exp (Complex.arg (z * (Circle.exp (-a) : ℂ))) : ℂ) =
    z * (Circle.exp (-a) : ℂ) at h
  rw [Circle.exp_add, Circle.coe_mul, mul_left_comm, h, mul_left_comm,
    ← Circle.coe_mul, ← Circle.exp_add]
  simp
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Geometry
variable {E F : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qb F] [Qe ℝ F]
  [FiniteDimensional ℝ F]
theorem abB0 {ι : Type*}
    (p : ι → E) (hp : Qk ℝ p)
    (A D : E →ᴬ[ℝ] F) (hi : InjOn A (convexHull ℝ (range p)))
    (f : F → F) (hf : ∀ z ∈ convexHull ℝ (range p), f (A z) = D z) :
    Qk ℝ (A ∘ p) ∧
      ∃ B : F →ᴬ[ℝ] F, EqOn f B (convexHull ℝ (range (A ∘ p))) := by
  have hpA := A.toAffineMap.c4o hp hi
  obtain ⟨B, hB⟩ := hpA.range.eBT f
  have aeu : EqOn (B.toAffineMap.comp A.toAffineMap) D.toAffineMap (range p) := by
    rintro _ ⟨i, rfl⟩
    exact (hB (mem_range_self i)).trans
      (hf (p i) (subset_convexHull ℝ _ (mem_range_self i)))
  refine ⟨hpA, B, ?_⟩
  intro y hy
  have himage : convexHull ℝ (range (A ∘ p)) = A '' convexHull ℝ (range p) := by
    simpa only [range_comp, ContinuousAffineMap.coe_toAffineMap] using
      (A.toAffineMap.image_convexHull (range p)).symm
  obtain ⟨z, hz, rfl⟩ := himage ▸ hy
  exact (hf z hz).trans
    (AffineMap.eqOn_affineSpan aeu (convexHull_subset_affineSpan _ hz)).symm
end Geometry
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E] [Qh E]
  (K : SimplicialComplex ℝ E)
theorem kfv {v : K.vertices}
    (w : K.lJ.pZ.Walk v v) (hw : w.IsCycle) :
    ∃ (n : ℕ) (P : Polygon E (n + 3)), n + 3 = w.length ∧
      (∀ i : Fin (n + 3), P i = (w.getVert i.val : E)) ∧
      P 0 = (v : E) ∧ Function.Injective P ∧ P.vH ∧
      (∀ i, P.aq4 i ∈ K.faces) ∧ P.boundary ℝ ⊆ K.space := by
  let n := w.length - 3
  have uj : n + 3 = w.length := Nat.sub_add_cancel hw.three_le_length
  let P : Polygon E (n + 3) := ⟨fun i => (w.getVert i.val : E)⟩
  have hnext (i : Fin (n + 3)) : w.getVert (i + 1).val = w.getVert (i.val + 1) := by
    by_cases hi : i.val + 1 < n + 3
    · rw [Fin.val_add_one_of_lt' hi]
    · have he : i.val + 1 = w.length := by omega
      have hzero : i + 1 = 0 := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_one, Fin.val_zero]
        rw [he, ← uj, Nat.mod_self]
      rw [hzero, he, SimpleGraph.Walk.getVert_length]
      exact w.getVert_zero
  have hinj : Function.Injective P := by
    intro i j hij
    apply Fin.ext
    apply hw.getVert_injOn' (by change i.val ≤ w.length - 1; omega)
      (by change j.val ≤ w.length - 1; omega)
    exact Subtype.ext hij
  have n8 (i : Fin (n + 3)) : P.aq4 i ∈ K.faces := by
    have hadj := w.adj_getVert_succ (show i.val < w.length by omega)
    have h := hadj.2
    change ({w.getVert i.val, w.getVert (i.val + 1)} : Finset K.vertices).map
      (Function.Embedding.subtype _) ∈ K.faces at h
    have heq : P.aq4 i =
        ({(w.getVert i.val : E), (w.getVert (i.val + 1) : E)} : Finset E) := by
      ext x
      simp only [Polygon.aq4, P, finRotate_apply, hnext,
        Finset.mem_insert, Finset.mem_singleton]
    rw [heq]
    simpa only [Finset.map_insert, Finset.map_singleton,
      Function.Embedding.coe_subtype] using h
  have hP : P.vH := by
    intro i j
    rw [P.brM, P.brM]
    exact K.inter_subset_convexHull (n8 i) (n8 j)
  refine ⟨n, P, uj, fun _ => rfl, ?_, hinj, hP, n8, ?_⟩
  · exact congrArg Subtype.val w.getVert_zero
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [P.brM] at hi
    exact K.convexHull_subset_space (n8 i) hi
end Geometry.SimplicialComplex
end
section
open Set
namespace Path
private theorem abk4 {X Y : Type*} [Qd X]
    [Qd Y] {n : ℕ} (f : C(X, Y)) (a : Fin (n + 1) → X)
    (p : (i : Fin n) → Path (a i.castSucc) (a i.succ)) :
    (concat a p).map f.continuous =
      concat (f ∘ a) (fun i => (p i).map f.continuous) := by
  induction n with
  | zero => rw [concat_zero, concat_zero]; rfl
  | succ n ih =>
    erw [concat_succ, concat_succ, map_trans, ih]
    rfl
private theorem abk5 {X Y : Type*} [Qd X]
    [Qd Y] {n : ℕ} (f : C(X, Y))
    (a : Fin (n + 1) → X) (b : Fin (n + 1) → Y) (h : ∀ i, f (a i) = b i)
    (p : (i : Fin n) → Path (a i.castSucc) (a i.succ))
    (q : (i : Fin n) → Path (b i.castSucc) (b i.succ))
    (hp : ∀ i, (p i).map f.continuous = (q i).cast (h i.castSucc) (h i.succ)) :
    (concat a p).map f.continuous = (concat b q).cast (h 0) (h (Fin.last n)) := by
  have hb : f ∘ a = b := funext h
  subst b
  have hp' : (fun i => (p i).map f.continuous) = q := funext hp
  rw [abk4, hp']
  rfl
end Path
namespace SimpleGraph.Walk
private theorem abk6
    {V X : Type*} [Qd X] {G : SimpleGraph V}
    (a : V → X) (edge : ∀ {u v : V}, G.Adj u v → _root_.Path (a u) (a v))
    {u v : V} (w : G.Walk u v) {n : ℕ} (hn : n = w.length) :
    ((bpC a edge w).cast (congrArg a w.getVert_zero)
      (congrArg a (show w.getVert n = v by rw [hn, w.getVert_length]))).Homotopic
        (_root_.Path.concat (fun i : Fin (n + 1) => a (w.getVert i.val))
          (fun i : Fin n => edge (w.adj_getVert_succ (by
            change i.val < w.length
            exact i.isLt.trans_eq hn)))) := by
  subst n
  exact abk7 a edge w
end SimpleGraph.Walk
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E] [Qh E]
  (K : SimplicialComplex ℝ E)
theorem iPq {v : K.vertices}
    (w : K.lJ.pZ.Walk v v) {n : ℕ}
    (P : Polygon E (n + 3)) (hlen : n + 3 = w.length)
    (aeu : ∀ i : Fin (n + 3), P i = (w.getVert i.val : E))
    (hbase : P 0 = (v : E)) (hsub : P.boundary ℝ ⊆ K.space) :
    ((P.e1F.map (continuous_inclusion hsub)).cast
      (Subtype.ext hbase.symm) (Subtype.ext hbase.symm)).Homotopic
        (K.bBq w) := by
  let incl : C(P.boundary ℝ, K.space) := ⟨Set.inclusion hsub, continuous_inclusion hsub⟩
  let a : K.vertices → K.space := fun x => ⟨x, K.vertices_subset_space x.property⟩
  let b : Fin (n + 4) → K.space := fun i => a (w.getVert i.val)
  let q (i : Fin (n + 3)) :=
    K.cVS (w.adj_getVert_succ (show i.val < w.length by omega))
  have hpoint (i : Fin (n + 4)) :
      (P.cpL i : E) = (w.getVert i.val : E) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [P.kkk]
      change P 0 = (w.getVert (n + 3) : E)
      have hlast : w.getVert (n + 3) = v := by rw [hlen, w.getVert_length]
      exact hbase.trans (congrArg Subtype.val hlast).symm
    · rw [P.iUr]
      exact aeu j
  have hb (i : Fin (n + 4)) : incl (P.cpL i) = b i :=
    Subtype.ext (hpoint i)
  have hq (i : Fin (n + 3)) :
      (P.gVg i).map incl.continuous =
        (q i).cast (hb i.castSucc) (hb i.succ) := by
    apply Path.ext
    funext t
    apply Subtype.ext
    change AffineMap.lineMap (P.cpL i.castSucc : E)
        (P.cpL i.succ : E) (t : ℝ) =
      AffineMap.lineMap (w.getVert i.val : E) (w.getVert (i.val + 1) : E) (t : ℝ)
    rw [hpoint, hpoint]
    rfl
  have e3p := Path.abk5 incl P.cpL b hb
    P.gVg q hq
  have coW := SimpleGraph.Walk.abk6 a
    (fun h => K.cVS h) w hlen
  have h := coW.symm.pathCast (hb 0) (hb (Fin.last (n + 3)))
  erw [← e3p] at h
  have hstart : a v = incl (P.cpL 0) := by
    rw [P.q7V]
    exact Subtype.ext hbase.symm
  have j6 : a v = incl (P.cpL (Fin.last (n + 3))) := by
    rw [P.kkk]
    exact Subtype.ext hbase.symm
  exact h.pathCast hstart j6
end Geometry.SimplicialComplex
end
section
open Set
namespace Finset
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem rJM
    (s : Finset E) (A : E →ᵃ[ℝ] ℝ) (hA : InjOn A (s : Set E))
    {p x : E} (hp : p ∈ s) (hmin : ∀ v ∈ s, A p ≤ A v)
    (hx : x ∈ convexHull ℝ (s : Set E)) (hxA : A x = A p) : x = p := by
  let B := A - AffineMap.const ℝ E (A p)
  have hB : ∀ v ∈ s, 0 ≤ B v := by
    intro v hv
    change 0 ≤ A v - A p
    exact sub_nonneg.mpr (hmin v hv)
  have hxB : B x = 0 := by
    change A x - A p = 0
    exact sub_eq_zero.mpr hxA
  have hz := s.ciY B hB hx hxB
  have hsub : (s : Set E) ∩ {v | B v = 0} ⊆ {p} := by
    intro v hv
    exact hA hv.1 hp (sub_eq_zero.mp hv.2)
  simpa only [convexHull_singleton, mem_singleton_iff] using convexHull_mono hsub hz
end Finset
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem rML
    (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ) (hA : InjOn A K.vertices)
    {p : E} (hp : p ∈ K.vertices) (hmin : ∀ v ∈ K.vertices, A p ≤ A v) :
    (∀ x ∈ K.space, A p ≤ A x) ∧ K.space ∩ {x | A x = A p} = {p} := by
  have hbound : ∀ x ∈ K.space, A p ≤ A x := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    apply convexHull_min (s := (s : Set E)) _ ((convex_Ici (A p)).affine_preimage A) hxs
    exact fun v hv => hmin v (K.down_closed hs (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v))
  refine ⟨hbound, Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨K.vertices_subset_space hp, rfl⟩)⟩
  rintro x ⟨hx, hxA⟩
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  have am4 : (s : Set E) ⊆ K.vertices := fun v hv =>
    K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  let B := A - AffineMap.const ℝ E (A p)
  have hz := s.ciY B
    (fun v hv => sub_nonneg.mpr (hmin v (am4 hv))) hxs (sub_eq_zero.mpr hxA)
  have hsub : (s : Set E) ∩ {v | B v = 0} ⊆ {p} := by
    intro v hv
    exact hA (am4 hv.1) hp (sub_eq_zero.mp hv.2)
  simpa only [convexHull_singleton] using convexHull_mono hsub hz
theorem ac0K
    (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ) (hA : InjOn A K.vertices)
    {p : E} (hp : p ∈ K.vertices) (hmax : ∀ v ∈ K.vertices, A v ≤ A p) :
    (∀ x ∈ K.space, A x ≤ A p) ∧ K.space ∩ {x | A x = A p} = {p} := by
  have bW3 : InjOn (-A) K.vertices := fun _ hx _ hy h => hA hx hy (neg_injective h)
  simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_le_neg_iff, neg_inj] using
    K.rML (-A) bW3 hp
      (fun v hv => neg_le_neg (hmax v hv))
theorem abOX
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hne : K.space.Nontrivial)
    (A : E →ᵃ[ℝ] ℝ) (hA : InjOn A K.vertices) :
    ∃ p q : E, p ∈ K.vertices ∧ q ∈ K.vertices ∧ A p < A q ∧
      (∀ x ∈ K.space, A p ≤ A x ∧ A x ≤ A q) ∧
      K.space ∩ {x | A x = A p} = {p} ∧
      K.space ∩ {x | A x = A q} = {q} := by
  have am4 : K.vertices.Nonempty := by
    obtain ⟨x, hx⟩ := hne.nonempty
    obtain ⟨s, hs, _⟩ := mem_space_iff.mp hx
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    exact ⟨v, K.down_closed hs (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v)⟩
  have hfinite : K.vertices.Finite := hK.preimage Finset.singleton_injective.injOn
  obtain ⟨p, hp, hmin⟩ := Set.exists_min_image K.vertices A hfinite am4
  obtain ⟨q, hq, hmax⟩ := Set.exists_max_image K.vertices A hfinite am4
  obtain ⟨hlo, nl5⟩ := K.rML A hA hp hmin
  obtain ⟨hhi, ac0L⟩ := K.ac0K A hA hq hmax
  have hpq : A p < A q := by
    apply lt_of_le_of_ne (hmin q hq)
    intro heq
    apply hne.not_subsingleton
    intro x hx y hy
    have ac0M : x = p := nl5.subset
      ⟨hx, le_antisymm ((hhi x hx).trans_eq heq.symm) (hlo x hx)⟩
    have ac0N : y = p := nl5.subset
      ⟨hy, le_antisymm ((hhi y hy).trans_eq heq.symm) (hlo y hy)⟩
    exact ac0M.trans ac0N.symm
  exact ⟨p, q, hp, hq, hpq, fun x hx => ⟨hlo x hx, hhi x hx⟩, nl5, ac0L⟩
end Geometry.SimplicialComplex
end
section
open Set
open scoped BigOperators
namespace bnj
variable {ι : Type*} [Fintype ι] [Qh ι]
omit [Qh ι] in
theorem e1c (s : Finset ι) : Convex ℝ (aSo s) := by
  intro u hu v hv a b ha hb hab
  refine ⟨convex_stdSimplex ℝ ι hu.1 hv.1 ha hb hab, ?_⟩
  intro i hi
  simp only [Pi.add_apply, Pi.smul_apply, hu.2 i hi, hv.2 i hi, smul_zero, add_zero]
end bnj
end
section
open Set
open scoped BigOperators
namespace Geometry.SimplicialComplex
open PoincareMT.Proofs.M02.Topology
variable {E : Type*} [Qb E] [Qe ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
  (c : K.faces → E)
  (hc : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
    (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s)
include hc in
private theorem ac3y :
    InjOn (Fintype.linearCombination ℝ c).toContinuousLinearMap
      (aJm K.faces).space := by
  let e := f4k K Subtype.val (fun s => s.property)
    (fun _ _ => Iff.rfl) c hc
  intro x hx y hy hxy
  have he : e ⟨x, hx⟩ = e ⟨y, hy⟩ := Subtype.ext hxy
  exact congrArg Subtype.val (e.injective he)
noncomputable def aK3 : SimplicialComplex ℝ E :=
  (aJm K.faces).i4V
    (Fintype.linearCombination ℝ c).toContinuousLinearMap (K.ac3y c hc)
theorem bwX [Qh E] (t : Finset E) :
    t ∈ (K.aK3 c hc).faces ↔
      ∃ s : Finset K.faces, s.Nonempty ∧
        (∀ i ∈ s, ∀ j ∈ s, i ≤ j ∨ j ≤ i) ∧ t = s.image c := by
  classical
  rw [aK3, g0y]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨s, hs, hchain, rfl⟩ := (c33 K.faces u).mp hu
    refine ⟨s, hs, hchain, ?_⟩
    simp only [Finset.image_image]
    apply Finset.image_congr
    intro i _
    simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Fintype.linearCombination_apply_single, one_smul]
  · rintro ⟨s, hs, hchain, rfl⟩
    refine ⟨s.image (fun i => Pi.single i (1 : ℝ)),
      (c33 K.faces _).mpr ⟨s, hs, hchain, ?_⟩, ?_⟩
    · apply Finset.image_congr
      intro i _
      funext j
      by_cases h : j = i <;> simp [h]
    · simp only [Finset.image_image]
      apply Finset.image_congr
      intro i _
      simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
        Fintype.linearCombination_apply_single, one_smul]
theorem fxf : (K.aK3 c hc).faces.Finite := by
  classical
  rw [aK3, g0y]
  exact (eZj K.faces).image _
theorem e4e : (K.aK3 c hc).space = K.space := by
  classical
  rw [aK3, rMe]
  have hclosed (s : Finset E) (hs : s ∈ K.faces) (t : Finset E) (hts : t ⊆ s)
      (ht : ∃ x ∈ convexHull ℝ (t : Set E), (0 : E →ᵃ[ℝ] ℝ) x = 0) :
      t ∈ K.faces := by
    obtain ⟨x, hx, _⟩ := ht
    exact K.down_closed hs hts
      (Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hx⟩))
  have hcov := mxG (0 : E →ᵃ[ℝ] ℝ) K.faces
    hclosed c (fun s => ⟨rfl, hc s⟩)
  have himage : (Fintype.linearCombination ℝ c).toContinuousLinearMap ''
      (aJm K.faces).space = range (a3o K.faces c) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.property, rfl⟩
  rw [himage, hcov]
  ext x
  constructor
  · rintro ⟨s, hs, _⟩
    exact K.convexHull_subset_space s.property hs
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact ⟨⟨s, hs⟩, hxs, rfl⟩
theorem kmQ : (K.aK3 c hc).aqi K := by
  classical
  refine ⟨K.e4e c hc, ?_⟩
  intro t ht
  obtain ⟨s, hs, hchain, rfl⟩ := (K.bwX c hc t).mp ht
  obtain ⟨m, hm, hmax⟩ := Finset.exists_maximal hs
  refine ⟨m.val, m.property, convexHull_min ?_ (convex_convexHull ℝ _)⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have his : i.val ⊆ m.val := by
    rcases hchain i hi m hm with h | h
    · exact h
    · exact hmax hi h
  obtain ⟨w, hw, hsum, hval⟩ := hc i
  exact convexHull_mono his
    (Finset.mem_convexHull'.mpr ⟨w, fun v hv => (hw v hv).le, hsum, hval⟩)
theorem rNB {N : ℕ}
    (hN : ∀ s ∈ K.faces, s.card ≤ N + 1) :
    ∀ s ∈ (K.aK3 c hc).faces, s.card ≤ N + 1 := by
  classical
  intro t ht
  rw [aK3, g0y] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  have hr : StrictMono (fun i : K.faces => i.val.card) := by
    intro i j hij
    exact Finset.card_lt_card hij
  have hbound := f4o K.faces (fun i => i.val.card) hr
    1 (N + 1) (fun i => ⟨K.nonempty_of_mem_faces i.property |>.card_pos,
      hN i.val i.property⟩) s hs
  exact (Finset.card_image_le).trans (by omega)
end Geometry.SimplicialComplex
end
section
open Set Geometry
open scoped BigOperators
namespace bnj
variable {ι E F : Type*} [Fintype ι]
  [Qb E] [Qe ℝ E]
  [Qb F] [Qe ℝ F]
theorem ac3K (A : E →ᵃ[ℝ] F) (v : ι → E)
    {q : ι → ℝ} (hq : ∑ i, q i = 1) :
    A (bQ8 v q) = ∑ i, q i • A (v i) := by
  classical
  have h := Finset.univ.map_affineCombination v q hq A
  simpa only [Finset.affineCombination_eq_linear_combination _ _ _ hq,
    Function.comp_apply, nlY] using h
end bnj
namespace Geometry.SimplicialComplex
open bnj
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem rIq (K : SimplicialComplex ℝ E)
    [Fintype K.vertices] :
    ∃ f : E → (K.vertices → ℝ), K.n9 f ∧
      LeftInvOn f (bQ8 ((↑) : K.vertices → E))
        K.lJ.toPreAbstractSimplicialComplex.asf := by
  classical
  let v : E → (K.vertices → ℝ) := Function.extend ((↑) : K.vertices → E)
    (fun i => Pi.single i 1) (fun _ => 0)
  obtain ⟨f, hf, hfv⟩ := K.cMj v
  have hv (i : K.vertices) : f i = Pi.single i 1 := by
    rw [hfv i.property]
    exact Subtype.val_injective.extend_apply _ _ i
  refine ⟨f, hf, ?_⟩
  intro q hq
  obtain ⟨s, hs, hqs⟩ := mem_iUnion₂.mp hq
  obtain ⟨a, ha⟩ := hf (s.map (Function.Embedding.subtype _)) hs
  have hx : bQ8 ((↑) : K.vertices → E) q ∈
      convexHull ℝ ((s.map (Function.Embedding.subtype _)) : Set E) := by
    rw [Finset.coe_map, Function.Embedding.coe_subtype, ← dY3]
    exact mem_image_of_mem _ hqs
  rw [ha hx]
  change a.toAffineMap (bQ8 ((↑) : K.vertices → E) q) = q
  rw [ac3K a.toAffineMap _ hqs.1.2]
  change (∑ i : K.vertices, q i • a (i : E)) = q
  have hsum : (∑ i : K.vertices, q i • a (i : E)) = ∑ i, q i • Pi.single i 1 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ s
    · have his : (i : E) ∈ s.map (Function.Embedding.subtype _) :=
        Finset.mem_map.mpr ⟨i, hi, rfl⟩
      rw [← ha (subset_convexHull ℝ _ his), hv]
    · rw [hqs.2 i hi, zero_smul, zero_smul]
  rw [hsum]
  ext i
  simp [Pi.single_apply, Pi.smul_apply, Finset.sum_apply]
theorem q4U (K : SimplicialComplex ℝ E)
    [Fintype K.vertices] :
    InjOn (bQ8 ((↑) : K.vertices → E))
      K.lJ.toPreAbstractSimplicialComplex.asf := by
  obtain ⟨_, _, hleft⟩ := K.rIq
  exact hleft.injOn
noncomputable def buq (K : SimplicialComplex ℝ E)
    [Fintype K.vertices] :
    K.lJ.toPreAbstractSimplicialComplex.asf ≃ₜ K.space := by
  let A := K.lJ.toPreAbstractSimplicialComplex
  let v := ((↑) : K.vertices → E)
  let : CompactSpace A.asf :=
    isCompact_iff_compactSpace.mp A.rNJ
  let e : A.asf ≃ₜ bQ8 v '' A.asf :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.imageOfInjOn (bQ8 v) A.asf
        K.q4U)
      (((bQ8 v).continuous.comp continuous_subtype_val).subtype_mk _)
  exact e.trans (Homeomorph.setCongr K.nkd)
end Geometry.SimplicialComplex
end
section
open Set
namespace Polygon
variable {E : Type*} [Qb E] [Qe ℝ E] {N : ℕ}
theorem ac3j (P : Polygon E (N + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    {F : Set E} (hF : F.Finite) (hFP : F ⊆ P.boundary ℝ) :
    ∃ (M : ℕ) (Q : Polygon E (M + 3)), Q.vH ∧
      Function.Injective Q ∧ Q.boundary ℝ = P.boundary ℝ ∧
      range P ∪ F ⊆ range Q := by
  classical
  let : Fintype F := hF.fintype
  choose i r hr he using fun x : F =>
    P.nmw (hFP x.property)
  let T : Finset ℝ := insert 0 (insert 1 (Finset.univ.image r))
  have hT : (T : Set ℝ) ⊆ Icc (0 : ℝ) 1 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨le_rfl, zero_le_one⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨zero_le_one, le_rfl⟩
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨(hr x).1, (hr x).2.le⟩
  obtain ⟨m, t, ht, ht0, ht1, fuc, _⟩ :=
    T.iUL zero_lt_one hT (by simp [T]) (by simp [T])
  have hmarked (k : Fin (N + 3)) {z : ℝ} (hz : z ∈ T) (hz1 : z < 1) :
      AffineMap.lineMap (P k) (P (finRotate (N + 3) k)) z ∈ range (P.bNB t) := by
    obtain ⟨l, hl⟩ := fuc.symm ▸ (show z ∈ (T : Set ℝ) from hz)
    have hlast : l ≠ Fin.last (m + 1) := by
      intro h
      rw [h, ht1] at hl
      exact hz1.ne hl.symm
    obtain ⟨q, hq⟩ := Fin.eq_castSucc_of_ne_last hlast
    refine ⟨finProdFinEquiv (k, q), ?_⟩
    rw [P.duC, hq, hl]
  have alI : range P ∪ F ⊆ range (P.bNB t) := by
    intro x hx
    rcases hx with ⟨k, rfl⟩ | hx
    · simpa only [AffineMap.lineMap_apply_zero] using
        hmarked k (z := 0) (by simp [T]) zero_lt_one
    · have hrT : r ⟨x, hx⟩ ∈ T := by
        simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr (Or.inr ⟨⟨x, hx⟩, rfl⟩)
      obtain ⟨j, hj⟩ := hmarked (i ⟨x, hx⟩) hrT (hr ⟨x, hx⟩).2
      exact ⟨j, hj.trans (he ⟨x, hx⟩)⟩
  have hex : ∃ (L : ℕ) (Q : Polygon E L), 3 ≤ L ∧ Q.vH ∧
      Function.Injective Q ∧ Q.boundary ℝ = P.boundary ℝ ∧
      range P ∪ F ⊆ range Q := by
    refine ⟨(N + 3) * (m + 1), P.bNB t, ?_,
      P.gVh hP hinj t ht ht0 ht1,
      P.gVi hP hinj t ht ht0 ht1,
      P.gVj t ht ht0 ht1, alI⟩
    have hmul : N + 3 ≤ (N + 3) * (m + 1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (N + 3) (by omega : 1 ≤ m + 1)
    omega
  obtain ⟨L, Q, hL, hQ⟩ := hex
  obtain ⟨M, hM⟩ : ∃ M, L = M + 3 := ⟨L - 3, by omega⟩
  subst L
  exact ⟨M, Q, hQ⟩
end Polygon
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E] [Qh E]
theorem f8K (K : SimplicialComplex ℝ E)
    (hK : K.lJ.pZ.Connected) : IsPathConnected K.space := by
  have u6 (u v : K.vertices) (h : K.lJ.pZ.Adj u v) :
      JoinedIn K.space (u : E) (v : E) := by
    have he : ({(u : E), (v : E)} : Finset E) ∈ K.faces := by
      have n8 := h.2
      change ({u, v} : Finset K.vertices).map (Function.Embedding.subtype _) ∈ K.faces
        at n8
      simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
        using n8
    apply JoinedIn.of_segment_subset
    rw [← convexHull_pair]
    simpa only [Finset.coe_insert, Finset.coe_singleton] using K.convexHull_subset_space he
  have coW (u v : K.vertices) (p : K.lJ.pZ.Walk u v) :
      JoinedIn K.space (u : E) (v : E) := by
    induction p with
    | @nil u => exact JoinedIn.refl (vertices_subset_space u.property)
    | @cons u v w h p ih => exact (u6 u v h).trans ih
  obtain ⟨u⟩ := hK.nonempty
  refine ⟨u, vertices_subset_space u.property, ?_⟩
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  obtain ⟨v, hvs⟩ := K.nonempty_of_mem_faces hs
  have hv : v ∈ K.vertices := K.down_closed hs
    (Finset.singleton_subset_iff.mpr hvs) (Finset.singleton_nonempty v)
  obtain ⟨p⟩ := hK u ⟨v, hv⟩
  refine (coW u ⟨v, hv⟩ p).trans (JoinedIn.of_segment_subset ?_)
  exact ((convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ hvs) hxs).trans (K.convexHull_subset_space hs)
theorem rHZ (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) {q : E} {β : ℝ}
    (o8 : ∀ v ∈ K.vertices, v ≠ q → β < A v) :
    ∀ y ∈ (K.link q).space, β < A y := by
  intro y hy
  obtain ⟨s, hs, hys⟩ := mem_space_iff.mp hy
  apply convexHull_min (s := (s : Set E)) _ ((convex_Ioi β).affine_preimage A) hys
  intro v hv
  exact o8 v (K.down_closed hs.1 (Finset.singleton_subset_iff.mpr hv)
    (Finset.singleton_nonempty v)) (fun hvq => hs.2.1 (hvq ▸ hv))
theorem acNq (K : SimplicialComplex ℝ E)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hAq : A q = 0)
    {β : ℝ} (hβ : 0 < β) (o8 : ∀ v ∈ K.vertices, v ≠ q → β < A v) :
    K.space ∩ {x | A x = β} =
      (fun y => AffineMap.lineMap q y (β / A y)) '' (K.link q).space := by
  have ju := K.rHZ A o8
  ext x
  constructor
  · rintro ⟨hx, hAx⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨t, ht, htc, hst⟩ := hpure s hs
    have hxt := convexHull_mono hst hxs
    have hqt : q ∈ t := by
      by_contra hqt
      have tW : β < A x := by
        apply convexHull_min (s := (t : Set E)) _ ((convex_Ioi β).affine_preimage A) hxt
        intro v hv
        exact o8 v (K.down_closed ht (Finset.singleton_subset_iff.mpr hv)
          (Finset.singleton_nonempty v)) (fun hvq => hqt (hvq ▸ hv))
      exact (ne_of_gt tW) hAx
    have hcard : (t.erase q).card = 2 := by rw [Finset.card_erase_of_mem hqt, htc]
    have hne : (t.erase q).Nonempty := Finset.card_pos.mp (by omega)
    have hteq : (t : Set E) = insert q (t.erase q : Set E) := by
      rw [← Finset.coe_insert, Finset.insert_erase hqt]
    rw [hteq, convexHull_insert (show (t.erase q : Set E).Nonempty from hne)] at hxt
    obtain ⟨a, ha, y, hy, hxy⟩ := mem_convexJoin.mp hxt
    have haq : a = q := ha
    subst a
    have gZW : y ∈ (K.link q).space := mem_space_iff.mpr
      ⟨t.erase q, ⟨K.down_closed ht (Finset.erase_subset _ _) hne,
        Finset.notMem_erase _ _, by simpa only [Finset.insert_erase hqt] using ht⟩, hy⟩
    have hypos : 0 < A y := hβ.trans (ju y gZW)
    rw [segment_eq_image_lineMap] at hxy
    obtain ⟨r, _, rfl⟩ := hxy
    have hr : r = β / A y := (eq_div_iff hypos.ne').mpr (by
      simpa only [mem_ofPred_eq, A.apply_lineMap, hAq,
        AffineMap.lineMap_apply_ring', sub_zero, add_zero]
        using hAx)
    exact ⟨y, gZW, by dsimp only; rw [← hr]⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨s, hs, hys⟩ := mem_space_iff.mp hy
    have hypos : 0 < A y := hβ.trans (ju y hy)
    have hr : β / A y ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hβ.le hypos.le, (div_le_one hypos).mpr (ju y hy).le⟩
    refine ⟨K.convexHull_subset_space hs.2.2 ?_, ?_⟩
    · exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (Finset.mem_insert_self q s))
        (convexHull_mono (Finset.subset_insert q s) hys)
        (lineMap_mem_segment ℝ q y hr)
    · change A (AffineMap.lineMap q y (β / A y)) = β
      rw [A.apply_lineMap, hAq, AffineMap.lineMap_apply_ring', sub_zero, add_zero,
        div_mul_cancel₀ β hypos.ne']
variable [FiniteDimensional ℝ E]
theorem abEC (K : SimplicialComplex ℝ E)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hAq : A q = 0)
    {β : ℝ} (hβ : 0 < β) (o8 : ∀ v ∈ K.vertices, v ≠ q → β < A v)
    (ace : (K.link q).lJ.pZ.Connected) :
    IsConnected (K.space ∩ {x | A x = β}) := by
  rw [K.acNq hpure A hAq hβ o8]
  apply ((K.link q).f8K ace).isConnected.image
    (fun y => AffineMap.lineMap q y (β / A y))
  have hA := A.continuous_of_finiteDimensional.continuousOn (s := (K.link q).space)
  have hdiv : ContinuousOn (fun y => β / A y) (K.link q).space :=
    continuousOn_const.div hA (fun y hy =>
      (hβ.trans (K.rHZ A o8 y hy)).ne')
  have hcont := (hdiv.smul (continuousOn_id.sub (continuousOn_const (c := q)))).add
    (continuousOn_const (c := q))
  apply hcont.congr
  intro y _
  exact AffineMap.lineMap_apply_module' q y (β / A y)
end Geometry.SimplicialComplex
end
section
open Set
namespace AbstractSimplicialComplex
variable {ι E F : Type*} [Fintype ι] [Qh ι]
  [Qb E] [Qe ℝ E]
  [Qb F] [Qe ℝ F]
abbrev e4G (A : Qn ι) (b : Module.Basis ι ℝ E)
    (F : Type*) [Qb F] [Qe ℝ F] :=
  {Q : E →L[ℝ] F // A.bVf (fun i => Q (b i))}
noncomputable def acMo (A : Qn ι)
    (b : Module.Basis ι ℝ E) (F : Type*) [Qb F] [Qe ℝ F] :
    A.e4G b F ≃ₜ A.aKx F :=
  b.fy4.toHomeomorph.subtype (fun Q => by
    change A.bVf (fun i => Q (b i)) ↔
      A.bVf (b.fy4 Q)
    have he : b.fy4 Q = fun i => Q (b i) :=
      funext (b.niY Q)
    rw [he])
abbrev rni (A : Qn ι) (b : Module.Basis ι ℝ E)
    (s : Set ι) (w : ι → F) :=
  {Q : A.e4G b F // EqOn (fun i => Q.val (b i)) w s}
noncomputable def abUg (A : Qn ι)
    (b : Module.Basis ι ℝ E) (s : Set ι) (w : ι → F) :
    A.rni b s w ≃ₜ A.cjr s w :=
  (acMo A b F).subtype (fun Q => by
    change EqOn (fun i => Q.val (b i)) w s ↔
      EqOn (b.fy4 Q.val) w s
    have he : b.fy4 Q.val = fun i => Q.val (b i) :=
      funext (b.niY Q.val)
    rw [he])
end AbstractSimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qh E]
theorem acYI
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (A : E →ᵃ[ℝ] ℝ) (hconn : IsPreconnected (K.space ∩ {x | 0 < A x})) :
    (K.lJ.pZ.induce
      {v : K.vertices | 0 < A (v : E)}).Preconnected := by
  classical
  let G := K.lJ.pZ.induce {v : K.vertices | 0 < A (v : E)}
  have agu (t : Finset E) (ht : t ∈ K.faces) (v : E) (hv : v ∈ t) :
      v ∈ K.vertices :=
    K.down_closed ht (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have n8 (t : Finset E) (ht : t ∈ K.faces)
      (u v : {v : K.vertices // 0 < A (v : E)})
      (hu : (u.val : E) ∈ t) (hv : (v.val : E) ∈ t) : G.Reachable u v := by
    by_cases huv : u = v
    · exact huv ▸ SimpleGraph.Reachable.rfl
    apply SimpleGraph.Adj.reachable
    have c0i : u.val ≠ v.val := fun h => huv (Subtype.ext h)
    refine ⟨c0i, ?_⟩
    change ({u.val, v.val} : Finset K.vertices).map (Function.Embedding.subtype _) ∈ K.faces
    simp only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
    exact K.down_closed ht (by simpa only [Finset.insert_subset_iff,
      Finset.singleton_subset_iff] using And.intro hu hv) (Finset.insert_nonempty _ _)
  have mo {t : Finset E} {x : E}
      (hx : x ∈ convexHull ℝ (t : Set E)) (hxA : 0 < A x) :
      ∃ v ∈ t, 0 < A v := by
    by_contra h
    push_neg at h
    have hbound : convexHull ℝ (t : Set E) ⊆ {y | A y ≤ 0} :=
      convexHull_min (fun y hy => h y hy) ((convex_Iic (0 : ℝ)).affine_preimage A)
    exact hxA.not_ge (hbound hx)
  intro a b
  let Red (t : Finset E) : Prop :=
    ∃ v : {v : K.vertices // 0 < A (v : E)}, (v.val : E) ∈ t ∧ G.Reachable a v
  let U : Set E := ⋃ t ∈ {t | t ∈ K.faces ∧ Red t}, convexHull ℝ (t : Set E)
  let V : Set E := ⋃ t ∈ {t | t ∈ K.faces ∧ ¬ Red t}, convexHull ℝ (t : Set E)
  have ac4h : {t | t ∈ K.faces ∧ Red t}.Finite := hK.subset (fun _ h => h.1)
  have ac4i : {t | t ∈ K.faces ∧ ¬ Red t}.Finite := hK.subset (fun _ h => h.1)
  have hU : IsClosed U := ac4h.isClosed_biUnion
    (fun t _ => t.finite_toSet.isCompact_convexHull ℝ |>.isClosed)
  have hV : IsClosed V := ac4i.isClosed_biUnion
    (fun t _ => t.finite_toSet.isCompact_convexHull ℝ |>.isClosed)
  have hcover : K.space ∩ {x | 0 < A x} ⊆ U ∪ V := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx.1
    by_cases hr : Red t
    · exact Or.inl (mem_iUnion₂.mpr ⟨t, ⟨ht, hr⟩, hxt⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨t, ⟨ht, hr⟩, hxt⟩)
  have hdisj : (K.space ∩ {x | 0 < A x}) ∩ (U ∩ V) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hxU, hxV⟩
    obtain ⟨t, ⟨ht, ac4j⟩, hxt⟩ := mem_iUnion₂.mp hxU
    obtain ⟨u, ⟨hu, iXz⟩, hxu⟩ := mem_iUnion₂.mp hxV
    have c9Z : x ∈ convexHull ℝ ((t ∩ u : Finset E) : Set E) := by
      simpa only [Finset.coe_inter] using K.inter_subset_convexHull ht hu ⟨hxt, hxu⟩
    obtain ⟨v, hv, hvA⟩ := mo c9Z hx.2
    have hvt := (Finset.mem_inter.mp hv).1
    have hvu := (Finset.mem_inter.mp hv).2
    let v' : {v : K.vertices // 0 < A (v : E)} := ⟨⟨v, agu t ht v hvt⟩, hvA⟩
    obtain ⟨w, hwt, haw⟩ := ac4j
    exact iXz ⟨v', hvu, haw.trans (n8 t ht w v' hwt hvt)⟩
  have haS : (a.val : E) ∈ K.space ∩ {x | 0 < A x} :=
    ⟨K.vertices_subset_space a.val.property, a.property⟩
  have haU : (a.val : E) ∈ U := by
    refine mem_iUnion₂.mpr ⟨{(a.val : E)}, ⟨a.val.property, ?_⟩, ?_⟩
    · exact ⟨a, Finset.mem_singleton_self _, SimpleGraph.Reachable.rfl⟩
    · exact subset_convexHull ℝ _ (Finset.mem_singleton_self _)
  have kH := isPreconnected_iff_subset_of_disjoint_closed.mp hconn U V hU hV hcover hdisj
  have hleft : K.space ∩ {x | 0 < A x} ⊆ U := kH.resolve_right (fun h => by
    have hx : (a.val : E) ∈ (K.space ∩ {x | 0 < A x}) ∩ (U ∩ V) :=
      ⟨haS, haU, h haS⟩
    rw [hdisj] at hx
    exact hx)
  have hbU : (b.val : E) ∈ U :=
    hleft ⟨K.vertices_subset_space b.val.property, b.property⟩
  obtain ⟨t, ⟨ht, dEF⟩, hbt⟩ := mem_iUnion₂.mp hbU
  have hbmem : (b.val : E) ∈ t := (K.vertex_mem_convexHull_iff b.val.property ht).mp hbt
  obtain ⟨v, hvt, hav⟩ := dEF
  exact hav.trans (n8 t ht v b hvt hbmem)
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E] [Qh E]
theorem ac3P
    (K : SimplicialComplex ℝ E) (A : E → ℝ) (p : K.vertices)
    (ace : ((K.link (p : E)).lJ.pZ.induce
      {v : (K.link (p : E)).vertices | A (v : E) < A p}).Preconnected)
    (a b : K.vertices) (hpa : K.lJ.pZ.Adj p a)
    (hpb : K.lJ.pZ.Adj p b)
    (ha : A a < A p) (hb : A b < A p) :
    (K.lJ.pZ.induce
      {v : K.vertices | A (v : E) < A p}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  have bUS (v : K.vertices) (hpv : K.lJ.pZ.Adj p v) :
      (v : E) ∈ (K.link (p : E)).vertices := by
    refine ⟨v.property, ?_, ?_⟩
    · intro h
      exact hpv.1 (Subtype.ext (Finset.mem_singleton.mp h))
    · have n8 := hpv.2
      change ({p, v} : Finset K.vertices).map (Function.Embedding.subtype _) ∈ K.faces
        at n8
      simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
        using n8
  let lift : (K.link (p : E)).lJ.pZ.induce
      {v : (K.link (p : E)).vertices | A (v : E) < A p} →g
      K.lJ.pZ.induce {v : K.vertices | A (v : E) < A p} :=
    { toFun := fun x => ⟨⟨x.val, x.val.property.1⟩, x.property⟩
      map_rel' := by
        intro x y hxy
        refine ⟨?_, ?_⟩
        · intro h
          have hval : (x.val : E) = (y.val : E) :=
            congrArg (fun z : K.vertices => (z : E)) h
          exact hxy.1 (Subtype.ext hval)
        · have n8 := hxy.2
          change ({x.val, y.val} : Finset (K.link (p : E)).vertices).map
            (Function.Embedding.subtype _) ∈ (K.link (p : E)).faces at n8
          change ({(⟨x.val, x.val.property.1⟩ : K.vertices),
            (⟨y.val, y.val.property.1⟩ : K.vertices)} : Finset K.vertices).map
            (Function.Embedding.subtype _) ∈ K.faces
          simp only [Finset.map_insert, Finset.map_singleton,
            Function.Embedding.coe_subtype] at n8 ⊢
          exact n8.1 }
  exact (ace ⟨⟨a, bUS a hpa⟩, ha⟩ ⟨⟨b, bUS b hpb⟩, hb⟩).map lift
theorem rNQ
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hG : K.lJ.pZ.Preconnected)
    (A : E → ℝ) (hA : InjOn A K.vertices)
    (ace : ∀ p ∈ K.vertices,
      ((K.link p).lJ.pZ.induce
        {v : (K.link p).vertices | A (v : E) < A p}).Preconnected)
    (c : ℝ) : (K.lJ.pZ.induce
      {v : K.vertices | A (v : E) < c}).Preconnected := by
  let : Finite K.vertices := (K.asy hK).to_subtype
  apply hG.ac3Q (fun v : K.vertices => A v)
    (fun x y h => Subtype.ext (hA x.property y.property h)) ?_ c
  intro p a b hpa hpb ha hb
  exact K.ac3P A p (ace p p.property)
    a b hpa hpb ha hb
theorem rlT
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hG : K.lJ.pZ.Preconnected)
    (A : E → ℝ) (hA : InjOn A K.vertices)
    (ace : ∀ p ∈ K.vertices,
      ((K.link p).lJ.pZ.induce
        {v : (K.link p).vertices | A (v : E) < A p}).Preconnected ∧
        ((K.link p).lJ.pZ.induce
          {v : (K.link p).vertices | A p < A (v : E)}).Preconnected)
    (c : ℝ) :
    (K.lJ.pZ.induce
      {v : K.vertices | A (v : E) < c}).Preconnected ∧
      (K.lJ.pZ.induce
        {v : K.vertices | c < A (v : E)}).Preconnected := by
  refine ⟨K.rNQ hK hG A hA
    (fun p hp => (ace p hp).1) c, ?_⟩
  have bW3 : InjOn (fun x => -A x) K.vertices := by
    intro x hx y hy h
    exact hA hx hy (neg_injective h)
  have ac3R : ∀ p ∈ K.vertices,
      ((K.link p).lJ.pZ.induce
        {v : (K.link p).vertices | -A (v : E) < -A p}).Preconnected := by
    intro p hp
    have hs : {v : (K.link p).vertices | -A (v : E) < -A p} =
        {v : (K.link p).vertices | A p < A (v : E)} := by
      ext v
      change (-A (v : E) < -A p) ↔ A p < A (v : E)
      exact neg_lt_neg_iff
    exact hs.symm ▸ (ace p hp).2
  have h := K.rNQ hK hG
    (fun x => -A x) bW3 ac3R (-c)
  have hs : {v : K.vertices | -A (v : E) < -c} =
      {v : K.vertices | c < A (v : E)} := by
    ext v
    change (-A (v : E) < -c) ↔ c < A (v : E)
    exact neg_lt_neg_iff
  exact hs ▸ h
end Geometry.SimplicialComplex
end
section
open Set Geometry
theorem Set.Finite.eit {ι : Type*} {s : Set ι}
    (hs : s.Finite) (f : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ β : ℝ, β ∈ Ioo 0 δ ∧ ∀ i ∈ s, 0 < f i → β < f i := by
  classical
  let t : Finset ℝ := insert δ ((hs.toFinset.image f).filter (0 < ·))
  have ht : t.Nonempty := ⟨δ, Finset.mem_insert_self _ _⟩
  have hpos : ∀ x ∈ t, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hδ
    · exact (Finset.mem_filter.mp hx).2
  have hm : 0 < t.min' ht := hpos _ (t.min'_mem ht)
  refine ⟨t.min' ht / 2, ⟨half_pos hm, ?_⟩, fun i hi hfi => ?_⟩
  · exact (half_lt_self hm).trans_le (t.min'_le δ (Finset.mem_insert_self _ _))
  · apply (half_lt_self hm).trans_le
    exact t.min'_le (f i) (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨i, hs.mem_toFinset.mpr hi, rfl⟩, hfi⟩))
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem rji (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (A : E →ᵃ[ℝ] ℝ) {q : E}
    (hzero : ∀ z ∈ K.vertices, A z = 0 → z = q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ β : ℝ, β ∈ Ioo 0 δ ∧ ∀ z ∈ K.vertices, z ≠ q → A z < 0 ∨ β < A z := by
  obtain ⟨β, hβ, o8⟩ :=
    (K.asy hK).eit A hδ
  refine ⟨β, hβ, fun z hz hzq => ?_⟩
  have hAz : A z ≠ 0 := fun h => hzq (hzero z hz h)
  rcases lt_or_gt_of_ne hAz with hneg | hpos
  · exact Or.inl hneg
  · exact Or.inr (o8 z hz hpos)
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem acPk
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (A : E →ᵃ[ℝ] ℝ) (hA : InjOn A K.vertices) {x : E}
    (hacc : x ∈ closure ((K.space ∩ {y | A y = A x}) \ {x})) :
    x ∈ closure (K.space ∩ {y | A y < A x}) ∧
      x ∈ closure (K.space ∩ {y | A x < A y}) := by
  classical
  let : Finite K.faces := hK.to_subtype
  let C (s : K.faces) : Set E :=
    (convexHull ℝ (s.val : Set E) ∩ {y | A y = A x}) \ {x}
  have hcover : ((K.space ∩ {y | A y = A x}) \ {x}) = ⋃ s : K.faces, C s := by
    ext y
    constructor
    · rintro ⟨⟨hyK, hyA⟩, hyx⟩
      obtain ⟨s, hs, hys⟩ := mem_space_iff.mp hyK
      exact mem_iUnion.mpr ⟨⟨s, hs⟩, ⟨hys, hyA⟩, hyx⟩
    · intro hy
      obtain ⟨s, hys⟩ := mem_iUnion.mp hy
      exact ⟨⟨K.convexHull_subset_space s.property hys.1.1, hys.1.2⟩, hys.2⟩
  rw [hcover, closure_iUnion_of_finite] at hacc
  obtain ⟨s, hxs⟩ := mem_iUnion.mp hacc
  have hx : x ∈ convexHull ℝ (s.val : Set E) := by
    apply (s.val.finite_toSet.isClosed_convexHull ℝ).closure_subset_iff.mpr
      (show C s ⊆ convexHull ℝ (s.val : Set E) from fun _ h => h.1.1)
    exact hxs
  obtain ⟨y, hy⟩ := closure_nonempty_iff.mp (nonempty_of_mem hxs)
  have nkC : (s.val : Set E) ⊆ K.vertices := by
    intro v hv
    exact K.down_closed s.property (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v)
  have hboth := s.val.acQz
    (K.nonempty_of_mem_faces s.property) A (hA.mono nkC) hx hy.1.1
    (fun heq => hy.2 heq.symm) hy.1.2
  have n8 := K.convexHull_subset_space s.property
  exact ⟨closure_mono (inter_subset_inter_left _ n8) hboth.1,
    closure_mono (inter_subset_inter_left _ n8) hboth.2⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem acT7 (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) {q : E} {β : ℝ}
    (hreg : ∀ z ∈ K.vertices, A z ∈ Icc 0 β → z = q)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hsc : s.card = 3) (htc : t.card = 3) (hst : s ≠ t)
    {x b : E} (hxs : x ∈ convexHull ℝ (s : Set E))
    (hxt : x ∈ convexHull ℝ (t : Set E)) (hxA : A x ∈ Icc 0 β) (hbA : A b = 0)
    (bJg : b = q → A x = 0) (acR : A x = 0 → x = b)
    (u6 : ∀ e : Finset E, e.card = 2 → e ⊆ s →
      x ∈ convexHull ℝ (e : Set E) → b ∈ convexHull ℝ (e : Set E))
    (adi : convexHull ℝ (t : Set E) ∩ {z | A z = 0} ⊆ {q}) : x = q := by
  by_cases hxq : x = q
  · exact hxq
  obtain ⟨e, he, _, hes, het, hxe, _⟩ :=
    K.i3K A hreg hs ht hsc htc hst hxs hxt hxA hxq
  have hbe : b ∈ convexHull ℝ (e : Set E) := u6 e he hes hxe
  have hbq : b = q := mem_singleton_iff.mp (adi ⟨convexHull_mono het hbe, hbA⟩)
  exact (acR (bJg hbq)).trans hbq
theorem acT8 (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hAq : A q = 0) {β : ℝ}
    (hreg : ∀ z ∈ K.vertices, A z ∈ Icc 0 β → z = q)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hsc : s.card = 3) (htc : t.card = 3) (hst : s ≠ t)
    {x b : E} (hxs : x ∈ convexHull ℝ (s : Set E))
    (hxt : x ∈ convexHull ℝ (t : Set E)) (hxA : A x ∈ Icc 0 β) (hbA : A b = 0)
    (bJg : b = q → A x = 0) (acR : A x = 0 → x = b)
    (u6 : ∀ e : Finset E, e.card = 2 → e ⊆ s →
      x ∈ convexHull ℝ (e : Set E) → b ∈ convexHull ℝ (e : Set E))
    (htop : ∀ e : Finset E, e.card = 2 → e ⊆ t → q ∉ e →
      x ∈ convexHull ℝ (e : Set E) → A x = β) : x = q ∨ A x = β := by
  classical
  by_cases hxq : x = q
  · exact Or.inl hxq
  obtain ⟨e, he, _, hes, het, hxe, hAe⟩ :=
    K.i3K A hreg hs ht hsc htc hst hxs hxt hxA hxq
  by_cases hqe : q ∈ e
  · have hbe := u6 e he hes hxe
    have hbq : b = q := hAe hbe (subset_convexHull ℝ (e : Set E) hqe)
      (hbA.trans hAq.symm)
    exact Or.inl ((acR (bJg hbq)).trans hbq)
  · exact Or.inr (htop e he het hqe hxe)
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
def c5M (K : SimplicialComplex ℝ E)
    (A : Finset E → E →ᵃ[ℝ] ℝ) : Set E :=
  {x | ∃ t ∈ K.faces, t.card = 3 ∧ x ∈ convexHull ℝ (t : Set E) ∧ A t x = 0}
def cpT (K : SimplicialComplex ℝ E)
    (A : Finset E → E →ᵃ[ℝ] ℝ) : Set E :=
  {q | q ∈ K.vertices ∧ ∃ t ∈ K.faces, t.card = 3 ∧ q ∈ t ∧ A t q = 0}
theorem g0s (K : SimplicialComplex ℝ E)
    {A : Finset E → E →ᵃ[ℝ] ℝ} (hA : K.cjk A)
    (q : K.cpT A) {t : Finset E}
    (ht : t ∈ K.faces) (htc : t.card = 3) (hqt : q.val ∈ t) : A t q.val = 0 := by
  obtain ⟨s, hs, hsc, hqs, hzero⟩ := q.property.2
  exact (hA s hs hsc t ht htc q.val (subset_convexHull ℝ (s : Set E) hqs)
    (subset_convexHull ℝ (t : Set E) hqt)).mp hzero
abbrev eE5 (K : SimplicialComplex ℝ E)
    (A : Finset E → E →ᵃ[ℝ] ℝ) :=
  K.cpT A ⊕ K.bVp A
noncomputable def cXj (K : SimplicialComplex ℝ E)
    (A : Finset E → E →ᵃ[ℝ] ℝ) : K.eE5 A → E
  | .inl q => q.val
  | .inr e => K.dvO A e
theorem acWn (K : SimplicialComplex ℝ E)
    (A : Finset E → E →ᵃ[ℝ] ℝ) : Function.Injective (K.cXj A) := by
  intro a b h
  cases a with
  | inl q =>
    cases b with
    | inl r => exact congrArg Sum.inl (Subtype.ext h)
    | inr e => exact False.elim (K.rLp A e q.property.1 h.symm)
  | inr e =>
    cases b with
    | inl q => exact False.elim (K.rLp A e q.property.1 h)
    | inr f => exact congrArg Sum.inr (K.acWg A h)
theorem acWr (K : SimplicialComplex ℝ E)
    (A : Finset E → E →ᵃ[ℝ] ℝ) (v : K.eE5 A) :
    K.cXj A v ∈ K.c5M A := by
  cases v with
  | inl q =>
    obtain ⟨t, ht, htc, hqt, hz⟩ := q.property.2
    exact ⟨t, ht, htc, subset_convexHull ℝ (t : Set E) hqt, hz⟩
  | inr e =>
    have ht := K.e5X A e
    have hp := K.kvB A e
    exact ⟨K.eE4 A e, ht.1, ht.2.1,
      convexHull_mono ht.2.2.1 hp.1, hp.2⟩
variable [Qh E]
def c6j (K : SimplicialComplex ℝ E)
    (A : Finset E → E →ᵃ[ℝ] ℝ) : K.eE5 A → Finset E
  | .inl q => {q.val}
  | .inr e => e.val
def cFt (K : SimplicialComplex ℝ E)
    (A : Finset E → E →ᵃ[ℝ] ℝ) : SimpleGraph (K.eE5 A) where
  Adj a b :=
    K.c6j A a ∪ K.c6j A b ∈ K.faces ∧
      (K.c6j A a ∪ K.c6j A b).card = 3
  symm := ⟨by intro a b h; simpa only [Finset.union_comm] using h⟩
  loopless := ⟨by
    intro a h
    rw [Finset.union_self] at h
    cases a with
    | inl q => simpa [c6j] using h.2
    | inr e =>
      have hc3 : e.val.card = 3 := h.2
      have hc := K.i4N A e
      omega⟩
theorem rLv (K : SimplicialComplex ℝ E)
    (A : Finset E → E →ᵃ[ℝ] ℝ) (q r : K.cpT A) :
    ¬ (K.cFt A).Adj (.inl q) (.inl r) := by
  intro h
  have hc : ({q.val, r.val} : Finset E).card = 3 := by
    simpa [cFt, c6j] using h.2
  by_cases hqr : q.val = r.val <;> simp [hqr] at hc
end Geometry.SimplicialComplex
end
section
open Set Geometry NormedSpace PoincareMT.aY.Smoothing
private noncomputable def acUS {n : ℕ} {theta : ℝ}
    (w : a0f n theta) : (dZ9 w).space ≃ₜ Circle := by
  let K := dZ9 w
  have hK : Ql K.space :=
    K.adC (abTM w)
  letI : CompactSpace K.space := isCompact_iff_compactSpace.mp hK
  have hc : ContinuousOn (NormedSpace.normalize : ℂ → ℂ) K.space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    apply (khb ?_).continuousWithinAt
    intro hzero
    exact (rm9 w hs).b8f
      (hzero ▸ hxs)
  let e : K.space ≃ₜ NormedSpace.normalize '' K.space :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.imageOfInjOn _ _ (rna w))
      (hc.domRestrict.subtype_mk _)
  exact e.trans (Homeomorph.setCongr (abTN w))
namespace Polygon
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}
theorem blL (P : Polygon E (n + 3))
    (hP : P.vH) (amM : Function.Injective P) :
    Nonempty (P.boundary ℝ ≃ₜ Circle) := by
  obtain ⟨w, hw⟩ := rm0 n
    (show Real.pi / 2 ∈ Ioo (0 : ℝ) Real.pi from
      ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩)
  let w' : a0f n (Real.pi / 2) := ⟨w, hw⟩
  let Q : Polygon ℂ (n + 3) := ⟨bzt w'⟩
  have hQ : Q.vH := by
    intro i j
    simpa only [Polygon.edgeSet, Polygon.aq4, Finset.coe_pair,
      affineSegment_eq_segment, finRotate_apply, cE6] using
      rm8 w' i j
  have fq : Q.boundary ℝ = (dZ9 w').space := by
    simpa only [Polygon.boundary, Polygon.edgeSet, affineSegment_eq_segment,
      finRotate_apply, cE6] using (m7B w').symm
  obtain ⟨e⟩ := P.acUT Q hP hQ amM
    (rm1 w')
  exact ⟨(e.trans (Homeomorph.setCongr fq)).trans (acUS w')⟩
end Polygon
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Qh E]
theorem m3s (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ)
    (hK : K.faces.Finite) (hreg : ∀ v ∈ K.vertices, A v ≠ 0)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2) :
    ∃ (n : (K.dtv A).ConnectedComponent → ℕ)
      (P : ∀ C, Polygon E (n C + 3)),
      (∀ C, Function.Injective (P C) ∧ (P C).vH) ∧
      K.space ∩ {x | A x = 0} = ⋃ C, (P C).boundary ℝ ∧
      Pairwise (fun C D => Disjoint ((P C).boundary ℝ) ((P D).boundary ℝ)) := by
  let : Finite (K.cpa A) := (K.mIu A hK).to_subtype
  obtain ⟨n, P, hP, hcover, hdisj⟩ :=
    (K.dtv A).f6X
      (K.cpb A hreg) (K.acUl A k9)
      (K.qRm A hreg)
      (fun {_ _ _ _} hef hgk => K.qRn A hreg hef hgk)
  refine ⟨n, P, fun C => ⟨(hP C).1, (hP C).2.1⟩, ?_, hdisj⟩
  exact (K.acMb A hreg hpure).trans hcover
end Geometry.SimplicialComplex
end
section
open Set
namespace bnj
variable {ι E : Type*} [Fintype ι] [Qb E] [Qe ℝ E]
theorem acX4 (v : ι → E) (hv : Qk ℝ v) :
    InjOn (bQ8 v) (affineSpan ℝ (stdSimplex ℝ ι)) := by
  intro q hq r hr he
  have acX5 := nlS (η := 0) hq
  have acX6 := nlS (η := 0) hr
  funext i
  exact hv.eq_of_sum_eq_sum (acX5.trans acX6.symm)
    (by simpa only [nlY] using he) i (Finset.mem_univ i)
variable [Nonempty ι]
omit [Fintype ι] in
theorem rLn [Finite ι] (v : ι → E)
    (hv : Qk ℝ v) :
    intrinsicFrontier ℝ (convexHull ℝ (range v)) =
      ⋃ i : ι, convexHull ℝ (v '' {j | j ≠ i}) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have himage : bQ8 v '' stdSimplex ℝ ι = convexHull ℝ (range v) := by
    simpa [aSo] using dY3 v Finset.univ
  have cW := (bQ8 v).toLinearMap.toAffineMap.dtp
    (stdSimplex ℝ ι) (acX4 v hv)
  change intrinsicFrontier ℝ (bQ8 v '' stdSimplex ℝ ι) =
    bQ8 v '' intrinsicFrontier ℝ (stdSimplex ℝ ι) at cW
  rw [himage] at cW
  rw [cW]
  have hbound : (Fintype.card ι : ℝ) * 0 < 1 := by simp
  have bM5 (i : ι) : ((Finset.univ.erase i : Finset ι) : Set ι) = {j | j ≠ i} := by
    ext j
    simp
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨hqs, i, hi⟩ := (rLQ hbound).mp hq
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    have aRd : q ∈ aSo (Finset.univ.erase i) := by
      refine ⟨hqs, fun j hj => ?_⟩
      have hji : j = i := by simpa using hj
      simpa only [hji] using hi
    have h := mem_image_of_mem (bQ8 v) aRd
    rw [dY3] at h
    simpa only [bM5] using h
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have hi' : x ∈ bQ8 v '' aSo (Finset.univ.erase i) := by
      rw [dY3]
      simpa only [bM5] using hi
    obtain ⟨q, hq, rfl⟩ := hi'
    refine ⟨q, (rLQ hbound).mpr ?_, rfl⟩
    exact ⟨hq.1, i, hq.2 i (Finset.notMem_erase i Finset.univ)⟩
end bnj
namespace AffineIndependent
variable {E : Type*} [Qb E] [Qe ℝ E] [Qh E]
theorem bYE {s : Finset E} (hs : s.Nonempty)
    (hv : Qk ℝ ((↑) : s → E)) (x : E) :
    x ∈ intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) ↔
      ∃ i ∈ s, x ∈ convexHull ℝ ((s.erase i : Finset E) : Set E) := by
  let : Nonempty s := hs.to_subtype
  have he (i : s) : ((↑) : s → E) '' {j | j ≠ i} = (s.erase i : Set E) := by
    ext y
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact Finset.mem_erase.mpr ⟨fun h => hj (Subtype.ext h), j.property⟩
    · intro hy
      obtain ⟨hyi, hys⟩ := Finset.mem_erase.mp hy
      exact ⟨⟨y, hys⟩, fun h => hyi (congrArg Subtype.val h), rfl⟩
  have cW := bnj.rLn ((↑) : s → E) hv
  have hrange : range ((↑) : s → E) = (s : Set E) := by ext; simp
  rw [hrange] at cW
  simp only [he] at cW
  rw [cW, mem_iUnion]
  simp only [Subtype.exists, exists_prop]
omit [Qh E] in
theorem bGV {s t : Finset E}
    (hv : Qk ℝ ((↑) : s → E)) (ht : t ⊂ s) :
    convexHull ℝ (t : Set E) ⊆ intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) := by
  classical
  obtain ⟨i, hi, hit⟩ := Finset.exists_of_ssubset ht
  intro x hx
  apply (bYE ⟨i, hi⟩ hv x).mpr
  refine ⟨i, hi, convexHull_mono ?_ hx⟩
  intro y hy
  exact Finset.mem_erase.mpr ⟨fun h => hit (h ▸ hy), ht.subset hy⟩
end AffineIndependent
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qb F] [Qe ℝ F]
  {K : SimplicialComplex ℝ E} {f : E → F}
theorem n9.gWD (hf : K.n9 f)
    (hinj : InjOn f K.space) {s : Finset E} (hs : s ∈ K.faces) :
    Qk ℝ ((↑) : ↥(f '' (s : Set E)) → F) := by
  obtain ⟨a, ha⟩ := hf s hs
  have afB2 : InjOn a.toAffineMap (convexHull ℝ (s : Set E)) := by
    intro x hx y hy hxy
    exact hinj (K.convexHull_subset_space hs hx) (K.convexHull_subset_space hs hy)
      ((ha hx).trans (hxy.trans (ha hy).symm))
  have hrange : range ((↑) : s → E) = (s : Set E) := Subtype.range_coe
  have h := a.toAffineMap.c4o
    (p := ((↑) : s → E)) (K.indep hs) (by rwa [hrange])
  have he : a.toAffineMap ∘ ((↑) : s → E) = f ∘ ((↑) : s → E) := by
    funext v
    exact (ha (subset_convexHull ℝ _ v.property)).symm
  rw [he] at h
  have hr : range (f ∘ ((↑) : s → E)) = f '' (s : Set E) := by ext y; simp
  have h' := h.range
  change Qk ℝ ((↑) : range (f ∘ ((↑) : s → E)) → F) at h'
  rwa [hr] at h'
noncomputable def n9.afc (hf : K.n9 f)
    (hinj : InjOn f K.space) : SimplicialComplex ℝ F := by
  classical
  refine { K.toPreAbstractSimplicialComplex.map f with
    indep := ?_
    inter_subset_convexHull := ?_ }
  · rintro _ ⟨s, hs, rfl⟩
    change Qk ℝ ((↑) : ↥((s.image f : Finset F) : Set F) → F)
    rw [Finset.coe_image]
    exact hf.gWD hinj hs
  · rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ y ⟨hys, hyt⟩
    simp only [Finset.coe_image] at hys hyt ⊢
    rw [← hf.image_convexHull hs] at hys
    rw [← hf.image_convexHull ht] at hyt
    obtain ⟨x, hx, hxy⟩ := hys
    obtain ⟨z, hz, hzy⟩ := hyt
    have he : x = z := hinj (K.convexHull_subset_space hs hx)
      (K.convexHull_subset_space ht hz) (hxy.trans hzy.symm)
    have hxi := K.inter_subset_convexHull hs ht ⟨hx, he.symm ▸ hz⟩
    have hsint : s ∩ t ∈ K.faces := K.down_closed hs Finset.inter_subset_left
      (Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, by simpa using hxi⟩))
    have hyi : y ∈ convexHull ℝ (f '' ((s : Set E) ∩ t)) := by
      rw [← Finset.coe_inter, ← hf.image_convexHull hsint]
      exact ⟨x, by simpa using hxi, hxy⟩
    exact convexHull_mono (by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨mem_image_of_mem f hv.1, mem_image_of_mem f hv.2⟩) hyi
theorem n9.aq0 [Qh F] (hf : K.n9 f)
    (hinj : InjOn f K.space) :
    (hf.afc hinj).faces = (fun s : Finset E => s.image f) '' K.faces := by
  classical
  change (fun s : Finset E => @Finset.image E F (Classical.decEq F) f s) '' K.faces = _
  congr 1
  funext s
  ext y
  simp only [Finset.mem_image]
theorem n9.akX (hf : K.n9 f)
    (hinj : InjOn f K.space) : (hf.afc hinj).space = f '' K.space := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp hy
    rw [hf.aq0 hinj] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    rw [Finset.coe_image, ← hf.image_convexHull hs] at hyt
    obtain ⟨x, hx, hxy⟩ := hyt
    exact ⟨x, K.convexHull_subset_space hs hx, hxy⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    apply convexHull_subset_space (s := s.image f)
      (show s.image f ∈ (hf.afc hinj).faces from
        (hf.aq0 hinj) ▸ mem_image_of_mem _ hs)
    rw [Finset.coe_image, ← hf.image_convexHull hs]
    exact mem_image_of_mem f hxs
theorem n9.apx (hf : K.n9 f)
    (hinj : InjOn f K.space) (hK : K.faces.Finite) : (hf.afc hinj).faces.Finite := by
  classical
  rw [hf.aq0 hinj]
  exact hK.image _
theorem n9.aTS (hf : K.n9 f)
    (hinj : InjOn f K.space) : (hf.afc hinj).vertices = f '' K.vertices := by
  classical
  ext y
  constructor
  · intro hy
    have n8 : {y} ∈ (hf.afc hinj).faces := hy
    rw [hf.aq0 hinj] at n8
    obtain ⟨s, hs, he⟩ := n8
    have acYn : f '' (s : Set E) = {y} := by
      simpa only [Finset.coe_image, Finset.coe_singleton] using
        congrArg (fun t : Finset F => (t : Set F)) he
    have hymem : y ∈ f '' (s : Set E) := by rw [acYn]; simp
    obtain ⟨x, hx, hxy⟩ := hymem
    exact ⟨x, K.down_closed hs (Finset.singleton_subset_iff.mpr hx)
      (Finset.singleton_nonempty x), hxy⟩
  · rintro ⟨x, hx, rfl⟩
    change {f x} ∈ (hf.afc hinj).faces
    rw [hf.aq0 hinj]
    exact ⟨{x}, hx, by simp⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem acXl
    (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ)
    {x : E} (hx : x ∈ K.space) (ju : A x ∉ A '' K.vertices) :
    x ∈ closure (K.space ∩ {y | A y < A x}) ∧
      x ∈ closure (K.space ∩ {y | A x < A y}) := by
  classical
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  obtain ⟨v, hv, hmin⟩ := s.exists_min_image A (K.nonempty_of_mem_faces hs)
  obtain ⟨w, hw, hmax⟩ := s.exists_max_image A (K.nonempty_of_mem_faces hs)
  have hvK : v ∈ K.vertices :=
    K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty _)
  have hwK : w ∈ K.vertices :=
    K.down_closed hs (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty _)
  have hlo : A v ≤ A x :=
    convexHull_min (fun y hy => hmin y hy) ((convex_Ici (A v)).affine_preimage A) hxs
  have hhi : A x ≤ A w :=
    convexHull_min (fun y hy => hmax y hy) ((convex_Iic (A w)).affine_preimage A) hxs
  have acXm : A v < A x :=
    lt_of_le_of_ne hlo (fun h => ju ⟨v, hvK, h⟩)
  have acXn : A x < A w :=
    lt_of_le_of_ne hhi (fun h => ju ⟨w, hwK, h.symm⟩)
  have n8 : convexHull ℝ (s : Set E) ⊆ K.space := K.convexHull_subset_space hs
  have jG := (convex_convexHull ℝ (s : Set E)).egv A
    hxs (subset_convexHull ℝ _ hv) acXm
  have j4 := (convex_convexHull ℝ (s : Set E)).eB0 A
    hxs (subset_convexHull ℝ _ hw) acXn
  exact ⟨closure_mono (inter_subset_inter_left _ n8) jG,
    closure_mono (inter_subset_inter_left _ n8) j4⟩
theorem abEc
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (A : E →ᵃ[ℝ] ℝ) :
    (A '' K.vertices).Finite ∧
      ∀ x ∈ K.space, A x ∉ A '' K.vertices →
        x ∈ closure (K.space ∩ {y | A y < A x}) ∧
          x ∈ closure (K.space ∩ {y | A x < A y}) := by
  classical
  exact ⟨(K.asy hK).image A,
    fun _ hx ju => K.acXl A hx ju⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace PoincareMT.aY.aeQ
theorem qYt
    {X Y A : Type*} [Qd X] [T2Space X] [CompactSpace X]
    [Qd Y] [T2Space Y] [Qd A] [LocallyPathConnectedSpace A]
    {D : Set X} {B M S O K : Set Y} (f : X → Y) (hf : Continuous f)
    (H : D ≃ₜ B) (hH : ∀ x : D, f x = H x)
    (W : (A × unitInterval) ≃ₜ K) (a : A)
    (hO : IsOpen O) (hOK : O ⊆ K) (hOM : O ⊆ M)
    (hcenter : ∀ z, (W z : Y) ∈ S ↔ (z.2 : ℝ) = 1/2)
    (haO : (W (a,⟨1/2,by norm_num,by norm_num⟩) : Y) ∈ O)
    (y₀ : Y) (hcover : connectedComponentIn (M \ S) y₀ ⊆ B)
    (η : Bool → C(unitInterval,X))
    (hstart : ∀ b, f (η b 0) = W (a,⟨1/2,by norm_num,by norm_num⟩))
    (hfinite : (f ⁻¹' {f (η false 0)}).Finite)
    (az2 : ∀ b (t : unitInterval), 0 < (t : ℝ) → (t : ℝ) < 1/2 →
      η b t ∈ D ∧ f (η b t) ∈ connectedComponentIn (M \ S) y₀)
    (ε : ℝ) (hε : 0 < ε) (positive : Bool)
    (kH : ∀ b (t : unitInterval), 0 < (t : ℝ) → (t : ℝ) < ε →
      ∀ z : A × unitInterval, (W z : Y) = f (η b t) →
        if positive then 1/2 < (z.2 : ℝ) else (z.2 : ℝ) < 1/2) :
    η false 0 = η true 0 := by
  apply mNa hf hfinite rfl
    ((hstart true).trans (hstart false).symm)
  intro V hV gKd
  let m : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
  have haV : (W (a,m) : Y) ∈ V := (hstart false) ▸ gKd
  obtain ⟨u,lo,hi,hu,hau,fuu,hlo,hhi,afm,chy⟩ :=
    qYu W a hO hV hcenter ⟨haV,haO⟩
  let γ (b : Bool) : C(unitInterval,Y) := ⟨fun t => f (η b t),hf.comp (η b).continuous⟩
  have aaU2 (b : Bool) := qYv W hO hOK hu (γ b) (a,m)
    ⟨hau,hlo,hhi⟩ (hstart b) (by change f (η b 0) ∈ O; rw [hstart]; exact haO)
  choose δ hδ aqE mNb using aaU2
  let e := min ε (min (δ false) (δ true))
  have he : 0 < e := lt_min hε (lt_min (hδ false) (hδ true))
  have heε : e ≤ ε := min_le_left _ _
  have heδ (b : Bool) : e ≤ δ b := by
    cases b
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have aSk : e ≤ 1/2 := (heδ false).trans (aqE false)
  let C : Set Y := (fun z => (W z : Y)) ''
    (u ×ˢ (if positive then Ioo m hi else Ioo lo m))
  have hC : IsPreconnected C := (chy positive).1
  have hCV : C ⊆ V := fun _ hx => ((chy positive).2 hx).1.1
  have hCM : C ⊆ M \ S := fun _ hx =>
    ⟨hOM ((chy positive).2 hx).1.2,((chy positive).2 hx).2⟩
  have eN9 (b : Bool) (t : unitInterval) (ht : 0 < (t : ℝ)) (hte : (t : ℝ) < e) :
      f (η b t) ∈ C := by
    obtain ⟨z,hz,cly⟩ := mNb b t (hte.trans_le (heδ b))
    refine ⟨z,⟨hz.1,?_⟩,cly⟩
    have hs := kH b t ht (hte.trans_le heε) z cly
    cases positive
    · exact ⟨hz.2.1,hs⟩
    · exact ⟨hs,hz.2.2⟩
  let t₀ : unitInterval := ⟨e/2,by linarith,by linarith⟩
  have qYw : 0 < (t₀ : ℝ) := by change 0 < e/2; linarith
  have qYx : (t₀ : ℝ) < e := by change e/2 < e; linarith
  have aaU3 : C ⊆ connectedComponentIn (M \ S) y₀ := by
    have hsub := hC.subset_connectedComponentIn (eN9 false t₀ qYw qYx) hCM
    rwa [← connectedComponentIn_eq (az2 false t₀ qYw (qYx.trans_le aSk)).2] at hsub
  have hCB : C ⊆ B := aaU3.trans hcover
  let L : Set X := (fun z : B => (H.symm z : X)) '' (Subtype.val ⁻¹' C)
  have aaU4 : IsPreconnected (Subtype.val ⁻¹' C : Set B) := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    simpa only [Subtype.image_preimage_coe,inter_eq_right.mpr hCB] using hC
  have hL : IsPreconnected L := aaU4.image _
    (continuous_subtype_val.comp H.symm.continuous).continuousOn
  have hLV : L ⊆ f ⁻¹' V := by
    rintro x ⟨z,hz,rfl⟩
    change f (H.symm z) ∈ V
    rw [hH,H.apply_symm_apply]
    exact hCV hz
  have qYy (b : Bool) (t : unitInterval) (ht : 0 < (t : ℝ)) (hte : (t : ℝ) < e) :
      η b t ∈ L := by
    have htD := (az2 b t ht (hte.trans_le aSk)).1
    refine ⟨H ⟨η b t,htD⟩,?_,?_⟩
    · change (H ⟨η b t,htD⟩ : Y) ∈ C
      rw [← hH]
      exact eN9 b t ht hte
    · exact congrArg Subtype.val (H.symm_apply_apply _)
  exact ⟨L,hL,hLV,
    qYz (η false) he (aSk.trans (by norm_num)) (qYy false),
    qYz (η true) he (aSk.trans (by norm_num)) (qYy true)⟩
end PoincareMT.aY.aeQ
end
section
open Set
namespace PoincareMT.aY.acr
theorem m83
    {X : Type*} [Qd X] {S U : Set X} (hSU : S ⊆ U)
    (D : C(unitInterval × X, X)) (hzero : ∀ x, D (0, x) = x)
    (hS : ∀ t, MapsTo (fun x => D (t, x)) S S)
    (hU : ∀ t, MapsTo (fun x => D (t, x)) U U)
    (j6 : MapsTo (fun x => D (1, x)) U S) :
    ∃ E : ContinuousMap.HomotopyEquiv S U, E.toFun = ContinuousMap.inclusion hSU := by
  let i : C(S, U) := ContinuousMap.inclusion hSU
  let r : C(U, S) := ⟨fun x => ⟨D (1, x), j6 x.property⟩,
    (D.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  let HS : (ContinuousMap.id S).Homotopy (r.comp i) := {
    toFun := fun z => ⟨D (z.1, z.2), hS z.1 z.2.property⟩
    continuous_toFun := (D.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun x => Subtype.ext (hzero x)
    map_one_left := fun _ => rfl }
  let HU : (ContinuousMap.id U).Homotopy (i.comp r) := {
    toFun := fun z => ⟨D (z.1, z.2), hU z.1 z.2.property⟩
    continuous_toFun := (D.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun x => Subtype.ext (hzero x)
    map_one_left := fun _ => rfl }
  exact ⟨⟨i, r, ⟨HS.symm⟩, ⟨HU.symm⟩⟩, rfl⟩
theorem gc5
    {X Y : Type*} [Qd X] [Qd Y]
    [PathConnectedSpace X] (E : ContinuousMap.HomotopyEquiv X Y) :
    PathConnectedSpace Y := by
  classical
  let H := E.right_inv.some
  refine ⟨Nonempty.map E inferInstance, fun x y => ?_⟩
  exact ⟨(H.evalAt x).symm.trans
    (((PathConnectedSpace.somePath (E.invFun x) (E.invFun y)).map E.continuous).trans
      (H.evalAt y))⟩
end PoincareMT.aY.acr
end
section
open Set
namespace AffineMap
variable {E F : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qb F] [Qe ℝ F]
theorem rz3 (f : E →ᵃ[ℝ] F) (s : Set E)
    (hf : InjOn f (affineSpan ℝ s)) :
    intrinsicInterior ℝ (f '' s) = f '' intrinsicInterior ℝ s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let A := affineSpan ℝ s
  let B := affineSpan ℝ (f '' s)
  let : Nonempty A := ⟨⟨hs.choose, subset_affineSpan ℝ s hs.choose_spec⟩⟩
  let : Nonempty B := ⟨⟨f hs.choose,
    subset_affineSpan ℝ (f '' s) (mem_image_of_mem f hs.choose_spec)⟩⟩
  have hmap : A.map f = B := AffineSubspace.map_span f s
  let g : A →ᵃ[ℝ] B := f.restrict hmap.le
  have hginj : Function.Injective g := by
    intro x y hxy
    exact Subtype.ext (hf x.property y.property (congrArg Subtype.val hxy))
  let e : A ≃ᵃ[ℝ] B := AffineEquiv.ofBijective
    ⟨hginj, AffineMap.restrict.surjective f hmap⟩
  let h := e.toContinuousAffineEquiv.toHomeomorph
  have hpre : h '' (Subtype.val ⁻¹' s : Set A) =
      (Subtype.val ⁻¹' (f '' s) : Set B) := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := hy
      refine ⟨⟨x, subset_affineSpan ℝ s hx⟩, hx, ?_⟩
      exact Subtype.ext hxy
  change Subtype.val '' interior (Subtype.val ⁻¹' (f '' s) : Set B) =
    f '' (Subtype.val '' interior (Subtype.val ⁻¹' s : Set A))
  rw [← hpre, ← h.image_interior, image_image, image_image]
  rfl
end AffineMap
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Qh E]
theorem acEd
    (K : SimplicialComplex ℝ E) {T U : Finset E}
    (hTf : T ∈ K.faces) (hUf : U ∈ K.faces)
    (hT : T.card = 3) (hU : U.card = 3) (hne : T ≠ U)
    {x y : E}
    (hxT : x ∈ convexHull ℝ (T : Set E))
    (hxU : x ∈ convexHull ℝ (U : Set E))
    (hyT : y ∈ convexHull ℝ (T : Set E))
    (hyU : y ∈ convexHull ℝ (U : Set E)) (hxy : x ≠ y) :
    ∃ a b c d : E, a ≠ b ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧
      T = ({a, b, c} : Finset E) ∧ U = ({a, b, d} : Finset E) ∧
      x ∈ segment ℝ a b ∧ y ∈ segment ℝ a b := by
  classical
  have hx : x ∈ convexHull ℝ ((T ∩ U : Finset E) : Set E) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hTf hUf]
    exact ⟨hxT, hxU⟩
  have hy : y ∈ convexHull ℝ ((T ∩ U : Finset E) : Set E) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hTf hUf]
    exact ⟨hyT, hyU⟩
  have hpos : 0 < (T ∩ U).card := by
    by_contra hzero
    have hz : (T ∩ U).card = 0 := by omega
    have hempty : (T ∩ U : Finset E) = ∅ := by simpa using hz
    rw [hempty, Finset.coe_empty, convexHull_empty] at hx
    exact hx.elim
  have afBA : 2 ≤ (T ∩ U).card := by
    by_contra hlt
    have hcard : (T ∩ U).card = 1 := by omega
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
    have hxz : x = z := by
      have : x ∈ convexHull ℝ ({z} : Set E) := by simpa [hz] using hx
      simpa [convexHull_singleton, mem_singleton_iff] using this
    have hyz : y = z := by
      have : y ∈ convexHull ℝ ({z} : Set E) := by simpa [hz] using hy
      simpa [convexHull_singleton, mem_singleton_iff] using this
    exact hxy (hxz.trans hyz.symm)
  have acEe : T ∩ U ≠ T := by
    intro h
    apply hne
    exact Finset.eq_of_subset_of_card_le
      (h ▸ Finset.inter_subset_right) (by omega)
  have afBB : (T ∩ U).card < T.card := by
    exact Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, acEe⟩)
  have hinter : (T ∩ U).card = 2 := by omega
  obtain ⟨a, b, hab, hab'⟩ := Finset.card_eq_two.mp hinter
  have hpT : ({a, b} : Finset E) ⊆ T := by
    rw [← hab']
    exact Finset.inter_subset_left
  have hpU : ({a, b} : Finset E) ⊆ U := by
    rw [← hab']
    exact Finset.inter_subset_right
  obtain ⟨c, hc, hTc⟩ := Finset.exists_eq_insert_iff.mpr
    ⟨hpT, by simp [hT, hab]⟩
  obtain ⟨d, hd, hUd⟩ := Finset.exists_eq_insert_iff.mpr
    ⟨hpU, by simp [hU, hab]⟩
  have hca : c ≠ a := by intro h; exact hc (h ▸ Finset.mem_insert_self _ _)
  have hcb : c ≠ b := by intro h; exact hc (h ▸ Finset.mem_insert_of_mem (by simp))
  have hda : d ≠ a := by intro h; exact hd (h ▸ Finset.mem_insert_self _ _)
  have hdb : d ≠ b := by intro h; exact hd (h ▸ Finset.mem_insert_of_mem (by simp))
  refine ⟨a, b, c, d, hab, hca, hcb, hda, hdb, ?_, ?_, ?_, ?_⟩
  · rw [hTc.symm]
    ext z
    simp [or_comm, or_left_comm, or_assoc]
  · rw [hUd.symm]
    ext z
    simp [or_comm, or_left_comm, or_assoc]
  · rw [← convexHull_pair]
    simpa [hab'] using hx
  · rw [← convexHull_pair]
    simpa [hab'] using hy
end Geometry.SimplicialComplex
end
section
open Set Metric Topology
open scoped OnePoint
namespace cxa
variable {E X : Type*} [Qb E] [Qe ℝ E] [ProperSpace E]
  [Qd X] [CompactSpace X] [T2Space X]
theorem absj [Nonempty (sphere (0 : E) 1)]
    (e : Qc (sphere (0 : E) 1 × Ioo (-1 : ℝ) 1) X)
    (hes : e.source = univ) {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hdis : Disjoint A B)
    (hcover : A ∪ range (a4W e hes) ∪ B = univ)
    (bVa : ∀ z, a4W e hes z ∈ A ↔ (z.2 : ℝ) = -1)
    (dZK : ∀ z, a4W e hes z ∈ B ↔ (z.2 : ℝ) = 1) :
    ∃ q : C(X, OnePoint E), Function.Surjective q ∧
      (∀ x ∈ A, q x = ((0 : E) : OnePoint E)) ∧
      (∀ x ∈ B, q x = ∞) ∧
      ∀ z, q (a4W e hes z) = bux z := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB.isCompact
  let : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  let Z := A ⊕ ((sphere (0 : E) 1 × Icc (-1 : ℝ) 1) ⊕ B)
  let F : C(Z, X) :=
    ⟨Sum.elim Subtype.val (Sum.elim (a4W e hes) Subtype.val),
      continuous_subtype_val.sumElim
        ((a4W e hes).continuous.sumElim continuous_subtype_val)⟩
  let L : C(Z, OnePoint E) :=
    ⟨Sum.elim (fun _ => ((0 : E) : OnePoint E))
        (Sum.elim bux (fun _ => ∞)),
      continuous_const.sumElim (abqE.sumElim continuous_const)⟩
  have hF : Function.Surjective F := by
    intro x
    have hx : x ∈ A ∪ range (a4W e hes) ∪ B :=
      hcover.symm.subset (mem_univ x)
    rcases hx with (hx | ⟨z, rfl⟩) | hx
    · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
    · exact ⟨Sum.inr (Sum.inl z), rfl⟩
    · exact ⟨Sum.inr (Sum.inr ⟨x, hx⟩), rfl⟩
  have xg : Function.FactorsThrough L F := by
    intro x y hxy
    rcases x with a | (z | b) <;> rcases y with a' | (w | b')
    · rfl
    · change (a : X) = a4W e hes w at hxy
      change ((0 : E) : OnePoint E) = bux w
      apply ((eDU w).mpr ((bVa w).mp ?_)).symm
      rw [← hxy]
      exact a.property
    · change (a : X) = (b' : X) at hxy
      have hb : (a : X) ∈ B := by rw [hxy]; exact b'.property
      exact False.elim (Set.disjoint_left.mp hdis a.property hb)
    · change a4W e hes z = (a' : X) at hxy
      change bux z = ((0 : E) : OnePoint E)
      apply (eDU z).mpr ((bVa z).mp ?_)
      rw [hxy]
      exact a'.property
    · change a4W e hes z = a4W e hes w at hxy
      exact congrArg bux (abrx e hes hxy)
    · change a4W e hes z = (b' : X) at hxy
      change bux z = ∞
      apply (eDV z).mpr ((dZK z).mp ?_)
      rw [hxy]
      exact b'.property
    · change (b : X) = (a' : X) at hxy
      have ha : (b : X) ∈ A := by rw [hxy]; exact a'.property
      exact False.elim (Set.disjoint_left.mp hdis ha b.property)
    · change (b : X) = a4W e hes w at hxy
      change ∞ = bux w
      apply ((eDV w).mpr ((dZK w).mp ?_)).symm
      rw [← hxy]
      exact b.property
    · rfl
  have hquot := F.continuous.isClosedMap.isQuotientMap F.continuous hF
  let q : C(X, OnePoint E) := hquot.lift L xg
  have hqF (z : Z) : q (F z) = L z :=
    congrArg (fun g : C(Z, OnePoint E) => g z) (hquot.lift_comp L xg)
  have hqC (z : sphere (0 : E) 1 × Icc (-1 : ℝ) 1) :
      q (a4W e hes z) = bux z := hqF (Sum.inr (Sum.inl z))
  refine ⟨q, ?_, ?_, ?_, hqC⟩
  · intro y
    obtain ⟨z, hz⟩ := absX y
    exact ⟨a4W e hes z, (hqC z).trans hz⟩
  · intro x hx
    exact hqF (Sum.inl ⟨x, hx⟩)
  · intro x hx
    exact hqF (Sum.inr (Sum.inr ⟨x, hx⟩))
end cxa
end
section
open Set Topology
namespace ContinuousMap
variable {E X Y : Type*} [Qb E] [Qe ℝ E] [ProperSpace E]
  [Infinite E] [Qd X] [T2Space X] [RegularSpace X] [CompactSpace X]
  [Qd Y] [T2Space Y] [RegularSpace Y]
theorem rdc (q : C(X, Y))
    (hq : Function.Surjective q) (a b : Y) (hab : a ≠ b)
    (abD : ∀ x y, q x = q y ↔ x = y ∨
      (q x = a ∧ q y = a) ∨ (q x = b ∧ q y = b))
    (p : X) (hpa : q p ≠ a) (hpb : q p ≠ b)
    (C : Qc X E) (hCs : C.source = {p}ᶜ) (hCt : C.target = univ)
    (D : Qc Y E) (hDs : D.source = {q p}ᶜ) (hDt : D.target = univ)
    {U : Set X} (hU : IsOpen U) (hBU : q ⁻¹' {b} ⊆ U) :
    ∃ K : Set X, Ql K ∧ q ⁻¹' {b} ⊆ interior K ∧ K ⊆ U ∧
      aPk E K (frontier K) := by
  let T : Set Y := {q p}ᶜ
  let N : Set X := q ⁻¹' T
  have hT : IsOpen T := isClosed_singleton.isOpen_compl
  have hN : IsOpen N := hT.preimage q.continuous
  have bNh : N = {p}ᶜ := by
    ext x
    change (q x ≠ q p) ↔ x ≠ p
    constructor
    · intro hx hxp
      exact hx (congrArg q hxp)
    · intro hx he
      rcases (abD x p).mp he with hxp | hA | hB
      · exact hx hxp
      · exact hpa hA.2
      · exact hpb hB.2
  have hAN : q ⁻¹' {a} ⊆ N := by
    intro x hx he
    exact hpa (he.symm.trans hx)
  have hBN : q ⁻¹' {b} ⊆ N := by
    intro x hx he
    exact hpb (he.symm.trans hx)
  let aT : T := ⟨a, hpa.symm⟩
  let bT : T := ⟨b, hpb.symm⟩
  let qN : C(N, T) := q.restrictPreimage T
  have hqN : IsQuotientMap qN :=
    (q.continuous.isClosedMap.isQuotientMap q.continuous hq).restrictPreimage_isOpen hT
  have habT : aT ≠ bT := fun he => hab (congrArg Subtype.val he)
  have abs4 (x y : N) : qN x = qN y ↔ x = y ∨
      (qN x = aT ∧ qN y = aT) ∨ (qN x = bT ∧ qN y = bT) := by
    simp only [Subtype.ext_iff]
    change (q (x : X) = q (y : X)) ↔ (x : X) = (y : X) ∨
      (q (x : X) = a ∧ q (y : X) = a) ∨ (q (x : X) = b ∧ q (y : X) = b)
    exact abD (x : X) (y : X)
  have abs5 : q ⁻¹' {a} ⊆ range (Subtype.val : N → X) := by
    intro x hx
    exact ⟨⟨x, hAN hx⟩, rfl⟩
  have abs6 : q ⁻¹' {b} ⊆ range (Subtype.val : N → X) := by
    intro x hx
    exact ⟨⟨x, hBN hx⟩, rfl⟩
  have duL : qN ⁻¹' {aT} = (Subtype.val : N → X) ⁻¹' (q ⁻¹' {a}) := by
    ext x
    exact Subtype.ext_iff
  have cWr : qN ⁻¹' {bT} = (Subtype.val : N → X) ⁻¹' (q ⁻¹' {b}) := by
    ext x
    exact Subtype.ext_iff
  have hAc : Ql (qN ⁻¹' {aT}) := by
    rw [duL]
    exact IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
      (isClosed_singleton.preimage q.continuous).isCompact abs5
  have hBc : Ql (qN ⁻¹' {bT}) := by
    rw [cWr]
    exact IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
      (isClosed_singleton.preimage q.continuous).isCompact abs6
  let CN : N ≃ₜ E :=
    ((Homeomorph.setCongr (bNh.trans hCs.symm)).trans C.toHomeomorphSourceTarget).trans
      ((Homeomorph.setCongr hCt).trans (Homeomorph.Set.univ E))
  let DT : T ≃ₜ E :=
    ((Homeomorph.setCongr hDs.symm).trans D.toHomeomorphSourceTarget).trans
      ((Homeomorph.setCongr hDt).trans (Homeomorph.Set.univ E))
  have hUN : IsOpen ((Subtype.val : N → X) ⁻¹' U) := hU.preimage continuous_subtype_val
  have hBUN : qN ⁻¹' {bT} ⊆ (Subtype.val : N → X) ⁻¹' U := by
    intro x hx
    exact hBU (congrArg Subtype.val hx)
  obtain ⟨K, hK, hBK, hKU, ga9⟩ := qN.abs8
    hqN aT bT habT abs4 hAc hBc CN.toOpenPartialHomeomorph rfl rfl
      DT.toOpenPartialHomeomorph rfl rfl hUN hBUN
  obtain ⟨xb, hxb⟩ := hq b
  let : Nonempty N := ⟨⟨xb, hBN hxb⟩⟩
  let L : Qc N X :=
    hN.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  have hLs : L.source = univ := rfl
  have rdl (x : N) : x ∈ L.source := hLs.symm ▸ mem_univ x
  obtain ⟨hLK, abs9⟩ := L.m0r hK (fun x _ => rdl x) ga9
  have hLI : IsOpen (L '' interior K) :=
    L.isOpen_image_of_subset_source isOpen_interior (fun x _ => rdl x)
  have hLIK : L '' interior K ⊆ interior (L '' K) :=
    interior_maximal (image_mono interior_subset) hLI
  refine ⟨L '' K, hLK, ?_, ?_, abs9⟩
  · intro x hx
    let xN : N := ⟨x, hBN hx⟩
    have hxK : xN ∈ interior K := hBK (Subtype.ext hx)
    exact hLIK ⟨xN, hxK, rfl⟩
  · rintro x ⟨y, hy, rfl⟩
    exact hKU hy
end ContinuousMap
end
section
open Set
namespace Homeomorph
variable {X Y E : Type*} [MetricSpace X] [CompactSpace X]
  [Qd Y] [T2Space Y]
  [Qb E] [Qe ℝ E] [ProperSpace E]
theorem absg
    (K L : ℕ → Set X) (hK : ∀ n, Ql (K n)) (hL : ∀ n, Ql (L n))
    (iV2 : ∀ n, K (n + 1) ⊆ interior (K n))
    (iV3 : ∀ n, L (n + 1) ⊆ interior (L n))
    (f71 : ∀ n, aPk E (K n) (frontier (K n)))
    (f9X : ∀ n, aPk E (L n) (frontier (L n)))
    (hdis : Disjoint (K 0) (L 0)) (f : C(X, Y)) (hf : Function.Surjective f)
    (abD : ∀ x y, f x = f y ↔ x = y ∨
      ((x ∈ ⋂ n, K n) ∧ (y ∈ ⋂ n, K n)) ∨ ((x ∈ ⋂ n, L n) ∧ (y ∈ ⋂ n, L n)))
    {D P : Set X} {C B : Set Y} (hKD : K 0 ⊆ D) (hLD : L 0 ⊆ Dᶜ)
    (hP : P ⊆ (interior (K 0) ∪ interior (L 0))ᶜ)
    (hmark : ∀ x, f x ∈ B ↔ x ∈ P) (wD : ∀ x, f x ∈ C ↔ x ∈ D) :
    ∃ H : X ≃ₜ Y, EqOn H f P ∧ (∀ x, H x ∈ B ↔ x ∈ P) ∧
      ∀ x, H x ∈ C ↔ x ∈ D := by
  classical
  obtain ⟨gA, hgA, m0x, klU⟩ :=
    rcK K hK iV2 f71
  obtain ⟨gB, hgB, rdA, eZX⟩ :=
    rcK L hL iV3 f9X
  have hgAD : ∀ x, gA x ∈ D ↔ x ∈ D :=
    Function.rdm gA
      ((iInter_subset K 0).trans hKD) m0x (by
        intro x hx
        exact klU (fun hxK => hx (hKD (interior_subset hxK))))
  have abtw : ∀ x, gB x ∈ Dᶜ ↔ x ∈ Dᶜ :=
    Function.rdm gB
      ((iInter_subset L 0).trans hLD) rdA (by
        intro x hx
        exact eZX (fun hxL => hx (hLD (interior_subset hxL))))
  have hgBD (x : X) : gB x ∈ D ↔ x ∈ D := not_iff_not.mp (abtw x)
  have hBA : (⋂ n, L n) ⊆ (interior (K 0))ᶜ := by
    intro x hx hxK
    exact Set.disjoint_left.mp hdis (interior_subset hxK) (mem_iInter.mp hx 0)
  have hAB : Disjoint (⋂ n, K n) (⋂ n, L n) :=
    hdis.mono (iInter_subset K 0) (iInter_subset L 0)
  have cWr (x : X) : gA x ∈ ⋂ n, L n ↔ x ∈ ⋂ n, L n := by
    constructor
    · intro hx
      have heq : gA x = gA (gA x) := (klU (hBA hx)).symm
      rcases (m0x x (gA x)).mp heq with hxx | ⟨_, hyA⟩
      · exact hxx.symm ▸ hx
      · exact False.elim (Set.disjoint_left.mp hAB hyA hx)
    · intro hx
      rwa [klU (hBA hx)]
  let g : C(X, X) := gB.comp gA
  have hg : Function.Surjective g := hgB.comp hgA
  have hgD (x : X) : g x ∈ D ↔ x ∈ D := (hgBD (gA x)).trans (hgAD x)
  have e3M (x y : X) : g x = g y ↔ x = y ∨
      ((x ∈ ⋂ n, K n) ∧ (y ∈ ⋂ n, K n)) ∨ ((x ∈ ⋂ n, L n) ∧ (y ∈ ⋂ n, L n)) := by
    change gB (gA x) = gB (gA y) ↔ _
    rw [rdA, m0x, cWr, cWr]
    exact or_assoc
  have hqg := g.continuous.isClosedMap.isQuotientMap g.continuous hg
  have hqf := f.continuous.isClosedMap.isQuotientMap f.continuous hf
  obtain ⟨H, hHg⟩ := hqg.m0y hqf
    (fun x y => (e3M x y).trans (abD x y).symm)
  have hH : EqOn H f P := by
    intro x hx
    have cdc : x ∉ interior (K 0) := fun h => hP hx (Or.inl h)
    have f6C : x ∉ interior (L 0) := fun h => hP hx (Or.inr h)
    have a5W : g x = x := by
      change gB (gA x) = x
      calc
        gB (gA x) = gB x := congrArg gB (klU cdc)
        _ = x := eZX f6C
    have heq := hHg x
    rwa [a5W] at heq
  refine ⟨H, hH, H.abq4 hf hH hmark, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := hg y
  rw [hHg x, wD x, hgD x]
end Homeomorph
end
section
open Set NormedSpace
namespace PoincareMT.aY.Smoothing
variable {n : ℕ}
noncomputable def a9I (v : (bbA n).cjq ℂ)
    (i : Fin (n + 3)) : Circle :=
  ⟨v.val.val i, mem_sphere_zero_iff_norm.mpr (v.property i)⟩
noncomputable def bHi (v : (bbA n).cjq ℂ)
    (i : Fin (n + 3)) : ℝ :=
  Circle.gcF (a9I v i) (a9I v (i + 1))
theorem abUk (v : (bbA n).cjq ℂ)
    (i : Fin (n + 3)) : LinearIndependent ℝ
      ((↑) : ↥({(a9I v i : ℂ), (a9I v (i + 1) : ℂ)} : Set ℂ) → ℂ) := by
  have hs : ({i, i + 1} : Finset (Fin (n + 3))) ∈ (bbA n).faces :=
    ⟨by simp, i, Finset.Subset.refl _⟩
  have h := v.val.property.abUl hs
  rw [show (({i, i + 1} : Finset (Fin (n + 3))) : Set (Fin (n + 3))) =
    {i, i + 1} from Finset.coe_pair, image_pair] at h
  exact h
theorem gcG (v : (bbA n).cjq ℂ)
    (i : Fin (n + 3)) : bHi v i ∈ Ioo (-Real.pi) Real.pi :=
  ⟨Circle.abUm _ _,
    Circle.abUn (abUk v i)⟩
theorem m7G
    (v : (bbA n).cjq ℂ) (i k : Fin (n + 3)) :
    (a9I v k : ℂ) ∈ NormedSpace.normalize ''
      segment ℝ (a9I v i : ℂ) (a9I v (i + 1)) ↔ k = i ∨ k = i + 1 := by
  have hs : ({i, i + 1} : Finset (Fin (n + 3))) ∈ (bbA n).faces :=
    ⟨by simp, i, Finset.Subset.refl _⟩
  have h := v.val.property.abUo hs k
  simpa only [Finset.coe_pair, image_pair, convexHull_pair, Finset.mem_insert,
    Finset.mem_singleton, normalize_eq_self_of_norm_eq_one (v.property k), a9I] using h
private theorem rnj (i : Fin (n + 3)) : i + 1 ≠ i := by
  intro h
  have hzero : (1 : Fin (n + 3)) = 0 := add_left_cancel (h.trans (add_zero i).symm)
  have hv := congrArg Fin.val hzero
  simp only [Fin.val_one, Fin.val_zero] at hv
  omega
private theorem rnk (i : Fin (n + 3)) : i + 1 + 1 ≠ i := by
  intro h
  have hzero : (1 : Fin (n + 3)) + 1 = 0 := by
    apply add_left_cancel (a := i)
    simpa only [add_assoc, add_zero] using h
  have hv := congrArg Fin.val hzero
  simp only [Fin.val_add, Fin.val_one, Fin.val_zero] at hv
  rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < n + 3)] at hv
  omega
theorem abUp (v : (bbA n).cjq ℂ)
    (i : Fin (n + 3)) (hi : 0 < bHi v i) : 0 < bHi v (i + 1) := by
  let a := Complex.arg (a9I v i)
  let b := a + bHi v i
  let c := b + bHi v (i + 1)
  have hea : Circle.exp a = a9I v i := Circle.exp_arg _
  have heb : Circle.exp b = a9I v (i + 1) := by
    dsimp only [b]
    rw [Circle.exp_add, hea]
    exact Circle.iZt _ _
  have hec : Circle.exp c = a9I v (i + 1 + 1) := by
    dsimp only [c]
    rw [Circle.exp_add, heb]
    exact Circle.iZt _ _
  have hc : (Circle.exp c : ℂ) ∉ NormedSpace.normalize ''
      segment ℝ (Circle.exp a : ℂ) (Circle.exp b) := by
    rw [hea, heb, hec, m7G]
    exact fun h => h.elim (rnk i) (rnj (i + 1))
  have ha : (Circle.exp a : ℂ) ∉ NormedSpace.normalize ''
      segment ℝ (Circle.exp b : ℂ) (Circle.exp c) := by
    rw [hea, heb, hec, m7G]
    exact fun h => h.elim (Ne.symm (rnj i)) (Ne.symm (rnk i))
  have hbc := Complex.abUq
    (a := a) (b := b) (c := c) (by dsimp [b]; linarith)
    (by dsimp [b]; linarith [(gcG v i).2])
    (by dsimp [c]; linarith [(gcG v (i + 1)).1]) hc ha
  dsimp only [c] at hbc
  linarith
theorem rnl (v : (bbA n).cjq ℂ)
    {theta : ℝ} (lX : theta ∈ Ioo (0 : ℝ) Real.pi)
    (hzero : a9I v 0 = 1) (hone : a9I v 1 = Circle.exp theta) :
    bHi v 0 = theta := by
  change Complex.arg ((a9I v (0 + 1) / a9I v 0 : Circle) : ℂ) = theta
  rw [zero_add, hzero, hone, div_one]
  exact Circle.arg_exp (by linarith [Real.pi_pos, lX.1]) lX.2.le
theorem m7H (v : (bbA n).cjq ℂ)
    {theta : ℝ} (lX : theta ∈ Ioo (0 : ℝ) Real.pi)
    (hzero : a9I v 0 = 1) (hone : a9I v 1 = Circle.exp theta)
    (i : Fin (n + 3)) : 0 < bHi v i := by
  induction i using Fin.induction with
  | zero => rw [rnl v lX hzero hone]; exact lX.1
  | succ i ih =>
      have h := abUp v i.castSucc ih
      simpa only [Fin.coeSucc_eq_succ] using h
end PoincareMT.aY.Smoothing
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem abPC [Qh E]
    (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) (hK : K.faces.Finite) {q : E} (hq : q ∈ K.vertices)
    (hAq : A q = 0) (hzero : ∀ v ∈ K.vertices, A v = 0 → v = q)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2) :
    ∃ (m : ℕ) (n : Fin m → ℕ) (P : ∀ i, Polygon E (n i + 3)),
      (∀ i, Function.Injective (P i) ∧ (P i).vH) ∧
      K.space ∩ {x | A x = 0} = {q} ∪ ⋃ i, (P i).boundary ℝ ∧
      Pairwise (fun i j => (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ {q}) ∧
      (aJW (fun i => (P i).boundary ℝ) = 0 →
        ((K.du9 A q).neighborSet none).ncard = 0 ∨
          ((K.du9 A q).neighborSet none).ncard = 2) := by
  classical
  let := (K.rma A hK).fintype
  have hco : ∀ e ∈ K.faces, A.aJR e →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2 :=
    fun e he heA => k9 e he (AffineMap.aJR.card A heA)
  obtain ⟨m, n, P, hP, hcover, hpair, hcycles⟩ :=
    (K.du9 A q).abPD
      (K.dJT A q) none
      (by
        intro v hv
        cases v with
        | none => exact (hv rfl).elim
        | some e => exact K.rmb A hAq hzero hco e)
      (K.abPE A hK hAq hzero hco)
      (K.abPF A hq)
      (fun {_ _ _ _} hab hcd => K.abPG A hAq hab hcd)
  refine ⟨m, n, P, hP, ?_, hpair, ?_⟩
  · rw [K.abPH A hq hAq hzero hpure, hcover]
  · intro hz
    exact (hcycles ((gbP _).mp hz)).abPI none
theorem rhM (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) (hK : K.faces.Finite) {q : E} (hq : q ∈ K.vertices)
    (hAq : A q = 0) (hzero : ∀ v ∈ K.vertices, A v = 0 → v = q)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2) :
    ∃ (m : ℕ) (n : Fin m → ℕ) (P : ∀ i, Polygon E (n i + 3)),
      (∀ i, Function.Injective (P i) ∧ (P i).vH) ∧
      K.space ∩ {x | A x = 0} = {q} ∪ ⋃ i, (P i).boundary ℝ ∧
      Pairwise (fun i j => (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ {q}) := by
  classical
  obtain ⟨m, n, P, hP, hcover, hpair, _⟩ :=
    K.abPC A hK hq hAq hzero hpure k9
  exact ⟨m, n, P, hP, hcover, hpair⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.afP
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem riF
    (K : SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    (hcard : s.card = Module.finrank ℝ E + 1)
    (a : E →ᵃ[ℝ] E) (ha : InjOn a (convexHull ℝ (s : Set E))) :
    ∃ A : E ≃ᵃ[ℝ] E, A.toAffineMap = a := by
  classical
  let b := (K.indep hs).bY5 hcard
  have hspan : affineSpan ℝ (s : Set E) = ⊤ := by
    simpa only [b, AffineIndependent.iZh] using b.tot
  have hsne : (s : Set E).Nonempty := by
    exact Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega))
  have hinj := a.bYI
    (convex_convexHull ℝ _) hsne.convexHull ha
  rw [affineSpan_convexHull, hspan] at hinj
  have kL : Function.Injective a := fun x y h => hinj (by trivial) (by trivial) h
  have hl : Function.Injective a.linear := a.linear_injective_iff.mpr kL
  have hb : Function.Bijective a := a.linear_bijective_iff.mp
    ⟨hl, LinearMap.injective_iff_surjective.mp hl⟩
  exact ⟨AffineEquiv.ofBijective hb, rfl⟩
theorem abQw
    (K : SimplicialComplex ℝ E) (hdim : 0 < Module.finrank ℝ E)
    {s t u : Finset E} (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (hscard : s.card = Module.finrank ℝ E)
    (htcard : t.card = Module.finrank ℝ E + 1)
    (hucard : u.card = Module.finrank ℝ E + 1)
    (hst : s ⊆ t) (hsu : s ⊆ u) (htu : t ≠ u)
    {f : E → E} (hf : InjOn f K.space)
    (A B : E ≃ᵃ[ℝ] E)
    (hA : EqOn A f (convexHull ℝ (t : Set E)))
    (hB : EqOn B f (convexHull ℝ (u : Set E))) :
    0 < LinearMap.det (A.linear : E →ₗ[ℝ] E) *
      LinearMap.det (B.linear : E →ₗ[ℝ] E) := by
  classical
  obtain ⟨p, hps, hpt⟩ := Finset.exists_eq_insert_iff.mpr
    (And.intro hst (show s.card + 1 = t.card by omega))
  obtain ⟨q, hqs, hqu⟩ := Finset.exists_eq_insert_iff.mpr
    (And.intro hsu (show s.card + 1 = u.card by omega))
  have hpq : p ≠ q := by
    intro he
    apply htu
    rw [← hpt, ← hqu, he]
  have hpmem : p ∈ t := by rw [← hpt]; exact Finset.mem_insert_self p s
  let i : t := ⟨p, hpmem⟩
  let b := (K.indep ht).bY5 htcard
  have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r, hrs⟩ := hsne
  let j : t := ⟨r, hst hrs⟩
  have hij : i ≠ j := by
    intro h
    have hpr : p = r := congrArg Subtype.val h
    exact hps (hpr.symm ▸ hrs)
  have aNM : b '' {k : t | k ≠ i} = (s : Set E) := by
    ext y
    constructor
    · rintro ⟨k, hk, rfl⟩
      change (k : E) ∈ s
      have hkp : (k : E) ≠ p := fun h => hk (Subtype.ext h)
      have hkt := (Finset.ext_iff.mp hpt (k : E)).mpr k.property
      exact (Finset.mem_insert.mp hkt).resolve_left hkp
    · intro hy
      refine ⟨⟨y, hst hy⟩, ?_, rfl⟩
      intro h
      have he : y = p := congrArg Subtype.val h
      exact hps (he ▸ (show y ∈ s from hy))
  have hrange : range b = (t : Set E) :=
    (K.indep ht).iZh htcard
  have bxN : range (Function.update b i q) = (u : Set E) := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      by_cases hki : k = i
      · subst k
        rw [Function.update_self, ← hqu]
        exact Finset.mem_insert_self q s
      · rw [Function.update_of_ne hki]
        have hks : b k ∈ (s : Set E) := by
          rw [← aNM]
          exact mem_image_of_mem b hki
        exact hsu hks
    · intro hy
      rw [← hqu] at hy
      rcases Finset.mem_insert.mp hy with he | hys
      · exact ⟨i, by simpa only [Function.update_self] using he.symm⟩
      · change y ∈ (s : Set E) at hys
        rw [← aNM] at hys
        obtain ⟨k, hk, rfl⟩ := hys
        exact ⟨k, Function.update_of_ne hk q b⟩
  have rmk : affineSpan ℝ (u : Set E) = ⊤ := by
    simpa using ((K.indep hu).bY5 hucard).tot
  have kL : affineSpan ℝ (range (Function.update b i q)) = ⊤ := by
    rw [bxN]
    exact rmk
  have abQx : t ∩ u = s := by
    ext y
    simp only [← hpt, ← hqu, Finset.mem_inter, Finset.mem_insert]
    aesop
  obtain ⟨x, hxs⟩ := Set.Nonempty.intrinsicInterior
    (convex_convexHull ℝ (s : Set E)) (Finset.coe_nonempty.mpr ⟨r, hrs⟩).convexHull
  have aIa : x ∈ intrinsicInterior ℝ (convexHull ℝ (b '' {k : t | k ≠ i})) := by
    rwa [aNM]
  have hxi : b.coord i x = 0 := b.gcs
    (s := {k : t | k ≠ i}) (by simp)
    (convexHull_subset_affineSpan _ (intrinsicInterior_subset aIa))
  have hxpos : ∀ k, k ≠ i → 0 < b.coord k x := fun k hk =>
    b.m6U aIa hk
  have agh (y : E) (hy : y ∈ convexHull ℝ (t : Set E) ∩
      convexHull ℝ (u : Set E)) : b.coord i y = 0 := by
    have hys := K.inter_subset_convexHull ht hu hy
    rw [← Finset.coe_inter, abQx, ← aNM] at hys
    exact b.gcs (s := {k : t | k ≠ i}) (by simp)
      (convexHull_subset_affineSpan _ hys)
  have dxX : b.coord i q < 0 :=
    b.m6V i q x
      (b.m6W i q kL) hxi hxpos
      (fun y hy => agh y (by simpa only [hrange, bxN] using hy))
  have hagree (k : t) (hk : k ≠ i) : B (b k) = A (b k) := by
    have hks : b k ∈ (s : Set E) := by rw [← aNM]; exact mem_image_of_mem b hk
    exact (hB (subset_convexHull ℝ _ (hsu hks))).trans
      (hA (subset_convexHull ℝ _ (hst hks))).symm
  let C : E ≃ᵃ[ℝ] E := B.trans A.symm
  have bM2 (k : t) (hk : k ≠ i) : C (b k) = b k := by
    change A.symm (B (b k)) = b k
    rw [hagree k hk, A.symm_apply_apply]
  have rml : range (Function.update b i (C q)) = C '' (u : Set E) := by
    rw [← bxN, ← range_comp]
    congr 1
    funext k
    by_cases hki : k = i
    · subst k
      simp only [Function.update_self, Function.comp_apply]
    · simp only [Function.update_of_ne hki, Function.comp_apply, bM2 k hki]
  have abQy : affineSpan ℝ (range (Function.update b i (C q))) = ⊤ := by
    rw [rml]
    exact C.toAffineMap.span_eq_top_of_surjective C.surjective rmk
  have abQz (y : E) (hy : y ∈ convexHull ℝ (range b) ∩
      convexHull ℝ (range (Function.update b i (C q)))) : b.coord i y = 0 := by
    rw [hrange, rml] at hy
    change y ∈ convexHull ℝ (t : Set E) ∩
      convexHull ℝ (C.toAffineMap '' (u : Set E)) at hy
    rw [← C.toAffineMap.image_convexHull] at hy
    obtain ⟨z, hz, hzy⟩ := hy.2
    have abQA : A y = B z := by
      rw [← hzy]
      change A (A.symm (B z)) = B z
      exact A.apply_symm_apply _
    have iB1 : f y = f z := (hA hy.1).symm.trans (abQA.trans (hB hz))
    have hyz : y = z := hf (K.convexHull_subset_space ht hy.1)
      (K.convexHull_subset_space hu hz) iB1
    exact agh y ⟨hy.1, hyz.symm ▸ hz⟩
  have jYG : b.coord i (A.symm (B q)) < 0 :=
    b.m6V i (C q) x
      (b.m6W i (C q) abQy)
      hxi hxpos abQz
  exact abQB b i j hij A B hagree q dxX jYG
end PoincareMT.aY.afP
end
section
open Set Filter Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
theorem aaf5
    {A : Type*} [Qd A] {V : Set A} {a : A} (ha : a ∈ V) :
    closure (connectedComponentIn V a) ∩ V ⊆ connectedComponentIn V a := by
  intro x hx
  have he := Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image
    (connectedComponent (⟨a, ha⟩ : V))
  rw [isClosed_connectedComponent.closure_eq, ← connectedComponentIn_eq_image ha] at he
  have hsub : (⟨x, hx.2⟩ : V) ∈ connectedComponent (⟨a, ha⟩ : V) := by
    rw [he]
    exact hx.1
  rw [connectedComponentIn_eq_image ha]
  exact ⟨⟨x, hx.2⟩, hsub, rfl⟩
theorem mz0
    {A Q : Type*} [Qd A] [LocallyConnectedSpace A]
    [Qd Q] [T2Space Q]
    (q : A → Q) (hq : Continuous q) (ho : IsOpenMap q)
    {U : Set Q} (hU : IsOpen U) {a : A} (ha : q a ∈ U)
    (hcompact : Ql (closure (connectedComponentIn (q ⁻¹' U) a)))
    {K : Set Q} (hK : IsPreconnected K) (hKU : K ⊆ U) (hKa : q a ∈ K) :
    K ⊆ q '' connectedComponentIn (q ⁻¹' U) a := by
  let C := connectedComponentIn (q ⁻¹' U) a
  have hCopen : IsOpen C := (hU.preimage hq).connectedComponentIn
  apply hK.subset_of_closure_inter_subset (ho C hCopen)
    ⟨q a, hKa, mem_image_of_mem q (mem_connectedComponentIn ha)⟩
  rintro y ⟨hy, hyK⟩
  have hy' : y ∈ q '' closure C :=
    closure_minimal (image_mono subset_closure) (hcompact.image hq).isClosed hy
  obtain ⟨x, hx, rfl⟩ := hy'
  exact mem_image_of_mem q (aaf5
    (show a ∈ q ⁻¹' U from ha) ⟨hx, hKU hyK⟩)
theorem mz1
    {E E' H H' M M' : Type*}
    [Qb E] [Qe ℝ E]
    [Qb E'] [Qe ℝ E']
    [Qd H] [Qd H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [Qd M] [Qj H M]
    [Qd M'] [Qj H' M'] [Nonempty M]
    (q : M → M') (hq : IsLocalDiffeomorph I J ∞ q)
    {C : Set M} (hC : IsOpen C) (hinj : InjOn q C) :
    ∃ e : PartialDiffeomorph I J M M' ∞,
      e.source = C ∧ e.target = q '' C ∧ (e : M → M') = q := by
  classical
  let p := OpenPartialHomeomorph.ofContinuousOpen (hinj.toPartialEquiv q C)
    hq.contMDiff.continuous.continuousOn hq.isLocalHomeomorph.isOpenMap hC
  have hps : Qf J I ∞ p.symm p.target := by
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    let h := hq (p.symm x)
    have hs := h.localInverse_contMDiffAt
    have hright : q (p.symm x) = x := p.right_inv hx
    rw [hright] at hs
    apply hs.congr_of_eventuallyEq
    filter_upwards [(p.symm.continuousAt hx).preimage_mem_nhds
      (h.localInverse.open_target.mem_nhds h.localInverse_mem_target),
      p.open_target.mem_nhds hx] with y hy hyT
    have hh := h.localInverse_left_inv hy
    rw [show q (p.symm y) = y from p.right_inv hyT] at hh
    exact hh.symm
  exact ⟨{
    toPartialEquiv := p.toPartialEquiv
    open_source := p.open_source
    open_target := p.open_target
    contMDiffOn_toFun := hq.contMDiff.contMDiffOn
    contMDiffOn_invFun := hps }, rfl, rfl, rfl⟩
theorem aacX
    {A Q : l5} [Nonempty A.carrier]
    (q : A.carrier → Q.carrier) (hq : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ q)
    {C : Set A.carrier} (hC : IsOpen C) (hinj : InjOn q C) :
    ∃ e : PartialDiffeomorph (𝓡 3) (𝓡 3) A.carrier Q.carrier ∞,
      e.source = C ∧ e.target = q '' C ∧ (e : A.carrier → Q.carrier) = q :=
  mz1 q hq hC hinj
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.M38
noncomputable def bwF (f : ℝ → ℝ) (x : cZ) : cZ :=
  (f ‖x‖ / ‖x‖) • x
@[simp] theorem aadn (f : ℝ → ℝ) : bwF f 0 = 0 := by
  simp [bwF]
theorem gPT (f : ℝ → ℝ) (hf0 : f 0 = 0)
    (hf : ∀ t, 0 ≤ t → 0 ≤ f t) (x : cZ) :
    ‖bwF f x‖ = f ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx, hf0]
  rw [bwF, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (hf _ (norm_nonneg x)) (norm_nonneg x)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]
theorem fsc (e : ℝ ≃o ℝ) (he0 : e 0 = 0) :
    Function.LeftInverse (bwF e.symm) (bwF e) := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have he : ∀ t, 0 ≤ t → 0 ≤ e t := fun t ht => by
    simpa only [he0] using e.monotone ht
  have hpos : 0 < e ‖x‖ := by
    simpa only [he0] using e.strictMono (norm_pos_iff.mpr hx)
  rw [bwF, gPT e he0 he, OrderIso.symm_apply_apply,
    bwF, smul_smul]
  have hscalar : (‖x‖ / e ‖x‖) * (e ‖x‖ / ‖x‖) = 1 := by
    field_simp [hpos.ne', norm_ne_zero_iff.mpr hx]
  rw [hscalar, one_smul]
theorem iLl (f : ℝ → ℝ) (c : ℝ) (x : cZ)
    (h : f ‖x‖ = c * ‖x‖) : bwF f x = c • x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [bwF, h, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hx)]
theorem fsd (f : ℝ → ℝ) (hf : Qp ℝ ∞ f)
    (a c : ℝ) (ha : 0 < a) (aj7 : ∀ t, t ≤ a → f t = c * t) :
    Qp ℝ ∞ (bwF f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply ((contDiff_id.const_smul c :
      Qp ℝ ∞ (fun y : cZ => c • y)).contDiffAt).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : cZ) ha] with y hy
    exact iLl f c y (aj7 _
      (show ‖y‖ < a by simpa only [Metric.mem_ball, dist_zero_right] using hy).le)
  · have hn : ContDiffAt ℝ ∞ (fun y : cZ => ‖y‖) x :=
      contDiffAt_norm ℝ hx
    exact ((hf.contDiffAt.comp x hn).div hn (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
@[simp] theorem aado {r c : ℝ} (hc : 0 < c) (hcr : c < r) :
    (dfO r c hc hcr).symm 0 = 0 := by
  apply (dfO r c hc hcr).injective
  simp
noncomputable def bni (r c : ℝ) (hc : 0 < c) (hcr : c < r) :
    Diffeomorph (𝓡 3) (𝓡 3) cZ cZ ∞ where
  toFun := bwF (dfO r c hc hcr)
  invFun := bwF (dfO r c hc hcr).symm
  left_inv := fsc _ (by simp)
  right_inv := fsc _ (aado hc hcr)
  contMDiff_toFun := contMDiff_iff_contDiff.mpr
    (fsd _ (iLk r c) (1 / 4) c (by norm_num)
      (fun t ht => kaU r c t ht))
  contMDiff_invFun := contMDiff_iff_contDiff.mpr
    (fsd _ (qH5 hc hcr) (c / 4) c⁻¹
      (by positivity) (fun t ht => by
        rw [aadm hc hcr t ht]
        exact div_eq_inv_mul t c))
theorem iKY {r c : ℝ} (hc : 0 < c) (hcr : c < r)
    (x : cZ) :
    ‖bni r c hc hcr x‖ = bDN r c ‖x‖ := by
  apply gPT _ (by simp)
  intro t ht
  simpa using (iKZ hc hcr).monotone ht
theorem kaW {r c : ℝ} (hc : 0 < c) (hcr : c < r) :
    bni r c hc hcr '' Metric.closedBall 0 1 = Metric.closedBall 0 r := by
  ext y
  obtain ⟨x, rfl⟩ := (bni r c hc hcr).surjective y
  change bni r c hc hcr x ∈
    bni r c hc hcr '' Metric.closedBall 0 1 ↔
    bni r c hc hcr x ∈ Metric.closedBall 0 r
  have himage : bni r c hc hcr x ∈
      bni r c hc hcr '' Metric.closedBall 0 1 ↔
      x ∈ Metric.closedBall 0 1 := by
    constructor
    · rintro ⟨z, hz, heq⟩
      have hzx : z = x := (bni r c hc hcr).injective heq
      exact hzx ▸ hz
    · exact Set.mem_image_of_mem _
  rw [himage]
  simp only [Metric.mem_closedBall, dist_zero_right, iKY]
  simpa only [mAz] using
    ((iKZ hc hcr).le_iff_le (a := ‖x‖) (b := 1)).symm
theorem gPU {r c : ℝ} (hc : 0 < c) (hcr : c < r) :
    bni r c hc hcr '' Metric.ball 0 2 = Metric.ball 0 (r + c) := by
  ext y
  obtain ⟨x, rfl⟩ := (bni r c hc hcr).surjective y
  change bni r c hc hcr x ∈
    bni r c hc hcr '' Metric.ball 0 2 ↔
    bni r c hc hcr x ∈ Metric.ball 0 (r + c)
  have himage : bni r c hc hcr x ∈
      bni r c hc hcr '' Metric.ball 0 2 ↔ x ∈ Metric.ball 0 2 := by
    constructor
    · rintro ⟨z, hz, heq⟩
      have hzx : z = x := (bni r c hc hcr).injective heq
      exact hzx ▸ hz
    · exact Set.mem_image_of_mem _
  rw [himage]
  simp only [Metric.mem_ball, dist_zero_right, iKY]
  have htwo : bDN r c 2 = r + c := by
    rw [kaV r c 2 (by norm_num)]
    ring
  rw [← htwo, (iKZ hc hcr).lt_iff_lt]
theorem gPV {r c : ℝ} (hc : 0 < c) (hcr : c < r)
    (z : aZ) (t : ℝ) (ht : 1 / 2 ≤ t) :
    bni r c hc hcr (t • z.val) = (r + c * (t - 1)) • z.val := by
  have htpos : 0 < t := by linarith
  have hz : ‖z.val‖ = 1 := by simp
  change (bDN r c ‖t • z.val‖ / ‖t • z.val‖) • (t • z.val) = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos, hz, mul_one,
    kaV r c t ht, smul_smul, div_mul_cancel₀ _ htpos.ne']
end PoincareMT.M38
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.M38
theorem z9A (x y : cZ) (h : ‖x‖ = ‖y‖) :
    ∃ e : cZ ≃ₗᵢ[ℝ] cZ,
      LinearMap.det e.toLinearMap = 1 ∧ e x = y := by
  classical
  by_cases hxy : x = y
  · exact ⟨LinearIsometryEquiv.refl ℝ _, by simp, hxy⟩
  have hy : y ≠ 0 := by
    intro hy
    have hx : x = 0 := norm_eq_zero.mp (by simpa [hy] using h)
    exact hxy (hx.trans hy.symm)
  let : Fact (Module.finrank ℝ cZ = 2 + 1) := ⟨by simp⟩
  have hdim : Module.finrank ℝ (ℝ ∙ y)ᗮ = 2 :=
    Submodule.finrank_orthogonal_span_singleton hy
  obtain ⟨v, hv⟩ := (Module.finrank_pos_iff_exists_ne_zero
    (R := ℝ) (M := (ℝ ∙ y)ᗮ)).mp (by omega)
  have hv0 : (v : cZ) ≠ 0 := fun heq => hv (Subtype.ext heq)
  let a := (ℝ ∙ (x - y))ᗮ.reflection
  let b := (ℝ ∙ (v : cZ))ᗮ.reflection
  have ha : a x = y := Submodule.reflection_sub h
  have hb : b y = y := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2))
  have hda : LinearMap.det a.toLinearMap = -1 := by
    dsimp [a]
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
      finrank_span_singleton (sub_ne_zero.mpr hxy)]
    norm_num
  have hdb : LinearMap.det b.toLinearMap = -1 := by
    dsimp [b]
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
      finrank_span_singleton hv0]
    norm_num
  refine ⟨a.trans b, ?_, ?_⟩
  · change LinearMap.det (b.toLinearMap.comp a.toLinearMap) = 1
    rw [LinearMap.det_comp, hda, hdb]
    norm_num
  · change b (a x) = y
    rw [ha, hb]
theorem mzE
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    aav A = A.1.toEuclideanLin := rfl
theorem z7W (x y : cZ) (h : ‖x‖ = ‖y‖) :
    ∃ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ, aav A x = y := by
  obtain ⟨e, hdet, he⟩ := z9A x y h
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let A := LinearMap.toMatrix b.toBasis b.toBasis e.toLinearMap
  have hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    apply Matrix.mem_specialOrthogonalGroup_iff.mpr
    exact ⟨e.toMatrix_mem_unitaryGroup b b, (LinearMap.det_toMatrix _ _).trans hdet⟩
  refine ⟨⟨A, hA⟩, ?_⟩
  rw [mzE, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  change Matrix.toLin b.toBasis b.toBasis
    (LinearMap.toMatrix b.toBasis b.toBasis e.toLinearMap) x = y
  rw [Matrix.toLin_toMatrix]
  exact he
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
open Poincare.Topology
private instance cDL :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
def coJ (x : cZ) : Qa ℝ (Fin 4) :=
  WithLp.toLp 2 (Fin.cons 1 x)
theorem iLi (x : cZ) : coJ x ≠ 0 := by
  intro h
  have he := congrArg (fun v : Qa ℝ (Fin 4) => v 0) h
  norm_num [coJ] at he
noncomputable def dfN (x : cZ) : vG :=
  ⟨‖coJ x‖⁻¹ • coJ x, by
    simp only [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (iLi x))⟩
noncomputable def fsi (y : vG) : cZ :=
  (y.val 0)⁻¹ • bUt y
theorem kaT (x : cZ) : 0 < (dfN x).val 0 := by
  change 0 < ‖coJ x‖⁻¹ * 1
  simpa only [mul_one] using inv_pos.mpr (norm_pos_iff.mpr (iLi x))
theorem qHS (x : cZ) :
    fsi (dfN x) = x := by
  have ht : bUt (dfN x) = ‖coJ x‖⁻¹ • x := by
    ext i
    rfl
  change (‖coJ x‖⁻¹ * 1)⁻¹ • bUt (dfN x) = x
  rw [mul_one, inv_inv, ht, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (iLi x)), one_smul]
theorem aac3 (y : vG) (hy : 0 < y.val 0) :
    dfN (fsi y) = y := by
  have hv : coJ (fsi y) = (y.val 0)⁻¹ • y.val := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change 1 = (y.val 0)⁻¹ * y.val 0
      exact (inv_mul_cancel₀ hy.ne').symm
    · rfl
  have hn : ‖coJ (fsi y)‖ = (y.val 0)⁻¹ := by
    rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy),
      norm_eq_of_mem_sphere y, mul_one]
  apply Subtype.ext
  change ‖coJ (fsi y)‖⁻¹ •
    coJ (fsi y) = y.val
  rw [hn, inv_inv, hv, smul_smul, mul_inv_cancel₀ hy.ne', one_smul]
theorem qHT :
    Qo (𝓡 3) (𝓡 4) ∞ coJ := by
  apply (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.contMDiff.comp
  apply contMDiff_pi_space.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact contMDiff_const
  · exact (ContinuousLinearMap.proj j).contMDiff.comp
      (EuclideanSpace.equiv (Fin 3) ℝ).contDiff.contMDiff
theorem aac4 : Qo (𝓡 3) (𝓡 3) ∞ dfN := by
  have hn : Qo (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => ‖coJ x‖) := by
    intro x
    exact (contDiffAt_norm ℝ (iLi x)).contMDiffAt.comp x
      (qHT x)
  exact ((hn.inv₀ (fun x => norm_ne_zero_iff.mpr (iLi x))).smul
    qHT).codRestrict_sphere _
theorem qHU :
    Qo (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y : vG => y.val 0) :=
  (ContinuousLinearMap.proj 0).contMDiff.comp
    ((EuclideanSpace.equiv (Fin 4) ℝ).contDiff.contMDiff.comp contMDiff_coe_sphere)
theorem aac5 : Qf (𝓡 3) (𝓡 3) ∞ fsi
    {y : vG | 0 < y.val 0} := by
  apply (qHU.contMDiffOn.inv₀ (fun y hy => ne_of_gt hy)).smul
    qHV.contMDiffOn
noncomputable def aac6 :
    PartialDiffeomorph (𝓡 3) (𝓡 3) cZ vG ∞ where
  toFun := dfN
  invFun := fsi
  source := univ
  target := {y | 0 < y.val 0}
  map_source' := fun x _ => kaT x
  map_target' := fun _ _ => mem_univ _
  left_inv' := fun x _ => qHS x
  right_inv' := aac3
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const qHU.continuous
  contMDiffOn_toFun := aac4.contMDiffOn
  contMDiffOn_invFun := aac5
end PoincareMT.M38
end
section
noncomputable section
open Set Metric
open scoped BigOperators Manifold ContDiff Topology NNReal
universe u
namespace Poincare.Topology
structure dfv
    {N : Nat} {M : Type u} [Qd M]
    [Qj (Qa Real (Fin 3)) M]
    [Qm (𝓡 3) ∞ M]
    (e : C(M, Qa Real (Fin N))) (epsilon : NNReal) where
  j8U : 3 < N
  injective : Function.Injective e
  qA0 : ∀ p : M, Module.finrank Real (aP3 e p) = 3
  epsilon_pos : 0 < epsilon
  gyM : (epsilon : Real) ≤ brC N (N - 4) / (1000 * (N + 1))
  h : Real
  h_pos : 0 < h
  rho : Real
  bgR : 6 * (N + 1 : Real) * h < rho
  K : Geometry.SimplicialComplex Real (Qa Real (Fin N))
  finite : Set.Finite K.faces
  cover : ∀ x, infDist x (Set.range e) ≤ 10 * (N + 1 : Real) * h → x ∈ K.space
  geometry : ∀ s ∈ K.faces, s.card ≤ N + 1 ∧
    diam (convexHull Real (s : Set (Qa Real (Fin N)))) ≤
      2 * (N + 1 : Real) * h ∧
    (2 ≤ s.card → ∀ v ∈ s,
      h / 4 ≤ infDist v
        (affineSpan Real ((s.erase v : Finset (Qa Real (Fin N))) :
          Set (Qa Real (Fin N))) : Set (Qa Real (Fin N))))
  gap : ∀ s ∈ K.faces, s.card + 3 ≤ N →
    ∀ x ∈ convexHull Real (s : Set (Qa Real (Fin N))),
      brC N (N - 4) * h < infDist x (Set.range e)
  charts : ∀ p : M, ∃ g : Qc (aP3 e p) M,
    g.source = ball 0 (2 * rho) ∧ g 0 = p ∧
    (∀ v ∈ g.source,
      (aP3 e p).orthogonalProjectionOnto (e (g v) - e p) = v) ∧
    LipschitzOnWith epsilon (fun v : aP3 e p =>
      e (g v) - e p - (v : Qa Real (Fin N))) g.source ∧
    (∀ q : M, dist (e q) (e p) < rho → q ∈ g.target)
  centers : ∀ s ∈ K.faces,
    (∃ q : M, e q ∈ convexHull Real (s : Set (Qa Real (Fin N)))) →
    N - 2 ≤ s.card ∧
    ∃ w : Qa Real (Fin N) → Real,
      (∀ v ∈ s, brC N (N - 4) /
        (2 * (N + 1 : Real) * (2 : Real) ^ (N + 1)) ≤ w v) ∧
      (∑ v ∈ s, w v) = 1 ∧
      (∑ v ∈ s, w v • v) = ccI (Set.range e) (N - 2) s
theorem zYU
    {N : Nat} (hN : 3 < N) {M : Type u} [Qd M]
    [Qj (Qa Real (Fin 3)) M]
    [Qm (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [Nonempty M]
    (e : C(M, Qa Real (Fin N)))
    (hs : Qo (𝓡 3) (𝓘(Real, Qa Real (Fin N))) ∞ e)
    (he : _root_.Topology.IsClosedEmbedding e)
    (hi : ∀ p : M, Function.Injective
      (mfderiv (𝓡 3) (𝓘(Real, Qa Real (Fin N))) e p))
    (epsilon : NNReal) (hepsilon : 0 < epsilon)
    (oQ : (epsilon : Real) ≤ brC N (N - 4) / (1000 * (N + 1)))
    (hmax : Real) (iJJ : 0 < hmax) :
    ∃ G : dfv e epsilon, G.h < hmax := by
  obtain ⟨h, hh, iJK, rho, _, bz9, K, hfinite, hcover, ad5, o8,
      abp, akf, _⟩ :=
    zYO hN e hs he hi epsilon hepsilon oQ hmax iJJ
  refine ⟨{
    j8U := hN
    injective := he.injective
    qA0 := fun p => mxx e p (hi p)
    epsilon_pos := hepsilon
    gyM := oQ
    h := h
    h_pos := hh
    rho := rho
    bgR := bz9
    K := K
    finite := hfinite
    cover := hcover
    geometry := ad5
    gap := o8
    charts := abp
    centers := ?_ }, iJK⟩
  intro s hsK nZ
  obtain ⟨hrank, _, w, _, hsum, hpoint, hbound⟩ := akf s hsK nZ
  exact ⟨hrank, w, hbound, hsum, hpoint⟩
end Poincare.Topology
end
end
section
set_option autoImplicit true
open Set Metric Filter Topology
noncomputable section
namespace Poincare.GromovHausdorff
universe u
private theorem lIE
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] (x y : Y) (r : ℝ)
    (akM : ∀ ε : ℝ, 0 < ε → ∃ z : Y,
      dist x z < r + ε ∧ dist z y < dist x y - r + ε) :
    ∃ z : Y, dist x z = r ∧ dist z y = dist x y - r := by
  let f : Y → ℝ := fun z => max (dist x z - r) (dist z y - (dist x y - r))
  have hf : Continuous f :=
    ((continuous_const.dist continuous_id).sub continuous_const).max
      ((continuous_id.dist continuous_const).sub continuous_const)
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMinOn
    (show (Set.univ : Set Y).Nonempty from ⟨x, mem_univ x⟩) hf.continuousOn
  have hz0 : f z ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨w, hw₁, hw₂⟩ := akM ε hε
    have hfw : f w < ε := max_lt (by linarith) (by linarith)
    simpa only [zero_add] using (hz (mem_univ w)).trans hfw.le
  have h₁ := (le_max_left (dist x z - r) (dist z y - (dist x y - r))).trans hz0
  have h₂ := (le_max_right (dist x z - r) (dist z y - (dist x y - r))).trans hz0
  have htri := dist_triangle x z y
  exact ⟨z, by linarith, by linarith⟩
private theorem nwC
    {A B : aIy.{u}} (R : bpS A B)
    {a b : A.carrier} {x y : B.carrier} {δ : ℝ}
    (ha : dist (R.left a) (R.right x) < δ)
    (hb : dist (R.left b) (R.right y) < δ) :
    |dist a b - dist x y| < 2 * δ := by
  have h := dist_dist_dist_le (R.left a) (R.left b) (R.right x) (R.right y)
  rw [R.bgE.dist_eq, R.beU.dist_eq, Real.dist_eq] at h
  linarith
private theorem r1a
    {Y : Type*} [MetricSpace Y]
    (hsplit : ∀ x y : Y, ∀ r ε : ℝ, 0 < r → 0 < ε → r < dist x y →
      ∃ z, dist x z = r ∧ dist z y < dist x y - r + ε)
    (p a : Y) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (ha : dist p a < r + δ) :
    ∃ z ∈ Metric.ball p r, dist a z < 3 * δ := by
  by_cases har : dist p a < r
  · exact ⟨a, mem_ball'.mpr har, by rw [dist_self]; positivity⟩
  let s := max (r - δ) (r / 2)
  have hs : 0 < s := (by positivity : 0 < r / 2).trans_le (le_max_right _ _)
  have hsr : s < r := max_lt (by linarith) (by linarith)
  obtain ⟨z, hz, hza⟩ := hsplit p a s δ hs hδ (hsr.trans_le (le_of_not_gt har))
  refine ⟨z, mem_ball'.mpr (hz.trans_lt hsr), ?_⟩
  rw [dist_comm]
  have : r - δ ≤ s := le_max_left _ _
  linarith
private theorem adHE
    (X : ℕ → axe.{u}) [∀ j, CompleteSpace (X j).carrier]
    (azd : ∀ δ R, 0 < δ → ∃ N : ℕ, ∀ j m,
      m ∈ b0p (X j).base δ R → m ≤ N)
    (hsplit : ∀ j, ∀ x y : (X j).carrier, ∀ r ε : ℝ,
      0 < r → 0 < ε → r < dist x y →
        ∃ z, dist x z = r ∧ dist z y < dist x y - r + ε)
    (phi : ℕ → ℕ) (n : ℕ) (Y : cdS.{u})
    (R : beS
      (fun j => ((bok X azd (phi j) n)
        |>.toaIy).toaxe)
      Y.toaIy.toaxe)
    (x y : Y.carrier) (r : ℝ) (hr : 0 < r) (hry : r < dist x y)
    (aMU : dist Y.base x + r + 1 < n) :
    ∃ z : Y.carrier, dist x z = r ∧ dist z y = dist x y - r := by
  apply lIE x y r
  intro ε hε
  let δ := min (min (ε / 8) ((dist x y - r) / 4)) (1 / 2)
  have hδ : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hδε : δ ≤ ε / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hδr : δ ≤ (dist x y - r) / 4 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have aBe : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨j, hj⟩ := (R.e6X.eventually_lt_const hδ).exists
  let A := (bok X azd (phi j) n).toaIy
  let Q : bpS A Y.toaIy :=
    { ambient := { carrier := (R.ambient j).carrier
                   metric := (R.ambient j).metric
                   base := R.right j Y.base }
      left := R.left j
      right := R.right j
      bgE := R.bgE j
      beU := R.beU j
      b4l := R.dL5 j
      b4m := rfl }
  have hQ : bnZ Q < δ := hj
  obtain ⟨a, ha⟩ := e87 Q hQ x
  obtain ⟨b, hb⟩ := e87 Q hQ y
  have hab := abs_lt.mp (nwC Q ha hb)
  have cld : r < dist a b := by linarith!
  obtain ⟨z, haz, hzb⟩ := hsplit (phi j) a.val b.val r δ hr hδ cld
  have adHF := (abs_lt.mp (d2F Q a x ha)).2
  have aYy : z ∈ Metric.closedBall (X (phi j)).base (n : ℝ) := by
    rw [Metric.mem_closedBall, dist_comm]
    have htri := dist_triangle (X (phi j)).base a.val z
    change dist (X (phi j)).base a.val - dist Y.base x < δ at adHF
    linarith
  let zA : A.carrier := ⟨z, aYy⟩
  obtain ⟨w, hw⟩ := ght Q hQ zA
  have haw := (abs_lt.mp (nwC Q ha hw)).1
  have hwb := (abs_lt.mp (nwC Q hw hb)).1
  change - (2 * δ) < dist a.val z - dist x w at haw
  change - (2 * δ) < dist z b.val - dist w y at hwb
  refine ⟨w, ?_, ?_⟩
  · linarith
  · have afEM : dist a.val b.val - dist x y < 2 * δ := hab.2
    linarith!
namespace aQW
theorem ocS
    (X : ℕ → axe.{u}) [∀ j, CompleteSpace (X j).carrier]
    (azd : ∀ δ R, 0 < δ → ∃ N : ℕ, ∀ j m,
      m ∈ b0p (X j).base δ R → m ≤ N)
    (hsplit : ∀ j, ∀ x y : (X j).carrier, ∀ r ε : ℝ,
      0 < r → 0 < ε → r < dist x y →
        ∃ z, dist x z = r ∧ dist z y < dist x y - r + ε)
    (phi : ℕ → ℕ) (S : aQW.{u})
    (hcover : ∀ R : ℝ, ∃ n : ℕ,
      Metric.closedBall S.aoy.base R ⊆ Set.range (S.bjX n))
    (hreal : ∀ i, Nonempty (beS
      (fun j => ((bok X azd (phi j) i)
        |>.toaIy).toaxe)
      (S.stage i).toaIy.toaxe))
    (x y : S.aoy.carrier) (r : ℝ) (hr : 0 ≤ r) (hry : r ≤ dist x y) :
    ∃ z : S.aoy.carrier, dist x z = r ∧ dist z y = dist x y - r := by
  rcases hr.eq_or_lt with hr | hr
  · exact ⟨x, by simp [← hr], by simp [← hr]⟩
  rcases hry.eq_or_lt with hry | hry
  · exact ⟨y, hry.symm, by simp [hry]⟩
  obtain ⟨i, hi⟩ := hcover (max (dist x S.aoy.base) (dist y S.aoy.base))
  have hx : x ∈ Set.range (S.bjX i) := hi (mem_closedBall.mpr (le_max_left _ _))
  have hy : y ∈ Set.range (S.bjX i) := hi (mem_closedBall.mpr (le_max_right _ _))
  obtain ⟨N, hN⟩ := exists_nat_gt (dist S.aoy.base x + r + 1)
  let n := max i N
  obtain ⟨a, ha⟩ := S.kzD (Nat.le_max_left i N) hx
  obtain ⟨b, hb⟩ := S.kzD (Nat.le_max_left i N) hy
  have hd : dist a b = dist x y := by
    rw [← (S.elc n).dist_eq, ha, hb]
  have hbase : dist (S.stage n).base a = dist S.aoy.base x := by
    rw [← (S.elc n).dist_eq, S.i8x, ha]
  obtain ⟨z, hza, hzb⟩ := adHE X azd hsplit phi n (S.stage n)
    (Classical.choice (hreal n)) a b r hr (by rwa [hd]) (by
      rw [hbase]
      exact hN.trans_le (by exact_mod_cast Nat.le_max_right i N))
  refine ⟨S.bjX n z, ?_, ?_⟩
  · rw [← ha, (S.elc n).dist_eq, hza]
  · calc
      dist (S.bjX n z) y = dist z b := by
        rw [← hb, (S.elc n).dist_eq]
      _ = dist x y - r := by rw [hzb, hd]
theorem tzs
    (X : ℕ → axe.{u}) [∀ j, CompleteSpace (X j).carrier]
    (azd : ∀ δ R, 0 < δ → ∃ N : ℕ, ∀ j m,
      m ∈ b0p (X j).base δ R → m ≤ N)
    (hsplit : ∀ j, ∀ x y : (X j).carrier, ∀ r ε : ℝ,
      0 < r → 0 < ε → r < dist x y →
        ∃ z, dist x z = r ∧ dist z y < dist x y - r + ε)
    (phi : ℕ → ℕ) (S : aQW.{u})
    (hcover : ∀ R : ℝ, ∃ n : ℕ,
      Metric.closedBall S.aoy.base R ⊆ Set.range (S.bjX n))
    (hreal : ∀ i, Nonempty (beS
      (fun j => ((bok X azd (phi j) i)
        |>.toaIy).toaxe)
      (S.stage i).toaIy.toaxe)) :
    aVe (fun j => X (phi j)) S.aoy := by
  classical
  have adHG := ocS
    X azd hsplit phi S hcover hreal
  have adHH (x y : S.aoy.carrier) (r ε : ℝ)
      (hr : 0 < r) (hε : 0 < ε) (hry : r < dist x y) :
      ∃ z, dist x z = r ∧ dist z y < dist x y - r + ε := by
    obtain ⟨z, hz, hzy⟩ := adHG x y r hr.le hry.le
    exact ⟨z, hz, by linarith⟩
  intro r hr
  refine ⟨fun _ => 0, tendsto_const_nhds, fun _ => by simpa using hr, ?_⟩
  simp only [add_zero]
  obtain ⟨i, hi⟩ := hcover r
  obtain ⟨N, hN⟩ := exists_nat_gt r
  let n := max i N
  have hrn : r < (n : ℝ) := hN.trans_le (by exact_mod_cast Nat.le_max_right i N)
  have hcov : Metric.closedBall S.aoy.base r ⊆ Set.range (S.bjX n) :=
    hi.trans (S.kzD (Nat.le_max_left i N))
  let B := asB S.aoy r hr
  have hex (y : B.carrier) : ∃ a, S.bjX n a = y.val :=
    hcov (Metric.ball_subset_closedBall y.property)
  choose f hf using hex
  have adHI : Isometry f := by
    apply Isometry.of_dist_eq
    intro a b
    rw [← (S.elc n).dist_eq, hf, hf]
    rfl
  have bo8 : f B.base = (S.stage n).base := by
    apply (S.elc n).injective
    rw [hf, S.i8x]
    rfl
  let R := Classical.choice (hreal n)
  constructor
  · refine ⟨2 * r, ?_⟩
    intro j a b
    change dist a.val b.val ≤ 2 * r
    have ha := mem_ball.mp a.property
    have hb := mem_ball'.mp b.property
    have ht := dist_triangle a.val (X (phi j)).base b.val
    linarith
  change Tendsto (fun j => cOg (asB (X (phi j)) r hr) B) atTop (𝓝 0)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun j => ha.trans_le (g2i _ _))
  · intro ε hε
    let δ := ε / 8
    have hδ : 0 < δ := by positivity
    filter_upwards [R.e6X.eventually_lt_const hδ] with j hj
    let A := (bok X azd (phi j) n).toaIy
    let Q : bpS A (S.stage n).toaIy :=
      { ambient := { carrier := (R.ambient j).carrier
                     metric := (R.ambient j).metric
                     base := R.right j (S.stage n).base }
        left := R.left j
        right := R.right j
        bgE := R.bgE j
        beU := R.beU j
        b4l := R.dL5 j
        b4m := rfl }
    have hQ : bnZ Q < δ := hj
    let A₀ := asB (X (phi j)) r hr
    let e : A₀.carrier → A.carrier := fun a =>
      ⟨a.val, mem_closedBall.mpr ((mem_ball.mp a.property).le.trans hrn.le)⟩
    have he : Isometry e := Isometry.of_dist_eq (fun _ _ => rfl)
    let Q₀ : bpS A₀ B :=
      { ambient := Q.ambient
        left := Q.left ∘ e
        right := Q.right ∘ f
        bgE := Q.bgE.comp he
        beU := Q.beU.comp adHI
        b4l := Q.b4l
        b4m := by
          change Q.right (f B.base) = Q.ambient.base
          exact (congrArg Q.right bo8).trans Q.b4m }
    have hbound : bnZ Q₀ ≤ 4 * δ := by
      apply Metric.hausdorffDist_le_of_mem_dist (by positivity)
      · rintro _ ⟨a, rfl⟩
        obtain ⟨w, hw⟩ := ght Q hQ (e a)
        have hrad := (abs_lt.mp
          (d2F Q (e a) w hw)).1
        have hwa : dist S.aoy.base (S.bjX n w) < r + δ := by
          rw [← S.i8x n,
            (S.elc n).dist_eq (S.stage n).base w]
          have ha : dist (X (phi j)).base a.val < r := mem_ball'.mp a.property
          change -δ < dist (X (phi j)).base a.val - dist (S.stage n).base w at hrad
          linarith!
        obtain ⟨z, hz, hwz⟩ := r1a
          adHH S.aoy.base (S.bjX n w) hr hδ hwa
        let zB : B.carrier := ⟨z, hz⟩
        refine ⟨Q₀.right zB, ⟨zB, rfl⟩, ?_⟩
        have hwf : dist (Q.right w) (Q.right (f zB)) < 3 * δ := by
          calc
            dist (Q.right w) (Q.right (f zB)) = dist w (f zB) :=
              Q.beU.dist_eq w (f zB)
            _ = dist (S.bjX n w) (S.bjX n (f zB)) :=
              ((S.elc n).dist_eq w (f zB)).symm
            _ < 3 * δ := by rw [hf]; exact hwz
        have ht := dist_triangle (Q.left (e a)) (Q.right w) (Q.right (f zB))
        change dist (Q.left (e a)) (Q.right (f zB)) ≤ 4 * δ
        linarith
      · rintro _ ⟨b, rfl⟩
        obtain ⟨a, ha⟩ := e87 Q hQ (f b)
        have hrad := (abs_lt.mp
          (d2F Q a (f b) ha)).2
        have kff : dist (X (phi j)).base a.val < r + δ := by
          have hb : dist S.aoy.base b.val < r := mem_ball'.mp b.property
          have hfb : dist (S.stage n).base (f b) = dist S.aoy.base b.val := by
            rw [← (S.elc n).dist_eq, S.i8x, hf]
          change dist (X (phi j)).base a.val - dist (S.stage n).base (f b) < δ at hrad
          rw [hfb] at hrad
          linarith
        obtain ⟨z, hz, haz⟩ := r1a
          (hsplit (phi j)) (X (phi j)).base a.val hr hδ kff
        let zA : A₀.carrier := ⟨z, hz⟩
        refine ⟨Q₀.left zA, ⟨zA, rfl⟩, ?_⟩
        have haz' : dist (Q.left a) (Q.left (e zA)) < 3 * δ := by
          rw [Q.bgE.dist_eq]
          exact haz
        have ht := dist_triangle (Q.right (f b)) (Q.left a) (Q.left (e zA))
        rw [dist_comm (Q.right (f b)) (Q.left a)] at ht
        change dist (Q.right (f b)) (Q.left (e zA)) ≤ 4 * δ
        linarith
    exact ((nwD Q₀).trans hbound).trans_lt (by dsimp [δ]; linarith)
theorem adHJ
    (S : aQW.{u})
    [ProperSpace S.aoy.carrier]
    (hsplit : ∀ x y : S.aoy.carrier, ∀ r : ℝ,
      0 ≤ r → r ≤ dist x y →
        ∃ z : S.aoy.carrier,
          dist x z = r ∧ dist z y = dist x y - r)
    (x y : S.aoy.carrier) :
    ∃ γ : ℝ → S.aoy.carrier, γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (γ s) (γ t) = |s - t| * dist x y := by
  exact Poincare.b9C.pkw hsplit x y
theorem tzr
    (S : aQW.{u})
    [ProperSpace S.aoy.carrier]
    (hsplit : ∀ x y : S.aoy.carrier, ∀ r : ℝ,
      0 ≤ r → r ≤ dist x y →
        ∃ z : S.aoy.carrier,
          dist x z = r ∧ dist z y = dist x y - r) :
    ∀ x y : S.aoy.carrier, ∃ γ : ℝ → S.aoy.carrier,
      γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (γ s) (γ t) = |s - t| * dist x y := by
  intro x y
  exact adHJ S hsplit x y
end aQW
end Poincare.GromovHausdorff
end
end
section
open Set
open scoped Manifold ContDiff Topology
open Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface.Euler
theorem b9v (a b : Plane) :
    adz a b '' Icc (0 : ℝ) 1 = affineSegment ℝ a b := by
  unfold affineSegment
  congr 1
  funext t
  simp [adz, AffineMap.lineMap_apply, add_comm]
theorem gvm (a b : Plane) (t : ℝ) :
    adz a b t = AffineMap.lineMap a b t := by
  simp [adz, AffineMap.lineMap_apply, add_comm]
theorem fe1 (b : Qg (Fin 3) ℝ Plane) (k : Fin 3) :
    affineSegment ℝ (b (k.succAbove 0)) (b (k.succAbove 1)) ⊆ convexHull ℝ (range b) := by
  rw [affineSegment_eq_segment]
  exact segment_subset_convexHull (mem_range_self _) (mem_range_self _)
theorem hr5 (b : Qg (Fin 3) ℝ Plane) (k : Fin 3) :
    affineSegment ℝ (b (k.succAbove 0)) (b (k.succAbove 1)) ⊆
      frontier (convexHull ℝ (range b)) := by
  rw [dyu]
  intro z hz
  exact mem_iUnion.mpr ⟨k, hz⟩
theorem uPu (b : Qg (Fin 3) ℝ Plane) :
    range b ⊆ frontier (convexHull ℝ (range b)) := by
  rintro z ⟨v, rfl⟩
  fin_cases v
  · exact hr5 b 1 (by
      rw [← b9v]
      exact ⟨0, by simp, by simp [adz]⟩)
  · exact hr5 b 0 (by
      rw [← b9v]
      exact ⟨0, by simp, by simp [adz]⟩)
  · exact hr5 b 0 (by
      rw [← b9v]
      exact ⟨1, by simp, by simp [adz]⟩)
universe u v
variable {M : Type u} [Qd M]
theorem fFX
    (F : Qc Plane M) (b : Qg (Fin 3) ℝ Plane)
    (hsource : convexHull ℝ (range b) ⊆ F.source) (k v : Fin 3) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (heq : F (adz (b (k.succAbove 0)) (b (k.succAbove 1)) t) = F (b v)) :
    t = 0 ∨ t = 1 := by
  have acW := fe1 b k
    (b9v _ _ ▸ mem_image_of_mem _ ht)
  have h := congrArg (b.coord (k.succAbove 1))
    (F.injOn (hsource acW) (hsource (subset_convexHull ℝ _ (mem_range_self v))) heq)
  rw [gvm, AffineMap.apply_lineMap,
    AffineMap.lineMap_apply_ring] at h
  have hne : k.succAbove 1 ≠ k.succAbove 0 := by
    intro h
    have h10 : (1 : Fin 2) = 0 := Fin.succAbove_right_injective h
    norm_num at h10
  rw [b.coord_apply_ne hne, b.coord_apply_eq, b.coord_apply] at h
  split_ifs at h <;> simp_all
theorem h9j
    (F : Qc Plane M) (b : Qg (Fin 3) ℝ Plane)
    (hsource : convexHull ℝ (range b) ⊆ F.source) (k l : Fin 3) (hkl : k ≠ l) :
    ((F ∘ adz (b (k.succAbove 0)) (b (k.succAbove 1))) '' Icc (0 : ℝ) 1) ∩
      ((F ∘ adz (b (l.succAbove 0)) (b (l.succAbove 1))) '' Icc (0 : ℝ) 1) ⊆
      {F (b (k.succAbove 0)), F (b (k.succAbove 1))} := by
  rintro q ⟨⟨s, hs, rfl⟩, ⟨t, ht, heq⟩⟩
  have hsrc (i : Fin 3) (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) :
      adz (b (i.succAbove 0)) (b (i.succAbove 1)) w ∈ F.source :=
    hsource (fe1 b i
      (b9v _ _ ▸ mem_image_of_mem _ hw))
  have h := congrArg (b.coord l) (F.injOn (hsrc l t ht) (hsrc k s hs) heq)
  simp only [gvm, AffineMap.apply_lineMap,
    AffineMap.lineMap_apply_ring, b.coord_apply] at h
  have j6 : s = 0 ∨ s = 1 := by
    fin_cases k <;> fin_cases l
    all_goals first | exact (hkl rfl).elim |
      (norm_num [Fin.succAbove, Fin.lt_def, Fin.ext_iff] at h
       first | (left; linarith) | (right; linarith))
  rcases j6 with rfl | rfl <;> simp [adz]
theorem adKb
    (F : Qc Plane M) (b : Qg (Fin 3) ℝ Plane)
    (hsource : convexHull ℝ (range b) ⊆ F.source) :
    Function.Injective (fun k : Fin 3 =>
      (F ∘ adz (b (k.succAbove 0)) (b (k.succAbove 1))) '' Icc (0 : ℝ) 1) := by
  intro k l heq
  dsimp only at heq
  by_contra hkl
  have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hk := mem_image_of_mem
    (F ∘ adz (b (k.succAbove 0)) (b (k.succAbove 1))) ht
  have hl := heq ▸ hk
  have j6 := h9j F b hsource k l hkl ⟨hk, hl⟩
  rcases j6 with hzero | hone
  · have := fFX F b hsource k (k.succAbove 0) ht hzero
    norm_num at this
  · have := fFX F b hsource k (k.succAbove 1) ht
      (mem_singleton_iff.mp hone)
    norm_num at this
variable [Qj Plane M] [Qm (𝓡 2) ∞ M]
theorem jlp
    (F : Qc Plane M) (b : Qg (Fin 3) ℝ Plane)
    (hsource : convexHull ℝ (range b) ⊆ F.source) (k : Fin 3) (edge : aVx M)
    (hinj : InjOn edge.map (Icc (0 : ℝ) 1))
    (himage : edge.map '' Icc (0 : ℝ) 1 =
      (F ∘ adz (b (k.succAbove 0)) (b (k.succAbove 1))) '' Icc (0 : ℝ) 1) :
    edge.map 0 ∈ ({F (b (k.succAbove 0)), F (b (k.succAbove 1))} : Set M) ∧
      edge.map 1 ∈ ({F (b (k.succAbove 0)), F (b (k.succAbove 1))} : Set M) := by
  let e := F ∘ adz (b (k.succAbove 0)) (b (k.succAbove 1))
  let param : M → ℝ := fun q => b.coord (k.succAbove 1) (F.symm q)
  let f := param ∘ edge.map
  have hsrc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      adz (b (k.succAbove 0)) (b (k.succAbove 1)) t ∈ F.source :=
    hsource (fe1 b k
      (b9v _ _ ▸ mem_image_of_mem _ ht))
  have u7 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : param (e t) = t := by
    dsimp only [param, e, Function.comp_apply]
    rw [F.left_inv (hsrc t ht), gvm,
      AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]
    have hne : k.succAbove 1 ≠ k.succAbove 0 := by
      intro h
      have h10 : (1 : Fin 2) = 0 := Fin.succAbove_right_injective h
      norm_num at h10
    rw [b.coord_apply_ne hne, b.coord_apply_eq]
    ring
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      f t ∈ Icc (0 : ℝ) 1 ∧ e (f t) = edge.map t := by
    obtain ⟨s, hs, heq⟩ := himage ▸ mem_image_of_mem edge.map ht
    have hfs : f t = s := by change param (edge.map t) = s; rw [← heq, u7 s hs]
    exact ⟨hfs ▸ hs, by rw [hfs]; exact heq⟩
  have htarget : MapsTo edge.map (Icc (0 : ℝ) 1) F.target := by
    intro t ht
    rw [← (hf t ht).2]
    exact F.map_source (hsrc _ (hf t ht).1)
  have hcont : ContinuousOn f (Icc (0 : ℝ) 1) :=
    (continuous_barycentric_coord b (k.succAbove 1)).comp_continuousOn
      (F.symm.continuousOn.comp edge.smooth.continuousOn htarget)
  have hfi : InjOn f (Icc (0 : ℝ) 1) := by
    intro s hs t ht heq
    apply hinj hs ht
    rw [← (hf s hs).2, ← (hf t ht).2, heq]
  have hsurj (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : ∃ t ∈ Icc (0 : ℝ) 1, f t = v := by
    have hev : e v ∈ edge.map '' Icc (0 : ℝ) 1 := by rw [himage]; exact mem_image_of_mem e hv
    obtain ⟨t, ht, heq⟩ := hev
    exact ⟨t, ht, by change param (edge.map t) = v; rw [heq, u7 v hv]⟩
  obtain ⟨s, hs, hs0⟩ := hsurj 0 (by simp)
  obtain ⟨t, ht, ht1⟩ := hsurj 1 (by simp)
  have hz : (0 : ℝ) ∈ Icc 0 1 := by simp
  have ho : (1 : ℝ) ∈ Icc 0 1 := by simp
  have j6 : (f 0 = 0 ∧ f 1 = 1) ∨ (f 0 = 1 ∧ f 1 = 0) := by
    rcases hcont.strictMonoOn_of_injOn_Icc' (by norm_num) hfi with hmono | hanti
    · left
      constructor
      · have hle := hmono.monotoneOn hz hs hs.1
        rw [hs0] at hle
        exact le_antisymm hle (hf 0 hz).1.1
      · have hle := hmono.monotoneOn ht ho ht.2
        rw [ht1] at hle
        exact le_antisymm (hf 1 ho).1.2 hle
    · right
      constructor
      · have hle := hanti.antitoneOn hz ht ht.1
        rw [ht1] at hle
        exact le_antisymm (hf 0 hz).1.2 hle
      · have hle := hanti.antitoneOn hs ho hs.2
        rw [hs0] at hle
        exact le_antisymm hle (hf 1 ho).1.1
  rw [← (hf 0 (by simp)).2, ← (hf 1 (by simp)).2]
  rcases j6 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;>
    simp [e, adz]
theorem adKc
    (F : Qc Plane M) (b : Qg (Fin 3) ℝ Plane)
    (hsource : convexHull ℝ (range b) ⊆ F.source) (k : Fin 3) (edge : aVx M)
    (hinj : InjOn edge.map (Icc (0 : ℝ) 1))
    (himage : edge.map '' Icc (0 : ℝ) 1 =
      (F ∘ adz (b (k.succAbove 0)) (b (k.succAbove 1))) '' Icc (0 : ℝ) 1) :
    ({edge.map 0, edge.map 1} : Set M) =
      {F (b (k.succAbove 0)), F (b (k.succAbove 1))} := by
  have hne : edge.map 0 ≠ edge.map 1 := by
    intro h
    have := hinj (by simp) (by simp) h
    norm_num at this
  obtain ⟨hzero, hone⟩ := jlp F b hsource k edge hinj himage
  simp only [mem_insert_iff, mem_singleton_iff] at hzero hone
  rcases hzero with hzero | hzero <;> rcases hone with hone | hone
  · exact (hne (hzero.trans hone.symm)).elim
  · rw [hzero, hone]
  · rw [hzero, hone, pair_comm]
  · exact (hne (hzero.trans hone.symm)).elim
theorem iaj
    [T2Space M] {I : Type v} (face : I → auq M)
    (F : I → Qc Plane M) (b : I → Qg (Fin 3) ℝ Plane)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (fq : ∀ i k, ((face i).boundary k).map = F i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (hinj : ∀ i k, InjOn ((face i).boundary k).map (Icc (0 : ℝ) 1))
    (hinter : ∀ i j, i ≠ j →
      (∃ k l : Fin 3, (face i).carrier ∩ (face j).carrier =
          ((face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
          ((face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ w : Fin 3, (face i).carrier ∩ (face j).carrier ⊆ {F i (b i w)})
    (i j : I) (k l : Fin 3)
    (hne : ((face i).boundary k).map '' Icc (0 : ℝ) 1 ≠
      ((face j).boundary l).map '' Icc (0 : ℝ) 1) :
    (((face i).boundary k).map '' Icc (0 : ℝ) 1) ∩
      (((face j).boundary l).map '' Icc (0 : ℝ) 1) ⊆
      {((face i).boundary k).map 0, ((face i).boundary k).map 1} := by
  have j6 (i : I) (k : Fin 3) :
      ({((face i).boundary k).map 0, ((face i).boundary k).map 1} : Set M) =
        {F i (b i (k.succAbove 0)), F i (b i (k.succAbove 1))} := by
    simp [fq, adz]
  have hinc (i : I) (k : Fin 3) :
      ((face i).boundary k).map '' Icc (0 : ℝ) 1 ⊆ (face i).carrier :=
    ((face i).aPE k).trans (face i).aoL.frontier_subset
  have aap (i : I) (k l : Fin 3) (hkl : k ≠ l) :
      (((face i).boundary k).map '' Icc (0 : ℝ) 1) ∩
        (((face i).boundary l).map '' Icc (0 : ℝ) 1) ⊆
        {((face i).boundary k).map 0, ((face i).boundary k).map 1} := by
    rw [j6, fq, fq]
    exact h9j (F i) (b i) (hsource i) k l hkl
  by_cases hij : i = j
  · subst j
    exact aap i k l (fun hkl => hne (hkl ▸ rfl))
  intro q hq
  have go4 : q ∈ (face i).carrier ∩ (face j).carrier := ⟨hinc i k hq.1, hinc j l hq.2⟩
  rcases hinter i j hij with ⟨k', l', hk, hl⟩ | ⟨w, hw⟩
  · have hqi : q ∈ ((face i).boundary k').map '' Icc (0 : ℝ) 1 := hk ▸ go4
    have hqj : q ∈ ((face j).boundary l').map '' Icc (0 : ℝ) 1 := hl ▸ hqi
    by_cases hkk : k = k'
    · subst k'
      have hll : l' ≠ l := fun h => hne (h ▸ hl)
      have eLv := aap j l' l hll ⟨hqj, hq.2⟩
      obtain ⟨hzero, hone⟩ := jlp (F i) (b i)
        (hsource i) k ((face j).boundary l') (hinj j l') (by rw [← fq]; exact hl.symm)
      rw [j6]
      rcases eLv with hq0 | hq1
      · exact hq0 ▸ hzero
      · exact hq1 ▸ hone
    · exact aap i k k' hkk ⟨hq.1, hqi⟩
  · obtain ⟨t, ht, htq⟩ := hq.1
    have adKd : F i (adz (b i (k.succAbove 0)) (b i (k.succAbove 1)) t) =
        F i (b i w) := by
      change (F i ∘ adz (b i (k.succAbove 0)) (b i (k.succAbove 1))) t = _
      rw [← fq, htq]
      exact mem_singleton_iff.mp (hw go4)
    rcases fFX (F i) (b i) (hsource i) k w ht adKd with rfl | rfl
    · exact Or.inl htq.symm
    · exact Or.inr (mem_singleton_iff.mpr htq.symm)
end PoincareMT.Topology.Surface.Euler
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
theorem r2p
    (F : Qc (Qa ℝ (Fin 2)) (ℝ × ℝ))
    {p : Qa ℝ (Fin 2)} (hp : p ∈ F.source)
    {D : Set (Qa ℝ (Fin 2))} (hD : IsOpen D) (hpD : p ∈ D)
    (hF : Qi ℝ ∞ F D)
    (L : Qa ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ))
    (hd : HasFDerivAt F (L : Qa ℝ (Fin 2) →L[ℝ] (ℝ × ℝ)) p) :
    ∃ G : Qc (Qa ℝ (Fin 2)) (ℝ × ℝ),
      p ∈ G.source ∧ (∀ z, G z = F z) ∧ G.source ⊆ D ∧
      Qi ℝ ∞ G G.source ∧ Qi ℝ ∞ G.symm G.target := by
  have cmI := hF.contDiffAt (hD.mem_nhds hpD)
  have hInv : (fderiv ℝ F) ⁻¹'
      range (fun e : Qa ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ) =>
        (e : Qa ℝ (Fin 2) →L[ℝ] (ℝ × ℝ))) ∈ 𝓝 p := by
    apply (cmI.continuousAt_fderiv (by simp)).preimage_mem_nhds
    rw [hd.fderiv]
    exact L.nhds
  obtain ⟨V, asj, hVopen, hpV⟩ := _root_.mem_nhds_iff.mp hInv
  let G := F.restrOpen (D ∩ V) (hD.inter hVopen)
  have hGD : G.source ⊆ D := fun _ hz => hz.2.1
  refine ⟨G, ⟨hp, hpD, hpV⟩, fun _ => rfl, hGD, hF.mono hGD, ?_⟩
  intro q hq
  have aWh := G.map_target hq
  have cXU : ContDiffAt ℝ ∞ F (G.symm q) :=
    hF.contDiffAt (hD.mem_nhds (hGD aWh))
  obtain ⟨A, hA⟩ := asj aWh.2.2
  change (A : Qa ℝ (Fin 2) →L[ℝ] (ℝ × ℝ)) = fderiv ℝ F (G.symm q) at hA
  apply (G.contDiffAt_symm (f₀' := A) hq ?_ cXU).contDiffWithinAt
  change HasFDerivAt F (A : Qa ℝ (Fin 2) →L[ℝ] (ℝ × ℝ)) (G.symm q)
  rw [hA]
  exact (cXU.differentiableAt (by simp)).hasFDerivAt
universe u
variable {M : Type u} [Qd M]
  [Qj (Qa ℝ (Fin 2)) M] [Qm (𝓡 2) ∞ M]
theorem adK2 (x y : M) {rx ry : ℝ}
    (hrx : 0 < rx) (hry : 0 < ry)
    (c6h : closedBall (chartAt (Qa ℝ (Fin 2)) x x) rx ⊆
      (chartAt (Qa ℝ (Fin 2)) x).target)
    (cE7 : closedBall (chartAt (Qa ℝ (Fin 2)) y y) ry ⊆
      (chartAt (Qa ℝ (Fin 2)) y).target)
    {p : M} (hpx : p ∈ ar0 x rx) (hpy : p ∈ ar0 y ry)
    (l7 : cjO x rx y ry) :
    ∃ C : Qc (Qa ℝ (Fin 2)) M,
      p ∈ C.target ∧
      C.target ⊆ (chartAt (Qa ℝ (Fin 2)) x).source ∩
        (chartAt (Qa ℝ (Fin 2)) y).source ∧
      Qf (𝓡 2) (𝓡 2) ∞ C C.source ∧
      Qf (𝓡 2) (𝓡 2) ∞ C.symm C.target ∧
      C.symm p = m8.symm (ry ^ 2, rx ^ 2) ∧
      (∀ z ∈ C.source,
        ‖chartAt (Qa ℝ (Fin 2)) y (C z) -
          chartAt (Qa ℝ (Fin 2)) y y‖ ^ 2 = z 0 ∧
        ‖chartAt (Qa ℝ (Fin 2)) x (C z) -
          chartAt (Qa ℝ (Fin 2)) x x‖ ^ 2 = z 1) ∧
      (∀ z ∈ C.source, C z ∈ ar0 y ry ↔ z 0 = ry ^ 2) ∧
      (∀ z ∈ C.source, C z ∈ ar0 x rx ↔ z 1 = rx ^ 2) := by
  let ex := chartAt (Qa ℝ (Fin 2)) x
  let ey := chartAt (Qa ℝ (Fin 2)) y
  let D := (ey.symm.trans ex).source
  let f := fun w : Qa ℝ (Fin 2) => ‖w - ey y‖ ^ 2
  let g := fun w : Qa ℝ (Fin 2) => ‖ex (ey.symm w) - ex x‖ ^ 2
  have i8C := eFC x c6h hpx
  have eFE := eFC y cE7 hpy
  have hpD : ey p ∈ D := by
    refine ⟨ey.map_source eFE, ?_⟩
    change ey.symm (ey p) ∈ ex.source
    rwa [ey.left_inv eFE]
  have aNA : Qi ℝ ∞ (ex ∘ ey.symm) D := by
    have h := (contMDiffOn_chart (I := 𝓡 2) (n := ∞) (x := x)).comp
      ((contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (x := y)).mono
        (show D ⊆ ey.target from fun _ hz => hz.1)) (fun _ hz => hz.2)
    exact h.contDiffOn
  have hF7 : Qi ℝ ∞ f D :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffOn
  have hgOn : Qi ℝ ∞ g D :=
    (contDiff_norm_sq ℝ).comp_contDiffOn (aNA.sub contDiffOn_const)
  obtain ⟨aeh, ag6, hf, hg, hdf, v, hvf, hvg⟩ :=
    r2r x y hrx hry c6h cE7 hpx hpy l7
  obtain ⟨F, hpF, hF, _, _⟩ :=
    Poincare.Topology.Plane.Curves.kzi hf hg hdf hvf hvg
  have hFeq : (F : Qa ℝ (Fin 2) → ℝ × ℝ) = fun w => (f w, g w) := funext hF
  have hFOn : Qi ℝ ∞ F D := by
    rw [hFeq]
    exact hF7.prodMk hgOn
  obtain ⟨A, hA⟩ :=
    Poincare.Topology.Plane.Curves.kzh hdf hvf hvg
  have hdF : HasFDerivAt F (A : Qa ℝ (Fin 2) →L[ℝ] (ℝ × ℝ)) (ey p) := by
    rw [hFeq]
    convert! ((hf.differentiableAt (by simp)).hasFDerivAt).prodMk
      ((hg.differentiableAt (by simp)).hasFDerivAt) using 1
    exact ContinuousLinearMap.ext hA
  obtain ⟨G, hpG, a6r, hGD, hG, apS⟩ :=
    r2p F hpF (ey.symm.trans ex).open_source hpD hFOn A hdF
  let L := m8
  let H := L.toHomeomorph.toOpenPartialHomeomorph.trans G.symm
  let C := H.trans ey.symm
  have hH : Qi ℝ ∞ H H.source :=
    apS.comp L.contDiff.contDiffOn (fun _ hz => hz.2)
  have aNc : Qi ℝ ∞ H.symm H.target :=
    L.symm.contDiff.comp_contDiffOn (hG.mono (fun _ hz => hz.1))
  have hC : Qf (𝓡 2) (𝓡 2) ∞ C C.source :=
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (x := y)).comp
      (hH.contMDiffOn.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
  have aHi : Qf (𝓡 2) (𝓡 2) ∞ C.symm C.target :=
    aNc.contMDiffOn.comp
      ((contMDiffOn_chart (I := 𝓡 2) (n := ∞) (x := y)).mono (fun _ hz => hz.1))
      (fun _ hz => hz.2)
  have bXX : C.target ⊆ ex.source ∩ ey.source := by
    intro q hq
    refine ⟨?_, hq.1⟩
    have h := (hGD hq.2.1).2
    change ey.symm (ey q) ∈ ex.source at h
    rwa [ey.left_inv hq.1] at h
  have aae (z : Qa ℝ (Fin 2)) (hz : z ∈ C.source) :
      ‖ey (C z) - ey y‖ ^ 2 = z 0 ∧ ‖ex (C z) - ex x‖ ^ 2 = z 1 := by
    have h := G.right_inv hz.1.2
    rw [a6r, hF] at h
    have hpair : f (G.symm (L z)) = z 0 ∧ g (G.symm (L z)) = z 1 :=
      Prod.mk.inj h
    constructor
    · change ‖ey (ey.symm (G.symm (L z))) - ey y‖ ^ 2 = z 0
      rw [ey.right_inv (show G.symm (L z) ∈ ey.target from hz.2)]
      exact hpair.1
    · exact hpair.2
  refine ⟨C, ⟨eFE, hpG, mem_univ _⟩, bXX, hC, aHi, ?_, aae, ?_, ?_⟩
  · change L.symm (G (ey p)) = L.symm (ry ^ 2, rx ^ 2)
    rw [a6r, hF]
    exact congrArg L.symm (Prod.ext aeh ag6)
  · intro z hz
    rw [eFD y hry cE7 (bXX (C.map_source hz)).2,
      (aae z hz).1]
  · intro z hz
    rw [eFD x hrx c6h (bXX (C.map_source hz)).1,
      (aae z hz).2]
end PoincareMT.Topology.Surface
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [Qj (Qa ℝ (Fin 2)) M]
  [Qm (𝓡 2) ∞ M]
omit [T2Space M] [Qm (𝓡 2) ∞ M] in
theorem adLd (x : M) {r : ℝ} (hr : 0 < r)
    (htarget : closedBall (chartAt (Qa ℝ (Fin 2)) x x) r ⊆
      (chartAt (Qa ℝ (Fin 2)) x).target)
    {p : M} (hp : p ∈ ar0 x r) {s : Set M} (hs : s ∈ 𝓝 p) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ s ∧
      Finite (ConnectedComponents ((W \ ar0 x r) : Set M)) := by
  let c := chartAt (Qa ℝ (Fin 2)) x
  have hps := eFC x htarget hp
  obtain ⟨hf, hdf⟩ := nw8 x hr htarget hp
  have oW := (eFD x hr htarget hps).mp hp
  apply adKX c hps hf hdf
    (c.open_target.mem_nhds (c.map_source hps)) _ hs
  intro z hz
  have h := eFD x hr htarget (c.map_target hz)
  change c.symm z ∈ ar0 x r ↔ ‖c (c.symm z) - c x‖ ^ 2 = r ^ 2 at h
  rw [c.right_inv hz] at h
  change c.symm z ∈ ar0 x r ↔ ‖z - c x‖ ^ 2 = ‖c p - c x‖ ^ 2
  rw [show ‖c p - c x‖ ^ 2 = r ^ 2 from oW]
  exact h
omit [T2Space M] in
theorem r2w (x y : M) {rx ry : ℝ}
    (hrx : 0 < rx) (hry : 0 < ry)
    (c6h : closedBall (chartAt (Qa ℝ (Fin 2)) x x) rx ⊆
      (chartAt (Qa ℝ (Fin 2)) x).target)
    (cE7 : closedBall (chartAt (Qa ℝ (Fin 2)) y y) ry ⊆
      (chartAt (Qa ℝ (Fin 2)) y).target)
    {p : M} (hpx : p ∈ ar0 x rx) (hpy : p ∈ ar0 y ry)
    (l7 : cjO x rx y ry)
    {s : Set M} (hs : s ∈ 𝓝 p) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ s ∧
      Finite (ConnectedComponents ((W \ (ar0 x rx ∪ ar0 y ry)) : Set M)) := by
  obtain ⟨aeh, ag6, hf, hg, hdf, v, hvf, hvg⟩ :=
    r2r x y hrx hry c6h cE7 hpx hpy l7
  obtain ⟨N, hN, hpN, _, hly, hlx⟩ :=
    adK6 x y hrx hry c6h cE7 hpx hpy
  apply adKY
    (chartAt (Qa ℝ (Fin 2)) y)
    (eFC y cE7 hpy) hf hg hdf hvf hvg
    (hN.mem_nhds hpN) _ hs
  intro z hz
  simp only [mem_union, hlx z hz, hly z hz, aeh, ag6, or_comm]
theorem adLe
    (s : Finset M) (r : M → ℝ) (hpos : ∀ x ∈ s, 0 < r x)
    (htarget : ∀ x ∈ s,
      closedBall (chartAt (Qa ℝ (Fin 2)) x x) (r x) ⊆
        (chartAt (Qa ℝ (Fin 2)) x).target)
    (a4A : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z →
      ∀ p ∈ ar0 x (r x), p ∈ ar0 y (r y) →
        p ∉ ar0 z (r z))
    (l7 : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      cjO x (r x) y (r y) ∨
        cjO y (r y) x (r x))
    {p : M} (hp : p ∈ ⋃ x ∈ s, ar0 x (r x)) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧
      Finite (ConnectedComponents ((W \ (⋃ x ∈ s, ar0 x (r x))) : Set M)) := by
  obtain ⟨N, hN, hpN, hlocal | hlocal⟩ :=
    adLc s r htarget a4A hp
  · obtain ⟨i, hi, hpi, hlocal⟩ := hlocal
    obtain ⟨W, hW, hpW, hWN, hfin⟩ := adLd i
      (hpos i hi) (htarget i hi) hpi (hN.mem_nhds hpN)
    refine ⟨W, hW, hpW, ?_⟩
    have heq : W \ (⋃ x ∈ s, ar0 x (r x)) = W \ ar0 i (r i) := by
      ext q
      have hq : q ∈ N → (q ∈ ⋃ x ∈ s, ar0 x (r x) ↔ q ∈ ar0 i (r i)) := by
        intro hqN
        simpa only [mem_inter_iff, hqN, true_and] using Iff.of_eq (congrArg (q ∈ ·) hlocal)
      simp only [mem_sdiff]
      exact and_congr_right fun hqW => not_congr (hq (hWN hqW))
    rwa [heq]
  · obtain ⟨i, hi, j, hj, hij, hpi, hlocal⟩ := hlocal
    have hex : ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ N ∧
        Finite (ConnectedComponents ((W \ (ar0 i (r i) ∪ ar0 j (r j))) : Set M)) := by
      rcases l7 i hi j hj hij with hreg | hreg
      · exact r2w i j (hpos i hi) (hpos j hj)
          (htarget i hi) (htarget j hj) hpi.1 hpi.2 hreg (hN.mem_nhds hpN)
      · rw [union_comm (ar0 i (r i))]
        exact r2w j i
          (hpos j hj) (hpos i hi) (htarget j hj) (htarget i hi) hpi.2 hpi.1 hreg
          (hN.mem_nhds hpN)
    obtain ⟨W, hW, hpW, hWN, hfin⟩ := hex
    refine ⟨W, hW, hpW, ?_⟩
    have heq : W \ (⋃ x ∈ s, ar0 x (r x)) =
        W \ (ar0 i (r i) ∪ ar0 j (r j)) := by
      ext q
      have hq : q ∈ N → (q ∈ ⋃ x ∈ s, ar0 x (r x) ↔
          q ∈ ar0 i (r i) ∪ ar0 j (r j)) := by
        intro hqN
        simpa only [mem_inter_iff, hqN, true_and] using Iff.of_eq (congrArg (q ∈ ·) hlocal)
      simp only [mem_sdiff]
      exact and_congr_right fun hqW => not_congr (hq (hWN hqW))
    rwa [heq]
theorem r2x
    (s : Finset M) (r : M → ℝ) (hpos : ∀ x ∈ s, 0 < r x)
    (htarget : ∀ x ∈ s,
      closedBall (chartAt (Qa ℝ (Fin 2)) x x) (r x) ⊆
        (chartAt (Qa ℝ (Fin 2)) x).target)
    (hcover : (⋃ x ∈ s, (chartAt (Qa ℝ (Fin 2)) x).symm ''
      ball (chartAt (Qa ℝ (Fin 2)) x x) (r x)) = (univ : Set M))
    (a4A : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z →
      ∀ p ∈ ar0 x (r x), p ∈ ar0 y (r y) →
        p ∉ ar0 z (r z))
    (l7 : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      cjO x (r x) y (r y) ∨
        cjO y (r y) x (r x)) :
    Finite (ConnectedComponents ((acU s r)ᶜ : Set M)) := by
  apply adLf s r hpos htarget hcover
  rw [nxb s r hpos htarget]
  exact fun p hp => adLe
    s r hpos htarget a4A l7 hp
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Topology Matrix
open Poincare.Topology.Plane.Curves Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [Qj (Qa ℝ (Fin 2)) M] [Qm (𝓡 2) ∞ M]
namespace bCf
variable {F : Qc (Qa ℝ (Fin 2)) M}
  {lo hi : ℝ → ℝ} {a b : ℝ} {hab : a < b}
  (B : bCf F lo hi hab)
  {U : Set ℝ} (hU : IsOpen U)
  (hlo : Qi ℝ ∞ lo U) (hhi : Qi ℝ ∞ hi U)
noncomputable def adI (_B : bCf F lo hi hab)
    (hU : IsOpen U) (hlo : Qi ℝ ∞ lo U) (hhi : Qi ℝ ∞ hi U) :
    Qc (Qa ℝ (Fin 2)) M :=
  (((m8.toHomeomorph.toOpenPartialHomeomorph.trans
    (dm8 (hU.inter (isOpen_interior (s := {t | lo t < hi t})))
      (hlo.mono inter_subset_left) (hhi.mono inter_subset_left)
      (fun t ht => show t ∈ {t | lo t < hi t} from interior_subset ht.2))).trans
    m8.symm.toHomeomorph.toOpenPartialHomeomorph).trans F)
noncomputable def aa5 (_B : bCf F lo hi hab) :
    Bool → Qg (Fin 3) ℝ (Qa ℝ (Fin 2))
  | false => bdz hab zero_lt_one
  | true => bmf hab zero_lt_one
omit [T2Space M] in
theorem adL1 (i : Bool) :
    (B.face i).map = B.adI hU hlo hhi := by
  cases i
  · exact B.fAm
  · exact B.kz0.trans B.fAm
omit [T2Space M] in
theorem adL2 (i : Bool) :
    (B.face i).source = convexHull ℝ (range (B.aa5 i)) := by
  cases i
  · exact B.nxh
  · exact B.nxk
omit [T2Space M] in
theorem aLP (i : Bool) :
    (B.face i).carrier = B.adI hU hlo hhi ''
      convexHull ℝ (range (B.aa5 i)) := by
  rw [(B.face i).bOw, B.adL1 hU hlo hhi,
    B.adL2]
omit [T2Space M] in
theorem ce5
    (hF : Qf (𝓡 2) (𝓡 2) ∞ F F.source) :
    Qf (𝓡 2) (𝓡 2) ∞ (B.adI hU hlo hhi)
      (B.adI hU hlo hhi).source := by
  let L := m8
  let G := dm8 (hU.inter (isOpen_interior (s := {t | lo t < hi t})))
    (hlo.mono inter_subset_left) (hhi.mono inter_subset_left)
    (fun t ht => show t ∈ {t | lo t < hi t} from interior_subset ht.2)
  let H := (L.toHomeomorph.toOpenPartialHomeomorph.trans G).trans
    L.symm.toHomeomorph.toOpenPartialHomeomorph
  have hG : Qi ℝ ∞ G G.source :=
    jyj (hlo.mono inter_subset_left) (hhi.mono inter_subset_left)
  have hH : Qi ℝ ∞ H H.source :=
    L.symm.contDiff.comp_contDiffOn
      (hG.comp L.contDiff.contDiffOn (fun _ hz => hz.1.2))
  exact hF.comp (hH.contMDiffOn.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
omit [T2Space M] in
theorem ckO
    (auc : Qf (𝓡 2) (𝓡 2) ∞ F.symm F.target) :
    Qf (𝓡 2) (𝓡 2) ∞ (B.adI hU hlo hhi).symm
      (B.adI hU hlo hhi).target := by
  let L := m8
  let G := dm8 (hU.inter (isOpen_interior (s := {t | lo t < hi t})))
    (hlo.mono inter_subset_left) (hhi.mono inter_subset_left)
    (fun t ht => show t ∈ {t | lo t < hi t} from interior_subset ht.2)
  let H := (L.toHomeomorph.toOpenPartialHomeomorph.trans G).trans
    L.symm.toHomeomorph.toOpenPartialHomeomorph
  have apS : Qi ℝ ∞ G.symm G.target :=
    jyk (hlo.mono inter_subset_left) (hhi.mono inter_subset_left)
      (fun t ht => show t ∈ {t | lo t < hi t} from interior_subset ht.2)
  have aNc : Qi ℝ ∞ H.symm H.target :=
    L.symm.contDiff.comp_contDiffOn
      (apS.comp L.contDiff.contDiffOn (fun _ hz => hz.2.1))
  exact aNc.contMDiffOn.comp (auc.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
omit [T2Space M] in
theorem kRS (hI : Icc a b ⊆ U) :
    {z : Qa ℝ (Fin 2) | z 0 ∈ Icc a b ∧ z 1 ∈ Icc (0 : ℝ) 1} ⊆
      (B.adI hU hlo hhi).source := by
  intro z hz
  refine ⟨⟨⟨mem_univ _, ?_⟩, mem_univ _⟩, ?_⟩
  · refine ⟨⟨hI hz.1, mem_interior_iff_mem_nhds.mpr ?_⟩, mem_univ _⟩
    exact ((hlo _ (hI hz.1)).continuousWithinAt.continuousAt
      (hU.mem_nhds (hI hz.1))).eventually_lt
      ((hhi _ (hI hz.1)).continuousWithinAt.continuousAt
        (hU.mem_nhds (hI hz.1))) (B.gap _ hz.1)
  · apply B.a2C
    change m8
      (m8.symm (a5k lo hi (m8 z))) ∈
        {q : ℝ × ℝ | q.1 ∈ Icc a b ∧ lo q.1 ≤ q.2 ∧ q.2 ≤ hi q.1}
    rw [m8.apply_symm_apply, ← i8p B.gap]
    exact ⟨m8 z, hz, rfl⟩
omit [T2Space M] in
theorem bdy (hI : Icc a b ⊆ U) (i : Bool) :
    convexHull ℝ (range (B.aa5 i)) ⊆ (B.adI hU hlo hhi).source := by
  apply Subset.trans _ (B.kRS hU hlo hhi hI)
  rw [← dNS hab zero_lt_one]
  cases i
  · exact subset_union_left
  · exact subset_union_right
omit [T2Space M] in
theorem nxl (i : Bool) :
    B.adI hU hlo hhi '' convexHull ℝ (range (B.aa5 i)) ⊆
      (chartAt (Qa ℝ (Fin 2)) (B.face i).chart).source := by
  rw [← B.aLP hU hlo hhi]
  exact (B.face i).cGO
theorem c0p (hI : Icc a b ⊆ U) (i : Bool) :
    frontier (B.face i).carrier = B.adI hU hlo hhi ''
      frontier (convexHull ℝ (range (B.aa5 i))) := by
  let C := B.adI hU hlo hhi
  let K := convexHull ℝ (range (B.aa5 i))
  have hK : Ql K := (finite_range (B.aa5 i)).isCompact_convexHull ℝ
  have hsub : K ⊆ C.source := B.bdy hU hlo hhi hI i
  have himage : C '' K ⊆ C.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact C.map_source (hsub hz)
  have cHM := hK.image_of_continuousOn (C.continuousOn.mono hsub)
  have g6b : C.IsImage K (C '' K) := by
    intro z hz
    constructor
    · rintro ⟨w, hw, heq⟩
      exact C.injOn (hsub hw) hz heq ▸ hw
    · exact mem_image_of_mem C
  rw [B.aLP hU hlo hhi]
  simpa only [inter_eq_right.mpr (hK.isClosed.frontier_subset.trans hsub),
    inter_eq_right.mpr (cHM.isClosed.frontier_subset.trans himage)] using
    g6b.frontier.image_eq.symm
omit [T2Space M] in
private theorem r25 (hI : Icc a b ⊆ U) :
    (B.lower.boundary 1).map '' Icc (0 : ℝ) 1 =
      (B.adI hU hlo hhi ∘ adz
        (!₂[a, 0] : Qa ℝ (Fin 2)) !₂[b, 1]) '' Icc (0 : ℝ) 1 := by
  rw [← B.nxm]
  change (B.face false).carrier ∩ (B.face true).carrier = _
  rw [B.aLP hU hlo hhi,
    B.aLP hU hlo hhi,
    ← (B.adI hU hlo hhi).injOn.image_inter
      (B.bdy hU hlo hhi hI false)
      (B.bdy hU hlo hhi hI true)]
  change B.adI hU hlo hhi ''
    (convexHull ℝ (range (bdz hab zero_lt_one)) ∩
      convexHull ℝ (range (bmf hab zero_lt_one))) = _
  rw [rZN hab zero_lt_one]
  have acW : adz (!₂[a, 0] : Qa ℝ (Fin 2)) !₂[b, 1] ''
      Icc (0 : ℝ) 1 = affineSegment ℝ (!₂[a, 0] : Qa ℝ (Fin 2)) !₂[b, 1] := by
    unfold affineSegment
    congr 1
    funext t
    simp [adz, AffineMap.lineMap_apply, add_comm]
  rw [← acW, image_image]
  rfl
omit [T2Space M] in
theorem ckQ (hI : Icc a b ⊆ U) (i : Bool) (k : Fin 3) :
    ((B.face i).boundary k).map '' Icc (0 : ℝ) 1 =
      (B.adI hU hlo hhi ∘ adz
        (B.aa5 i (k.succAbove 0)) (B.aa5 i (k.succAbove 1))) ''
          Icc (0 : ℝ) 1 := by
  cases i <;> fin_cases k
  · apply congrArg (fun f : ℝ → M => f '' Icc (0 : ℝ) 1)
    funext t
    change (B.lower.boundary 0).map t = _
    rw [B.right_edge]
    change F (m8.symm (b, lo b + t * (hi b - lo b))) =
      F (m8.symm (a5k lo hi
        (m8 (adz !₂[b, 0] !₂[b, 1] t))))
    have he : m8
        (adz (!₂[b, 0] : Qa ℝ (Fin 2)) !₂[b, 1] t) = (b, t) := by
      ext <;> simp [adz, m8]
    rw [he]
    rfl
  · exact B.r25 hU hlo hhi hI
  · apply congrArg (fun f : ℝ → M => f '' Icc (0 : ℝ) 1)
    funext t
    change (B.lower.boundary 2).map t = _
    rw [B.fFS]
    change F (m8.symm (a + t * (b - a), lo (a + t * (b - a)))) =
      F (m8.symm (a5k lo hi
        (m8 (adz !₂[a, 0] !₂[b, 0] t))))
    have he : m8
        (adz (!₂[a, 0] : Qa ℝ (Fin 2)) !₂[b, 0] t) =
          (a + t * (b - a), 0) := by
      ext <;> simp [adz, m8]
    rw [he, kRW]
  · apply congrArg (fun f : ℝ → M => f '' Icc (0 : ℝ) 1)
    funext t
    change (B.upper.boundary 0).map t = _
    rw [B.kzY]
    change F (m8.symm (a + t * (b - a), hi (a + t * (b - a)))) =
      F (m8.symm (a5k lo hi
        (m8 (adz !₂[a, 1] !₂[b, 1] t))))
    have he : m8
        (adz (!₂[a, 1] : Qa ℝ (Fin 2)) !₂[b, 1] t) =
          (a + t * (b - a), 1) := by
      ext <;> simp [adz, m8]
    rw [he, r0e]
  · change (B.upper.boundary 1).map '' Icc (0 : ℝ) 1 = _
    rw [← B.kz1]
    exact B.r25 hU hlo hhi hI
  · apply congrArg (fun f : ℝ → M => f '' Icc (0 : ℝ) 1)
    funext t
    change (B.upper.boundary 2).map t = _
    rw [B.left_edge]
    change F (m8.symm (a, lo a + t * (hi a - lo a))) =
      F (m8.symm (a5k lo hi
        (m8 (adz !₂[a, 0] !₂[a, 1] t))))
    have he : m8
        (adz (!₂[a, 0] : Qa ℝ (Fin 2)) !₂[a, 1] t) = (a, t) := by
      ext <;> simp [adz, m8]
    rw [he]
    rfl
end bCf
namespace ajc
variable {F : Qc (Qa ℝ (Fin 2)) M}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
noncomputable def adI (i : Fin B.interface.count × Bool) :
    Qc (Qa ℝ (Fin 2)) M :=
  (B.pair i.1).adI
    (B.interface.aKJ B.acq B.ajT i.1).parameter.open_target
    contDiffOn_const
    ((B.interface.aKJ B.acq B.ajT i.1).cPe
      B.ajT)
noncomputable def aa5 (i : Fin B.interface.count × Bool) :
    Qg (Fin 3) ℝ (Qa ℝ (Fin 2)) := (B.pair i.1).aa5 i.2
omit [T2Space M] in
theorem aLP (i : Fin B.interface.count × Bool) :
    (B.face i).carrier = B.adI i '' convexHull ℝ (range (B.aa5 i)) :=
  (B.pair i.1).aLP _ _ _ i.2
omit [T2Space M] in
theorem ce5
    (hF : Qf (𝓡 2) (𝓡 2) ∞ F F.source) (i : Fin B.interface.count × Bool) :
    Qf (𝓡 2) (𝓡 2) ∞ (B.adI i) (B.adI i).source :=
  (B.pair i.1).ce5 _ _ _
    (fGl F hF B.cuts B.acq B.ajT)
omit [T2Space M] in
theorem ckO
    (auc : Qf (𝓡 2) (𝓡 2) ∞ F.symm F.target) (i : Fin B.interface.count × Bool) :
    Qf (𝓡 2) (𝓡 2) ∞ (B.adI i).symm (B.adI i).target :=
  (B.pair i.1).ckO _ _ _
    (gpM F auc B.cuts B.acq B.ajT)
omit [T2Space M] in
theorem bdy (i : Fin B.interface.count × Bool) :
    convexHull ℝ (range (B.aa5 i)) ⊆ (B.adI i).source :=
  (B.pair i.1).bdy _ _ _
    (fun _ ht => (B.interface.aKJ B.acq B.ajT i.1).dk4
      ht) i.2
omit [T2Space M] in
theorem nxl (i : Fin B.interface.count × Bool) :
    B.adI i '' convexHull ℝ (range (B.aa5 i)) ⊆
      (chartAt (Qa ℝ (Fin 2)) (B.face i).chart).source :=
  (B.pair i.1).nxl _ _ _ i.2
theorem c0p (i : Fin B.interface.count × Bool) :
    frontier (B.face i).carrier = B.adI i ''
      frontier (convexHull ℝ (range (B.aa5 i))) :=
  (B.pair i.1).c0p _ _ _
    (fun _ ht => (B.interface.aKJ B.acq B.ajT i.1).dk4
      ht) i.2
omit [T2Space M] in
theorem ckQ (i : Fin B.interface.count × Bool) (k : Fin 3) :
    ((B.face i).boundary k).map '' Icc (0 : ℝ) 1 =
      (B.adI i ∘ adz
        (B.aa5 i (k.succAbove 0)) (B.aa5 i (k.succAbove 1))) '' Icc (0 : ℝ) 1 :=
  (B.pair i.1).ckQ _ _ _
    (fun _ ht => (B.interface.aKJ B.acq B.ajT i.1).dk4
      ht) i.2 k
end ajc
end PoincareMT.Topology.Surface
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology Matrix
open Poincare.Topology.Plane.Curves Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface.ajc
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [Qj (Qa ℝ (Fin 2)) M] [Qm (𝓡 2) ∞ M]
  {F : Qc (Qa ℝ (Fin 2)) M}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
omit [T2Space M] in
theorem n6A {i j : Fin B.interface.count} {t : ℝ}
    (hi : t ∈ Icc (B.cut i.castSucc) (B.cut i.succ))
    (hj : t ∈ Icc (B.cut j.castSucc) (B.cut j.succ)) :
    B.aur i t = B.aur j t := by
  have aj4 {i j : Fin B.interface.count} (hij : i < j)
      (hi : t ∈ Icc (B.cut i.castSucc) (B.cut i.succ))
      (hj : t ∈ Icc (B.cut j.castSucc) (B.cut j.succ)) :
      B.aur i t = B.aur j t := by
    have hle : i.succ ≤ j.castSucc := by
      change (i : ℕ) + 1 ≤ j
      exact hij
    have ahw : B.cut i.succ = B.cut j.castSucc :=
      le_antisymm (B.aof.monotone hle) (hj.1.trans hi.2)
    have he : i.succ = j.castSucc := B.aof.injective ahw
    have ht : t = B.cut i.succ := le_antisymm hi.2 (ahw.symm ▸ hj.1)
    rw [ht, (B.a1s i).2, he, (B.a1s j).1]
  rcases lt_trichotomy i j with hij | hij | hij
  · exact aj4 hij hi hj
  · subst j
    rfl
  · exact (aj4 hij hj hi).symm
noncomputable def height (t : ℝ) : ℝ :=
  if h : ∃ i : Fin B.interface.count, t ∈ Icc (B.cut i.castSucc) (B.cut i.succ)
    then B.aur h.choose t else 0
omit [T2Space M] in
theorem ce4 {i : Fin B.interface.count} {t : ℝ}
    (ht : t ∈ Icc (B.cut i.castSucc) (B.cut i.succ)) : B.height t = B.aur i t := by
  have h : ∃ j : Fin B.interface.count, t ∈ Icc (B.cut j.castSucc) (B.cut j.succ) := ⟨i, ht⟩
  rw [height, dif_pos h]
  exact B.n6A h.choose_spec ht
omit [T2Space M] in
theorem erF : ContinuousOn B.height (Icc (0 : ℝ) 1) := by
  rw [← B.dkT]
  apply (locallyFinite_of_finite _).continuousOn_iUnion (fun _ => isClosed_Icc)
  intro i
  let G := B.interface.aKJ B.acq B.ajT i
  apply ((G.cPe B.ajT).continuousOn.mono
    (fun _ ht => G.dk4 ht)).congr
  intro t ht
  exact B.ce4 ht
omit [T2Space M] in
theorem height_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < B.height t := by
  rw [← B.dkT] at ht
  obtain ⟨i, hi⟩ := mem_iUnion.mp ht
  rw [B.ce4 hi]
  exact ((B.interface.aKJ B.acq B.ajT i).c8z hi).1
omit [T2Space M] in
theorem a7A : B.rE =
    {q : Qa ℝ (Fin 2) | (m8 q).1 ∈ Icc (0 : ℝ) 1 ∧
      0 ≤ (m8 q).2 ∧ (m8 q).2 ≤ B.height (m8 q).1} := by
  ext q
  constructor
  · intro hq
    obtain ⟨i, hi⟩ := mem_iUnion.mp hq
    refine ⟨?_, hi.2.1, ?_⟩
    · rw [← B.dkT]
      exact mem_iUnion.mpr ⟨i, hi.1⟩
    · rw [B.ce4 hi.1]
      exact hi.2.2
  · intro hq
    have ht := hq.1
    rw [← B.dkT] at ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    refine mem_iUnion.mpr ⟨i, hi, hq.2.1, ?_⟩
    rw [← B.ce4 hi]
    exact hq.2.2
omit [T2Space M] in
theorem a2C : B.rE ⊆ B.coordinates.source := by
  intro q hq
  obtain ⟨i, hi⟩ := mem_iUnion.mp hq
  exact (B.pair i).a2C hi
def carrier : Set M := ⋃ i, (B.face i).carrier
omit [T2Space M] in
theorem bOw : B.carrier = B.coordinates '' B.rE := B.cover
theorem aoL : IsClosed B.carrier :=
  isClosed_iUnion_of_finite fun i => (B.face i).aoL
omit [T2Space M] in
theorem dys : B.carrier ⊆ B.coordinates.target := by
  rw [B.bOw]
  rintro _ ⟨q, hq, rfl⟩
  exact B.coordinates.map_source (B.a2C hq)
omit [T2Space M] in
theorem mem_carrier_iff {z : M} (hz : z ∈ B.coordinates.target) :
    z ∈ B.carrier ↔ B.coordinates.symm z ∈ B.rE := by
  rw [B.bOw]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [B.coordinates.left_inv (B.a2C hq)]
  · intro hq
    exact ⟨B.coordinates.symm z, hq, B.coordinates.right_inv hz⟩
def bZa : Set (Qa ℝ (Fin 2)) :=
  {q | (m8 q).1 ∈ Ioo (0 : ℝ) 1 ∧
    0 < (m8 q).2 ∧ (m8 q).2 < B.height (m8 q).1}
omit [T2Space M] in
theorem adLP : IsOpen B.bZa := by
  let D : Set (Qa ℝ (Fin 2)) := {q | (m8 q).1 ∈ Ioo (0 : ℝ) 1}
  have hD : IsOpen D := isOpen_Ioo.preimage (continuous_fst.comp m8.continuous)
  have hH : ContinuousOn (fun q : Qa ℝ (Fin 2) =>
      B.height (m8 q).1 - (m8 q).2) D :=
    (B.erF.comp (continuous_fst.comp m8.continuous).continuousOn
      (fun _ hq => ⟨hq.1.le, hq.2.le⟩)).sub
        (continuous_snd.comp m8.continuous).continuousOn
  have htop := hH.isOpen_inter_preimage hD (isOpen_Ioi (a := (0 : ℝ)))
  have acR : IsOpen {q : Qa ℝ (Fin 2) | 0 < (m8 q).2} :=
    isOpen_Ioi.preimage (continuous_snd.comp m8.continuous)
  convert htop.inter acR using 1
  ext q
  simp only [bZa, D, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi, sub_pos]
  tauto
omit [T2Space M] in
theorem r2X : B.bZa ⊆ B.rE := by
  rw [B.a7A]
  intro q hq
  exact ⟨⟨hq.1.1.le, hq.1.2.le⟩, hq.2.1.le, hq.2.2.le⟩
omit [T2Space M] in
theorem nxg : B.coordinates '' B.bZa ⊆ interior B.carrier := by
  apply (B.coordinates.isOpen_image_of_subset_source B.adLP
    (B.r2X.trans B.a2C)).subset_interior_iff.mpr
  rw [B.bOw]
  exact image_mono B.r2X
omit [T2Space M] in
theorem c8p : B.height 0 = B.cuts.left.parameter ra := by
  have fO : B.agr.castSucc = 0 := rfl
  have hmem : (0 : ℝ) ∈ Icc (B.cut B.agr.castSucc) (B.cut B.agr.succ) := by
    rw [fO, B.aJ7]
    exact ⟨le_rfl, by simpa only [fO, B.aJ7] using
      (B.aof           (Fin.castSucc_lt_succ (i := B.agr))).le⟩
  rw [B.ce4 hmem]
  have h := (B.a1s B.agr).1
  rw [fO, B.aJ7, B.interface.dyB] at h
  exact h
omit [T2Space M] in
theorem crF : B.height 1 = B.cuts.right.parameter rb := by
  have hlast : B.agp.succ = Fin.last B.interface.count := by
    apply Fin.ext
    dsimp [agp]
    have hn := B.interface.count_pos
    omega
  have hmem : (1 : ℝ) ∈ Icc (B.cut B.agp.castSucc) (B.cut B.agp.succ) := by
    rw [hlast, B.aId]
    exact ⟨by simpa only [hlast, B.aId] using
      (B.aof   (Fin.castSucc_lt_succ (i := B.agp))).le, le_rfl⟩
  rw [B.ce4 hmem]
  have h := (B.a1s B.agp).2
  rw [hlast, B.aId, B.interface.cGM] at h
  exact h
def akz (_B : ajc F lo a b ua wa ub wb ra rb) : Set M :=
  (fun x => F (m8.symm (x, lo x))) '' Icc a b
def bqG : Set M := ⋃ i : Fin B.interface.count,
  (fun q : ℝ × ℝ => F (m8.symm q)) ''
    segment ℝ
      (B.interface.cut i.castSucc, lo (B.interface.cut i.castSucc) + B.interface.height i.castSucc)
      (B.interface.cut i.succ, lo (B.interface.cut i.succ) + B.interface.height i.succ)
def akV (_B : ajc F lo a b ua wa ub wb ra rb) : Set M :=
  (fun q : ℝ × ℝ => F (m8.symm q)) ''
  segment ℝ (a, lo a) (a + ra * ua, lo a + ra * wa)
def ajW (_B : ajc F lo a b ua wa ub wb ra rb) : Set M :=
  (fun q : ℝ × ℝ => F (m8.symm q)) ''
  segment ℝ (b, lo b) (b + rb * ub, lo b + rb * wb)
omit [T2Space M] in
theorem dNJ :
    (fun t => B.coordinates (m8.symm (t, B.height t))) '' Icc (0 : ℝ) 1 =
      B.bqG := by
  rw [← B.dkT, image_iUnion]
  apply iUnion_congr
  intro i
  let G := B.interface.aKJ B.acq B.ajT i
  calc
    _ = (fun q : ℝ × ℝ => F (m8.symm q)) ''
        ((fun t => B.cuts.coordinates B.acq B.ajT (t, G.aur t)) ''
          Icc (B.cut i.castSucc) (B.cut i.succ)) := by
      rw [image_image]
      apply image_congr
      intro t ht
      rw [B.ce4 ht, B.eJ7]
    _ = _ := congrArg (fun S => (fun q : ℝ × ℝ => F (m8.symm q)) '' S)
      (G.kzl B.acq B.ajT)
private theorem r2Y {η : ℝ} (hη : 0 ≤ η) :
    (fun t : ℝ => t * η) '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) η := by
  simpa using (continuous_id.mul_const η).continuousOn.image_Icc_of_monotoneOn
    (zero_le_one : (0 : ℝ) ≤ 1) (fun x _ y _ hxy => mul_le_mul_of_nonneg_right hxy hη)
omit [T2Space M] in
theorem cGN :
    (fun z => B.coordinates (m8.symm (0, z))) '' Icc (0 : ℝ) (B.height 0) =
      B.akV := by
  unfold akV
  rw [← B.fbO, ← r2Y (B.height_pos (by simp)).le, image_image]
  congr 1
  funext t
  rw [(B.pair B.agr).left_edge]
  have fO : B.agr.castSucc = 0 := rfl
  have hh := (B.a1s B.agr).1
  rw [fO, B.aJ7, B.interface.dyB] at hh
  change B.coordinates (m8.symm (0, t * B.height 0)) =
    B.coordinates (m8.symm
      (B.cut B.agr.castSucc, 0 + t * (B.aur B.agr
        (B.cut B.agr.castSucc) - 0)))
  rw [fO, B.aJ7, hh, B.c8p, sub_zero, zero_add]
omit [T2Space M] in
theorem cyZ :
    (fun z => B.coordinates (m8.symm (1, z))) '' Icc (0 : ℝ) (B.height 1) =
      B.ajW := by
  unfold ajW
  rw [← B.ffy, ← r2Y (B.height_pos (by simp)).le, image_image]
  congr 1
  funext t
  rw [(B.pair B.agp).right_edge]
  have hlast : B.agp.succ = Fin.last B.interface.count := by
    apply Fin.ext
    dsimp [agp]
    have hn := B.interface.count_pos
    omega
  have hh := (B.a1s B.agp).2
  rw [hlast, B.aId, B.interface.cGM] at hh
  change B.coordinates (m8.symm (1, t * B.height 1)) =
    B.coordinates (m8.symm
      (B.cut B.agp.succ, 0 + t * (B.aur B.agp
        (B.cut B.agp.succ) - 0)))
  rw [hlast, B.aId, hh, B.crF, sub_zero, zero_add]
theorem adLQ : frontier B.carrier ⊆
    B.akz ∪ B.bqG ∪ B.akV ∪ B.ajW := by
  intro z hz
  have hzB := B.aoL.frontier_subset hz
  rw [B.bOw] at hzB
  obtain ⟨q, hq, rfl⟩ := hzB
  have hq' := hq
  rw [B.a7A] at hq'
  have jU {x y : ℝ} (hx : x = (m8 q).1)
      (hy : y = (m8 q).2) :
      B.coordinates (m8.symm (x, y)) = B.coordinates q := by
    apply congrArg B.coordinates
    apply m8.injective
    rw [m8.apply_symm_apply]
    exact Prod.ext hx hy
  by_cases hx0 : (m8 q).1 = 0
  · left
    right
    rw [← B.cGN]
    refine ⟨(m8 q).2, ?_, ?_⟩
    · simpa only [mem_Icc, hx0] using hq'.2
    · exact jU hx0.symm rfl
  by_cases hx1 : (m8 q).1 = 1
  · right
    rw [← B.cyZ]
    refine ⟨(m8 q).2, ?_, ?_⟩
    · simpa only [mem_Icc, hx1] using hq'.2
    · exact jU hx1.symm rfl
  by_cases hy0 : (m8 q).2 = 0
  · left
    left
    left
    have hab : a < b := by
      simpa only [B.cuts.A_zero, B.cuts.cGR] using
        B.cuts.separated 0 ⟨by linarith [B.cuts.radius_pos], B.cuts.radius_pos⟩
    refine ⟨a + (m8 q).1 * (b - a), ?_, ?_⟩
    · constructor <;> nlinarith [hq'.1.1, hq'.1.2]
    · exact (B.fbM _).symm.trans (jU rfl hy0.symm)
  by_cases hyH : (m8 q).2 = B.height (m8 q).1
  · left
    left
    right
    rw [← B.dNJ]
    refine ⟨(m8 q).1, hq'.1, ?_⟩
    exact jU rfl hyH.symm
  exact False.elim (hz.2 (B.nxg
    ⟨q, ⟨⟨lt_of_le_of_ne hq'.1.1 (Ne.symm hx0), lt_of_le_of_ne hq'.1.2 hx1⟩,
      lt_of_le_of_ne hq'.2.1 (Ne.symm hy0), lt_of_le_of_ne hq'.2.2 hyH⟩, rfl⟩))
def adLR : Set (Qa ℝ (Fin 2)) :=
  B.coordinates.source ∩ {q | (m8 q).1 ∈ Ioo (0 : ℝ) 1 ∧
    |(m8 q).2| < B.height (m8 q).1}
omit [T2Space M] in
theorem te1 {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    m8.symm (t, 0) ∈ B.adLR := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  constructor
  · apply B.a2C
    rw [B.a7A]
    simpa only [mem_ofPred_eq, m8.apply_symm_apply, Prod.fst, Prod.snd] using
      And.intro ht' (And.intro (le_refl (0 : ℝ)) (B.height_pos ht').le)
  · simpa only [mem_ofPred_eq, m8.apply_symm_apply, Prod.fst, Prod.snd, abs_zero] using
      And.intro ht (B.height_pos ht')
private theorem kzX {X : Type*} [Qd X]
    {S : Set X} {q : X} (γ : ℝ → X) (hγ : Continuous γ) (hzero : γ 0 = q)
    (hout : ∀ t > 0, γ t ∉ S) : q ∉ interior S := by
  intro hq
  have hlim : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 q) := by
    rw [← hzero]
    exact hγ.continuousAt.mono_left nhdsWithin_le_nhds
  have hm := hlim.eventually (mem_interior_iff_mem_nhds.mp hq)
  obtain ⟨t, ht, hpos⟩ := (hm.and self_mem_nhdsWithin).exists
  exact hout t hpos ht
omit [T2Space M] in
theorem adLS {q : Qa ℝ (Fin 2)}
    (hq : q ∈ B.coordinates.source) (hi : B.coordinates q ∈ interior B.carrier) :
    q ∈ interior B.rE := by
  have hopen : IsOpen (B.coordinates.source ∩ B.coordinates ⁻¹' interior B.carrier) :=
    B.coordinates.continuousOn.isOpen_inter_preimage B.coordinates.open_source isOpen_interior
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset (hopen.mem_nhds ⟨hq, hi⟩)
  intro w hw
  have hm := (B.mem_carrier_iff (B.coordinates.map_source hw.1)).mp (interior_subset hw.2)
  simpa only [B.coordinates.left_inv hw.1] using hm
omit [T2Space M] in
theorem hv9 {q : Qa ℝ (Fin 2)} (hq : q ∈ B.rE)
    (o9 : (m8 q).1 = 0 ∨ (m8 q).1 = 1 ∨
      (m8 q).2 = 0 ∨
      (m8 q).2 = B.height (m8 q).1) :
    B.coordinates q ∈ frontier B.carrier := by
  have hmem : B.coordinates q ∈ B.carrier := by
    rw [B.bOw]
    exact mem_image_of_mem _ hq
  refine ⟨subset_closure hmem, ?_⟩
  intro hi
  have hqi := B.adLS (B.a2C hq) hi
  rcases o9 with hx | hx | hy | hy
  · apply kzX
      (fun s => m8.symm ((m8 q).1 - s,
        (m8 q).2)) (by fun_prop)
      (by simpa only [sub_zero] using m8.symm_apply_apply q) ?_ hqi
    intro s hs hmem
    rw [B.a7A] at hmem
    have h := hmem.1.1
    simp only [m8.apply_symm_apply, hx, zero_sub] at h
    linarith
  · apply kzX
      (fun s => m8.symm ((m8 q).1 + s,
        (m8 q).2)) (by fun_prop)
      (by simpa only [add_zero] using m8.symm_apply_apply q) ?_ hqi
    intro s hs hmem
    rw [B.a7A] at hmem
    have h := hmem.1.2
    simp only [m8.apply_symm_apply, hx] at h
    linarith
  · apply kzX
      (fun s => m8.symm ((m8 q).1,
        (m8 q).2 - s)) (by fun_prop)
      (by simpa only [sub_zero] using m8.symm_apply_apply q) ?_ hqi
    intro s hs hmem
    rw [B.a7A] at hmem
    have h := hmem.2.1
    simp only [m8.apply_symm_apply, hy, zero_sub] at h
    linarith
  · apply kzX
      (fun s => m8.symm ((m8 q).1,
        (m8 q).2 + s)) (by fun_prop)
      (by simpa only [add_zero] using m8.symm_apply_apply q) ?_ hqi
    intro s hs hmem
    rw [B.a7A] at hmem
    have h := hmem.2.2
    simp only [m8.apply_symm_apply, hy] at h
    linarith
omit [T2Space M] in
theorem b9t :
    B.akz ∪ B.bqG ∪ B.akV ∪ B.ajW ⊆ frontier B.carrier := by
  intro z hz
  rcases hz with ((hz | hz) | hz) | hz
  · obtain ⟨x, hx, rfl⟩ := hz
    have hab : a < b := by
      simpa only [B.cuts.A_zero, B.cuts.cGR] using
        B.cuts.separated 0 ⟨by linarith [B.cuts.radius_pos], B.cuts.radius_pos⟩
    let t := (x - a) / (b - a)
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hab).le,
        (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hx.2 a)⟩
    have hx' : a + t * (b - a) = x := by
      dsimp [t]
      rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
      ring
    have hq : m8.symm (t, 0) ∈ B.rE := by
      rw [B.a7A]
      simpa only [mem_ofPred_eq, m8.apply_symm_apply, Prod.fst, Prod.snd] using
        And.intro ht (And.intro (le_refl (0 : ℝ)) (B.height_pos ht).le)
    have h := B.hv9 hq (Or.inr (Or.inr (Or.inl (by simp))))
    simpa only [B.fbM, hx'] using h
  · rw [← B.dNJ] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    apply B.hv9
    · rw [B.a7A]
      simpa only [mem_ofPred_eq, m8.apply_symm_apply, Prod.fst, Prod.snd] using
        And.intro ht (And.intro (B.height_pos ht).le (le_refl (B.height t)))
    · exact Or.inr (Or.inr (Or.inr (by simp)))
  · rw [← B.cGN] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    apply B.hv9
    · rw [B.a7A]
      simpa only [mem_ofPred_eq, m8.apply_symm_apply, Prod.fst, Prod.snd, mem_Icc] using
        And.intro (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) hs
    · exact Or.inl (by simp)
  · rw [← B.cyZ] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    apply B.hv9
    · rw [B.a7A]
      simpa only [mem_ofPred_eq, m8.apply_symm_apply, Prod.fst, Prod.snd, mem_Icc] using
        And.intro (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) hs
    · exact Or.inr (Or.inl (by simp))
theorem fF2 : frontier B.carrier =
    B.akz ∪ B.bqG ∪ B.akV ∪ B.ajW :=
  Subset.antisymm B.adLQ B.b9t
end PoincareMT.Topology.Surface.ajc
end
section
open Set
open scoped Manifold ContDiff Topology
open Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface
private theorem i8I (a b : Plane) :
    adz a b '' Icc (0 : ℝ) 1 = affineSegment ℝ a b := by
  unfold affineSegment
  congr 1
  funext t
  simp [adz, AffineMap.lineMap_apply, add_comm]
private theorem kAa (b : Qg (Fin 3) ℝ Plane) (k : Fin 3) :
    affineSegment ℝ (b (k.succAbove 0)) (b (k.succAbove 1)) ⊆
      frontier (convexHull ℝ (range b)) := by
  rw [dyu]
  intro z hz
  exact mem_iUnion.mpr ⟨k, hz⟩
private theorem adM9 (b : Qg (Fin 3) ℝ Plane) :
    range b ⊆ frontier (convexHull ℝ (range b)) := by
  rintro z ⟨v, rfl⟩
  fin_cases v
  · exact kAa b 1 (by
      rw [← i8I]
      exact ⟨0, by simp, by simp [adz]⟩)
  · exact kAa b 0 (by
      rw [← i8I]
      exact ⟨0, by simp, by simp [adz]⟩)
  · exact kAa b 0 (by
      rw [← i8I]
      exact ⟨1, by simp, by simp [adz]⟩)
universe u v
variable {M : Type u} [Qd M] [T2Space M]
  [Qj Plane M] [Qm (𝓡 2) ∞ M]
inductive aqX
    (F G : Qc Plane M) (b c : Qg (Fin 3) ℝ Plane) : Prop
  | disjoint
      (h : Disjoint (F '' convexHull ℝ (range b)) (G '' convexHull ℝ (range c)))
  | point (q : M)
      (hF : q ∈ F '' frontier (convexHull ℝ (range b)))
      (hG : q ∈ G '' frontier (convexHull ℝ (range c)))
      (h : (F '' convexHull ℝ (range b)) ∩ (G '' convexHull ℝ (range c)) ⊆ {q})
  | dAT (i j : Fin 3) (a d a' d' : ℝ)
      (ha : a ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
      (ha' : a' ∈ Icc (0 : ℝ) 1) (hd' : d' ∈ Icc (0 : ℝ) 1)
      (hF : (F '' convexHull ℝ (range b)) ∩ (G '' convexHull ℝ (range c)) =
        (F ∘ adz (b (i.succAbove 0)) (b (i.succAbove 1))) '' uIcc a d)
      (hG : (F '' convexHull ℝ (range b)) ∩ (G '' convexHull ℝ (range c)) =
        (G ∘ adz (c (j.succAbove 0)) (c (j.succAbove 1))) '' uIcc a' d')
namespace aqX
variable {F G : Qc Plane M} {b c : Qg (Fin 3) ℝ Plane}
omit [T2Space M] [Qj Plane M] [Qm (𝓡 2) ∞ M] in
theorem symm (h : aqX F G b c) :
    aqX G F c b := by
  cases h with
  | disjoint hd => exact .disjoint hd.symm
  | point q hF hG hq => exact .point q hG hF (by simpa only [inter_comm] using hq)
  | dAT i j a d a' d' ha hd ha' hd' hF hG =>
      exact .dAT j i a' d' a d ha' hd' ha hd
        (by simpa only [inter_comm] using hG) (by simpa only [inter_comm] using hF)
omit [T2Space M] [Qj Plane M] [Qm (𝓡 2) ∞ M] in
theorem iat (h : aqX F G b c) :
    (F '' convexHull ℝ (range b)) ∩ (G '' convexHull ℝ (range c)) ⊆
      (F '' frontier (convexHull ℝ (range b))) ∩ (G '' frontier (convexHull ℝ (range c))) := by
  cases h with
  | disjoint hd => rw [disjoint_iff_inter_eq_empty.mp hd]; exact empty_subset _
  | point q hF hG hq =>
      intro p hp
      rw [mem_singleton_iff.mp (hq hp)]
      exact ⟨hF, hG⟩
  | dAT i j a d a' d' ha hd ha' hd' hF hG =>
      have u6 (K : Qc Plane M) (B : Qg (Fin 3) ℝ Plane)
          (k : Fin 3) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
          (K ∘ adz (B (k.succAbove 0)) (B (k.succAbove 1))) '' uIcc s t ⊆
            K '' frontier (convexHull ℝ (range B)) := by
        rintro p ⟨v, hv, rfl⟩
        apply mem_image_of_mem K
        apply kAa B k
        rw [← i8I]
        exact mem_image_of_mem _ ⟨(le_min hs.1 ht.1).trans hv.1, hv.2.trans (max_le hs.2 ht.2)⟩
      intro p hp
      exact ⟨u6 F b i ha hd (hF ▸ hp), u6 G c j ha' hd' (hG ▸ hp)⟩
theorem oGu (h : aqX F G b c) :
    ∃ P : Finset M,
      (P : Set M) ⊆ (F '' frontier (convexHull ℝ (range b))) ∩
        (G '' frontier (convexHull ℝ (range c))) ∧
      ∀ (S T : Finset M), (P : Set M) ⊆ S → (P : Set M) ⊆ T →
      ∀ (R : dm0 F b S) (Q : dm0 G c T),
      (S : Set M) ∩ (G '' convexHull ℝ (range c)) =
        (T : Set M) ∩ (F '' convexHull ℝ (range b)) →
      ∀ (t : R.mesh.Triangle) (u : Q.mesh.Triangle),
      ((∃ k l : Fin 3, (R.face t).carrier ∩ (Q.face u).carrier =
            ((R.face t).boundary k).map '' Icc (0 : ℝ) 1 ∧
          ((R.face t).boundary k).map '' Icc (0 : ℝ) 1 =
            ((Q.face u).boundary l).map '' Icc (0 : ℝ) 1) ∨
        ∃ v : Fin 3, (R.face t).carrier ∩ (Q.face u).carrier ⊆
          {F (acE R.mesh t v)}) ∧
      (R.face t).carrier ∩ (Q.face u).carrier ⊆
        frontier (R.face t).carrier ∩ frontier (Q.face u).carrier := by
  classical
  cases h with
  | disjoint hd =>
      refine ⟨∅, by simp, ?_⟩
      intro S T _ _ R Q _ t u
      have hempty := disjoint_iff_inter_eq_empty.mp
        (R.adM8 Q hd t u)
      exact ⟨Or.inr ⟨0, by rw [hempty]; exact empty_subset _⟩,
        by rw [hempty]; exact empty_subset _⟩
  | point q hF hG hq =>
      refine ⟨{q}, ?_, ?_⟩
      · simpa only [Finset.coe_singleton, singleton_subset_iff, mem_inter_iff] using And.intro hF hG
      · intro S T hS hT R Q _ t u
        obtain ⟨hp, hf⟩ := R.adM7 Q hq
          (hS (by simp)) (hT (by simp)) t u
        exact ⟨Or.inr hp, hf⟩
  | dAT i j a d a' d' ha hd ha' hd' hF hG =>
      let e := F ∘ adz (b (i.succAbove 0)) (b (i.succAbove 1))
      let f := G ∘ adz (c (j.succAbove 0)) (c (j.succAbove 1))
      let P : Finset M := {e a, e d, f a', f d'}
      have hP : (P : Set M) ⊆
          (F '' convexHull ℝ (range b)) ∩ (G '' convexHull ℝ (range c)) := by
        intro p hp
        change p ∈ P at hp
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · rw [hF]; exact mem_image_of_mem e left_mem_uIcc
        · rw [hF]; exact mem_image_of_mem e right_mem_uIcc
        · rw [hG]; exact mem_image_of_mem f left_mem_uIcc
        · rw [hG]; exact mem_image_of_mem f right_mem_uIcc
      refine ⟨P, hP.trans (iat (.dAT i j a d a' d' ha hd ha' hd' hF hG)), ?_⟩
      intro S T hS hT R Q caH t u
      exact R.adM3 Q i j a d a' d' ha hd ha' hd'
        (hS (by simp [P, e])) (hS (by simp [P, e]))
        (hT (by simp [P, f])) (hT (by simp [P, f])) hF hG caH t u
end aqX
omit [T2Space M] in
private theorem adNa
    {F : Qc Plane M} {b : Qg (Fin 3) ℝ Plane} {S : Finset M}
    (R : dm0 F b S) (t u : R.mesh.Triangle) (htu : t ≠ u) :
    (∃ k l : Fin 3, (R.face t).carrier ∩ (R.face u).carrier =
        ((R.face t).boundary k).map '' Icc (0 : ℝ) 1 ∧
      ((R.face t).boundary k).map '' Icc (0 : ℝ) 1 =
        ((R.face u).boundary l).map '' Icc (0 : ℝ) 1) ∨
    ∃ v : Fin 3, (R.face t).carrier ∩ (R.face u).carrier ⊆
      {F (acE R.mesh t v)} := by
  have u6 (s : R.mesh.Triangle) (k : Fin 3) :
      ((R.face s).boundary k).map '' Icc (0 : ℝ) 1 =
        F '' affineSegment ℝ (acE R.mesh s (k.succAbove 0))
          (acE R.mesh s (k.succAbove 1)) := by
    rw [R.amf, image_comp, i8I]
  rw [R.aCZ, R.aCZ, ← F.injOn.image_inter (R.ayI t) (R.ayI u)]
  rcases fbG R.mesh t u htu with ⟨k, l, hk, hl⟩ | ⟨v, hvt, hv⟩
  · exact Or.inl ⟨k, l, by rw [hk, u6], by rw [u6, u6, hl]⟩
  · obtain ⟨j, hj⟩ : v ∈ range (R.mesh.akA t) := by
      rw [R.mesh.b0h]
      exact hvt
    refine Or.inr ⟨j, ?_⟩
    rintro q ⟨z, hz, rfl⟩
    rw [mem_singleton_iff.mp (hv hz), ← hj]
    exact mem_singleton _
theorem adJ7
    {I : Type v} [Finite I]
    (F : I → Qc Plane M) (b : I → Qg (Fin 3) ℝ Plane)
    (hF : ∀ i, Qf (𝓡 2) (𝓡 2) ∞ (F i) (F i).source)
    (auc : ∀ i, Qf (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (chart : I → M)
    (lC : ∀ i, F i '' convexHull ℝ (range (b i)) ⊆ (chartAt Plane (chart i)).source)
    (aXV : ∀ i j, i ≠ j → aqX (F i) (F j) (b i) (b j))
    (hcover : (⋃ i, F i '' convexHull ℝ (range (b i))) = univ) :
    Nonempty (i8H F b) := by
  classical
  let J := {ij : I × I // ij.1 ≠ ij.2}
  choose P hP using fun ij : J => (aXV ij.1.1 ij.1.2 ij.2).oGu
  let V : Set M := (⋃ i, F i '' range (b i)) ∪ ⋃ ij : J, (P ij : Set M)
  have hV : V.Finite :=
    (finite_iUnion (fun i => (finite_range (b i)).image (F i))).union
      (finite_iUnion (fun ij => (P ij).finite_toSet))
  let iaq := hV.toFinset
  let S (i : I) : Finset M := iaq.filter (fun q => q ∈ F i '' frontier (convexHull ℝ (range (b i))))
  have hS (i : I) : (S i : Set M) ⊆ F i '' frontier (convexHull ℝ (range (b i))) :=
    fun _ hq => (Finset.mem_filter.mp hq).2
  have aeu (i : I) : F i '' range (b i) ⊆ (S i : Set M) := by
    intro q hq
    refine Finset.mem_filter.mpr ⟨?_, image_mono (adM9 (b i)) hq⟩
    exact (Set.Finite.mem_toFinset hV).mpr (Or.inl (mem_iUnion.mpr ⟨i, hq⟩))
  have iar (ij : J) : (P ij : Set M) ⊆ S ij.1.1 ∧ (P ij : Set M) ⊆ S ij.1.2 := by
    have ahv {q : M} (hq : q ∈ (P ij : Set M)) : q ∈ iaq :=
      (Set.Finite.mem_toFinset hV).mpr (Or.inr (mem_iUnion.mpr ⟨ij, hq⟩))
    exact ⟨fun _ hq => Finset.mem_filter.mpr ⟨ahv hq, ((hP ij).1 hq).1⟩,
      fun _ hq => Finset.mem_filter.mpr ⟨ahv hq, ((hP ij).1 hq).2⟩⟩
  have cQO (i : I) : F i '' frontier (convexHull ℝ (range (b i))) ⊆
      F i '' convexHull ℝ (range (b i)) :=
    image_mono ((finite_range (b i)).isCompact_convexHull ℝ).isClosed.frontier_subset
  have caH (i j : I) (hij : i ≠ j) :
      (S i : Set M) ∩ (F j '' convexHull ℝ (range (b j))) =
        (S j : Set M) ∩ (F i '' convexHull ℝ (range (b i))) := by
    ext q
    constructor
    · rintro ⟨hqi, hqj⟩
      have eN1 := cQO i (hS i hqi)
      exact ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqi).1,
        ((aXV i j hij).iat ⟨eN1, hqj⟩).2⟩, eN1⟩
    · rintro ⟨hqj, hqi⟩
      have fLK := cQO j (hS j hqj)
      exact ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqj).1,
        ((aXV i j hij).iat ⟨hqi, fLK⟩).1⟩, fLK⟩
  choose R ivu using fun i => oGv (F i) (hF i) (auc i)
    (b i) (hsource i) (S i) (hS i) (aeu i) (chart i) (lC i)
  let A := (i : I) × (R i).mesh.Triangle
  let face (a : A) := (R a.1).face a.2
  let coordinates (a : A) := F a.1
  let basis (a : A) := acE (R a.1).mesh a.2
  have aGe (a d : A) (had : a ≠ d) :
      ((∃ k l : Fin 3, (face a).carrier ∩ (face d).carrier =
            ((face a).boundary k).map '' Icc (0 : ℝ) 1 ∧
          ((face a).boundary k).map '' Icc (0 : ℝ) 1 =
            ((face d).boundary l).map '' Icc (0 : ℝ) 1) ∨
        ∃ w : Fin 3, (face a).carrier ∩ (face d).carrier ⊆ {coordinates a (basis a w)}) ∧
      (face a).carrier ∩ (face d).carrier ⊆ frontier (face a).carrier := by
    rcases a with ⟨i, t⟩
    rcases d with ⟨j, u⟩
    by_cases hij : i = j
    · subst j
      have htu : t ≠ u := fun h => had (h ▸ rfl)
      exact ⟨adNa (R i).todm0 t u htu,
        (R i).bmb t u htu⟩
    · let ij : J := ⟨(i, j), hij⟩
      have h := (hP ij).2 (S i) (S j) (iar ij).1 (iar ij).2
        (R i).todm0 (R j).todm0 (caH i j hij) t u
      exact ⟨h.1, h.2.trans inter_subset_left⟩
  refine ⟨{
    marks := S
    subdivision := R
    intersections := fun a d had => (aGe a d had).1
    bmb := fun a d had => (aGe a d had).2
    cover := ?_ }⟩
  apply subset_antisymm (subset_univ _)
  intro q hq
  obtain ⟨i, hqi⟩ := mem_iUnion.mp (hcover.symm ▸ hq)
  rw [← (R i).cover] at hqi
  obtain ⟨t, hqt⟩ := mem_iUnion.mp hqi
  exact mem_iUnion.mpr ⟨⟨i, t⟩, hqt⟩
end PoincareMT.Topology.Surface
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u v
variable {M : Type u} [Qd M] [T2Space M]
  [Qj (Qa ℝ (Fin 2)) M] [Qm (𝓡 2) ∞ M]
theorem adNL
    {I : Type v} [Finite I] (edge : I → aVx M) (i : I) (p q : M)
    (hinj : InjOn (edge i).map (Icc (0 : ℝ) 1))
    (hsource : (edge i).map '' Icc (0 : ℝ) 1 ⊆
      (chartAt (Qa ℝ (Fin 2)) p).source)
    (nZ : ∀ j, j ≠ i →
      (edge i).map '' Icc (0 : ℝ) 1 ∩ (edge j).map '' Icc (0 : ℝ) 1 ⊆
        {(edge i).map 0, (edge i).map 1})
    {r : ℝ} (hr : 0 < r)
    (htarget : closedBall (chartAt (Qa ℝ (Fin 2)) q q) r ⊆
      (chartAt (Qa ℝ (Fin 2)) q).target)
    (u6 : (edge i).map '' Icc (0 : ℝ) 1 ⊆ ar0 q r)
    (agL : ar0 q r ⊆ ⋃ j, (edge j).map '' Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {s : Set M} (hs : s ∈ 𝓝 ((edge i).map t)) :
    ∃ u ∈ s, ∃ v ∈ s,
      u ∉ (⋃ j, (edge j).map '' Icc (0 : ℝ) 1) ∧
      v ∉ (⋃ j, (edge j).map '' Icc (0 : ℝ) 1) ∧
      connectedComponentIn (⋃ j, (edge j).map '' Icc (0 : ℝ) 1)ᶜ u ≠
        connectedComponentIn (⋃ j, (edge j).map '' Icc (0 : ℝ) 1)ᶜ v ∧
      ∀ x : M,
        (edge i).map t ∈
            frontier (connectedComponentIn (⋃ j, (edge j).map '' Icc (0 : ℝ) 1)ᶜ x) ↔
          connectedComponentIn (⋃ j, (edge j).map '' Icc (0 : ℝ) 1)ᶜ x =
              connectedComponentIn (⋃ j, (edge j).map '' Icc (0 : ℝ) 1)ᶜ u ∨
            connectedComponentIn (⋃ j, (edge j).map '' Icc (0 : ℝ) 1)ᶜ x =
              connectedComponentIn (⋃ j, (edge j).map '' Icc (0 : ℝ) 1)ᶜ v := by
  let K : Set M := ⋃ j, (edge j).map '' Icc (0 : ℝ) 1
  have kO : ∀ j, j ≠ i → (edge i).map t ∉ (edge j).map '' Icc (0 : ℝ) 1 := by
    intro j hji hj
    have hpoint := nZ j hji ⟨⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩, hj⟩
    rcases hpoint with hzero | hone
    · exact ht.1.ne' (hinj ⟨ht.1.le, ht.2.le⟩ (by simp) hzero)
    · exact ht.2.ne (hinj ⟨ht.1.le, ht.2.le⟩ (by simp) hone)
  let other : Set M := ⋃ j : {j : I // j ≠ i}, (edge j).map '' Icc (0 : ℝ) 1
  have abZ : Ql other := isCompact_iUnion (fun j =>
    isCompact_Icc.image_of_continuousOn (edge j).smooth.continuousOn)
  have lK2 : (edge i).map t ∉ other := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact kO j j.2 hj
  have hlocal : ∀ z ∈ otherᶜ, z ∈ K ↔ z ∈ ar0 q r := by
    intro z hz
    refine ⟨?_, fun h => agL h⟩
    intro hzK
    obtain ⟨j, hj⟩ := mem_iUnion.mp hzK
    by_cases hji : j = i
    · exact u6 (hji ▸ hj)
    · exact (hz (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)).elim
  have r3V : (edge i).map t ∈ ar0 q r :=
    u6 ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
  have htK : (edge i).map t ∈ K := agL r3V
  obtain ⟨W, U, V, amu, htW, hWs, _, _, cqj, cql,
    _, asY, bWK⟩ :=
    nw7 edge i p hinj hsource ht kO hs
  have hW : W ∈ 𝓝 ((edge i).map t) := amu.mem_nhds htW
  have hUV : U ∪ V ⊆ W \ K := by rw [asY]
  have hUK : U ⊆ Kᶜ := fun _ h => (hUV (Or.inl h)).2
  have hVK : V ⊆ Kᶜ := fun _ h => (hUV (Or.inr h)).2
  obtain ⟨u, hu⟩ := cqj.nonempty
  obtain ⟨v, hv⟩ := cql.nonempty
  have xO (z : M) (hzW : z ∈ W) (hzK : z ∉ K) :
      connectedComponentIn Kᶜ z = connectedComponentIn Kᶜ u ∨
        connectedComponentIn Kᶜ z = connectedComponentIn Kᶜ v := by
    have i3o : z ∈ U ∪ V := by rw [← asY]; exact ⟨hzW, hzK⟩
    rcases i3o with hzU | hzV
    · exact Or.inl (connectedComponentIn_eq
        (cqj.isConnected.2.subset_connectedComponentIn hu hUK hzU)).symm
    · exact Or.inr (connectedComponentIn_eq
        (cql.isConnected.2.subset_connectedComponentIn hv hVK hzV)).symm
  obtain ⟨x, hxW, y, hyW, hxK, hyK, _, _, hxy⟩ :=
    adNs q hr htarget agL r3V
      (abZ.isClosed.isOpen_compl.mem_nhds lK2) hlocal hW
  have aDj : connectedComponentIn Kᶜ u ≠ connectedComponentIn Kᶜ v := by
    intro heq
    have hx : connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ u :=
      (xO x hxW hxK).elim id (fun h => h.trans heq.symm)
    have hy : connectedComponentIn Kᶜ y = connectedComponentIn Kᶜ u :=
      (xO y hyW hyK).elim id (fun h => h.trans heq.symm)
    exact hxy (hx.trans hy.symm)
  refine ⟨u, hWs (hUV (Or.inl hu)).1, v, hWs (hUV (Or.inr hv)).1,
    hUK hu, hVK hv, aDj, ?_⟩
  intro x
  exact Poincare.Topology.nxG
    hW asY cqj.isConnected.2 cql.isConnected.2 hu hv htK
    bWK.1 bWK.2
end PoincareMT.Topology.Surface
end
