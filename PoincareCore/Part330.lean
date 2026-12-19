/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Normed.Affine.MazurUlam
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
open ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
private theorem zzr (d : alJ M P p e)
    (y : E3) (t : Real) :
    Saddle.toE2 (d.frame (y + t • (M.v : E3))) = Saddle.toE2 (d.frame y) := by
  let J₀ : E3 ≃ᵢ E3 := { d.frame.toEquiv with isometry_toFun := d.ezG }
  let J := J₀.toRealLinearIsometryEquivOfMapZero d.ezH
  have hJ (x : E3) : J x = d.frame x := rfl
  let axis : E3 := EuclideanSpace.single 2 1
  have hJv : J (M.v : E3) = axis := by
    apply ext_inner_right Real
    intro x
    obtain ⟨y, rfl⟩ := J.surjective x
    rw [J.inner_map_map]
    simpa [axis, PiLp.inner_apply, hJ] using (d.bjF y).symm
  change Saddle.toE2 (J (y + t • (M.v : E3))) = Saddle.toE2 (J y)
  rw [map_add, map_smul, hJv]
  ext i
  fin_cases i <;> simp [Saddle.toE2, axis]
theorem zzs
    (d : alJ M P p e) {t : Real} (ht : t ∈ Icc (-d.delta) d.delta) :
    d.A (inner Real (M.v : E3) (g p) + t) =
      (fun x => Saddle.toE2 (d.flatten (g (e x)))) ''
        (agC d.r ∩ {x : E2 | -(x 0)^2 + (x 1)^2 = t}) ∪
      ⋃ i, (fun s => Saddle.toE2 (d.frame (g (d.strips i (s, 0))))) ''
        Icc (d.a i) (d.b i) := by
  let z := inner Real (M.v : E3) (g p) + t
  have sO : d.A z = (Saddle.toE2 ∘ d.frame) ''
      ((d.D ∘ g) '' {q | inner Real (M.v : E3) (g q) = z}) := by
    ext x
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, heq⟩
      have hq : inner Real (M.v : E3) (g q) = z := by
        have hh := congrArg (fun y : E3 => y 2) heq
        change d.frame (d.D (g q)) 2 = z at hh
        rwa [d.bjF, d.brz] at hh
      refine ⟨d.D (g q), ⟨q, hq, rfl⟩, ?_⟩
      change Saddle.toE2 (d.flatten (g q)) = x
      rw [heq]
      ext i
      fin_cases i <;> rfl
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨g q, mem_range_self q, ?_⟩
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact ((d.bjF (d.D (g q))).trans (d.brz _)).trans hq
  rw [sO, (d.eeL t ht).2.1, image_union, image_image, image_iUnion]
  congr 1
  apply iUnion_congr
  intro i
  rw [image_image]
  apply image_congr
  intro s _
  exact zzr d _ t
theorem zzt
    (hg : g ∈ M.tree.leaves) (d : alJ M P p e)
    (hsize : 2 * d.r < Real.sqrt d.scale * d.aPi)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2)
    (V : Set E2) (hV : IsOpen V)
    (aFj : ∀ x ∈ agC d.r,
      (d.flatten (g (e x))) 2 = inner Real (M.v : E3) (g p) →
        Saddle.toE2 (d.flatten (g (e x))) ∈ V) :
    ∃ δ : Real, 0 < δ ∧ δ ≤ d.delta ∧ ∃ N : Set E2,
      IsOpen N ∧ IsCompact (closure N) ∧ closure N ⊆ V ∧
      (∀ t ∈ Icc (-δ) δ,
        d.A (inner Real (M.v : E3) (g p) + t) ∩ closure N =
          d.B (inner Real (M.v : E3) (g p) + t) ∩ closure N) ∧
      (∀ t ∈ Icc (-δ) δ,
        d.A (inner Real (M.v : E3) (g p) + t) \ closure N =
          d.A (inner Real (M.v : E3) (g p)) \ closure N) ∧
      ∀ t ∈ Icc (-δ) δ, ∀ x ∈ agC d.r,
        -(x 0)^2 + (x 1)^2 = t → Saddle.toE2 (d.flatten (g (e x))) ∈ N := by
  obtain ⟨ε, hε, N, hN, hNc, hNV, agh, amm⟩ :=
    zzu hg d d.r_pos d.dGM hsize
      V hV aFj
  let δ := min ε d.delta
  have hδ : 0 < δ := lt_min hε d.avI
  have hδε : δ ≤ ε := min_le_left _ _
  have hδd : δ ≤ d.delta := min_le_right _ _
  let c := inner Real (M.v : E3) (g p)
  have htime {t : Real} (ht : t ∈ Icc (-δ) δ) : t ∈ Icc (-d.delta) d.delta :=
    ⟨by linarith [ht.1], ht.2.trans hδd⟩
  have auI (t : Real) (ht : t ∈ Icc (-δ) δ) (x : E2) (hx : x ∈ agC d.r)
      (hxt : -(x 0)^2 + (x 1)^2 = t) : Saddle.toE2 (d.flatten (g (e x))) ∈ N := by
    apply amm x hx
    change d.frame (d.D (g (e x))) 2 ∈ _
    rw [d.bjF, d.brz, zF x (d.dGM hx)]
    constructor <;> linarith [ht.1, ht.2]
  have ayC (t : Real) (ht : t ∈ Icc (-δ) δ) :
      d.A (c + t) \ closure N =
        (⋃ i, (fun s => Saddle.toE2 (d.frame (g (d.strips i (s, 0))))) ''
          Icc (d.a i) (d.b i)) \ closure N := by
    rw [zzs d (htime ht)]
    have hsub : (fun x => Saddle.toE2 (d.flatten (g (e x)))) ''
        (agC d.r ∩ {x : E2 | -(x 0)^2 + (x 1)^2 = t}) ⊆ closure N := by
      rintro _ ⟨x, ⟨hx, hxt⟩, rfl⟩
      exact subset_closure (auI t ht x hx hxt)
    rw [union_sdiff_distrib, sdiff_eq_empty.mpr hsub, empty_union]
  refine ⟨δ, hδ, hδd, N, hN, hNc, hNV, ?_, ?_, auI⟩
  · intro t ht
    apply agh
    constructor <;> linarith [ht.1, ht.2]
  · intro t ht
    simpa only [add_zero] using (ayC t ht).trans
      (ayC 0 ⟨by linarith, hδ.le⟩).symm
end Poincare.Manifold.kG.akl.Terminal
end
end
