/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part325
import PoincareCore.Part330
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Function Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
theorem zNH
    {h : E2 → Real} {V : Set E2} (hV : IsOpen V)
    (hVs : sphere (0 : E2) 1 ⊆ V) (hh : ContDiffOn Real ∞ h V)
    (c : Real) (hc : ∀ x ∈ sphere (0 : E2) 1, h x = c)
    (hreg : ∀ x ∈ sphere (0 : E2) 1, fderiv Real h x ≠ 0) :
    ∃ T : PartialDiffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
      sphere (0 : E2) 1 ⊆ T.source ∧ T.source ⊆ V ∧
      (∀ x ∈ sphere (0 : E2) 1, T x = x) ∧
      T '' sphere (0 : E2) 1 = sphere (0 : E2) 1 ∧
      ∀ x ∈ T.source, 0 < 1 + h x - c ∧
        T x = ((1 + h x - c) / ‖x‖) • x ∧ h x = c + ‖T x‖ - 1 := by
  let W := V ∩ {x : E2 | x ≠ 0 ∧ 0 < 1 + h x - c}
  have hW : IsOpen W := by
    have ho : IsOpen (V ∩ {x : E2 | 0 < 1 + h x - c}) :=
      ((contDiffOn_const.add hh).sub contDiffOn_const).continuousOn.isOpen_inter_preimage
        hV isOpen_Ioi
    convert ho.inter isClosed_singleton.isOpen_compl using 1
    ext x
    simp only [W, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
    tauto
  have hsW : sphere (0 : E2) 1 ⊆ W := by
    intro x hx
    refine ⟨hVs hx, ?_, ?_⟩
    · exact ne_zero_of_mem_unit_sphere ⟨x, hx⟩
    · rw [hc x hx]
      norm_num
  let k : E2 → E2 := fun x => ((1 + h x - c) / ‖x‖) • x
  have hk : ContDiffOn Real ∞ k W := by
    intro x hx
    exact ((((contDiffAt_const.add ((hh x hx.1).contDiffAt (hV.mem_nhds hx.1))).sub
      contDiffAt_const).div (contDiffAt_norm Real hx.2.1)
        (norm_ne_zero_iff.mpr hx.2.1)).smul contDiffAt_id).contDiffWithinAt
  have bML (x : E2) (hx : x ∈ sphere (0 : E2) 1) : k x = x := by
    simp only [k, hc x hx, mem_sphere_zero_iff_norm.mp hx]
    simp
  have qwW (x : E2) (hx : x ∈ W) : ‖k x‖ = 1 + h x - c := by
    dsimp only [k]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hx.2.2 (norm_pos_iff.mpr hx.2.1))]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx.2.1)
  obtain ⟨k₀, hk₀, _, gOR⟩ := Poincare.acI.Interior.cYK
    (isCompact_sphere (0 : E2) 1) hW hsW hk
  have qwX (q : S1) : k₀ q = q := (gOR q q.property).eq_of_nhds.trans (bML q q.property)
  have zNI (q : S1) : Bijective (fderiv Real k₀ q) := by
    let D := fderiv Real k₀ q
    let L := fderiv Real h q
    have hqd : DifferentiableAt Real h q :=
      ((hh q (hVs q.property)).contDiffAt (hV.mem_nhds (hVs q.property))).differentiableAt (by simp)
    have hnorm : (fun x => ‖k₀ x‖ ^ 2) =ᶠ[𝓝 (q : E2)] fun x => (1 + h x - c) ^ 2 := by
      filter_upwards [gOR q q.property, hW.mem_nhds (hsW q.property)] with x he hx
      rw [he, qwW x hx]
    have cNY := (hk₀.differentiable (by simp) q).hasFDerivAt.norm_sq
    have cqI := (((hasFDerivAt_const (1 : Real) (q : E2)).add hqd.hasFDerivAt).sub_const c).pow 2
    simp only [Pi.add_apply] at cqI
    have hder := hnorm.fderiv_eq (𝕜 := Real)
    rw [cNY.fderiv, cqI.fderiv, qwX q, hc q q.property] at hder
    have hinner (u : E2) : inner Real (q : E2) (D u) = L u := by
      have heq := congrArg (fun A : E2 →L[Real] Real => A u) hder
      norm_num at heq
      exact heq
    have aks (u : E2) (hu : inner Real (q : E2) u = 0) : D u = u :=
      msT hk₀ qwX q u hu
    have hpp : inner Real (q : E2) q = 1 := by simp
    have r8 (u : E2) : inner Real (q : E2) (u - inner Real (q : E2) u • (q : E2)) = 0 := by
      simp only [inner_sub_right, inner_smul_right, hpp, mul_one, sub_self]
    have hLp : L q ≠ 0 := by
      intro hp
      apply hreg q q.property
      ext u
      change L u = 0
      have hzero : L (u - inner Real (q : E2) u • (q : E2)) = 0 := by
        rw [← hinner, aks _ (r8 u)]
        exact r8 u
      simpa only [map_sub, map_smul, hp, smul_zero, sub_zero] using hzero
    have hinj : Injective D := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro u hu
      change D u = 0 at hu
      have hDu : D u = u - inner Real (q : E2) u • (q : E2) +
          inner Real (q : E2) u • D q := by
        have heq := aks _ (r8 u)
        rw [map_sub, map_smul] at heq
        exact eq_add_of_sub_eq heq
      have heq := congrArg (inner Real (q : E2)) hu
      rw [hDu] at heq
      simp only [inner_add_right, r8, inner_smul_right, hinner, zero_add,
        inner_zero_right] at heq
      have hqu : inner Real (q : E2) u = 0 := (mul_eq_zero.mp heq).resolve_right hLp
      rwa [aks u hqu] at hu
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hlocal (q : E2) (hq : q ∈ sphere (0 : E2) 1) :
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ k q :=
    (gOp hk₀ (zNI ⟨q, hq⟩)).congr_of_eventuallyEq
      (gOR q hq).symm
  obtain ⟨n, hn, _, hnk, hns, iI4⟩ := Poincare.c0q
    (isCompact_sphere (0 : E2) 1)
    (show InjOn k (sphere (0 : E2) 1) by
      intro x hx y hy heq
      rwa [bML x hx, bML y hy] at heq) hlocal
  let T : PartialDiffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞ :=
    { n.restrOpen W hW with
      contMDiffOn_toFun := hns.mono inter_subset_left
      contMDiffOn_invFun := iI4.mono inter_subset_left }
  have hTc : sphere (0 : E2) 1 ⊆ T.source := fun x hx => ⟨hn hx, hsW hx⟩
  have bUC (x : E2) (hx : x ∈ sphere (0 : E2) 1) : T x = x :=
    (hnk (hn hx)).trans (bML x hx)
  refine ⟨T, hTc, fun x hx => hx.2.1, bUC, ?_, ?_⟩
  · rw [image_congr bUC, image_id']
  · intro x hx
    have heq : T x = k x := hnk hx.1
    refine ⟨hx.2.2.2, heq, ?_⟩
    rw [heq, qwW x hx.2]
    ring
open ahp
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
theorem zNJ
    (data : ayn M P p e) (i : Fin 3) :
    ∃ c : Real, (c = data.ends.adT ∨ c = data.ends.adM) ∧
      ∃ T : PartialDiffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
        sphere (0 : E2) 1 ⊆ T.source ∧ T.source ⊆ (data.am9 i).source ∧
        (∀ x ∈ sphere (0 : E2) 1, T x = x) ∧
        T '' sphere (0 : E2) 1 = sphere (0 : E2) 1 ∧
        ∀ x ∈ T.source,
          inner Real (M.v : E3)
            (data.toalJ.aa7 (data.am9 i x)) =
              c + ‖T x‖ - 1 := by
  let h : S2 → Real := fun q => inner Real (M.v : E3)
    (data.toalJ.aa7 q)
  have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h :=
    (innerSL Real (M.v : E3)).contMDiff.comp
      (data.toalJ.aa7.contMDiff.comp contMDiff_coe_sphere)
  obtain ⟨c, hc, fq⟩ : ∃ c : Real,
      (c = data.ends.adT ∨ c = data.ends.adM) ∧
      ∀ x ∈ sphere (0 : E2) 1, h (data.am9 i x) = c := by
    rcases f3U data i with ⟨_, hlo⟩ | ⟨_, hhi⟩
    · exact ⟨data.ends.adT, Or.inl rfl, hlo⟩
    · exact ⟨data.ends.adM, Or.inr rfl, hhi⟩
  have hsm : ContDiffOn Real ∞ (h ∘ data.am9 i) (data.am9 i).source :=
    (hh.comp_contMDiffOn (data.dWl i)).contDiffOn
  have l7 (x : E2) (hx : x ∈ sphere (0 : E2) 1) :
      fderiv Real (h ∘ data.am9 i) x ≠ 0 := by
    let m : PartialDiffeomorph (𝓡 2) (𝓡 2) E2 S2 ∞ :=
      { data.am9 i with
        contMDiffOn_toFun := data.dWl i
        contMDiffOn_invFun := data.eeU i }
    have hmx := m.isLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞
      (data.cvS i (sphere_subset_closedBall hx))
    have hreg := iI5 data (data.am9 i x)
      (hc.imp (fun he => (fq x hx).trans he) (fun he => (fq x hx).trans he))
    change mfderiv (𝓡 2) 𝓘(Real, Real) h (m x) ≠ 0 at hreg
    intro hz
    have hchain := mfderiv_comp x (hh.mdifferentiable (by simp) _)
      (hmx.mdifferentiableAt (by simp))
    change mfderiv (𝓡 2) 𝓘(Real, Real) (h ∘ (m : E2 → S2)) x = _ at hchain
    have hz' : mfderiv (𝓡 2) 𝓘(Real, Real) (h ∘ (m : E2 → S2)) x = 0 := by
      simpa only [mfderiv_eq_fderiv, TangentSpace, m,
        OpenPartialHomeomorph.coe_toPartialEquiv] using hz
    rw [hz'] at hchain
    apply hreg
    ext u
    obtain ⟨w, rfl⟩ := (hmx.mfderivToContinuousLinearEquiv (by simp)).surjective u
    have heq := congrArg (fun A : E2 →L[Real] Real => A w) hchain
    exact heq.symm
  obtain ⟨T, hTs, hTV, bUC, hTc, hTh⟩ := zNH
    (data.am9 i).open_source
    (sphere_subset_closedBall.trans (data.cvS i)) hsm c fq l7
  exact ⟨c, hc, T, hTs, hTV, bUC, hTc, fun x hx => (hTh x hx).2.2⟩
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
def bjE (d : alJ M P p e) :
    Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ where
  toFun y := d.frame y - inner Real (M.v : E3) (g p) • EuclideanSpace.single 2 1
  invFun y := d.frame.symm (y + inner Real (M.v : E3) (g p) • EuclideanSpace.single 2 1)
  left_inv y := by simp
  right_inv y := by simp
  contMDiff_toFun := (d.frame.contDiff.sub contDiff_const).contMDiff
  contMDiff_invFun := (d.frame.symm.contDiff.comp (contDiff_id.add contDiff_const)).contMDiff
theorem mrB (d : alJ M P p e) (y : E3) :
    bjE d y =
      d.frame y - inner Real (M.v : E3) (g p) • EuclideanSpace.single 2 1 := rfl
theorem f25 (d : alJ M P p e) (y : E3) :
    bjE d y 2 = inner Real (M.v : E3) y - inner Real (M.v : E3) (g p) := by
  simp [mrB, PiLp.sub_apply, PiLp.smul_apply, d.bjF]
theorem zC3 (d : alJ M P p e) (y : E3) :
    Saddle.toE2 (bjE d y) = Saddle.toE2 (d.frame y) := by
  ext i
  fin_cases i <;> simp [mrB, Saddle.toE2, PiLp.sub_apply, PiLp.smul_apply]
theorem zC4 (d : alJ M P p e) (y : E3) (t : Real) :
    d.frame (y + t • (M.v : E3)) = d.frame y + t • EuclideanSpace.single 2 1 := by
  let J₀ : E3 ≃ᵢ E3 := { d.frame.toEquiv with isometry_toFun := d.ezG }
  let J := J₀.toRealLinearIsometryEquivOfMapZero d.ezH
  have hJ (x : E3) : J x = d.frame x := rfl
  have hJv : J (M.v : E3) = EuclideanSpace.single 2 1 := by
    apply ext_inner_right Real
    intro x
    obtain ⟨z, rfl⟩ := J.surjective x
    rw [J.inner_map_map]
    simpa [PiLp.inner_apply, hJ] using (d.bjF z).symm
  change J (y + t • (M.v : E3)) = J y + _
  rw [map_add, map_smul, hJv]
theorem zzm (d : alJ M P p e)
    (y : E3) (t : Real) :
    bjE d (y + t • (M.v : E3)) =
      bjE d y + t • EuclideanSpace.single 2 1 := by
  change d.frame (y + t • (M.v : E3)) - _ = (d.frame y - _) + _
  rw [zC4]
  abel
def cKS (d : alJ M P p e) :
    Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ :=
  ((bjE d).symm.trans d.D).trans (bjE d)
def qrC (d : alJ M P p e) :
    Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ := d.aa7.trans (bjE d)
theorem mqB (d : alJ M P p e) (y : E3) :
    cKS d y 2 = y 2 := by
  change bjE d (d.D ((bjE d).symm y)) 2 = y 2
  rw [f25, d.brz, ← f25,
    Diffeomorph.apply_symm_apply]
theorem eYs (d : alJ M P p e)
    (y : E3) : cKS d (bjE d y) =
      bjE d (d.D y) := by
  change bjE d (d.D ((bjE d).symm
    (bjE d y))) = _
  rw [Diffeomorph.symm_apply_apply]
theorem zC5 (d : alJ M P p e)
    (hzero : ∀ y, inner Real (M.v : E3) y = inner Real (M.v : E3) (g p) → d.D y = y)
    (y : E3) (hy : y 2 = 0) : cKS d y = y := by
  obtain ⟨x, rfl⟩ := (bjE d).surjective y
  change bjE d x 2 = 0 at hy
  change cKS d (bjE d x) = bjE d x
  rw [f25] at hy
  rw [eYs, hzero x (sub_eq_zero.mp hy)]
theorem iHP (d : alJ M P p e)
    (y : E3) (x : E2) (t : Real) :
    bjE d y = Saddle.toE3 x t ↔
      d.frame y = Saddle.toE3 x (inner Real (M.v : E3) (g p) + t) := by
  constructor
  · intro h
    rw [mrB] at h
    ext i
    fin_cases i
    · simpa [Saddle.toE3, PiLp.sub_apply, PiLp.smul_apply] using
        congrArg (fun q : E3 => q 0) h
    · simpa [Saddle.toE3, PiLp.sub_apply, PiLp.smul_apply] using
        congrArg (fun q : E3 => q 1) h
    · have hh := congrArg (fun q : E3 => q 2) h
      simp [Saddle.toE3, PiLp.sub_apply, PiLp.smul_apply] at hh ⊢
      linarith
  · intro h
    change d.frame y - _ = _
    rw [h]
    ext i
    fin_cases i <;> simp [Saddle.toE3, PiLp.sub_apply, PiLp.smul_apply]
theorem zC6 (d : alJ M P p e)
    (t : Real) :
    {x : E2 | Saddle.toE3 x t ∈ range
      (fun q => cKS d (bjE d (g q)))} =
      d.A (inner Real (M.v : E3) (g p) + t) := by
  ext x
  constructor
  · rintro ⟨q, hq⟩
    change cKS d (bjE d (g q)) = _ at hq
    rw [eYs] at hq
    exact ⟨g q, mem_range_self q, (iHP d _ x t).mp hq⟩
  · rintro ⟨_, ⟨q, rfl⟩, hq⟩
    refine ⟨q, ?_⟩
    change cKS d (bjE d (g q)) = _
    rw [eYs]
    exact (iHP d _ x t).mpr hq
theorem zC7 (d : alJ M P p e)
    (t : Real) :
    {x : E2 | Saddle.toE3 x t ∈ ((qrC d).trans
      (cKS d)) '' sphere (0 : E3) 1} =
      d.B (inner Real (M.v : E3) (g p) + t) := by
  ext x
  constructor
  · rintro ⟨q, hq, heq⟩
    change cKS d (bjE d (d.aa7 q)) = _ at heq
    rw [eYs] at heq
    exact ⟨d.aa7 q, ⟨q, hq, rfl⟩,
      (iHP d _ x t).mp heq⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, heq⟩
    refine ⟨q, hq, ?_⟩
    change cKS d (bjE d (d.aa7 q)) = _
    rw [eYs]
    exact (iHP d _ x t).mpr heq
end Poincare.Manifold.kG.akl.Terminal
end
end
