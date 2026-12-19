/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part030
import PoincareCore.Part028
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle
private abbrev E2 := EuclideanSpace Real (Fin 2)
private def eAj (q : E2) : Real := Real.sqrt (1-‖q‖^2)
private def gOJ (q : E2) : Real := Real.sqrt (eAj q / (1+eAj q))
private def gOK (q : E2) : Real := Real.sqrt (1 / (1+eAj q))
private theorem f3P {q : E2} (hq : q ∈ ball (0 : E2) 1) : 0 < eAj q := by
  apply Real.sqrt_pos.mpr
  have hn := mem_ball_zero_iff.mp hq
  nlinarith [norm_nonneg q]
private theorem mun : ContDiffOn Real ∞ eAj (ball (0 : E2) 1) :=
  (contDiff_const.sub (contDiff_id.norm_sq Real)).contDiffOn.sqrt (fun _ hq =>
    ne_of_gt (Real.sqrt_pos.mp (f3P hq)))
private theorem zK4 :
    ContDiffOn Real ∞ gOJ (ball (0 : E2) 1) := by
  apply (mun.div (contDiffOn_const.add mun)
    (fun q hq => by have := f3P hq; positivity)).sqrt
  intro q hq
  exact ne_of_gt (div_pos (f3P hq) (by have := f3P hq; positivity))
private theorem zK5 :
    ContDiffOn Real ∞ gOK (ball (0 : E2) 1) := by
  apply (contDiffOn_const.div (contDiffOn_const.add mun)
    (fun q hq => by have := f3P hq; positivity)).sqrt
  intro q hq
  exact ne_of_gt (div_pos zero_lt_one (by have := f3P hq; positivity))
def cn7 (q : E2) : E2 :=
  WithLp.toLp 2 ![gOJ q * q 0, gOK q * q 1]
theorem zK6 {q : E2} (hq : q ∈ ball (0 : E2) 1) :
    mtR q = -1 - (cn7 q 0)^2 + (cn7 q 1)^2 := by
  have ht := f3P hq
  have hd : 0 < 1+eAj q := by positivity
  have ht2 : (eAj q)^2 = 1-‖q‖^2 :=
    Real.sq_sqrt (le_of_lt (Real.sqrt_pos.mp ht))
  change -eAj q - (q 0)^2 =
    -1 - (gOJ q * q 0)^2 + (gOK q * q 1)^2
  rw [mul_pow, mul_pow, gOJ, gOK,
    Real.sq_sqrt (div_pos ht hd).le, Real.sq_sqrt (div_pos zero_lt_one hd).le]
  field_simp
  nlinarith [bBd q]
theorem zJT :
    ∃ e : OpenPartialHomeomorph E2 E2,
      0 ∈ e.source ∧ e 0 = 0 ∧
      MapsTo e e.source (ball (0 : E2) 1) ∧
      ContDiffOn Real ∞ e e.source ∧ ContDiffOn Real ∞ e.symm e.target ∧
      ∀ x ∈ e.source, mtR (e x) = -1-(x 0)^2+(x 1)^2 := by
  let C : E2 ≃L[Real] Real × Real :=
    (EuclideanSpace.equiv (Fin 2) Real).trans
      (LinearEquiv.finTwoArrow Real Real).toContinuousLinearEquiv
  have hC (x : E2) : C x = (x 0, x 1) := rfl
  have hC0 (x : Real × Real) : C.symm x 0 = x.1 := rfl
  have hC1 (x : Real × Real) : C.symm x 1 = x.2 := rfl
  let U : Set (Real × Real) := C.symm ⁻¹' ball (0 : E2) 1
  have hU : IsOpen U := isOpen_ball.preimage C.symm.continuous
  have h0 : (0 : Real × Real) ∈ U := by simp [U]
  let u := gOJ ∘ C.symm
  let w := gOK ∘ C.symm
  have hu : ContDiffOn Real ∞ u U :=
    zK4.comp C.symm.contDiff.contDiffOn (fun _ hx => hx)
  have hw : ContDiffOn Real ∞ w U :=
    zK5.comp C.symm.contDiff.contDiffOn (fun _ hx => hx)
  obtain ⟨Q, hQ0, hQzero, hQU, muo, hQ, hQi⟩ :=
    Poincare.Analysis.Calculus.Morse.mup
      hU h0 hu (contDiffOn_const (c := (0 : Real))) hw
      (by simp [u, gOJ, eAj]) (by simp [w, gOK, eAj])
  have h0t : (0 : Real × Real) ∈ Q.target := hQzero ▸ Q.map_source hQ0
  have iIT : Q.symm 0 = 0 := by
    calc
      Q.symm 0 = Q.symm (Q 0) := by rw [hQzero]
      _ = 0 := Q.left_inv hQ0
  let e := (C.toHomeomorph.toOpenPartialHomeomorph.trans Q.symm).trans
    C.symm.toHomeomorph.toOpenPartialHomeomorph
  have he (x : E2) : e x = C.symm (Q.symm (C x)) := rfl
  have hei (x : E2) : e.symm x = C.symm (Q (C x)) := rfl
  have hes : ∀ x ∈ e.source, C x ∈ Q.target := fun _ hx => hx.1.2
  have het : ∀ x ∈ e.target, C x ∈ Q.source := fun _ hx => hx.2.1
  refine ⟨e, ⟨⟨mem_univ _, by simpa using h0t⟩, mem_univ _⟩,
    by simp [he, iIT], ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hQU (Q.map_target (hes x hx))
  · exact C.symm.contDiff.contDiffOn.comp
      (hQi.comp C.contDiff.contDiffOn (fun x hx => hes x hx)) (fun _ _ => mem_univ _)
  · exact C.symm.contDiff.contDiffOn.comp
      (hQ.comp C.contDiff.contDiffOn (fun x hx => het x hx)) (fun _ _ => mem_univ _)
  · intro x hx
    have hmem : e x ∈ ball (0 : E2) 1 := hQU (Q.map_target (hes x hx))
    have aae : cn7 (e x) = x := by
      have h := Q.right_inv (hes x hx)
      rw [muo] at h
      have fO := congrArg Prod.fst h
      have kJ := congrArg Prod.snd h
      apply C.injective
      apply Prod.ext
      · simpa [hC, cn7, he, u, hC0,
          Poincare.Analysis.Calculus.Morse.eAk] using fO
      · simpa [hC, cn7, he, w, hC1,
          Poincare.Analysis.Calculus.Morse.eAk] using kJ
    rw [zK6 hmem, aae]
end Poincare.Manifold.kG.Saddle
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
def dWf (q : E2) : E3 := vector (q 0) (q 1) (a68 q)
theorem zKj : Continuous dWf := by
  unfold dWf vector a68
  fun_prop
theorem qu7 {q : E2} (hq : q ∈ deZ) :
    dWf q ∈ sphere (0 : E3) 1 := by
  have hn : ‖dWf q‖^2=1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, dWf,
      c3L, drX, cKR]
    rw [← bBd]
    exact (frm q).mp hq
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg (dWf q)]
private def mt3 : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
def dGL (q : E2) : S2 :=
  Plane.aNj mt3 (dWf q)
theorem ezB {q : E2} (hq : q ∈ deZ) :
    (dGL q : E3) = dWf q :=
  congrArg Subtype.val (Plane.cDd mt3
    ⟨dWf q, qu7 hq⟩)
theorem j7n : ContinuousOn dGL deZ := by
  apply (Plane.eeD (n := 2) (m := ∞)
    mt3).continuousOn.comp zKj.continuousOn
  intro q hq
  exact ne_zero_of_mem_unit_sphere ⟨dWf q, qu7 hq⟩
theorem zKk : dGL '' deZ = height ⁻¹' {(1 : Real)} := by
  apply Subset.antisymm
  · rintro p ⟨q, hq, rfl⟩
    change height (dGL q)=1
    rw [bga, ezB hq]
    simp only [dWf, c3L, drX, cKR]
    dsimp [a68]
    ring
  · intro p hp
    change height p=1 at hp
    let q : E2 := WithLp.toLp 2 ![(p : E3) 0, (p : E3) 1]
    have hq₀ : q 0=(p : E3) 0 := rfl
    have hq₁ : q 1=(p : E3) 1 := rfl
    have hq₂ : a68 q=(p : E3) 2 := by
      rw [bga] at hp
      dsimp [a68]
      rw [hq₀, hq₁]
      linarith
    have hq : q ∈ deZ := by
      rw [frm, bBd, hq₀, hq₁, hq₂]
      have hn := EuclideanSpace.norm_sq_eq (p : E3)
      simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hn
      exact hn.symm
    refine ⟨q, hq, ?_⟩
    apply Subtype.ext
    rw [ezB hq]
    ext i
    fin_cases i
    · exact hq₀
    · exact hq₁
    · exact hq₂
def dr2 : Set S2 := dGL '' dr4
def dr3 : Set S2 := dGL '' ezE
private theorem mt4 : dr4 ⊆ deZ := by
  rw [fqT]
  exact subset_union_left
private theorem mt5 : ezE ⊆ deZ := by
  rw [fqT]
  exact subset_union_right
theorem qu8 : IsConnected dr2 :=
  zKl.image _ (j7n.mono mt4)
theorem qu9 : IsConnected dr3 :=
  zKm.image _ (j7n.mono mt5)
theorem zKn : IsCompact dr2 :=
  zKo.image_of_continuousOn (j7n.mono mt4)
theorem zKp : IsCompact dr3 :=
  zKq.image_of_continuousOn (j7n.mono mt5)
theorem ezD : height ⁻¹' {(1 : Real)} =
    dr2 ∪ dr3 := by
  rw [← zKk, fqT, image_union]
  rfl
theorem qva {p : S2} (hp : p ∈ dr2) :
    (p : E3) 2 ∈ Icc bUB (3 / 5) := by
  obtain ⟨q, hq, rfl⟩ := hp
  rw [ezB (mt4 hq)]
  exact qvb hq
theorem qvc {p : S2} (hp : p ∈ dr3) :
    (p : E3) 2 ∈ Icc bt6 1 := by
  obtain ⟨q, hq, rfl⟩ := hp
  rw [ezB (mt5 hq)]
  exact quS hq
theorem mpX : Disjoint dr2 dr3 := by
  apply disjoint_left.mpr
  intro p hp hq
  have ho := qva hp
  have hi := qvc hq
  linarith [eAe.1, ho.2, hi.1]
private def frp (i : Fin 2) : Set S2 := ![dr2, dr3] i
private theorem qvd (i : Fin 2) : IsClosed (frp i) := by
  fin_cases i
  · exact zKn.isClosed
  · exact zKp.isClosed
private theorem qve (i : Fin 2) : IsConnected (frp i) := by
  fin_cases i
  · exact qu8
  · exact qu9
private theorem qvf : Pairwise (fun i j => Disjoint (frp i) (frp j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact mpX
  · exact mpX.symm
  · exact (hij rfl).elim
private theorem qvg : (⋃ i, frp i) = height ⁻¹' {(1 : Real)} := by
  rw [ezD]
  ext q
  simp [frp, Fin.exists_fin_two]
theorem zKr {p : S2} (hp : p ∈ dr2) :
    connectedComponentIn (height ⁻¹' {(1 : Real)}) p=dr2 :=
  Poincare.Topology.eeQ frp qvd
    (fun i => (qve i).isPreconnected) qvf qvg (i := 0) hp
theorem zKs {p : S2} (hp : p ∈ dr3) :
    connectedComponentIn (height ⁻¹' {(1 : Real)}) p=dr3 :=
  Poincare.Topology.eeQ frp qvd
    (fun i => (qve i).isPreconnected) qvf qvg (i := 1) hp
end Poincare.Manifold.kG.Saddle.Nested
end
end
section
noncomputable section
open Set Metric Function IsManifold
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
private instance : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
theorem zHv
    {f : S1 -> S2} (hf : ContMDiff (𝓡 1) (𝓡 2) ∞ f) :
    Dense (range f)ᶜ := by
  let L : E2 →L[Real] Real := EuclideanSpace.proj 0
  let g : Real -> S2 := f ∘ PoincareMT.asV
  have hg : ContMDiff 𝓘(Real, Real) (𝓡 2) ∞ g :=
    hf.comp PoincareMT.cvV
  have hG : ContMDiff (𝓡 2) (𝓡 2) ∞ (g ∘ L) := hg.comp L.contMDiff
  have hsing (x : E2) : ¬ Bijective (mfderiv (𝓡 2) (𝓡 2) (g ∘ L) x) := by
    intro hbij
    have hchain := mfderiv_comp x (hg.mdifferentiable (by simp) (L x))
      ((L.contMDiff (n := ∞)).mdifferentiable (by simp) x)
    rw [mfderiv_eq_fderiv, L.fderiv] at hchain
    have bZW : L (EuclideanSpace.single (1 : Fin 2) (1 : Real)) = 0 := by
      change (EuclideanSpace.single (1 : Fin 2) (1 : Real)) (0 : Fin 2) = 0
      simp
    have heq : mfderiv (𝓡 2) (𝓡 2) (g ∘ L) x
        (EuclideanSpace.single (1 : Fin 2) (1 : Real)) = 0 := by
      rw [hchain]
      change mfderiv 𝓘(Real, Real) (𝓡 2) g (L x)
        (L (EuclideanSpace.single (1 : Fin 2) (1 : Real))) = 0
      rw [bZW, map_zero]
    have hz := hbij.injective (heq.trans (map_zero _).symm)
    have hz' := congrArg (fun z : E2 => z (1 : Fin 2)) hz
    simp at hz'
  apply dense_iff_inter_open.mpr
  intro U hU hUne
  obtain ⟨p, hpU, hp⟩ := Poincare.Manifold.kGh hG hU hUne
  refine ⟨p, hpU, ?_⟩
  rintro ⟨q, hq⟩
  obtain ⟨t, ht⟩ := PoincareMT.eSq q
  apply hsing (EuclideanSpace.single (0 : Fin 2) t)
  apply hp
  simpa [comp_apply, L, g, ht] using hq
theorem zHt
    {f : S1 -> S2} (hf : ContMDiff (𝓡 1) (𝓡 2) ∞ f) :
    ∃ p : S2, p ∉ range f :=
  (zHv hf).nonempty
theorem zHu
    {f : S1 -> S2} (hf : ContMDiff (𝓡 1) (𝓡 2) ∞ f)
    (hfi : Injective f) (hfd : ∀ q, Injective (mfderiv (𝓡 1) (𝓡 2) f q))
    {p : S2} (hp : p ∉ range f) :
    _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (stereographic' 2 p ∘ f) := by
  let e := stereographic' 2 p
  have he : e ∈ maximalAtlas (𝓡 2) ∞ S2 :=
    IsManifold.subset_maximalAtlas ⟨p, rfl⟩
  have hsource (q : S1) : f q ∈ e.source := by
    rw [stereographic'_source]
    intro heq
    exact hp ⟨q, heq⟩
  have hs : ContMDiff (𝓡 1) (𝓡 2) ∞ (e ∘ f) := by
    intro q
    exact (contMDiffAt_of_mem_maximalAtlas he (hsource q)).comp q (hf q)
  have hinj : Injective (e ∘ f) := by
    intro q q' hqq'
    exact hfi (e.injOn (hsource q) (hsource q') hqq')
  apply Poincare.Geometry.Manifold.bj0 hs hinj
  intro q
  have hem : e.MDifferentiable (𝓡 2) (𝓡 2) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  rw [mfderiv_comp q (hem.mdifferentiableAt (hsource q))
    (hf.mdifferentiable (by simp) q)]
  exact (hem.mfderiv_injective (hsource q)).comp (hfd q)
end Poincare.Manifold.kG
end
end
