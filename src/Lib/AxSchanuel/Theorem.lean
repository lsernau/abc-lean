import Lib.AxSchanuel.Main
import Lib.Khovanskii.Poly
import Lib.Optimal.Projective.Analytic

/-!
# The Ax–Schanuel theorem

This file proves a form of the Ax–Schanuel theorem whose conclusion holds at a prescribed point, as
point counting needs. Let `𝒳` be a period domain, such as a Hermitian symmetric domain. A point `x`
has a Hodge cocharacter `μ x`, which grades a Lie algebra `𝔤`: degree `-1` is the tangent space, and
degrees `0, 1` form `F⁰`. Let `V ⊆ 𝒳` be Zariski closed for a projective embedding of a quotient of
`𝒳`, and assume that, as for an arithmetic quotient, the families of moderate growth in this
embedding satisfy the theorem of the fixed part (`IsModerateEmbedding`). Take a set
`B` of pairs `(u, x)`, with `u` a real vector on an algebraic curve (which point counting provides)
and `x` in `V`. Let `(w, p)`, with `p` in `𝒳`, be a *condensation point* of `B`: each of its
neighbourhoods contains uncountably many members of `B`.

If `B` lies in the graph of a map `ψ`, continuous at `w`, with `μ ∘ ψ` polynomial, then `ψ` maps `w`
and infinitely many points of the curve to a weakly special subdomain (`slice`) whose Zariski
closure contains a subvariety `W ∋ ψ w` of `V` of at least its dimension
(`IsModerateEmbedding.axLindemann`). The general form, `IsModerateEmbedding.axSchanuel`, puts `p`
and the points `x` (possibly equal to `p`) of infinitely many pairs on the subdomain. It asks that
`μ x` lie in the kernel of a matrix `N u` of polynomials in `u`, a subalgebra at `(w, p)`, with
conditions of rank and isolation there, and counts dimensions modulo that kernel. It is a form,
over a curve, of the product version of Daw and Ren (their Conj. 5.6), while Mok–Pila–Tsimerman
and Gao–Klingler bound the joint Zariski closure. The theorem of `Lib.AxSchanuel.Main` gives
analytic conditions on uncountably many pairs, so the identity theorem on analytic curves extends
them to `(w, p)`. The counts of optimal points (Zilber–Pink) and of Hecke translates in a subvariety
use these results.

Reference: Gao, Klingler, The Ax-Schanuel conjecture for variations of mixed Hodge structures, 2021,
Thm 1.1; Klingler, Ullmo, Yafaev, The hyperbolic Ax-Lindemann-Weierstrass conjecture, 2016, Thm 1.6;
Daw, Ren, Applications of the hyperbolic Ax-Schanuel conjecture, 2018, Thm 5.14, §14.
-/

open ChartedSet Cocharacter Complex Filter Khovanskii Matrix Module MvPolynomial Set
  SeveralVariables Topology

/-- A matrix has rank at most `r` if and only if its minors of size `r + 1` vanish. -/
theorem Matrix.rank_le_iff_forall_det_eq_zero {ι κ : Type} [Fintype κ] {X : Matrix ι κ ℂ} {r : ℕ} :
    X.rank ≤ r ↔ ∀ (i : Fin (r + 1) → ι) (j : Fin (r + 1) → κ), (X.submatrix i j).det = 0 := by
  rw [← Nat.lt_succ_iff, ← not_le, le_rank_iff_exists_submatrix_det_ne_zero]
  simp

/-- The dimension formula for the images under `N` of two subspaces. -/
theorem Matrix.rankOn_sup_add {ι κ : Type} [Fintype κ] (N : Matrix ι κ ℂ) (S F : Submodule ℂ _) :
    N.rankOn (S ⊔ F) + finrank ℂ ↥(S.map N.mulVecLin ⊓ F.map N.mulVecLin) =
      N.rankOn S + N.rankOn F := by
  rw [rankOn, Submodule.map_sup, Submodule.finrank_sup_add_finrank_inf_eq]

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace PeriodDomain

variable {𝔤 : LieBasis} {A Λ ι : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [Fintype Λ]
  {X : Set A} {𝒳 : PeriodDomain 𝔤 X} {L : Matrix ι 𝔤.ι (MvPolynomial Λ ℂ)}

/-- The step `F⁰` of the filtration of `ν` is the image of the matrix `ad ν + 1`. -/
theorem filtrationZero_eq_range (ν : 𝔤.ι → ℂ) :
    filtrationZero ν = (𝔤.adjoint ν + 1).mulVecLin.range :=
  congrArg _ (LinearMap.ext (by simp))

variable (𝒳) in
/-- The conclusion of Ax–Schanuel at a point `o`. The rational subalgebra `U` gives a weakly special
subdomain (`slice`) through `o`, whose Zariski closure contains a subvariety `W ∋ o` of `V`. Modulo
a complex subspace `K` of `𝔤` (in the uses zero, or the kernel of a matrix), the tangent space of
the subdomain at `o` has dimension at most `dim W`. -/
structure LiesOverSlice (Q : QuasiProjectiveModel A) (V W : Set A) (U : Submodule ℚ (𝔤.ι → ℚ))
    (o : A) (K : Submodule ℂ (𝔤.ι → ℂ)) : Prop where
  /-- The set `W` lies in `V`. -/
  subset : W ⊆ V
  /-- It is closed and irreducible. -/
  isSubvariety : Q.IsSubvariety W
  /-- It holds the point `o`. -/
  mem : o ∈ W
  /-- The space `U` is a subalgebra that the cocharacter of `o` normalises. -/
  isStable : 𝒳.IsStable U o
  /-- The variety `W` lies in the Zariski closure of the subdomain. -/
  subset_of_slice_subset : ∀ Y, Q.IsClosed Y → 𝒳.slice U o ⊆ Y → W ⊆ Y
  /-- In the tangent space of the subdomain the vectors in `K` have codimension at most `dim W`. -/
  finrank_le : finrank ℂ ↥(U.complexSpan ⊓ tangent (𝒳.μ o)) ≤
    Q.dim W + finrank ℂ ↥(U.complexSpan ⊓ tangent (𝒳.μ o) ⊓ K)

variable (𝒳) in
/-- The point `x` is *incident* with the kernel `K` of `N`: its cocharacter lies in `K`, and
`K ∩ F⁰` has codimension at most `r` in the step `F⁰` at `x`. This imitates membership of a
subdomain: if `K` is the span of a subalgebra and `r` is least possible, the incident points lie in
the subdomain of that subalgebra. -/
def IsIncident (r : ℕ) (N : Matrix ι 𝔤.ι ℂ) (x : A) : Prop :=
  N *ᵥ 𝒳.μ x = 0 ∧ N.rankOn (filtrationZero (𝒳.μ x)) ≤ r

section Graded

variable {p x : A} (hp : p ∈ X) {N : Matrix ι 𝔤.ι ℂ}
  (stable : ∀ a ∈ N.mulVecLin.ker, ⁅𝒳.μ p, a⁆ ∈ N.mulVecLin.ker)
include hp stable

/-- Let the kernel of the matrix `N` be stable under the bracket with the Hodge cocharacter `μ p`.
Then the images under `N` of the tangent space (degree `-1`) and of `F⁰` (degrees `0, 1`) at `p`
meet only in zero, so the ranks of `N` on them add up. -/
theorem disjoint_map_tangent_map_filtrationZero :
    Disjoint ((tangent (𝒳.μ p)).map N.mulVecLin) ((filtrationZero (𝒳.μ p)).map N.mulVecLin) := by
  -- Let `N b = N a` with `a` tangent and `b ∈ F⁰`. Then `a - b` lies in the kernel.
  refine Submodule.disjoint_def.2 ?_
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, eq⟩
  have mem : a - b ∈ N.mulVecLin.ker := LinearMap.sub_mem_ker_iff.2 eq.symm
  -- The projection to the tangent space along `F⁰` is a polynomial in `ad (μ p)`, so it preserves
  -- the kernel. It takes `a - b` to `a`, so `N a = 0`.
  have part : tangentProj (𝒳.μ p) (a - b) = a := by
    rw [map_sub, tangentProj_of_mem_tangent ha, (isShort hp).tangentProj_eq_zero_iff.2 hb, sub_zero]
  simpa only [part] using! tangentProj_mem_of_mem_normalizer stable mem

/-- Let the kernel `K` of `N` be stable under `μ p`. If the rank of `N` on `U + F⁰` exceeds that on
`F⁰` by at most `d`, then the tangent vectors in `U` have dimension at most `d` modulo `K`. -/
theorem finrank_le_of_rankOn_sup_le {U d}
    (le : N.rankOn (U ⊔ filtrationZero (𝒳.μ p)) ≤ N.rankOn (filtrationZero (𝒳.μ p)) + d) :
    finrank ℂ ↥(U ⊓ tangent (𝒳.μ p)) ≤ d + finrank ℂ ↥(U ⊓ tangent (𝒳.μ p) ⊓ N.mulVecLin.ker) := by
  -- The ranks on `S` and `F⁰` add up, so the rank on `S` is at most `d`.
  set S := U ⊓ tangent (𝒳.μ p)
  set F := filtrationZero (𝒳.μ p)
  have disjoint : Disjoint (S.map N.mulVecLin) (F.map N.mulVecLin) :=
    (disjoint_map_tangent_map_filtrationZero hp stable).mono_left
      (Submodule.map_mono inf_le_right)
  have count : N.rankOn (S ⊔ F) = N.rankOn S + N.rankOn F := by
    rw [← rankOn_sup_add, disjoint.eq_bot, finrank_bot, add_zero]
  have mono : N.rankOn (S ⊔ F) ≤ N.rankOn (U ⊔ F) :=
    Submodule.finrank_mono (Submodule.map_mono (sup_le_sup_right inf_le_left F))
  linarith [S.finrank_map_add_finrank_inf_ker N.mulVecLin]

/-- Let the kernel `K` of `N` contain `μ p` and be stable under it. If the rank of `N` on `F⁰` is no
larger at `x` than at `p`, then the coordinate of `x` in the chart centred at `p` lies in `K`. -/
theorem coord_mem_of_rankOn_le (mem : 𝒳.μ p ∈ N.mulVecLin.ker) (hx : x ∈ X)
    (le : N.rankOn (filtrationZero (𝒳.μ x)) ≤ N.rankOn (filtrationZero (𝒳.μ p))) :
    𝒳.coord p x ∈ N.mulVecLin.ker := by
  -- The tangent space `T` at `p` is a complement of each step `F⁰`. So the rank on `F⁰` measures
  -- the intersection `I` of their images. It is zero at `p`, so also at `x`.
  let T := tangent (𝒳.μ p)
  let I (a) := T.map N.mulVecLin ⊓ (filtrationZero (𝒳.μ a)).map N.mulVecLin
  have count {a} (ha : a ∈ X) :
      N.rankOn ⊤ + finrank ℂ (I a) = N.rankOn T + N.rankOn (filtrationZero (𝒳.μ a)) := by
    rw [← (𝒳.isTransversal hp ha).isCompl.sup_eq_top, rankOn_sup_add]
  have at_p : I p = ⊥ := (disjoint_map_tangent_map_filtrationZero hp stable).eq_bot
  have at_x : I x = ⊥ := by
    rw [← Submodule.finrank_eq_zero] at at_p ⊢
    linarith [count hp, count hx]
  -- It contains the image of the coordinate `Z`, which is also the image of `μ p + Z ∈ F⁰`.
  exact at_x.le ⟨⟨_, 𝒳.coord_mem_tangentSpace hp hx, rfl⟩, _,
    (𝒳.isTransversal hp hx).add_harishChandraCoord_mem_filtrationZero,
    by simpa [mulVec_add] using! mem⟩

end Graded

/-! ### Analytic conditions -/

variable (𝒳) in
/-- A set `Z` of pairs of a vector and a point is *analytic*: for each holomorphic map `f` to the
period domain, `(u, f ζ) ∈ Z` is an analytic condition on `ζ = (u, v)`. -/
def IsAnalyticPairs (Z : Set ((Λ → ℂ) × A)) : Prop :=
  ∀ ⦃n⦄ ⦃Ω : Set (_ × (Fin n → ℂ))⦄ ⦃f⦄, IsHolomorphicMap X 𝒳.coord f Ω →
    IsAnalyticIn Ω {ζ | (ζ.1, f ζ) ∈ Z}

theorem IsAnalyticPairs.inter {Z Z' : Set ((Λ → ℂ) × A)} (hZ : 𝒳.IsAnalyticPairs Z)
    (hZ' : 𝒳.IsAnalyticPairs Z') : 𝒳.IsAnalyticPairs (Z ∩ Z') :=
  fun _ _ _ hf => (hZ hf).inter (hZ' hf)

/-- That the vector lies in an algebraic set is an analytic condition. -/
theorem isAnalyticPairs_zeroLocus (g : Ideal (MvPolynomial Λ ℂ)) :
    𝒳.IsAnalyticPairs {z : (Λ → ℂ) × A | z.1 ∈ zeroLocus ℂ g} := fun _ _ _ _ =>
  ⟨g, _, fun G => .aeval_mvPolynomial (analyticOnNhd_pi_iff.1 analyticOnNhd_fst) G.1, by simp⟩

/-- To lie in an analytic subset of the period domain is an analytic condition. -/
theorem IsAnalytic.isAnalyticPairs {Z} (hZ : 𝒳.IsAnalytic Z) :
    𝒳.IsAnalyticPairs {z : (Λ → ℂ) × A | z.2 ∈ Z} := by
  -- Compose the equations `g i` of `Z` with the holomorphic map `f`.
  intro _ _ f hf
  obtain ⟨_, g, hg, mem_iff⟩ := hZ
  exact ⟨_, (g · ∘ f), fun i => (hg i).analyticOnNhd_comp hf, fun _ hζ => mem_iff _ (hf.mapsTo hζ)⟩

variable (L) in
/-- That `L u` has rank at most `r` on the sum of a fixed subspace `K` and the step `F⁰` at `x` is
an analytic condition on `(u, x)`. -/
theorem isAnalyticPairs_rankOn_le (K : Submodule ℂ (𝔤.ι → ℂ)) (r : ℕ) :
    𝒳.IsAnalyticPairs {z | (L.map (eval z.1)).rankOn (K ⊔ filtrationZero (𝒳.μ z.2)) ≤ r} := by
  -- The grading `ν` of `F⁰` that the chart at `o` gives is holomorphic. So the rank is that of a
  -- holomorphic matrix `M`.
  intro n Ω f hf
  obtain ⟨o, ho⟩ := 𝒳.nonempty
  obtain ⟨m, b, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian K)
  let ν (ζ) := 𝒳.μ o + 𝒳.coord o (f ζ)
  let C (ζ) := fromCols (of b)ᵀ (𝔤.adjoint (ν ζ) + 1)
  let M (ζ : _ × _) := L.map (eval ζ.1) * C ζ
  have hν : AnalyticOnNhd ℂ ν Ω :=
    analyticOnNhd_const.add ((𝒳.isHolomorphic_coord ho).analyticOnNhd_comp hf)
  have rank_eq {ζ} (hζ : ζ ∈ Ω) :
      (L.map (eval ζ.1)).rankOn (.span ℂ (range b) ⊔ filtrationZero (𝒳.μ (f ζ))) = (M ζ).rank := by
    rw [← (𝒳.isTransversal ho (hf.mapsTo hζ)).filtrationZero_add_harishChandraCoord,
      filtrationZero_eq_range, rankOn_span_sup_range]
  -- The entries of `C` are constant or affine in `ν`, and those of `L u` are polynomials.
  have adjoint (i j) : AnalyticOnNhd ℂ (fun ζ => 𝔤.adjoint (ν ζ) i j) Ω :=
    (entryLinearMap ℂ ℂ i j ∘ₗ 𝔤.adjoint.toLinearMap).toContinuousLinearMap.comp_analyticOnNhd hν
  have hC (i) : ∀ j, AnalyticOnNhd ℂ (C · i j) Ω := Sum.rec (fun _ => analyticOnNhd_const)
    fun j => (adjoint i j).add (analyticOnNhd_const (v := (1 : Matrix ..) i j))
  have hM (i j) : AnalyticOnNhd ℂ (M · i j) Ω := Finset.analyticOnNhd_fun_sum _ fun k _ =>
    .mul (.aeval_mvPolynomial (analyticOnNhd_pi_iff.1 analyticOnNhd_fst) _) (hC k j)
  -- The equations are the minors of `M`.
  let minor (k : (Fin (r + 1) → ι) × (Fin (r + 1) → _)) (ζ) := ((M ζ).submatrix k.1 k.2).det
  refine ⟨_, minor, fun (i, j) ζ hζ => analyticAt_det fun a b => hM (i a) (j b) ζ hζ,
    fun ζ hζ => ?_⟩
  rw [mem_ofPred, mem_ofPred, rank_eq hζ, Prod.forall]
  exact rank_le_iff_forall_det_eq_zero

/-- **The identity theorem over a curve.** Let `Z₀` be an analytic set of pairs `(u, x)`, with `u`
on an algebraic curve `g = 0` and `x` in the period domain, that holds no pair `(w, x)` with `x ≠ p`
near `p`. Then `(w, p)` has a neighbourhood `O` such that each analytic set that holds uncountably
many pairs of `Z₀ ∩ O` holds `(w, p)`. -/
theorem IsAnalyticPairs.identity_theorem {Z₀ : Set ((Λ → ℂ) × A)} (hZ₀ : 𝒳.IsAnalyticPairs Z₀)
    {g : Ideal (MvPolynomial Λ ℂ)} (curve : ZerosDimLE g 1) (inside : Z₀ ⊆ zeroLocus ℂ g ×ˢ X)
    {w p} (hp : p ∈ X) (isolated : ∀ᶠ x in 𝓝 p, (w, x) ∈ Z₀ → x = p) :
    ∃ O ∈ 𝓝 (w, p), ∀ Z, 𝒳.IsAnalyticPairs Z → ¬(Z₀ ∩ O ∩ Z).Countable → (w, p) ∈ Z := by
  -- Idea: near `(w, p)` the set `Z₀` is at most an analytic curve. Almost every hyperplane `ℓ = 0`
  -- through `w` meets the curve `g = 0` in a finite set. Take one.
  obtain ⟨a, ha⟩ := (curve.ae_sup_span w).exists
  let ℓ : MvPolynomial Λ ℂ := ∑ j, a j • (.X j - C (w j))
  have zero : eval w ℓ = 0 := by simp [ℓ, ← Complex.coe_smul]
  have alone_on_curve : ∀ᶠ u in 𝓝 w, u ∈ zeroLocus ℂ (g ⊔ .span {ℓ}) → u = w := ha.eventually_eq _
  -- A chart `χ` of the domain gives the pairs coordinates `e z` in an open set `Ω`, and the map
  -- `pair` leads back. Analytic sets of pairs become analytic sets in `Ω`.
  obtain ⟨n, ⟨χ⟩⟩ := HasGlobalChart.exists_globalChart X 𝒳.coord
  let Ω : Set ((Λ → ℂ) × _) := Prod.snd ⁻¹' χ.target
  let pair (ζ : (Λ → ℂ) × _) := (ζ.1, χ.point ζ.2)
  let e (z : (Λ → ℂ) × A) := (z.1, χ.coord z.2)
  have pair_eq {z} (hz : z.2 ∈ X) : pair (e z) = z := Prod.ext rfl (χ.point_coord hz)
  have analytic {Z} (hZ : 𝒳.IsAnalyticPairs Z) : IsAnalyticIn Ω (pair ⁻¹' Z) :=
    hZ (χ.isHolomorphicMap_point.comp analyticOnNhd_snd (mapsTo_preimage ..))
  -- A zero `(u, x)` of `ℓ` on `Z₀` near `(w, p)` has `u = w`, hence `x = p`.
  have near : Ω ∈ 𝓝 (e (w, p)) := continuousAt_snd (χ.isOpen_target.mem_nhds (χ.coord_mem hp))
  have back : Tendsto pair (𝓝 (e (w, p))) (𝓝 (w, p)) :=
    tendsto_id.prodMap_nhds ((χ.tendsto_point hp).mono_right nhdsWithin_le_nhds)
  have alone : ∀ᶠ ζ in 𝓝 (e (w, p)), ζ ∈ pair ⁻¹' Z₀ → eval ζ.1 ℓ = 0 → ζ = e (w, p) := by
    filter_upwards [near, back.eventually (alone_on_curve.prod_nhds isolated)]
      with (u, v) hv ⟨eq_w, eq_p⟩ mem hu
    obtain rfl : u = w := eq_w (mem_zeroLocus_sup_span.2 ⟨(inside mem).1, hu⟩)
    obtain rfl : χ.point v = p := eq_p mem
    exact Prod.ext rfl (χ.coord_point hv).symm
  -- So the identity theorem for analytic curves holds in a neighbourhood `O` of `e (w, p)`.
  have hℓ : AnalyticOnNhd ℂ (fun ζ => eval ζ.1 ℓ) Ω :=
    .aeval_mvPolynomial (analyticOnNhd_pi_iff.1 analyticOnNhd_fst) ℓ
  obtain ⟨O, hO, identity⟩ := (analytic hZ₀).identity_theorem near hℓ zero alone
  -- Take the pairs with coordinates in `O`.
  refine ⟨e ⁻¹' O, continuousAt_id.prodMap' (χ.analyticOnNhd_coord _ hp).continuousAt hO,
    fun Z hZ uncountable => ?_⟩
  have coordinates : Z₀ ∩ e ⁻¹' O ∩ Z ⊆ pair '' (pair ⁻¹' Z₀ ∩ O ∩ pair ⁻¹' Z) := by
    intro z ⟨⟨in_Z₀, in_O⟩, in_Z⟩
    exact ⟨e z, by simpa [pair_eq (inside in_Z₀).2, in_Z₀, in_Z] using in_O⟩
  rw [← pair_eq (z := (w, p)) hp]
  exact identity _ (analytic hZ)
    fun countable => uncountable ((countable.image pair).mono coordinates)

variable {Q : QuasiProjectiveModel A} {𝒳 : PeriodDomain 𝔤 Q.carrier} {V : Set A}

/-- A Zariski closed set is an analytic subset of the period domain. -/
theorem _root_.ChartedSet.IsLocalEmbedding.isAnalytic
    (embeds : IsLocalEmbedding Q.carrier 𝒳.coord Q.coords) (hV : Q.IsClosed V) :
    𝒳.IsAnalytic V :=
  hV.isAnalytic_preimage (σ := .refl ℂ) embeds.isHolomorphic (mapsTo_id _) fun _ _ => .rfl

variable {Γ : Type} [Group Γ] [MulAction Γ Q.carrier] {π : Γ →* _}
  (embeds : 𝒳.IsModerateEmbedding Q π) (hV : Q.IsClosed V)
include embeds hV

/-! ### Condensation points -/

/-- The complex form of `IsModerateEmbedding.axSchanuel`. Let `B` be a set of pairs `(u, x)`, with
`u` a complex point of the curve `g = 0` and `x` in `V`, and let each neighbourhood of `(w, p)` hold
uncountably many of them, `p` in the domain.
Let `L` be a matrix of complex polynomials, with each `x` incident with
the kernel of `L u` (`IsIncident`) for the rank at `(w, p)`. Let the kernel `K` of `L w` be a
subalgebra that contains `μ p` and the coordinate of no other point of `V` near `p`. Then `p` and
the points `x` of uncountably many pairs lie on a weakly special subdomain as in `LiesOverSlice`. -/
theorem IsModerateEmbedding.axSchanuel_complex {g : Ideal (MvPolynomial Λ ℂ)}
    (curve : ZerosDimLE g 1) {w p} (hp : p ∈ Q.carrier) {B : Set ((Λ → ℂ) × A)}
    (many : ∃ᶠ z in 𝓝 (w, p) ⊓ cocountable, z ∈ B) (subset : ∀ z ∈ B, z.2 ∈ V ∧ z.1 ∈ zeroLocus ℂ g)
    (incident : ∀ z ∈ B, 𝒳.IsIncident ((L.map (eval w)).rankOn (filtrationZero (𝒳.μ p)))
      (L.map (eval z.1)) z.2)
    {K} (kernel : (L.map (eval w)).mulVecLin.ker = K) (μ_mem : 𝒳.μ p ∈ K)
    (hK : K.IsSubalgebra)
    (isolated : ∀ᶠ a in 𝓝 p, a ∈ V → 𝒳.coord p a ∈ K → a = p) :
    ∃ W U, 𝒳.LiesOverSlice Q V W U p K ∧ ¬{z ∈ B | z.2 ∈ 𝒳.slice U p}.Countable := by
  -- Uncountably many pairs near `(w, p)` satisfy the conclusion of Ax–Schanuel for one slice. This
  -- conclusion is analytic, so by the identity theorem it holds at `(w, p)`.
  subst kernel
  have larger {S T : Set ((Λ → ℂ) × A)} (many : ¬S.Countable) (le : S ⊆ T) : ¬T.Countable :=
    mt (·.mono le) many
  -- At a pair `z = (u, x)` write `N z` for `L u` and `F z` for the step `F⁰` at `x`. The curve, the
  -- set `V` and the bound on the rank define an analytic set `Z₀ ⊇ B`, which holds no other pair
  -- `(w, a)` nearby.
  let N (z : _ × A) := L.map (eval z.1)
  let F (z : (Λ → ℂ) × A) := filtrationZero (𝒳.μ z.2)
  let r := (N (w, p)).rankOn (F (w, p))
  let Z₀ := {z : _ × A | z.1 ∈ zeroLocus ℂ g ∧ z.2 ∈ V ∧ (N z).rankOn (F z) ≤ r}
  have in_Z₀ : B ⊆ Z₀ := fun z hz => ⟨(subset z hz).2, (subset z hz).1, (incident z hz).2⟩
  have hZ₀ : 𝒳.IsAnalyticPairs Z₀ := (isAnalyticPairs_zeroLocus g).inter <|
    (embeds.isAnalytic hV).isAnalyticPairs.inter (by simpa using! isAnalyticPairs_rankOn_le L ⊥ r)
  have alone : ∀ᶠ a in 𝓝 p, (w, a) ∈ Z₀ → a = p := isolated.mono fun a eq ⟨_, ha, le⟩ =>
    eq ha (coord_mem_of_rankOn_le hp (hK _ μ_mem) μ_mem (hV.subset ha) le)
  -- Let `S` consist of the pairs of `B` in the neighbourhood `O` of the identity theorem.
  obtain ⟨O, hO, identity : ∀ Z, 𝒳.IsAnalyticPairs Z → ¬(Z₀ ∩ O ∩ Z).Countable → (w, p) ∈ Z⟩ :=
    hZ₀.identity_theorem curve (fun _ ⟨root, in_V, _⟩ => ⟨root, hV.subset in_V⟩) hp alone
  let S := B ∩ O
  have uncountable : ¬S.Countable := frequently_mem_cocountable.1
    ((many.and_eventually (mem_inf_of_left hO)).filter_mono inf_le_right)
  -- Let `W` be a least closed set that holds the points of uncountably many of these pairs.
  let Often (W : Set A) : Prop := ¬{z ∈ S | z.2 ∈ W}.Countable
  have often_V : Often V := larger uncountable fun z hz => ⟨hz, (subset z hz.1).1⟩
  obtain ⟨W, W_subset, hW, often : Often W,
      least : ∀ Y, Q.IsClosed Y → Often (W ∩ Y) → W ⊆ Y⟩ :=
    Q.isNoetherian.exists_isSubvariety_of_prime Often (by simp [Often])
      (by simp [Often, sep_or, imp_iff_not_or]) hV often_V
  -- By Ax–Schanuel uncountably many of the pairs over `W` lie on one slice, and `U` adds at most
  -- `dim W` to their rank on `F⁰`, which is at most `r`. So they lie in the set `Z`.
  let S' := {z ∈ S | z.2 ∈ W}
  obtain ⟨U, o, hU : 𝒳.IsStable U o, on_slice : ¬{z ∈ S' | z.2 ∈ 𝒳.slice U o ∧
      (N z).rankOn (U.complexSpan ⊔ F z) ≤ (N z).rankOn (F z) + Q.dim W}.Countable⟩ :=
    embeds.axSchanuel_of_not_countable often hW (in_W := fun _ hz => hz.2) curve
      (root := fun z ⟨⟨hz, _⟩, _⟩ => (subset z hz).2)
      (kills := fun z ⟨⟨hz, _⟩, _⟩ => (incident z hz).1)
  let Z := {z : _ × A | z.2 ∈ W ∧ z.2 ∈ 𝒳.slice U o ∧
    (N z).rankOn (U.complexSpan ⊔ F z) ≤ r + Q.dim W}
  have many_in_Z : ¬(S ∩ Z).Countable := by
    refine larger on_slice ?_
    rintro z ⟨⟨hz, in_W⟩, in_slice, bound⟩
    exact ⟨hz, in_W, in_slice, bound.trans (Nat.add_le_add_right (incident z hz.1).2 _)⟩
  -- The three conditions in `Z` are analytic, so they hold at `(w, p)`.
  have hZ : 𝒳.IsAnalyticPairs Z := (embeds.isAnalytic hW.isClosed).isAnalyticPairs.inter
    (hU.isAnalytic_slice.isAnalyticPairs.inter
      (isAnalyticPairs_rankOn_le L U.complexSpan (r + Q.dim W)))
  obtain ⟨mem : p ∈ W, through : p ∈ 𝒳.slice U o, bound⟩ :=
    identity Z hZ (larger many_in_Z (by grw [← in_Z₀]))
  have same : 𝒳.slice U p = 𝒳.slice U o := slice_eq_of_mem through
  refine ⟨W, U, ?_, larger many_in_Z fun _ ⟨hz, _, in_slice, _⟩ => ⟨hz.1, same.ge in_slice⟩⟩
  -- A closed set `Y` that holds the slice holds the points of `S ∩ Z`, so `W` by minimality.
  exact
    { mem
      subset := W_subset
      isSubvariety := hW
      isStable := hU.of_mem_slice through
      subset_of_slice_subset Y hY contains := least Y hY <| larger many_in_Z
        fun _ ⟨hz, in_W, in_slice, _⟩ => ⟨hz, in_W, contains (same.ge in_slice)⟩
      finrank_le := finrank_le_of_rankOn_sup_le hp (hK _ μ_mem) bound }

variable {w : Λ → ℝ} {C : Set (Λ → ℝ)} (curve : ZerosDimLE (vanishingIdeal ℝ C) 1)
include curve

/-- **A theorem of Ax–Schanuel type at a condensation point.** Let `Q` embed a quotient of the
period domain in projective space. Assume that, as for an arithmetic quotient, the families of
moderate growth for `Q` satisfy the theorem of the fixed part (`IsModerateEmbedding`). Let `V` be
Zariski closed for `Q`. The points lie in the real normed space `A`, which contains the domain, and
the parameters in `ℝ^Λ`. Let `B` be a set of pairs `(u, x)`, with the parameter `u` in a real curve
`C` (a set whose Zariski closure has dimension at most one) and the point `x` in `V`, and let each
neighbourhood of the pair `(w, p)`, with `p` in the domain, hold uncountably many of them.
Let `N u` be the matrix of a linear map from `𝔤` to `ℂ^ι`, with entries polynomial in `u` of degree
at most `d`, and let `K` be the kernel of `N w`. Assume:
* on `B` the matrix `N u` kills the Hodge cocharacter `μ x`, and its rank on the Hodge step `F⁰` at
  `x` is at most that of `N w` at `p` (`IsIncident`);
* `K` is a subalgebra that contains `μ p`;
* no other point of `V` near `p` has its coordinate, in the chart centred at `p`, in `K`.

Then `p` and the points `x` of infinitely many pairs lie on the weakly special subdomain (`slice`)
of a rational subalgebra `U`, whose Zariski closure contains a subvariety `W ∋ p` of `V`. Modulo `K`
the tangent space of the subdomain at `p` has dimension at most `dim W` (`LiesOverSlice`). -/
theorem IsModerateEmbedding.axSchanuel [Finite ι] {p} (hp : p ∈ Q.carrier)
    {B : Set ((Λ → ℝ) × A)} (many : ∃ᶠ y in 𝓝 (w, p) ⊓ cocountable, y ∈ B)
    (subset : ∀ y ∈ B, y.2 ∈ V ∧ y.1 ∈ C)
    {d K} {N : (Λ → ℝ) → Matrix ι 𝔤.ι ℂ} (poly : IsPoly ∅ d N)
    (incident : ∀ y ∈ B, 𝒳.IsIncident ((N w).rankOn (filtrationZero (𝒳.μ p))) (N y.1) y.2)
    (kernel : (N w).mulVecLin.ker = K) (μ_mem : 𝒳.μ p ∈ K) (hK : K.IsSubalgebra)
    (isolated : ∀ᶠ a in 𝓝 p, a ∈ V → 𝒳.coord p a ∈ K → a = p) :
    ∃ W U, 𝒳.LiesOverSlice Q V W U p K ∧ {y ∈ B | y.2 ∈ 𝒳.slice U p}.Infinite := by
  -- The matrix `N` is the restriction to real points of a matrix `L` of complex polynomials.
  obtain ⟨L, rfl⟩ : ∃ L : Matrix ι 𝔤.ι (MvPolynomial Λ ℂ),
      (fun u => L.map (eval (ofReal ∘ u))) = N := by
    choose L value using fun i j => (isPolyIn_matrix_iff.1 poly i j).exists_mvPolynomial_eval_eq
    exact ⟨of L, funext₃ fun u i j => value i j u⟩
  -- The complex Zariski closure `g = 0` of `C` is a curve.
  let g := vanishingIdeal ℂ ((ofReal ∘ ·) '' C)
  replace curve : ZerosDimLE g 1 := curve.baseChange ℂ
  -- Read the pairs of `B` as complex ones. They lie over this curve and condense at `(w, p)`.
  let e (y : (Λ → ℝ) × A) : (Λ → ℂ) × A := (ofReal ∘ y.1, y.2)
  have on_curve : ∀ z ∈ e '' B, z.2 ∈ V ∧ z.1 ∈ zeroLocus ℂ g := forall_mem_image.2 fun y hy =>
    ⟨(subset y hy).1, fun _ vanishes => vanishes _ ⟨_, (subset y hy).2, rfl⟩⟩
  have complexify : Tendsto e (𝓝 (w, p) ⊓ cocountable) (𝓝 (e (w, p)) ⊓ cocountable) :=
    .inf (by fun_prop : ContinuousAt e _)
      (ofReal_injective.comp_left.prodMap Function.injective_id).tendsto_cocountable
  have condenses : ∃ᶠ z in 𝓝 (e (w, p)) ⊓ cocountable, z ∈ e '' B :=
    complexify.frequently (many.mono fun _ => mem_image_of_mem e)
  obtain ⟨W, U, lies, uncountable⟩ :=
    embeds.axSchanuel_complex hV curve hp condenses on_curve (forall_mem_image.2 incident) kernel
      μ_mem hK isolated
  -- These uncountably many complex pairs come from real pairs on the slice.
  refine ⟨W, U, lies, fun finite => uncountable ((finite.image e).countable.mono ?_)⟩
  exact (image_inter_preimage e B {z | z.2 ∈ 𝒳.slice U p}).ge

/-- **A theorem of Ax–Lindemann type**, along a curve and at a condensation point, for a moderate
embedding (`IsModerateEmbedding`). Let `ψ`, continuous at `w`, map real vectors `u` to points whose
Hodge cocharacter is a polynomial in `u`, and `w` to a point of the domain. Let each neighbourhood
of `w` hold uncountably many points of a real curve `C` that `ψ` maps to the Zariski closed set `V`.
Then `ψ` maps `w` and infinitely many points of `C` to one weakly special subdomain (`slice`) whose
Zariski closure contains a subvariety `W ∋ ψ w` of `V` of at least its dimension. -/
theorem IsModerateEmbedding.axLindemann {ψ : (Λ → ℝ) → A} (continuous : ContinuousAt ψ w) {d}
    (poly : IsPoly ∅ d (𝒳.μ ∘ ψ)) (hp : ψ w ∈ Q.carrier)
    (many : ∃ᶠ u in 𝓝 w ⊓ cocountable, ψ u ∈ V ∧ u ∈ C) :
    ∃ W U, 𝒳.LiesOverSlice Q V W U (ψ w) ⊥ ∧
      {u ∈ C | ψ u ∈ 𝒳.slice U (ψ w)}.Infinite := by
  -- The step `F⁰` at `ψ u` is the kernel of the projection `N u = (θ² - θ) / 2`, for `θ = ad μ`.
  let N (u) := (tangentProj (𝒳.μ (ψ u))).toMatrix'
  have θ : IsPoly ∅ d fun u => LieAlgebra.ad ℂ _ (𝒳.μ (ψ u)) := poly.map (𝔤.lie.restrictScalars ℝ)
  have poly_N : IsPoly ∅ (2 * d) N := ((θ.pow 2).sub (θ.mono (by omega))).map
    (((2⁻¹ : ℂ) • LinearMap.toMatrix'.toLinearMap).restrictScalars ℝ)
  have kernel {u} (hu : ψ u ∈ Q.carrier) : (N u).mulVecLin.ker = filtrationZero (𝒳.μ (ψ u)) :=
    Submodule.ext fun v => by simp [N, (isShort hu).tangentProj_eq_zero_iff]
  -- So `N u` kills `μ (ψ u)` and has rank zero on `F⁰`.
  have incident (u) (hu : ψ u ∈ V) {r} : 𝒳.IsIncident r (N u) (ψ u) := by
    have kills := (kernel (hV.subset hu)).ge
    rw [IsIncident, rankOn, LinearMap.le_ker_iff_map.1 kills, finrank_bot]
    exact ⟨kills (self_mem_filtrationZero _), zero_le⟩
  -- The kernel `F⁰` at `ψ w` holds no tangent vector but zero, so no coordinate of another point.
  have disjoint := (𝒳.isShort hp).isCompl.disjoint
  have isolated (a) (ha : a ∈ V) (inside : 𝒳.coord (ψ w) a ∈ filtrationZero (𝒳.μ (ψ w))) :
      a = ψ w := (𝒳.coord_eq_zero_iff hp (hV.subset ha)).1
    (disjoint.le_bot ⟨𝒳.coord_mem_tangentSpace hp (hV.subset ha), inside⟩)
  -- Apply Ax–Schanuel to the pairs `(u, ψ u)`.
  let e (u) := (u, ψ u)
  have injective : e.Injective := fun _ _ => congrArg Prod.fst
  have graph : Tendsto e (𝓝 w ⊓ cocountable) (𝓝 (e w) ⊓ cocountable) :=
    .inf (continuousAt_id.prodMk continuous) injective.tendsto_cocountable
  let B := e '' {u | ψ u ∈ V ∧ u ∈ C}
  obtain ⟨W, U, lies, infinite⟩ :=
    embeds.axSchanuel hV curve hp (B := B)
      (graph.frequently (many.mono fun u hu => ⟨u, hu, rfl⟩))
      (forall_mem_image.2 fun _ => id) poly_N (forall_mem_image.2 fun u hu => incident u hu.1)
      (kernel hp) (self_mem_filtrationZero _) (𝒳.isShort hp).isSubalgebra_filtrationZero
      (.of_forall isolated)
  refine ⟨W, U, { lies with finrank_le := lies.finrank_le.trans_eq ?_ },
    .of_image e (infinite.mono ?_)⟩
  · rw [inf_assoc, disjoint.eq_bot, inf_bot_eq, inf_bot_eq]
  · rintro _ ⟨⟨u, hu, rfl⟩, on⟩
    exact ⟨u, ⟨hu.2, on⟩, rfl⟩

end PeriodDomain

