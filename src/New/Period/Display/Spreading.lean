import Lib.Padic.Ring.AnnulusRing
import New.Period.Display.Line
import New.Period.Display.Points

/-!
# Spreading an isogeny over a ball of filtrations

This file shows that an isogeny between two points modulo `p` of a Shimura variety that lifts at one
Hodge filtration also lifts at others. Let `p` be a large split prime of good reduction
(`DeRhamPrime`), `t`, `t'` points over `W = W(𝔽̄_p)` with frames of their isocrystals
(`FramedWittPoint`), `O` the integers of `ℂ_p`, and `J` the ideal of a `(p - 2)`-th root of `p`,
whose divided powers are topologically nilpotent. The connection carries `t`, with its frame, to
each point over `O` congruent to it modulo `J`; by Grothendieck–Messing theory such a *parallel
transport* of `t` is determined by its Hodge filtration. A symmetry `ψ` of the tower *lifts at* a
filtration if it carries the transport of `t` with this filtration, with its frame, to one of `t'`
(`IsIsogenous`).

Both points move along a family of filtrations over a disc or an annulus, and by the identity
theorem the link persists in the family (`IsIsogenous.of_family`). So it follows the flow
`exp (s Z)` of a tangent vector `Z` that lies in `J` times both lattices (`smul_of_mulVec_eq`),
reaches the common filtration of two frames that differ by the Levi subgroup (`of_mem_levi`), lifts
on a ball of transports whose radius measures the distance of the lattices (`of_eqModIdeal`), and,
along a line between the lattices, gives an isogeny that lifts near the filtration of one end
(`isIsogenousNear_of_line`). `Crystalline.Isogeny`, `Display.FrobeniusIsogeny` and
`Display.Transfer` use this.
-/

open Matrix MinusculeChevalleyLattice ChevalleyLattice NilpotentDividedPowers

noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- Two bases of one lattice differ by an integral matrix. -/
theorem PadicPlace.isIntegralUpToPow_of_lattice_eq {v : PadicPlace p} {m}
    {k k' : GL (Fin m) v.WittField} (same : (k : v.Lattice m) = k') :
    (k⁻¹ * k').IsIntegralUpToPow p 0 v.Witt := by
  simpa only [GeneralLinearGroup.IsIntegralUpToPow, pow_zero, one_smul,
    ← v.wittIntegers_eq_range] using! QuotientGroup.eq.1 same

namespace HermitianDatum.CongruenceTower.DeRhamPrime

variable {n m : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical]
  {v : PadicPlace p} [T.GoodReduction v] {e : T.DeRhamPrime v m} {ψ : T.Symmetry}

local notation "O" => PadicPlace.ring v
local notation "ω" => PadicPlace.ofWitt v
local notation "J" => PadicPlace.dividedPowerIdeal v
local notation "ϖ" => PadicPlace.dividedPowerRoot v
local notation "exp" Z:max =>
  GeneralLinearGroup.rationalize (MinusculeChevalleyLattice.translation e.hodge Z)

namespace FramedWittPoint

variable {t t' : e.FramedWittPoint} {z : Framed m t.c.ring v.ring}
  {f f' : GL (Fin m) ℂ} {g g' : e.hodge.Flag ℂ}

/-- An adapted frame preserves the bracket. -/
theorem mem_autGroup (hf : t.IsAdapted f) : f ∈ e.hodge.autGroup ℂ :=
  (mul_mem_cancel_left (inv_mem (e.hodge.map_mem_autGroup _ t.mem))).1
    (hf.inv_mul_mem_autGroup_iff.2 t.isAdapted.smul_table)

/-- Let the frames `f`, `x` be adapted to `t` (`IsAdapted`), and let the tangent vector with
coordinates `Z` in a frame `f₀` that preserves the bracket have coordinates `y` in `J` in the frame
`f`. Over each `O`-algebra `κ : O → S` without additive torsion the exponentials `f₀ exp (s Z) f₀⁻¹`
of its multiples are `1` modulo `J` on the lattice. So they take `x` to frames that again give the
lattice of `t` over `S` and its Hodge filtration modulo `J S`. -/
theorem isStandardIn_conj_mul {x f₀} (hf : t.IsAdapted f) (hx : t.IsAdapted x)
    (aut : f₀ ∈ e.hodge.autGroup ℂ) {Z y} (hy : ∀ i, y i ∈ J)
    (eq : (f⁻¹ * f₀).1 *ᵥ algebraMap O ℂ ∘ e.hodge.tangentVector Z = algebraMap O ℂ ∘ y)
    {S F : Type} [CommRing S] [IsAddTorsionFree S] [CommRing F] [Algebra S F] [Algebra ℚ F]
    [IsRationalization S F] (κ : O →+* S) (s : S) :
    t.c.bundle.IsStandardIn (F := F) (t.y.map (κ.comp ω)) (f₀.map κ.rationalize * exp (s • κ ∘ Z) *
      (f₀.map κ.rationalize)⁻¹ * x.map κ.rationalize) ((J).map κ) := by
  -- In the basis `f` the exponential is `1` modulo `J`, and `x` is filtered modulo `J`.
  let a : GL _ F := (f⁻¹ * f₀).map κ.rationalize
  have conj : a * exp (s • κ ∘ Z) * a⁻¹ ∈ e.hodge.parahoric ((J).map κ) :=
    mul_translation_mul_inv_mem ((e.isLargeCharacteristic_witt.map ω).map κ)
      (e.hodge.map_mem_autGroup _ (mul_mem (inv_mem (mem_autGroup hf)) aut))
      (fun i ↦ Ideal.mul_mem_left _ s ((J).mem_map_of_mem κ (hy i)))
      (map_mulVec_tangentVector_smul eq κ s)
  have near : f⁻¹ * x ∈ e.hodge.parahoric J := hx.inv_mul_mem_iff.2 hf
  simpa [a, mul_assoc] using (hf.map Ideal.le_comap_map).mul <|
    mul_mem conj (map_mem_parahoric κ Ideal.le_comap_map near)

namespace IsIsogenous

open MvPowerSeries in
/-- **The identity theorem for isogenies.** Let `i` embed the `p`-adic `O`-algebra `κ : O → S` in
`O⟦X⟧`, let `o₀` be the value at `X = 0` and `o₁` another point of `S`. Let the frames `G`, `G'`
over `S` give the lattices of `t`, `t'` and their Hodge filtrations modulo `J`, and let them give
one family of filtrations. If `ψ` carries the deformation of `t` with the filtration at `o₀` to a
deformation of `t'`, it does so for the filtration at `o₁`. -/
theorem of_family {S : Type} [CommRing S] [IsPadicRing p S] {i : S →+* MvPowerSeries Unit O}
    (injective : Function.Injective i) {κ} {o₀ o₁ : S →+* O}
    (ho : o₀ = constantCoeff.comp i)
    (fixes₀ : o₀.comp κ = .id O) (fixes₁ : o₁.comp κ = .id O) {G G' : GL _ (Rationalization S)}
    (hG : t.c.bundle.IsStandardIn (t.y.map (κ.comp ω)) G ((J).map κ))
    (hG' : t'.c.bundle.IsStandardIn (t'.y.map (κ.comp ω)) G' ((J).map κ))
    (same : (G : e.hodge.Flag (Rationalization S)) = G')
    (h : t.IsIsogenous t' ψ ↑(G.map o₀.rationalize)) :
    t.IsIsogenous t' ψ ↑(G.map o₁.rationalize) := by
  -- Transport both points over `S` to the filtration. The values of these transports `w`, `w'` are
  -- parallel transports of `t`, `t'`.
  rw [← Framed.map_map] at hG hG'
  obtain ⟨w, path, exact : t.c.bundle.IsStandardIn w G ⊥⟩ := hG.exists_isParallelTransport
  obtain ⟨w', path', exact' : t'.c.bundle.IsStandardIn w' G' ⊥⟩ := hG'.exists_isParallelTransport
  have value {t : e.FramedWittPoint} {w} {o : S →+* O} (fixes : o.comp κ = .id O)
      (path : t.c.bundle.IsParallelTransport ((t.y.map ω).map κ) w ((J).map κ)) :
        t.IsParallelTransport (w.map o) := by
    simpa [← RingHom.comp_assoc, fixes, Ideal.map_map] using
      path.map_of_le (ψ := o) Ideal.le_comap_map
  have flags : w.flag e.hodge = w'.flag e.hodge := by rw [exact.flag_eq, exact'.flag_eq, same]
  have link : t.c.IsHeckeTranslate t'.c ψ (w.map o₀) (w'.map o₀) :=
    h.isHeckeTranslate (value fixes₀ path) (value fixes₀ path') (exact.map bot_le).flag_eq
      (Flag.map_eq _ flags).symm
  -- Over `ℂ⟦X⟧` they are transports modulo `I = (X)` of their values at `o₀`, which are linked.
  let j := (MvPowerSeries.map (O).subtype).comp i
  let I : Ideal (MvPowerSeries Unit ℂ) := RingHom.ker constantCoeff
  have expansion {t : e.FramedWittPoint} {w}
      (path : t.c.bundle.IsParallelTransport ((t.y.map ω).map κ) w ((J).map κ)) :
      t.c.bundle.IsParallelTransport (((w.map o₀).map κ).map j) (w.map j) I :=
    have over_S : t.c.bundle.IsParallelTransport ((w.map o₀).map κ) w ((J).map κ) :=
      ((value fixes₀ path).map_of_le Ideal.le_comap_map).of_left path
    over_S.map_of_sub_mem fun _ ↦ by
      simpa [I, j, sub_eq_zero, ho] using congr($fixes₀ (o₀ _)).symm
  -- So the translate of `w` is such a transport `z`. It has the filtration of `w'`, so it is `w'`.
  obtain ⟨z, linked : t.c.IsHeckeTranslate t'.c ψ (w.map j) z,
      parallel : t'.c.bundle.IsParallelTransport (((w'.map o₀).map κ).map j) z I⟩ :=
    ((link.map κ).map j).exists_isParallelTransport (fun a ↦ ⟨C a, rfl⟩) (expansion path)
  obtain rfl : z = w'.map j := (exact'.map bot_le).eq_of_flag_eq
    ((expansion path').of_left parallel) (linked.flag_eq.trans (Flag.map_eq _ flags))
  -- As `j` is injective, the link holds over `S`. Take its value at `o₁`.
  replace linked : t.c.IsHeckeTranslate t'.c ψ w w' :=
    linked.of_map ((MvPowerSeries.map_injective (O).subtype_injective).comp injective)
  exact { h with
    lifts := ⟨_, _, value fixes₁ path, value fixes₁ path', (exact.map bot_le).flag_eq,
      linked.map o₁⟩ }

/-- The filtration at which an isogeny lifts is that of a translate `f exp V`, with `V` in `J`, of
any frame `f` adapted to `t`. The translate is adapted too. -/
theorem exists_eq_mul_translation (h : t.IsIsogenous t' ψ g) (hf : t.IsAdapted f) :
    ∃ V, (∀ i, V i ∈ J) ∧ t.IsAdapted (f * exp V) ∧ g = ↑(f * exp V) :=
  have ⟨_, _, moved, _, flag, _⟩ := h.lifts
  have ⟨V, hV, exact⟩ := moved.exists_isStandardIn hf
  ⟨V, hV, moved.isAdapted exact, flag.symm.trans exact.flag_eq⟩

variable (hf : t.IsAdapted f) (hf' : t'.IsAdapted f')
include hf hf'

/-- **An isogeny follows the flow of a small tangent vector.** Let the frames `f`, `f'` be
adapted to `t`, `t'`. Let the tangent vector with coordinates
`Z` in the frame `f` lie in `J` times both lattices; `y` are its coordinates in the frame `f'`. If
`ψ` lifts at a filtration `g`, then also at its images under the exponentials of the multiples of
the vector by elements of `O`. -/
theorem smul_of_mulVec_eq {Z : Fin D.dim → O} (hZ : ∀ i, Z i ∈ J) {y : Fin m → O}
    (hy : ∀ i, y i ∈ J)
    (eq : (f'⁻¹ * f).1 *ᵥ algebraMap O ℂ ∘ e.hodge.tangentVector Z = algebraMap O ℂ ∘ y)
    (h : t.IsIsogenous t' ψ g) (a : O) : t.IsIsogenous t' ψ ((f * exp (a • Z) * f⁻¹) • g) := by
  -- The filtration is given by frames `x` and `x'` adapted to `t` and `t'`.
  obtain ⟨V, -, hx, rfl⟩ := h.exists_eq_mul_translation hf
  obtain ⟨V', -, hx', same⟩ := h.symm.exists_eq_mul_translation hf'
  set x := f * exp V
  set x' := f' * exp V'
  -- Let `S` be the ring of functions of `s` on the unit disc, an annulus with no hole (`n = 0`),
  -- with the expansion `i` at `s = 0` and the values `o₀`, `o₁` at `0`, `a`.
  obtain ⟨S, _, _, κ, s, i, o₁, -, injective, fixes₀, at₀ : _ = 0, fixes₁, at₁ : _ = a⟩ :=
    IsPadicRing.exists_annulus (p := p) (a := 0) (b := a) (γ := p) (n := 0) (k := 1) (by simp)
      (by simp) (by simp)
  set o₀ := MvPowerSeries.constantCoeff.comp i
  -- Over `S` the flow `E = f exp (s Z) f⁻¹` takes `x`, `x'` to standard frames.
  let j : ℂ →+* Rationalization S := κ.rationalize
  let E := f.map j * exp (s • κ ∘ Z) * (f.map j)⁻¹
  have source : t.c.bundle.IsStandardIn _ (E * x.map j) _ :=
    isStandardIn_conj_mul hf hx (mem_autGroup hf) (e.hodge.tangentVector_apply_mem hZ) (by simp) κ s
  have target : t'.c.bundle.IsStandardIn _ (E * x'.map j) _ :=
    isStandardIn_conj_mul hf' hx' (mem_autGroup hf) hy eq κ s
  -- At a point `o` of the disc, `E` is the flow at the time `o s`.
  have value {o : S →+* O} (fixes : o.comp κ = .id O) :
      (E * x.map j).map o.rationalize = f * exp (o s • Z) * f⁻¹ * x := by
    have vector : o ∘ (s • κ ∘ Z) = o s • Z := funext fun _ ↦ by simp [← o.comp_apply κ, fixes]
    simp [E, j, ← vector, ← map_translation ((e.isLargeCharacteristic_witt.map ω).map κ), fixes]
  -- So the isogeny follows these frames from `s = 0`, where `E = 1`, to `s = a`.
  have start : t.IsIsogenous t' ψ ↑((E * x.map j).map o₀.rationalize) := by
    rw [value fixes₀, at₀]
    simpa using h
  have stop : t.IsIsogenous t' ψ ↑((E * x.map j).map o₁.rationalize) :=
    start.of_family injective rfl fixes₀ fixes₁ source target
      (congrArg (E • ·) (Flag.map_eq j same))
  rwa [value fixes₁, at₁] at stop

/-- Let the tangent vector `V` lie in `J` times both lattices, as above. If `ψ` lifts at the
filtration of `f exp V`, then also at that of `f`: follow the flow of `V` back to the time `-1`. -/
theorem of_mul_translation {V : Fin D.dim → O} (hV : ∀ i, V i ∈ J) {y : Fin m → O}
    (hy : ∀ i, y i ∈ J)
    (eq : (f'⁻¹ * f).1 *ᵥ algebraMap O ℂ ∘ e.hodge.tangentVector V = algebraMap O ℂ ∘ y)
    (h : t.IsIsogenous t' ψ ↑(f * exp V)) : t.IsIsogenous t' ψ f := by
  simpa [translation_neg, mul_assoc] using h.smul_of_mulVec_eq hf hf' hV hy eq (-1)

/-- **An isogeny lifts at the filtration of two frames that differ by the Levi subgroup.** Let the
frames `f`, `f'` be adapted to `t`, `t'`, and let `f'⁻¹ f` lie in the Levi subgroup, the
centraliser of `μ`, so that they give one filtration. An isogeny `ψ` from `t` to `t'` that lifts at
some filtration `g` also lifts at this one. -/
theorem of_mem_levi (h : t.IsIsogenous t' ψ g) (levi : f'⁻¹ * f ∈ e.hodge.levi ℂ e.hodge.μ) :
    t.IsIsogenous t' ψ f := by
  -- The isogeny lifts at the common filtration of some `f exp V` and `f' exp V'`.
  obtain ⟨V, hV, -, rfl⟩ := h.exists_eq_mul_translation hf
  obtain ⟨V', hV', -, same⟩ := h.symm.exists_eq_mul_translation hf'
  -- Then `f'⁻¹ f` takes `V` to `V'`, so `V` lies in `J` times both lattices.
  have vector : (f'⁻¹ * f).1 *ᵥ algebraMap O ℂ ∘ e.hodge.tangentVector V =
      algebraMap O ℂ ∘ e.hodge.tangentVector V' :=
    mulVec_tangentVector_eq_of_flag_eq (e.isLargeCharacteristic_witt.map ω) _ levi
      (by simpa [mul_assoc] using congr(f'⁻¹ • $same.symm))
  exact h.of_mul_translation hf hf' hV (e.hodge.tangentVector_apply_mem hV') vector

omit hf hf'

variable (h : t.IsIsogenous t' ψ g)
include h

/-- **An isogeny lifts on a whole ball.** Let the lattice of each of `t`, `t'` contain `p ^ N` times
the other. Let `ψ` carry the parallel transport `w` of `t` (`IsParallelTransport`), with the Hodge
filtration `g`, to a transport of `t'`. Then it does so for each transport `z` of `t` that is
congruent to `w` modulo `p ^ N J`, for the ideal `J` of a `(p - 2)`-th root of `p`. -/
theorem of_eqModIdeal {N w} (within : (t'.f⁻¹ * t.f).IsIntegralUpToPow p N v.Witt)
    (start : t.IsParallelTransport w) (hw : w.flag e.hodge = g) (moved : t.IsParallelTransport z)
    (deep : RingHom.EqModIdeal (.span {(p : O) ^ N} * J) w.x z.x) :
    t.IsIsogenous t' ψ (z.flag e.hodge) := by
  -- The transport `z` is exactly standard in a frame `f`. Its matrix `q` in the frame of `t'` is
  -- bounded.
  obtain ⟨V, -, exact : t.c.bundle.IsStandardIn z (v.toComplexGL t.f * exp V) ⊥⟩ :=
    moved.exists_isStandardIn t.isAdapted
  set f := v.toComplexGL t.f * exp V
  let q := (v.toComplexGL t'.f)⁻¹ * f
  have bounded : q.IsIntegralUpToPow p N O := by
    simpa [q, f, mul_assoc] using (within.map (ω).rationalize).mul
      (e.hodge.translation V).isIntegralUpToPow_rationalize
  -- The transport `w` is exactly standard in some `f exp Z`, with `Z` in `p ^ N J`.
  have near : t.c.bundle.IsStandardIn w f (.span {(p : O) ^ N} * J) :=
    (exact.mono bot_le).of_isParallelTransport
      ((moved.of_left start).of_sub_mem fun _ ↦ deep.symm _)
  obtain ⟨Z, small, standard : t.c.bundle.IsStandardIn w (f * exp Z) ⊥⟩ :=
    near.exists_mul_translation (Ideal.mul_le_right.trans (IsAdicComplete.le_jacobson J))
  -- This vector is `p ^ N Y` with `Y` in `J`, and `M = p ^ N q` is integral. So `q Z = M Y` is in
  -- `J`.
  choose Y hY eq using fun i ↦
    Ideal.mem_span_singleton_mul.1 (e.hodge.tangentVector_apply_mem small i)
  choose M (hM : ∀ i j, (M i j).1 = (p ^ N • q.1) i j) using bounded.1
  have image : q.1 *ᵥ algebraMap O ℂ ∘ e.hodge.tangentVector Z = algebraMap O ℂ ∘ (of M *ᵥ Y) :=
    funext fun i ↦ by simp [mulVec, dotProduct, hM, ← eq, mul_assoc, mul_left_comm]
  have inside (i) : (of M *ᵥ Y) i ∈ J :=
    (J).sum_mem (t := .univ) fun j _ ↦ (J).mul_mem_left (M i j) (hY j)
  -- Hence the isogeny follows the flow of `Z`, from the filtration of `f exp Z` to that of `f`.
  replace h : t.IsIsogenous t' ψ ↑(f * exp Z) := by rwa [← standard.flag_eq, hw]
  rw [exact.flag_eq]
  exact h.of_mul_translation (moved.isAdapted exact) t'.isAdapted
    (fun i ↦ Ideal.mul_le_right (small i)) inside image

/-- If `t` and `t'` have the same lattice, an isogeny `ψ` between them that lifts at some filtration
lifts at the Hodge filtration of each parallel transport `z` of `t` (`IsParallelTransport`): this is
the ball for `N = 0`. -/
theorem of_lattice_eq (lattice : t'.lattice = t.lattice) (moved : t.IsParallelTransport z) :
    t.IsIsogenous t' ψ (z.flag e.hodge) :=
  have ⟨_, _, start, _, hw, _⟩ := h.lifts
  h.of_eqModIdeal (v.isIntegralUpToPow_of_lattice_eq lattice) start hw moved
    (by simpa using (start.of_left moved).eqModIdeal)

end IsIsogenous

variable (e) in
include e in
/-- Let `ϖ` be the `(p - 2)`-th root of `p` that generates `J`. Then `ϖ ^ (p - 4) = p / ϖ ^ 2` has
the form `ϖ ^ 4 ε` with `ε ∈ J`, and `p` does not divide `ϖ ^ (24 dim)`, because `p > 8` and
`p - 2 > 24 dim` at a de Rham prime. -/
theorem _root_.HermitianDatum.CongruenceTower.DeRhamPrime.exists_dividedPowerRoot_pow_eq :
    ∃ ε ∈ J, ϖ ^ (p - 4) = ϖ ^ 2 * (ϖ ^ 2 * ε) ∧ ϖ ^ 2 * ϖ ^ (p - 4) = p ∧
      ¬↑p ∣ (ϖ ^ 2) ^ (12 * D.dim) := by
  have large : 8 < p ∧ 24 * D.dim + 2 < p := by
    grind [e.characteristicBound_lt, characteristicBound, e.hodge.two_mul_dim_tangent_le_dim]
  have power := v.dividedPowerRoot_pow
  have unit : ¬IsUnit ϖ := fun unit ↦ Fact.out (p := ¬IsUnit (p : O)) (power ▸ unit.pow _)
  have ne : ϖ ≠ 0 := fun zero ↦ NeZero.ne (p : O) (by simp [← power, zero])
  refine ⟨ϖ ^ (p - 8), (J).pow_mem_of_mem v.dividedPowerRoot_mem _ (by omega), ?_⟩
  simp only [← power, ← pow_add, ← pow_mul, pow_dvd_pow_iff ne unit]
  exact ⟨congrArg _ (by omega), congrArg _ (by omega), by omega⟩

variable (t t') in
/-- Some isogeny from `t` to `t'` lifts at a filtration *near* that of `t'`: congruent to it modulo
`ϖ ^ (p - 4) = p / ϖ ^ 2`, almost modulo `p`, and not only modulo the generator `ϖ` of `J`. On the
annulus `x y = p` of `X₀(p)` at a supersingular point these are the points near one rim. Such
isogenies can be followed by Frobenius (`Display.FrobeniusIsogeny`). -/
def IsIsogenousNear : Prop :=
  ∃ ψ f, t'.IsAdapted f (.span {ϖ ^ (p - 4)}) ∧ t.IsIsogenous t' ψ f

/-- A change of level structure and frame preserves this relation. -/
theorem IsIsogenousNear.smul : t.IsIsogenousNear t' → ∀ g : e.StructureGroup,
    (g • t).IsIsogenousNear (g • t') :=
  fun ⟨ψ, f, near, isogeny⟩ g ↦ ⟨ψ, v.toComplexGL g.frame * f, near.smul g, isogeny.smul g⟩

/-- **Continuation along a line.** A line `Λ` from the lattice of `t` to that of `t'` gives, for
each factorisation `p = τ π`, a filtration congruent to that of `t` modulo `τ` and to that of `t'`
modulo `π`. Let `τ ∈ J` divide `ϖ ^ (p - 4) = p / ϖ ^ 2`. If an isogeny from `t'` to `t` lifts at
this filtration, then one lifts at a filtration near that of `t` (`IsIsogenousNear`). -/
theorem IsIsogenous.isIsogenousNear_of_line {a a'} (Λ : e.hodge.Line a a')
    (ha : t.c.bundle.IsStandardIn t.y a) (ha' : t'.c.bundle.IsStandardIn t'.y a') {τ π : O}
    (product : τ * π = p) (hτ : τ ∈ J) (dvd : τ ∣ ϖ ^ (p - 4))
    (h : t'.IsIsogenous t ψ (Λ.stop.frame ω π : GL _ ℂ)) : t'.IsIsogenousNear t := by
  -- On the annulus `U V = b ϖ`, expanded at `U = 1`, the parameter `U τ` runs from `τ` to
  -- `b τ = p / ϖ ^ 2`, and `p / (U τ) = V ϖ` stays small.
  obtain ⟨b, stop : ϖ ^ (p - 4) = b * τ⟩ := exists_eq_mul_left_of_dvd dvd
  obtain ⟨-, -, -, prime : ϖ ^ 2 * ϖ ^ (p - 4) = p, -⟩ := e.exists_dividedPowerRoot_pow_eq
  obtain ⟨S, _, _, κ, U, i, o₁, ⟨V, relation⟩, injective, fixes₀, at₀, fixes₁, at₁ : o₁ U = b⟩ :=
    IsPadicRing.exists_annulus (p := p) (a := 1) (b := b) (γ := ϖ) (n := 1)
      (by simp) ⟨τ * ϖ, by grind⟩ v.dividedPowerRoot_pow.symm.dvd
  let o₀ := MvPowerSeries.constantCoeff.comp i
  replace at₀ : o₀ U = 1 := at₀
  replace relation : κ b * κ ϖ = U * V := by simpa using relation
  have eq : U * κ τ * (V * κ ϖ) = p := by
    simp only [← map_natCast κ, ← prime, stop, map_mul, map_pow]
    linear_combination -κ ϖ * κ τ * relation
  -- Over the annulus the two frames `G`, `G'` of the line are standard modulo `J`.
  let j := κ.comp ω
  let G : GL _ (Rationalization S) := Λ.start.frame j (U * κ τ)
  have small (X) {x : O} (hx : x ∈ J) : X * κ x ∈ (J).map κ :=
    Ideal.mul_mem_left _ X ((J).mem_map_of_mem κ hx)
  have source : t.c.bundle.IsStandardIn (t.y.map j) G _ :=
    ha.halfLine Λ.start j (natCast_mem p _) (small U hτ)
  have target : t'.c.bundle.IsStandardIn (F := Rationalization S) _ (Λ.stop.frame j (V * κ ϖ)) _ :=
    ha'.halfLine Λ.stop j (natCast_mem p _) (small V v.dividedPowerRoot_mem)
  have value {o : S →+* O} (fixes : o.comp κ = .id O) :
      G.map o.rationalize = Λ.start.frame ω (o U * τ) := by
    rw [Λ.start.map_frame j (e.isLargeCharacteristic_witt.map j) congr(($fixes).comp ω)]
    simp [← o.comp_apply κ, fixes]
  -- So the inverse isogeny follows them from the point `o₀`, `U = 1`, to the point `o₁`, `U = b`.
  have start : t.IsIsogenous t' ψ⁻¹ ↑(G.map o₀.rationalize) := by
    rw [value fixes₀, at₀, one_mul, Λ.coe_frame_eq ω product]
    exact h.symm
  have finish : t.IsIsogenous t' ψ⁻¹ ↑(G.map o₁.rationalize) :=
    start.of_family injective rfl fixes₀ fixes₁ source target (Λ.coe_frame_eq j eq)
  rw [value fixes₁, at₁, ← stop] at finish
  have near : t.IsAdapted (Λ.start.frame ω (ϖ ^ (p - 4))) (.span {ϖ ^ (p - 4)}) :=
    ha.halfLine Λ.start ω v.natCast_mem_span_dividedPowerRoot_pow (Ideal.mem_span_singleton_self _)
  exact ⟨_, _, near, finish.symm⟩

end FramedWittPoint

end HermitianDatum.CongruenceTower.DeRhamPrime
