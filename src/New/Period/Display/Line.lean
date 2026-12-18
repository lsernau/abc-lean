import Lib.Chevalley.Building.MinusculeStep
import Lib.Padic.Display.GrothendieckMessing
import Lib.Padic.Display.Witt

/-!
# Lines between two lattices

This file joins two lattices of one isocrystal by a one-parameter family of Hodge filtrations, like
the annulus `t π = p` at a supersingular point of `X₀(p)`. Let `H` be a split semisimple Lie algebra
over `ℤ` with a minuscule cocharacter `μ`, which grades it in degrees `-1, 0, 1`
(`MinusculeChevalleyLattice`), let `p` be large for `H` (`IsLargeCharacteristic`), and let `W =
W(𝔽̄_p)`, with Frobenius `σ`. A basis over `W[1/p]` spans a lattice and, by the degrees of `μ`,
defines a filtration. In it `b σ` is a *display* if its matrix is `u μ(p)` with `u` invertible over
`W`. The basis is a *Hodge frame* of the isocrystal `b σ` if it also preserves the bracket and `u`
lies in the adjoint group. The *Hasse invariant* is the minor of `u` in degree `-1`, a unit in the
ordinary case.

A *line* from a basis `f` to a basis `f'` (`Line`) is a family of filtrations with a parameter `t`
dividing `p`, congruent to that of `f` modulo `t` and to that of `f'` modulo `p / t`. If `μ` is
nonzero on every simple factor, two Hodge frames are joined by a line (`nonempty_line`): put the
edges from `f` to `f μ(p)⁻¹` and from `f'` to `f' μ(p)⁻¹` in one apartment of the Bruhat–Tits
building. Let `b σ` be a display in the basis at which a line from `f'` to `b σ(f)` starts, and let
`p / t ^ 2` lie in `dividedPowerIdeal`. Moving a filtration that is congruent to those of `f` and
`f'` by the parameter `t` then makes it nearly ordinary: its Hasse invariant divides a power of `t`
(`Line.hasseInvariant_dvd_pow`). Used in `Display.Spreading`, `Crystalline.Isogeny` and
`Display.FrobeniusIsogeny`, which factors Frobenius through a given isogeny.
-/

open Matrix ChevalleyLattice

noncomputable section

namespace MinusculeChevalleyLattice

variable {n dim p : ℕ} [Fact p.Prime] {H : MinusculeChevalleyLattice n dim} {v : PadicPlace p}
  {b f f' : GL (Fin n) v.WittField}

local notation "𝛍" =>
  ChevalleyLattice.cocharacter (toChevalleyLattice H) (MinusculeChevalleyLattice.μ H)
local notation "μ" =>
  ChevalleyLattice.cocharacterAtPrime p (toChevalleyLattice H) (MinusculeChevalleyLattice.μ H)
local notation "exp" Z:max =>
  GeneralLinearGroup.rationalize (MinusculeChevalleyLattice.translation H Z)
local notation "W" => PadicPlace.Witt v
local notation "ι" => algebraMap W (PadicPlace.WittField v)

/-! ### Lines -/

variable (H f) in
/-- A *half-line* from the basis `f`: a family of bases `a exp (t Z)` of the lattice of `f`, its
*frames* (`HalfLine.frame`), where `exp Z` is short for the translation `exp (ad Z)` by a vector `Z`
of degree `-1`. Their filtrations form an affine line in the flag variety, and are congruent to that
of `f` modulo `p` and `t`. A `Line` is described by one half-line from each end. -/
structure HalfLine where
  /-- The basis at `t = 0`. -/
  a : GL (Fin n) v.WittField
  /-- The direction of the half-line: the coordinates, in the basis `a`, of a vector of degree
  `-1`. -/
  Z : Fin dim → W
  /-- The basis `a` gives the lattice of `f` and its filtration modulo `p`. -/
  near : f⁻¹ * a ∈ H.parahoric (.span {(p : W)})

section

variable {A F B E : Type} [CommRing A] [CommRing F] [Algebra A F] [Algebra ℚ F]
  [IsRationalization A F] [CommRing B] {t π : A} {I : Ideal A}

section

variable (ρ : H.HalfLine f) (j : v.Witt →+* A)

/-- The basis `a exp (t Z)` of a half-line at the parameter `t` in a `W`-algebra `j : W → A`, as a
matrix over `F = A ⊗ ℚ`. -/
abbrev HalfLine.frame (t : A) : GL (Fin n) F := ρ.a.map j.rationalize * exp (t • j ∘ ρ.Z)

/-- A map of `W`-algebras takes the frame at `t` to the frame at the image of `t`. -/
theorem HalfLine.map_frame (good : H.IsLargeCharacteristic A) [CommRing E] [Algebra B E]
    [Algebra ℚ E] [IsRationalization B E] {o : A →+* B} {k} (eq : o.comp j = k) :
    (ρ.frame j t : GL _ F).map o.rationalize = (ρ.frame k (o t) : GL _ E) := by
  have direction : o ∘ (t • j ∘ ρ.Z) = o t • k ∘ ρ.Z := funext fun _ ↦ by simp [← eq]
  simp [eq, map_translation good o, direction]

variable (hp : ↑p ∈ I) (ht : t ∈ I)
include hp ht

/-- The frame at `t` spans the lattice of `f`, and modulo each ideal `I` that contains `p` and `t`
it defines the filtration of `f`: the transition matrix is an integral automorphism that preserves
the filtration modulo `I` (`parahoric`). -/
theorem HalfLine.inv_mul_frame_mem (good : H.IsLargeCharacteristic A) :
    (f.map j.rationalize)⁻¹ * ρ.frame j t ∈ H.parahoric I (F := F) := by
  -- The matrix is the product of `f⁻¹ a`, as `p ∈ I`, and `exp (t Z)`, as `t ∈ I`.
  have base : (f⁻¹ * ρ.a).map j.rationalize ∈ H.parahoric I (F := F) :=
    map_mem_parahoric j (by simpa) ρ.near
  have translation : H.translation (t • j ∘ ρ.Z) ∈ H.parabolic A H.μ I :=
    (translation_mem_filtered_iff good).2 fun _ ↦ I.mul_mem_right _ ht
  simpa [mul_assoc] using mul_mem base ⟨_, translation, rfl⟩

/-- Let the basis `f` give the lattice of a framed point `y` over `W` and its Hodge filtration
modulo `p` (`IsStandardIn`). Then over `A` so does the frame at `t` of a half-line from `f`, modulo
each ideal `I` that contains `p` and `t`. -/
theorem Chart.IsStandardIn.halfLine {c : H.Chart p B} {y : Framed n B W} (h : c.IsStandardIn y f) :
    c.IsStandardIn (y.map j) (ρ.frame j t : GL _ F) I := by
  simpa using (h.map (π := j) (by simpa)).mul
    (ρ.inv_mul_frame_mem j hp ht (c.isLargeCharacteristic.map (y.map j).x))

end

variable (H f f') in
/-- A *line* from `f` to `f'`: a half-line from `f` and one from `f'` whose frames at `t` and at `π`
give one filtration whenever `t π = p` (`Line.coe_frame_eq`). This filtration is that of `f` modulo
`t` and that of `f'` modulo `π`. Let `ϖ ^ (p - 2) = p`. An isogeny that lifts at the filtration for
a multiple `t` of `ϖ` that divides `p / ϖ ^ 2` lifts along the line up to `t = p / ϖ ^ 2`
(`Display.Spreading`). The model is the annulus `t π = p` at a supersingular point of `X₀(p)`, with
`f⁻¹ f' = (0 1; -p 0)` in `PGL₂`. -/
structure Line where
  /-- The half-line from the first end. -/
  start : H.HalfLine f
  /-- The half-line backwards from the second end. -/
  stop : H.HalfLine f'
  /-- The factor over `W`, independent of `t`, of the transition matrix `μ(t)⁻¹ q r` between the two
  frames. -/
  q : GL (Fin n) W
  /-- The matrix `q` is an automorphism that preserves the filtration of `μ`. -/
  filtered : q ∈ H.parabolic W H.μ
  /-- For `t π = p` in a ring `A`, the two frames differ by `μ(t)⁻¹ q r` with `r` in the Levi
  subgroup of `μ`; here `c` is `t` as a unit of `F = A ⊗ ℚ`. The same `r` serves all maps
  `j : W → A`, so that the line can be compared with its preimage under Frobenius. -/
  exists_mem_levi {A F : Type} [CommRing A] [CommRing F] [Algebra A F] [Algebra ℚ F]
    [IsRationalization A F] {t π : A} (eq : t * π = p) :
    ∃ c : Fˣ, c = algebraMap A F t ∧ ∃ r ∈ H.levi F H.μ, ∀ j : W →+* A,
      stop.frame j π = start.frame j t * ((𝛍 c)⁻¹ * (q.map j).rationalize * r)
  /-- The direction of `start` also lies in the lattice of `stop.a μ(p)⁻¹`: it is integral in each
  basis `g` of that lattice. -/
  integral {g} : H.IsDisplay p W (g⁻¹ * stop.a) →
    ∃ Y, (g⁻¹ * start.a).1 *ᵥ ι ∘ H.tangentVector start.Z = ι ∘ Y

/-- For `t π = p` the two frames of a line give one filtration. -/
theorem Line.coe_frame_eq (Λ : H.Line f f') (j : v.Witt →+* A) (eq : t * π = p) :
    ((Λ.start.frame j t : GL _ F) : H.Flag F) = (Λ.stop.frame j π : GL _ F) := by
  obtain ⟨c, -, r, hr, line⟩ := Λ.exists_mem_levi (F := F) eq
  -- The transition matrix `μ(t)⁻¹ q r` is a product of three filtered matrices.
  have filtered : (𝛍 c)⁻¹ * (Λ.q.map j).rationalize * r ∈ H.parabolic F H.μ :=
    mul_mem (mul_mem (inv_mem (levi_le_parabolic cocharacter_mem_gradedAut))
      (map_mem_parabolic _ (map_mem_parabolic j Λ.filtered))) (levi_le_parabolic hr)
  exact Flag.eq_of_mem_filtered (by rwa [line, inv_mul_cancel_left])

end

/-! ### Existence -/

variable (good : H.IsLargeCharacteristic v.Witt)
include good

/-- Let `g` lie in the big cell, that is, let `g exp Y` lie in the parabolic subgroup `P` of `μ`. An
element `r` of the Levi subgroup that commutes with `g` fixes the vector `Y` of degree `-1`, since
it fixes the flag `g⁻¹ P = exp Y P`. -/
theorem mulVec_tangentVector_eq_of_commute {F : Type} [CommRing F] (j : W →+* F) {r g Y}
    (hr : r ∈ H.levi F H.μ) (comm : Commute r (g.map j))
    (cell : g * H.translation Y ∈ H.parabolic W H.μ) :
    r.1 *ᵥ j ∘ H.tangentVector Y = j ∘ H.tangentVector Y := by
  let P := (g * H.translation Y).map j
  have filtered : P ∈ H.parabolic F H.μ := map_mem_parabolic j cell
  have conj : P⁻¹ * (r * P) ∈ H.parabolic F H.μ :=
    mul_mem (inv_mem filtered) (mul_mem (levi_le_parabolic hr) filtered)
  refine mulVec_tangentVector_eq_of_flag_eq good j hr (Flag.eq_of_mem_filtered ?_)
  simpa [P, mul_assoc, comm.left_comm] using conj

/-- **The line between two edges of one apartment.** Let `p` be large for `H` (`good`). The basis
`a` defines an apartment, whose vertices are the lattices of the `a ν(p)`, for cocharacters `ν`. Let
`δ` be a cocharacter, and let `s` normalise the torus, act on its cocharacters by `z` (`induces`)
and be a product of exponentials of nilpotent vectors whose weights are orthogonal to `δ` and to
`μ + z μ` (`hs`). If `a` and `a δ(p) s μ(p)` give the lattices of `f` and `f'` and their filtrations
modulo `p` (`near`, `near'`), then some line leads from `f` to `f'`. The edge from `f` to
`f μ(p)⁻¹` then joins the vertices `0` and `-μ`, and that of `f'` joins `δ + z μ` and `δ`. -/
theorem nonempty_line_of_induces {δ z} {s : GL (Fin n) W} (induces : H.Induces s z)
    (hs : s ∈ H.elementaryGroup (H.weightSpace W (.perp δ ⊓ .perp (H.μ + z H.μ) : AddSubgroup _)))
    {a} (near : f⁻¹ * a ∈ H.parahoric (.span {(p : W)}))
    (near' : f'⁻¹ * (a * (H.cocharacterAtPrime p δ * s.rationalize * μ)) ∈
      H.parahoric (.span {(p : W)})) :
    Nonempty (H.Line f f') := by
  -- Put `η = z μ`. Two points `x` and `x s` of the centraliser `C` of `δ` and `μ + η` lie in the
  -- big cell, with coordinates `Z` and `Z'`.
  let η := z H.μ
  let C := H.gradedAut W (.perp δ ⊓ .perp (H.μ + η))
  obtain ⟨x, hx : x ∈ C, ⟨Z, cell : x * H.translation Z ∈ H.parabolic _ H.μ⟩, Z', cell'⟩ :=
    exists_mul_translation_mem_filtered_and good hs
  replace hs : s ∈ C := elementaryGroup_le_gradedAut hs
  -- The values of `ν = δ` and `ν = μ + η` commute with `C`, so they fix these coordinates.
  have commute {F : Type} [CommRing F] (j : W →+* F) {ν} (le : _ ≤ .perp ν) {g} (hg : g ∈ C) (c) :
      Commute (H.cocharacter ν c) (g.map j) :=
    commute_cocharacter_of_mem_gradedAut (map_mem_gradedAut j (gradedAut_mono le hg)) c
  -- The quotient `q = exp (-Z) s exp Z'` of the two filtered matrices compares the frames.
  let q := (H.translation Z)⁻¹ * s * H.translation Z'
  have filtered : q ∈ H.parabolic W H.μ := by
    simpa [q, mul_assoc] using mul_mem (inv_mem cell) cell'
  refine ⟨{ start := ⟨a, Z, near⟩, stop := ⟨_, Z', near'⟩, q, filtered
            exists_mem_levi {A F _ _ _ _ _ t π} eq := ?levi
            integral {g} := fun ⟨u, eq⟩ ↦ ⟨(u * s⁻¹).1 *ᵥ H.tangentVector Z, ?integral⟩ }⟩
  case levi =>
    -- Let `c`, `d` be the images of `t`, `π`. The map `r = δ(p) (μ + η)(c)` commutes with `C`.
    have units : algebraMap A F t * algebraMap A F π = p := by simp [← map_mul, eq]
    obtain ⟨⟨c, hc⟩, d, hd⟩ := IsUnit.mul_iff.1 (units ▸ IsUnit.natCast p)
    have prime : c * d = (IsUnit.natCast p).unit := Units.ext (by simpa [hc, hd] using units)
    let r := H.cocharacter δ (c * d) * H.cocharacter (H.μ + η) c
    have hr : r ∈ H.levi F H.μ := mul_mem cocharacter_mem_gradedAut cocharacter_mem_gradedAut
    refine ⟨c, hc, r * 𝛍 d, mul_mem hr cocharacter_mem_gradedAut, fun j ↦ ?_⟩
    let k := (algebraMap A F).comp j
    have central {g} (hg : g ∈ C) : Commute r (g.map k) :=
      (commute k inf_le_left hg _).mul_left (commute k inf_le_right hg c)
    have turn : s.map k * 𝛍 c = H.cocharacter η c * s.map k := (induces.map k).mul_cocharacter c
    have factor : H.cocharacter δ (c * d) * H.cocharacter η c = (𝛍 c)⁻¹ * r := by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc,
        (commute_cocharacter_of_mem_torus (cocharacter_mem_torus c) δ _).eq]
      simp [r, cocharacter_add, mul_assoc]
    -- Also `r` commutes with `exp Z'`, as it fixes `Z'`.
    have passes : Commute r (exp (j ∘ Z')) := by
      have fixes : r.1 *ᵥ k ∘ H.tangentVector Z' = k ∘ H.tangentVector Z' :=
        mulVec_tangentVector_eq_of_commute good k hr (central (mul_mem hx hs)) cell'
      have conj : r * H.translation (k ∘ Z') * r⁻¹ = H.translation (k ∘ Z') := by
        rw [translation, H.conj_expAdUnit hr.1, ← comp_tangentVector, fixes]
      rw [map_translation (good.map j)]
      exact mul_inv_eq_iff_eq_mul.1 conj
    have quotient : exp (j ∘ Z) * (q.map j).rationalize = s.map k * exp (j ∘ Z') := by
      simp [q, mul_assoc, map_translation good]
      rfl
    -- Scaling a vector of degree `-1` conjugates its exponential.
    have start : exp (t • j ∘ Z) = (𝛍 c)⁻¹ * (exp (j ∘ Z) * 𝛍 c) :=
      translation_smul_eq_conj (good.map j) hc
    have stop : exp (π • j ∘ Z') = (𝛍 d)⁻¹ * (exp (j ∘ Z') * 𝛍 d) :=
      translation_smul_eq_conj (good.map j) hd
    -- To show: `a δ(p) s μ(p) exp (π Z') = a exp (t Z) μ(c)⁻¹ q r μ(d)`, where `p = c d`.
    let α := a.map j.rationalize
    calc _ = α * (H.cocharacter δ (c * d) * s.map k * 𝛍 (c * d)) * exp (π • j ∘ Z') := by
          simp [α, HalfLine.frame, cocharacterAtPrime, prime]
          rfl
      _ = α * (H.cocharacter δ (c * d) * (s.map k * 𝛍 c)) * (exp (j ∘ Z') * 𝛍 d) := by
          simp [stop, mul_assoc]
      _ = α * ((𝛍 c)⁻¹ * r * s.map k) * (exp (j ∘ Z') * 𝛍 d) := by
          rw [turn, ← mul_assoc _ _ (s.map k), factor]
      _ = α * (𝛍 c)⁻¹ * (s.map k * exp (j ∘ Z')) * (r * 𝛍 d) := by
          simp [mul_assoc, (central hs).left_comm, passes.left_comm]
      _ = α * exp (t • j ∘ Z) * ((𝛍 c)⁻¹ * (q.map j).rationalize * (r * 𝛍 d)) := by
          rw [← quotient, start]
          group
  case integral =>
    -- If `g⁻¹ a' = u μ(p)`, then `g⁻¹ a δ(p) = u s⁻¹`, and `δ(p)` fixes `Z`.
    replace eq : (u * s⁻¹).map ι = g⁻¹ * a * H.cocharacterAtPrime p δ := by
      simp [← mul_inv_eq_of_eq_mul eq, mul_assoc]
    have fixes : (H.cocharacterAtPrime p δ).1 *ᵥ ι ∘ H.tangentVector Z = ι ∘ H.tangentVector Z :=
      mulVec_tangentVector_eq_of_commute good ι cocharacter_mem_gradedAut
        (commute ι inf_le_left hx _) cell
    rw [RingHom.comp_mulVec, ← GeneralLinearGroup.val_map_apply, eq, Units.val_mul (_ * a),
      ← mulVec_mulVec, fixes]

/-- **Two Hodge frames are joined by a line.** Let `p` be large for `H` (`good`), let `f` and `f'`
be Hodge frames for `b`, and let `μ` be nonzero on every simple factor. Then some line leads from
`f` to `f'`. -/
theorem nonempty_line (noncompact : H.compactPart ℂ H.μ = ⊥)
    (frame : H.IsHodgeFrame v b f) (frame' : H.IsHodgeFrame v b f') :
    Nonempty (H.Line f f') := by
  -- In the frame `f` the map `b σ` takes `γ μ(p)⁻¹`, with `γ = f⁻¹ f'`, to a matrix `γ'` that spans
  -- the lattice of `γ`, a neighbour.
  let K := v.wittIntegers.generalLinear (Fin n)
  let γ := f⁻¹ * f'
  let γ' := f⁻¹ * b * v.frobeniusGL f * v.frobeniusGL (γ * μ⁻¹)
  have image : γ⁻¹ * γ' ∈ K := by simpa [γ', γ, mul_assoc] using frame'.mul_mem.2
  have neighbour : (p : v.WittField) • ((γ * μ⁻¹)⁻¹ * γ').1 ∈ v.wittIntegers.matrix := by
    -- This is `p μ(p)` times `γ⁻¹ γ'`.
    simpa [mul_assoc] using
      mul_mem ((smul_cocharacter_mem_iff v.irreducible_prime).2 H.mem_minuscule) image.1
  have torus (τ) : H.cocharacterAtPrime p τ ∈ H.autGroup v.WittField := (cocharacter_mem_torus _).1
  have hγ : γ ∈ H.autGroup _ := mul_mem (inv_mem frame.mem) frame'.mem
  -- A parahoric `k` of level `p` moves the standard apartment to one through both edges. There
  -- these lattices are `δ` and `δ + z μ`, and `z` lifts to some `s` in the centraliser of `δ` and
  -- `μ + z μ`.
  obtain ⟨k, ⟨⟨inner, start⟩, -, stop⟩, δ, z, hz, lattices⟩ :=
    (good.map v.wittIntegersEquiv.toRingHom).exists_apartment v.irreducible_prime
      H.mem_minuscule noncompact v.frobenius_mem_wittIntegers frame.mul_mem
      (mul_mem hγ (inv_mem (torus H.μ))) neighbour
  obtain ⟨s, hs, induces : H.Induces s z⟩ := good.exists_induces_of_mem_reflectionGroup hz
  -- For `g = δ(p) s μ(p)` the frames `k g μ(p)⁻¹` and `k g` span the two lattices. So `(k g)⁻¹ γ`
  -- fixes both ends of the standard edge.
  let g : GL _ v.WittField := H.cocharacterAtPrime p δ * s.rationalize * μ
  obtain ⟨source, target⟩ :=
    lattices _ (v.mem_generalLinear_wittIntegers_iff.2 ⟨s, rfl⟩) (induces.map _)
  replace source : μ * ((k * g)⁻¹ * γ) * μ⁻¹ ∈ K := by
    simpa [g, mul_assoc] using QuotientGroup.eq.1 source
  replace target : (↑(k * g) : v.Lattice n) = γ := target.trans (QuotientGroup.eq.2 image).symm
  have edge {w} (aut : w ∈ H.autGroup _) (start : w ∈ K) (stop : μ * w * μ⁻¹ ∈ K) :
      w ∈ H.parahoric (.span {(p : v.Witt)}) := by
    simp [mem_parahoric_iff good, mem_integralAutGroup_iff, mul_mem, K, aut, start, stop, torus]
  have near : k ∈ H.parahoric (.span {(p : v.Witt)}) := edge inner.1 start stop
  have hg : g ∈ H.autGroup _ := mul_mem (mul_mem (torus δ) (induces.map _).mem) (torus _)
  have near' : (k * g)⁻¹ * γ ∈ H.parahoric (.span {(p : v.Witt)}) :=
    edge (mul_mem (inv_mem (mul_mem inner.1 hg)) hγ) (QuotientGroup.eq.1 target) source
  exact nonempty_line_of_induces good induces hs (a := f * k) (by simpa)
    (by simpa [γ, g, mul_assoc] using inv_mem near')

/-! ### Filtrations near a line

Let `O` be the ring of integers of `ℂ_p`, and `J` its ideal generated by a `(p - 2)`-th root of `p`,
whose divided powers are topologically nilpotent (`dividedPowerIdeal`). -/

local notation "O" => PadicPlace.ring v
local notation "ω" => PadicPlace.ofWitt v
local notation "𝔠" => PadicPlace.toComplexGL v
local notation "J" => PadicPlace.dividedPowerIdeal v
local notation "Ha" g:max => MinusculeChevalleyLattice.hasseInvariant H (Units.val g)

omit good in
/-- Two matrix equations with the same outer factors bound a Hasse invariant (`Ha`, the minor in
degree `-1`); used in `Line.hasseInvariant_dvd_pow`. *Integral* means over the valuation ring `O`
of `v` in `ℂ ≃ ℂ_p`, and `J` is the ideal of `O` generated by a `(p - 2)`-th root of `p`. Let the
complex matrix `γ` preserve the filtration of `μ`, let `r` centralise `μ` (`levi`), and let `c`, `d`
be nonzero, with `c = t` in `O`. Let `γ μ(c)⁻¹ k r = u μ(c d) exp Y` (`first`) and
`γ μ(d)⁻¹ w r = k'` (`second`), where `u`, `Y` and `M = t ^ 2 w` are integral and `k`, `k'` are
integral automorphisms that preserve the filtration modulo `J`. Then the Hasse invariant of `u`
divides `t ^ (4 dim)`, where `dim` is the rank of the part of degree `-1`. -/
theorem hasseInvariant_dvd_pow_of_mul_eq {γ r w : GL (Fin n) ℂ} (hγ : γ ∈ H.triangularMod H.μ ⊥)
    (hr : r ∈ H.levi ℂ H.μ) {c d : ℂˣ} {t : O} (hc : c = algebraMap O ℂ t) {u k k' : GL (Fin n) O}
    (hk : k ∈ H.parabolic _ H.μ J) (hk' : k' ∈ H.parabolic _ H.μ J)
    {Y : Fin dim → O} {M : Matrix _ _ O}
    (first : γ * (𝛍 c⁻¹ * k.rationalize) * r = u.rationalize * 𝛍 (c * d) * exp Y)
    (second : γ * (𝛍 d⁻¹ * w) * r = k'.rationalize)
    (integral : M.map (algebraMap O ℂ) = (c * c).1 • w.1) : Ha u ∣ t ^ (4 * dim) := by
  -- The invariant is multiplicative for upper triangular factors on the left and lower triangular
  -- ones on the right.
  apply_fun (Ha ·) at first second
  simp only [Units.val_mul, hasseInvariant_mul_left hγ,
    hasseInvariant_mul_right (levi_le_parabolic_neg hr),
    hasseInvariant_mul_left (levi_le_parabolic cocharacter_mem_gradedAut).2,
    hasseInvariant_mul_right (map_mem_parabolic _ translation_mem_parabolic_neg),
    hasseInvariant_mul_right (levi_le_parabolic_neg cocharacter_mem_gradedAut)] at first second
  -- So those of `γ` and `r` cancel, and those of `k` and `k'` are units.
  have eq : Ha k' * Ha k * t ^ (4 * dim) = Ha u * (Ha (H.translation Y) * H.hasseInvariant M) := by
    apply IsRationalization.injective O (F := ℂ)
    simp only [map_mul, map_pow, ← hc, ← map_hasseInvariant, integral]
    simp only [hasseInvariant, tangentBlock_cocharacter] at first second ⊢
    simp [field, mul_pow, submatrix_smul, tangentBlock] at first second ⊢
    rw [← first, ← second]
    ring
  have unit {g} (hg : g ∈ H.parabolic _ H.μ J) : IsUnit (Ha g) :=
    isUnit_hasseInvariant_of_mem_triangularMod (IsAdicComplete.le_jacobson J) hg.2
  exact ((unit hk').mul (unit hk)).dvd_mul_left.1 ⟨_, eq⟩

/-- **A step along a line towards Frobenius gives a nearly ordinary filtration.** Let `p` be large
for `H` (`good`), and let `p = t π`, `π = t ε` with `ε ∈ J`. Let `Λ` be a line from `f'` to the
image `b σ(f)` of `f`, with the half-line `a exp (t Z)` from the first end and the basis `a'` at the
second, and let `b σ` be a display in the basis `a` (`display`). Let `x` be a basis such that
* `a exp (-t Z) a⁻¹ x` gives the lattice of `f` and its filtration modulo `J` (`hx`);
* the filtration of `x` is that of `a exp (t Z) exp (π U)` with `U` integral (`same`);
* the matrix of `a'` in the basis `x` is `u μ(p)` with `u` integral (`eq`).
Then the Hasse invariant of `u` divides `t ^ (4 dim)`. The matrix `u μ(p)` is the display of the
deformation of `f` that `x` describes, which is ordinary if this invariant is a unit. -/
theorem Line.hasseInvariant_dvd_pow (Λ : H.Line f' (b * v.frobeniusGL f))
    (display : H.IsDisplay p W (Λ.start.a⁻¹ * b * v.frobeniusGL Λ.start.a)) {t π ε : O}
    (prime : t * π = p) (deep : π = t * ε) (hε : ε ∈ J) {x : GL (Fin n) ℂ}
    (hx : (𝔠 Λ.start.a * (Λ.start.frame ω t)⁻¹ * x)⁻¹ * 𝔠 f ∈ H.parahoric J) {U : Fin dim → O}
    (same : (x : H.Flag ℂ) = ↑(Λ.start.frame ω t * exp (π • U))) {u : GL (Fin n) O}
    (eq : x⁻¹ * 𝔠 Λ.stop.a = u.rationalize * μ) : Ha u ∣ t ^ (4 * dim) := by
  -- Let `c`, `d` be the units `t`, `π` of `ℂ`. Apply the last lemma to the Levi factor `r` of the
  -- line and the triangular matrix `γ` that compares `x` with `a exp (t Z) exp (π U)`.
  replace good := good.map ω
  obtain ⟨c, hc, r, hr, line⟩ := Λ.exists_mem_levi (F := ℂ) prime
  obtain ⟨d, product : c * d = (IsUnit.natCast p).unit⟩ := (Group.mulLeft_bijective c).2 _
  have hd : d = algebraMap O ℂ π :=
    c.mul_right_inj.1 (by rw [← Units.val_mul, product, hc, ← map_mul, prime]; simp)
  let γ := x⁻¹ * (Λ.start.frame ω t * exp (π • U))
  -- The first equation is the relation `a' exp (π Z') = a exp (t Z) μ(t)⁻¹ q r` of the line, read
  -- in the basis `x`. As `exp (-π U) μ(t)⁻¹ = μ(t)⁻¹ exp (-ε U)`, take `k = exp (-ε U) q`.
  let k := (H.translation (ε • U))⁻¹ * Λ.q.map ω
  have hk : k ∈ H.parabolic _ H.μ J :=
    mul_mem (inv_mem ((translation_mem_filtered_iff good).2 fun _ ↦ (J).mul_mem_right _ hε))
      (map_mem_parabolic ω Λ.filtered _)
  have slide : exp (π • U) = (𝛍 c)⁻¹ * (exp (ε • U) * 𝛍 c) := by
    rw [deep, mul_smul, translation_smul_eq_conj good hc]
  have first : γ * (𝛍 c⁻¹ * k.rationalize) * r =
      u.rationalize * 𝛍 (c * d) * exp (π • ω ∘ Λ.stop.Z) :=
    calc _ = x⁻¹ * (Λ.start.frame ω t * ((𝛍 c)⁻¹ * (Λ.q.map ω).rationalize * r)) := by
          simp [γ, k, slide, mul_assoc]
      _ = x⁻¹ * 𝔠 Λ.stop.a * exp (π • ω ∘ Λ.stop.Z) := by rw [← line, mul_assoc]
      _ = _ := by rw [eq, product, cocharacterAtPrime]
  -- The second is the same relation for the preimage of the line under `b σ`, read through
  -- `j = σ⁻¹` and in the basis `a exp (-t Z) a⁻¹ x`, whose image under `b σ` is `x'`. This line
  -- ends at `f`, so the matrix `k'` of its second frame is filtered modulo `J`.
  let j := (ω).comp (WittVector.frobeniusEquiv p v.Residue).symm.toRingHom
  have undo : j.comp WittVector.frobenius = ω :=
    RingHom.ext fun a ↦ congrArg ω ((WittVector.frobeniusEquiv p _).symm_apply_apply a)
  have hπ : π ∈ J := deep ▸ (J).mul_mem_left t hε
  let x' := b.map j.rationalize * 𝔠 Λ.start.a * (Λ.start.frame ω t)⁻¹ * x
  obtain ⟨k', hk', k'_eq : k'.rationalize = x'⁻¹ * Λ.stop.frame j π⟩ :
      x'⁻¹ * Λ.stop.frame j π ∈ H.parahoric J := by
    simpa [x', undo, mul_assoc] using
      mul_mem hx (Λ.stop.inv_mul_frame_mem j (NilpotentDividedPowers.natCast_mem p J) hπ good)
  -- It starts at `a μ(p)⁻¹ u'⁻¹`, with `u'` integral, and
  -- `exp (-π U) μ(p)⁻¹ = μ(π)⁻¹ exp (-U) μ(t)⁻¹`.
  obtain ⟨u', start⟩ : ∃ u' : GL (Fin n) O,
      (Λ.start.a⁻¹ * b * v.frobeniusGL Λ.start.a).map j.rationalize = u'.rationalize * 𝛍 (c * d) :=
    product ▸ display.map j
  let i := u'⁻¹ * H.translation (t • j ∘ Λ.start.Z)
  let w := (exp U)⁻¹ * (𝛍 c)⁻¹ * i.rationalize * (𝛍 c)⁻¹ * (Λ.q.map j).rationalize
  have second : γ * (𝛍 d⁻¹ * w) * r = k'.rationalize :=
    calc _ = x⁻¹ * Λ.start.frame ω t * (𝛍 (c * d))⁻¹ * i.rationalize *
          ((𝛍 c)⁻¹ * (Λ.q.map j).rationalize * r) := by
          simp [γ, w, mul_assoc, translation_smul_eq_conj good hd]
      _ = x'⁻¹ * (Λ.start.frame j t * ((𝛍 c)⁻¹ * (Λ.q.map j).rationalize * r)) := by
          simp [x', i, mul_assoc, ← mul_inv_eq_of_eq_mul start, undo]
      _ = _ := by rw [k'_eq, line]
  -- As `D = t μ(t)⁻¹` is integral, so is `M = t ^ 2 w`.
  let D := diagonal fun i ↦ t ^ (1 - H.degree H.μ i).toNat
  have D_eq : D.map (algebraMap O ℂ) = c.1 • (𝛍 c)⁻¹.1 := map_diagonal_pow _ hc
  let M := (H.translation U)⁻¹.1 * D * i.1 * D * (Λ.q.map j).1
  have integral : M.map (algebraMap O ℂ) = (c * c).1 • w.1 := by
    simp [M, w, D_eq, mul_smul, mul_assoc, -coe_units_inv]
    rfl
  exact hasseInvariant_dvd_pow_of_mul_eq (QuotientGroup.eq.1 same) hr hc hk hk' first second
    integral

/-- **Coordinates of a tangent vector at the two ends of a line.** Let `p` be large for `H`
(`good`), let `O` be the ring of integers of `ℂ_p` and `J` its ideal generated by a `(p - 2)`-th
root of `p` (`dividedPowerIdeal`). Let `p = t π` and `π = t ^ 2 ε` with `ε ∈ J`, and let `g`, `g'`
be the frames of the line `Λ` at `t` from its start and at `π` from its end. Let `g exp (π U)` and
`g' exp V` give one filtration, for `U` and `V` over `O`. Take the vector that in the basis `g'` has
degree `-1` and the coordinates `V`. Then all `n` of its coordinates `y` in the basis `g` lie in
`J`. This lets an isogeny lift along the family `g' exp (s V)` (`Display.Spreading`). -/
theorem Line.exists_mem_dividedPowerIdeal_mulVec_eq (Λ : H.Line f f') {t π ε : O}
    (prime : t * π = p) (deep : π = t * (t * ε)) (hε : ε ∈ J) {U V : Fin dim → O}
    (same : (↑(Λ.start.frame ω t * exp (π • U)) : H.Flag ℂ) = ↑(Λ.stop.frame ω π * exp V)) :
    ∃ y : Fin n → O, (∀ i, y i ∈ J) ∧ ((Λ.start.frame ω t)⁻¹ * Λ.stop.frame ω π).1 *ᵥ
      algebraMap O ℂ ∘ H.tangentVector V = algebraMap O ℂ ∘ y := by
  -- The frames differ by `μ(t)⁻¹ q r`. In `g μ(t)⁻¹` the filtration has the coordinates `t ε U`.
  replace good := good.map ω
  obtain ⟨c, hc, r, hr, line⟩ := Λ.exists_mem_levi (F := ℂ) prime
  let q := Λ.q.map ω
  let e : GL _ ℂ := Λ.start.frame ω t * (𝛍 c)⁻¹
  have moved : (↑(e * exp ((t * ε) • U)) : H.Flag ℂ) = ↑(e * (q.rationalize * (r * exp V))) :=
    calc _ = ↑(e * exp ((t * ε) • U) * 𝛍 c) :=
          (QuotientGroup.mk_mul_of_mem _ (levi_le_parabolic cocharacter_mem_gradedAut).2).symm
      _ = ↑(Λ.start.frame ω t * exp (π • U)) := by
          rw [deep, mul_smul t (t * ε), translation_smul_eq_conj good hc, mul_assoc, mul_assoc]
      _ = ↑(Λ.stop.frame ω π * exp V) := same
      _ = _ := by simp only [line, e, q, mul_assoc]
  have coords : (exp ((t * ε) • U) : H.Flag ℂ) = ↑(q.rationalize * (r * exp V)) :=
    smul_left_cancel e moved
  -- So in `g μ(t)⁻¹ q` it has coordinates `t ε Y`, and `r` takes `V` to them.
  obtain ⟨Y, near : (exp ((t * ε) • U) : H.Flag ℂ) = ↑(q.rationalize * exp ((t * ε) • Y))⟩ :=
    Flag.exists_eq_mul_translation_smul good (IsAdicComplete.le_jacobson J ((J).mul_mem_left t hε))
      (mul_mem (inv_mem (translation_smul_mem_parahoric good))
        ⟨q, map_mem_parabolic ω Λ.filtered _, rfl⟩)
  have image : r.1 *ᵥ _ ∘ H.tangentVector V = _ ∘ H.tangentVector ((t * ε) • Y) :=
    mulVec_tangentVector_eq_of_flag_eq good (algebraMap O ℂ) hr
      (smul_left_cancel (q.rationalize : GL _ ℂ) (near.symm.trans coords))
  -- The matrix `D = t μ(t)⁻¹` is integral, and the coordinates in `g` are `ε D q Y`.
  let D := diagonal fun i ↦ t ^ (1 - H.degree H.μ i).toNat
  have D_eq : (D * q.1).map (algebraMap O ℂ) = t • ((𝛍 c)⁻¹ * q.rationalize).1 := by
    rw [Matrix.map_mul, map_diagonal_pow _ hc, smul_mul_assoc, hc]
    rfl
  use ε • (D * q.1) *ᵥ H.tangentVector Y, fun _ ↦ (J).mul_mem_right _ hε
  let m : Matrix _ _ ℂ := ((𝛍 c)⁻¹ * q.rationalize).1
  calc _ = m *ᵥ r.1 *ᵥ algebraMap O ℂ ∘ H.tangentVector V := by
        rw [line, inv_mul_cancel_left, Units.val_mul, ← mulVec_mulVec]
    _ = m *ᵥ algebraMap O ℂ ∘ H.tangentVector ((t * ε) • Y) := by rw [image]
    _ = (t • m) *ᵥ algebraMap O ℂ ∘ (ε • H.tangentVector Y) := by
        rw [smul_mulVec, ← mulVec_smul, map_smul, mul_smul]
        rfl
    _ = _ := by rw [← mulVec_smul, RingHom.comp_mulVec, D_eq]

end MinusculeChevalleyLattice
