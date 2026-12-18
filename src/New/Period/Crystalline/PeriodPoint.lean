import Lib.Padic.Field.Complete
import Lib.Padic.Period.Wach
import New.Period.Display.HodgePart
import New.Period.Display.Inner

/-!
# Period points and Hecke matrices

This file sets up the objects for a pointwise form (`Crystalline.Main`) of a known theorem: for
large `p` the canonical `p`-adic local systems on a Shimura variety are crystalline, with the
de Rham bundle as crystal. `T` is the tower of all
congruence covers, `p > 15` a large split prime of good reduction (`DeRhamPrime`), `c` an affine
chart of the integral model, and `O` a perfectoid ring, such as the valuation ring of a complete
algebraically closed field `L`. A *period point* is a lift to `A_inf` of a point over `O` with a
basis `X` of the `ℤ_p`-lattice of Fontaine and Laffaille in its fibre, like a basis of a Tate
module; over `L` the allowed bases form one orbit of `G(ℤ_p)` (`IsPeriodFrame`).
A *symmetry* `ψ`, a Hecke map times a change of level structure, moves a point `ξ` of `T` to
`ξ ψ` and identifies the fibres, so has a matrix over `B_dR⁺` in two such bases (`IsHeckeMatrix`).
The basis `X` is *crystalline* at `ξ` if the lattice at `ξ ψ` has the basis `X ψ_p`, with `ψ_p` the
component at `p`, for each `ψ` that is integral on the compact factors (`isogenyGroup`).

Main results: period points exist over nonempty products of the valuation rings of such fields `L`
(`exists_periodPoint_pi`); over `L` the matrices form a cocycle (`IsHeckeMatrix.eq_mul`), and
between crystalline bases the matrix is `ψ_p` (`IsCrystalline.isHeckeMatrix`). Two lifts of a point
are joined by parallel transport, so the lattice depends only on the point. Read by `Igusa`,
`Gauss`, `Main` and `Isogeny` of this folder.

Reference: Esnault, Groechenig, appendix to Pila, Shankar, Tsimerman, Canonical heights on Shimura
varieties and the André–Oort conjecture, 2021, Thm A.22; ibid. Cor 5.3, Thm 5.1; Fontaine, Laffaille
1982; Faltings 1989.
-/

open Matrix MinusculeChevalleyLattice Chart.FrobeniusStructure Pointwise
open WittVector (frobenius isFrobeniusLift_frobenius fontaineTheta)
open DeRhamPlus (ofAInf fontaineXi theta)

noncomputable section

namespace HermitianDatum.CongruenceTower.DeRhamPrime.Chart

variable {n m : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
  [Fact p.Prime] {v : PadicPlace p} [T.GoodReduction v]
  {e : T.DeRhamPrime v m} {c c' c'' : e.Chart} {ψ ψ' κ : T.Symmetry}
  {O O' : Type} [CommRing O] [IsClosedPerfectoid p O] [CommRing O'] [IsClosedPerfectoid p O']
  {L L' : CompleteField p} {ξ : T.Point L}

/-! Notation. `𝒢` is the group `G(ℤ_p)`, `𝔮` maps matrices over `ℚ_p` to `B_dR⁺`, and `𝔢` maps
matrices over `B_dR⁺` to `B_dR`. -/

local notation "𝒢" => padicIntegralGroup p e.hodge
local notation "𝔮" => GeneralLinearGroup.map (DeRhamPlus.ofPadic p _)
local notation "𝔢" => GeneralLinearGroup.map (algebraMap _ (DeRham p _))

variable (c O) in
/-- A *period point*: a lift to Fontaine's ring `A_inf` of a point of the chart `c` over `O`, with a
basis over `B_dR` of the `ℤ_p`-lattice that Fontaine and Laffaille attach to the fibre of the de
Rham bundle. The model is an abelian scheme with a basis of its Tate module, written in a basis of
its crystalline homology. -/
structure PeriodPoint where
  /-- The point over `A_inf`, with a basis of the fibre. -/
  y : Framed m c.ring (AInf p O)
  /-- The basis of the `ℤ_p`-lattice, as the columns of a matrix in the basis of the fibre. -/
  X : GL (Fin m) (DeRham p O)
  /-- The basis of the fibre identifies it with the split Lie algebra and its filtration. -/
  isStandardIn : c.bundle.IsStandardIn y 1 ⊥
  /-- The matrix `X` is a period frame for the Frobenius, the lattice and the Hodge filtration of
  the fibre; in particular Frobenius fixes its columns. -/
  isPeriodFrame : e.hodge.IsPeriodFrame ((c.frobeniusStructure.isocrystal frobenius y).map
    (algebraMap _ (Cris p O)).rationalize) 1 1 X

namespace PeriodPoint

variable (P : c.PeriodPoint O) (P' : c'.PeriodPoint O) {γ : GL (Fin m) (DeRhamPlus p O)}
  [IsDomain O'] [ValuationRing O'] (f : O →+* O')

/-- The point over `O` that `P` lifts: its image under Fontaine's map `θ : A_inf → O`. -/
def value : c.ring →+* O := (fontaineTheta O p).comp P.y.x

/-- The point of `P`, with the basis of its fibre, after base change from `A_inf` to `B_dR⁺`. -/
abbrev toDeRhamPlus : Framed m c.ring (DeRhamPlus p O) := P.y.map (ofAInf p O)

/-- After any base change the basis of the fibre still identifies it with the split Lie algebra and
its filtration (`IsStandardIn`). -/
theorem isStandardIn_map {S F : Type} [CommRing S] [CommRing F] [Algebra S F] [Algebra ℚ F]
    [IsRationalization S F] (π : AInf p O →+* S) {J} : c.bundle.IsStandardIn (P.y.map π) 1 J := by
  simpa using P.isStandardIn.map (π := π) bot_le

/-- The base change of the point and its frame along a map to a valuation ring. -/
def map : c.PeriodPoint O' where
  y := P.y.map (AInf.map p f)
  X := P.X.map (DeRham.map p f)
  isStandardIn := P.isStandardIn_map _
  isPeriodFrame := by
    have comm : (algebraMap _ (Cris p O')).comp (AInf.map p f) =
        (Cris.map p f).comp (algebraMap ..) := RingHom.ext (by simp)
    rw [← map_isocrystal isFrobeniusLift_frobenius (WittVector.frobenius_comp_map _)]
    simpa only [GeneralLinearGroup.map_rationalize_map_rationalize, comm, map_one] using
      P.isPeriodFrame.map f

omit [IsDomain O'] [ValuationRing O'] in
@[simp] theorem _root_.DeRhamPlus.map_map_ofPadic (a : GL (Fin m) ℚ_[p]) :
    (𝔮 a).map (DeRhamPlus.map p f) = 𝔮 a :=
  GeneralLinearGroup.ext fun _ _ ↦ DeRhamPlus.map_ofPadic ..

@[simp] theorem value_map : (P.map f).value = f.comp P.value :=
  RingHom.ext fun _ ↦ AInf.fontaineTheta_map ..

theorem toDeRhamPlus_map : (P.map f).toDeRhamPlus = P.toDeRhamPlus.map (DeRhamPlus.map p f) := by
  simp only [toDeRhamPlus, map, Framed.map_map]
  exact congrArg _ (RingHom.ext (by simp))

/-- The same point with the basis `X k` of the lattice, for `k` in `𝒢 = G(ℤ_p)`, the automorphisms
over `ℤ_p` that preserve the conjugacy class of the Hodge cocharacter. -/
def mul (k : 𝒢) : c.PeriodPoint O :=
  { P with X := P.X * 𝔢 (𝔮 k.1), isPeriodFrame := P.isPeriodFrame.mul_ofPadic k.2 }

variable (ψ γ) in
/-- The identification of the fibres of `P` and `P'` by the symmetry `ψ` has the matrix `γ` over
`B_dR⁺` in their bases `X` and `X'`. The model is the matrix of a quasi-isogeny in bases of two Tate
modules. Precisely, the Hecke correspondence of `ψ` over `B_dR⁺` carries the point of `P`, with its
frame, to a point `z` (`IsHeckeTranslate`) that is congruent to that of `P'` modulo the kernel `(ξ)`
of `θ`; parallel transport compares `z` and `P'` by a matrix `G`; and `G X' = X γ` over `B_dR`. -/
def IsHeckeMatrix : Prop :=
  ∃ (G : GL _ (DeRhamPlus p O)) (z : _), c.IsHeckeTranslate c' ψ P.toDeRhamPlus z ∧
    c'.bundle.IsParallelTransport z (G • P'.toDeRhamPlus) (.span {fontaineXi p O}) ∧
      P.X * 𝔢 γ = 𝔢 G * P'.X

variable {P P'}

/-- The matrix of a symmetry commutes with base change to a valuation ring. -/
theorem IsHeckeMatrix.map (h : P.IsHeckeMatrix ψ P' γ) :
    (P.map f).IsHeckeMatrix ψ (P'.map f) (γ.map (DeRhamPlus.map p f)) := by
  obtain ⟨G, z, link, parallel, eq⟩ := h
  let F := DeRhamPlus.map p f
  have le : .span {fontaineXi p O} ≤ (Ideal.span {fontaineXi p O'}).comap F := by
    simpa [Ideal.mem_span_singleton] using (DeRhamPlus.associated_map_xi f).dvd
  refine ⟨G.map F, z.map F, ?_, ?_, ?_⟩
  · simpa only [toDeRhamPlus_map] using link.map F
  · simpa only [toDeRhamPlus_map, Framed.map_smul, RingHom.rationalize_self] using
      parallel.map_of_le le
  · simpa only [map_mul, DeRham.map_map_of_deRhamPlus] using! congr(($eq).map (DeRham.map p f))

/-- The basis of a Hecke translate of `P` over `B_dR⁺` identifies the fibre with the split Lie
algebra and its filtration modulo any ideal `J`, as that of `P` does. -/
theorem isStandardIn_of_isHeckeTranslate {z J} (link : c.IsHeckeTranslate c' ψ P.toDeRhamPlus z) :
    c'.bundle.IsStandardIn z 1 J :=
  link.isStandardIn _ (GeneralLinearGroup.rationalize_self _) (P.isStandardIn_map _)

/-- Let `z` be a point over `B_dR⁺` that is congruent to `P` modulo the kernel `(ξ)` of `θ`, in a
basis that identifies the fibre with the split Lie algebra and its filtration modulo `ξ`. Then the
parallel transport `G` from `P` to `z` is an automorphism that preserves the filtration modulo
`ξ`. -/
theorem mem_filtered_of_isParallelTransport {z} {G : GL _ (DeRhamPlus p O)}
    (standard : c.bundle.IsStandardIn z 1 (.span {fontaineXi p O}))
    (parallel : c.bundle.IsParallelTransport z (G • P.toDeRhamPlus) (.span {fontaineXi p O})) :
    G ∈ e.hodge.parabolic _ e.hodge.μ (.span {fontaineXi p O}) := by
  obtain ⟨_, filtered, rfl⟩ : G ∈ e.hodge.parahoric (.span {fontaineXi p O}) := by
    simpa using standard.mem_of_isParallelTransport (P.isStandardIn_map _) parallel
  exact filtered

/-- **The matrix of a symmetry exists**, if the points of `P` and `P'` over `C = O[1 / p]` are the
two images of a point `ℓ₀` of the Hecke correspondence of `ψ`. This is a point of the ring generated
by the functions of `c` and the translates by `ψ` of those of `c'`. -/
theorem exists_isHeckeMatrix_of_comp_eq {C : Type} [CommRing C] [Algebra O C] [Algebra ℚ C]
    [IsRationalization O C] {ℓ₀ : _ →+* C}
    (source : ℓ₀.comp (hasGaugeIn_functions_sup c c' ψ).source.x = (algebraMap ..).comp P.value)
    (target : ℓ₀.comp (hasGaugeIn_functions_sup c c' ψ).target.x =
      (algebraMap ..).comp P'.value) : ∃ γ, P.IsHeckeMatrix ψ P' γ := by
  -- Let `θ : B_dR⁺ → C` have the kernel `J = (ξ)`. It sends the lifts of `P`, `P'` to their values.
  let θ := theta p O C
  let J := Ideal.span {fontaineXi p O}
  have reduces {c : e.Chart} (Q : c.PeriodPoint O) :
      θ.comp Q.toDeRhamPlus.x = (algebraMap O C).comp Q.value := RingHom.ext (by simp [θ, value])
  -- The point `ℓ₀` lifts above `P`, and the second image `z` of the lift is congruent to `P'`.
  obtain ⟨z, isValue, lifts⟩ :=
    exists_isValue (DeRhamPlus.theta_surjective C) (source.trans (reduces P).symm)
  have link := isValue.isHeckeTranslate
  have same : θ.comp P'.toDeRhamPlus.x = θ.comp z.x := (reduces P').trans (lifts.trans target).symm
  obtain ⟨G, parallel⟩ :
      ∃ G : GL _ (DeRhamPlus p O), c'.bundle.IsParallelTransport z (G • P'.toDeRhamPlus) J :=
    ⟨_, c'.bundle.isParallelTransport_transport
      ((RingHom.eqModIdeal_iff_comp_eq (DeRhamPlus.ker_theta C)).2 same)⟩
  -- The transport `G` preserves the filtration modulo `ξ`, so `γ = X⁻¹ G X'` has no pole.
  have filtered : G ∈ e.hodge.parabolic _ e.hodge.μ J :=
    mem_filtered_of_isParallelTransport (isStandardIn_of_isHeckeTranslate link) parallel
  obtain ⟨γ, matrix : P.X * 𝔢 γ = 𝔢 G * P'.X⟩ :=
    P'.isPeriodFrame.exists_mul_eq_mul P.isPeriodFrame (by simpa using filtered)
  exact ⟨γ, G, z, link, parallel, matrix⟩

end PeriodPoint

/-! ### Existence over products of valuation rings -/

section Pi

variable {ι : Type} [Nonempty ι] {K : ι → CompleteField p}

/-- Each point of the chart over a nonempty product of valuation rings of complete algebraically
closed fields lifts to a period point. -/
theorem exists_periodPoint_pi (x : c.ring →+* ∀ i, (K i).ring) :
    ∃ P : c.PeriodPoint (∀ i, (K i).ring), P.value = x := by
  -- The chart is étale over affine space, so the point lifts to Fontaine's ring `A_inf`.
  obtain ⟨z, rfl⟩ := c.bundle.exists_lift x (AInf.fontaineTheta_surjective (p := p))
  -- The fibre at `θ z` is split over each factor, so over the product. By rigidity some basis `h`
  -- of the fibre at `z` identifies it with the split Lie algebra and its filtration.
  have split : e.hodge.IsSplitBracket (c.bundle.table.map ((fontaineTheta _ p).comp z)) :=
    .pi fun i ↦ c.bundle.isSplitBracket_valuationSubring
      ((Pi.evalRingHom _ i).comp ((fontaineTheta _ p).comp z))
  obtain ⟨h : GL _ (Rationalization _), standard⟩ :=
    c.bundle.exists_isStandardIn z AInf.fontaineTheta_surjective split
  -- In the basis `h` the frame is `1`, so the matrix `b` of Frobenius is itself a display.
  let b := c.frobeniusStructure.isocrystal frobenius ⟨z, h⟩
  have display : e.hodge.IsDisplay p (AInf p _) b := by
    simpa using isDisplay_isocrystal isFrobeniusLift_frobenius (standard.mono bot_le)
  -- It has a period frame for the Hodge filtration itself, its translate by `0`.
  have := Fact.mk e.lt_prime
  obtain ⟨X, frame⟩ :
      ∃ X, e.hodge.IsPeriodFrame (b.map (algebraMap _ (Cris p _)).rationalize) 1 1 X := by
    simpa using display.exists_isPeriodFrame (c.bundle.isLargeCharacteristic.map z)
      AInf.pi_bijective (z := 0) fun i ↦ map_isocrystal_mem_identityComponent _ standard
  exact ⟨⟨⟨z, h⟩, X, standard, frame⟩, rfl⟩

omit [Nonempty ι] in
open AffineChart Rationalization in
/-- Let points `η i` of the tower lie above points `x i` of the chart `c` over the valuation rings
(`IsAbove`). The values `ℓ i a` at the `η i` of a regular function `a` on `c` have a power of `p` as
a common denominator, so they come from the product of the valuation rings with `p` inverted
(`toPi`). -/
theorem pi_mem_range_toPi {η : ∀ i, T.Point (K i)} {x : ∀ i, c.ring →+* (K i).ring}
    (under : ∀ i, (η i).IsAbove (x i)) {S : Subring _} {ℓ : ∀ i, S →+* K i}
    (values : ∀ i, (η i).IsAbove (ℓ i)) {a : S} (ha : a.1 ∈ c.functions) :
    RingHom.pi ℓ a ∈ (toPi (K · |>.ring) (K ·)).range := by
  -- Some `p ^ k a` is integral on the chart, so its values `b i` are integral.
  obtain ⟨k, integral⟩ := exists_pow_mul_mem_integers ha
  let b (i) : (K i).ring :=
    ⟨ℓ i (p ^ k * a), value_mem (under i) (K i).valuation_natCast_lt_one (values i _) integral⟩
  exact ⟨algebraMap ℚ _ (p ^ k)⁻¹ * algebraMap _ _ b, funext fun i ↦ by simp [b, NeZero.ne p]⟩

open AffineChart Rationalization in
/-- Over a nonempty product of valuation rings of complete algebraically closed fields `K i`, the
symmetry `ψ` has a matrix (`IsHeckeMatrix`), if the components of `P` and `P'` are the images of
points `η i` of the tower and of their translates `η i ψ`. -/
theorem PeriodPoint.exists_isHeckeMatrix_pi {P : c.PeriodPoint (∀ i, (K i).ring)}
    {P' : c'.PeriodPoint (∀ i, (K i).ring)} {η : ∀ i, T.Point (K i)}
    (source : ∀ i, (η i).IsAbove (P.map (Pi.evalRingHom _ i)).value)
    (target : ∀ i, ((η i).translate ψ).IsAbove (P'.map (Pi.evalRingHom _ i)).value) :
    ∃ γ, P.IsHeckeMatrix ψ P' γ := by
  -- Each `η i` gives a point `ℓ i` of the ring `S` of the correspondence, with images `s` and `s'`
  -- in the two charts. They are the components of `P` and `P'`.
  let S := c.functions ⊔ ψ • c'.functions
  let s : c.ring →+* S := (hasGaugeIn_functions_sup c c' ψ).source.x
  let s' : c'.ring →+* S := (hasGaugeIn_functions_sup c c' ψ).target.x
  have point (i) : ∃ ℓ : S →+* K i, (η i).IsAbove ℓ ∧
      (∀ a, ℓ (s a) = P.value a i) ∧ ∀ a, ℓ (s' a) = P'.value a i := by
    simpa [s, s', RingHom.ext_iff] using exists_isAbove_functions_sup (source i) (target i)
  choose ℓ values below above using point
  -- The functions whose values `ℓ i a` have a common denominator form a ring `R`. It contains
  -- the functions of both charts, which generate `S`.
  let R := (toPi (K · |>.ring) (K ·)).range.comap (.pi ℓ)
  have first : c.functions ≤ R.map S.subtype := fun a ha ↦
    ⟨⟨a, le_sup_left (a := c.functions) ha⟩, pi_mem_range_toPi source values ha, rfl⟩
  have second : ψ • c'.functions ≤ R.map S.subtype := by
    -- The value of `ψ • a` at `η i` is the value of `a` at `η i ψ`.
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨⟨ψ • a, smul_mem_sup a ha⟩,
      pi_mem_range_toPi target (fun i ↦ (values i).translate smul_mem_sup) (a := ⟨a, ha⟩) ha, rfl⟩
  have bounded (a : S) : a ∈ R := by simpa using sup_le first second a.2
  -- So the `ℓ i` form one point `t` over the product with `p` inverted, with images `P` and `P'`.
  obtain ⟨t, eq : ∀ a, toPi (K · |>.ring) (K ·) (t a) = (ℓ · a)⟩ :=
    RingHom.exists_comp_eq_of_forall_mem_range toPi_injective (.pi ℓ) bounded
  have ext {a b} (same : ∀ i, ℓ i a = b i) : t a = algebraMap (∀ i, (K i).ring) _ b :=
    toPi_injective (F := (K ·)) ((eq a).trans (funext (by simpa using same)))
  exact exists_isHeckeMatrix_of_comp_eq (RingHom.ext fun a ↦ ext (below · a))
    (RingHom.ext fun a ↦ ext (above · a))

end Pi

/-- Each point of the chart over the valuation ring of a complete algebraically closed field lifts
to a period point. -/
theorem exists_periodPoint (x : c.ring →+* L.ring) : ∃ P : c.PeriodPoint L.ring, P.value = x :=
  have ⟨P, value⟩ := exists_periodPoint_pi (K := fun _ : Unit ↦ L) (RingHom.pi fun _ ↦ x)
  ⟨P.map (Pi.evalRingHom _ ()), by rw [P.value_map, value]; rfl⟩

namespace PeriodPoint

section

variable {P : c.PeriodPoint O} {P' : c'.PeriodPoint O}

/-! ### Symmetries that are integral at `p` -/

local notation "ι" => algebraMap (AInf p O) (Cris p O)
local notation "𝔠" => DeRhamPlus.ofCris p O
local notation "𝔡" => DeRham.ofCris p O
local notation "𝔞" => Cris.dividedPowerIdeal p O

/-- Let `y` and `y'` be points over `Cris`, each with a basis of the fibre of a flat bundle
(`Framed`), that are joined by parallel transport along a path that is constant modulo an ideal `J`
(`IsParallelTransport`). If the two points have the same image under `θ`, then their images over
`B_dR⁺` are parallel modulo `ξ`. -/
theorem _root_.FlatChart.IsParallelTransport.map_ofCris {dim : ℕ} {R : Type} [CommRing R]
    {a : FlatChart n dim p R} {y y' : Framed n R (Cris p O)} {J : Ideal (Cris p O)}
    (h : a.IsParallelTransport y y' J)
    (same : (Cris.theta p O).comp y.x = (Cris.theta p O).comp y'.x) :
    a.IsParallelTransport (y.map 𝔠) (y'.map 𝔠) (.span {fontaineXi p O}) :=
  h.map_of_sub_mem fun i ↦ (DeRhamPlus.ker_theta (Rationalization O)).le <| by
    simpa [sub_eq_zero] using congr(algebraMap O (Rationalization O) ($same (a.coord i))).symm

variable {y : Framed m c.ring (AInf p O)} {g : GL (Fin m) (Rationalization (Cris p O))}

/-- Let `y` be a framed point over `A_inf` whose image under `θ` is congruent to that of `P` modulo
`√p`. Then over `Cris` the point of `P`, with its frame multiplied by some `g`, is the parallel
transport of `y` modulo the ideal `𝔞` with divided powers. -/
theorem exists_isParallelTransport (near : ∀ a, ↑p ∣ (P.value a - fontaineTheta O p (y.x a)) ^ 2) :
    ∃ g : GL (Fin m) (Rationalization (Cris p O)),
    c.bundle.IsParallelTransport (y.map ι) (g • P.y.map ι) 𝔞 :=
  have := Fact.mk e.lt_prime
  ⟨_, c.bundle.isParallelTransport_transport fun a ↦ by
    simpa using Cris.mem_dividedPowerIdeal (a := P.y.x a - y.x a) (by simpa using! near a)⟩

/-- Let `g` be the parallel transport from the point of `P` to `y` over the variant `Cris` of
`A_cris`, modulo its ideal `𝔞` with divided powers, and let `f` be a basis of the lattice of `y`.
Then `g X`, for the basis `X` of `P`, is a basis of the lattice of Fontaine and Laffaille
(`IsPeriodFrame`) for the Frobenius at `y`, the lattice of `y`, and the filtration of `P`. -/
theorem isPeriodFrame_of_isParallelTransport {f} (lattice : c.bundle.IsStandardIn y f ⊤)
    (moved : c.bundle.IsParallelTransport (y.map ι) (g • P.y.map ι) 𝔞) :
    e.hodge.IsPeriodFrame ((c.frobeniusStructure.isocrystal frobenius y).map (ι).rationalize)
      (f.map (ι).rationalize) g (g.map (𝔡).rationalize * P.X) := by
  -- The transport intertwines the isocrystals `b` of the two points.
  have := Fact.mk e.lt_prime
  let b (z) : GL _ (Rationalization (Cris p O)) :=
    (c.frobeniusStructure.isocrystal frobenius z).map (ι).rationalize
  have intertwines : g * b P.y = b y * g.map (Cris.frobenius p O).rationalize :=
    mul_map_isocrystal isFrobeniusLift_frobenius Cris.frobenius_comp_algebraMap moved
  have frame : e.hodge.IsPeriodFrame (b y) g g (g.map (𝔡).rationalize * P.X) := by
    simpa [intertwines] using P.isPeriodFrame.smul (b := b P.y) g
  -- It preserves the lattices: `g = f k` with `k` integral. So `f = g k⁻¹` may replace `g`.
  obtain ⟨k, -, keeps : k.rationalize = (f.map (ι).rationalize)⁻¹ * (g * 1)⟩ :=
    (lattice.map le_rfl).mem_of_isParallelTransport (P.isStandardIn_map ι) (moved.mono le_top)
  simpa [keeps] using frame.mul_rationalize k⁻¹

end

variable {P : c.PeriodPoint L.ring} {P' : c'.PeriodPoint L.ring} {P'' : c''.PeriodPoint L.ring}
  {γ γ' : GL (Fin m) (DeRhamPlus p L.ring)}

/-- **Symmetries that are integral at `p` preserve the lattice.** Let `κ` be such a symmetry
(`integralGroup`), and let the points of `P` and `P'` be the images of the points `ξ` and `ξ κ` of
the tower. Then `κ` has a matrix in `𝒢 = G(ℤ_p)` in the bases `X` and `X'` of the two lattices
(`IsHeckeMatrix`). -/
theorem exists_isHeckeMatrix_of_mem_integralGroup (hκ : κ ∈ T.integralGroup p)
    (under : ξ.IsAbove P.value) (under' : (ξ.translate κ).IsAbove P'.value) :
    ∃ k ∈ 𝒢, P.IsHeckeMatrix κ P' (𝔮 k) := by
  -- The point under `ξ κ` lifts to a Hecke translate `z` of `P` over `A_inf`, with the same
  -- isocrystal.
  obtain ⟨z, lifts, isValue, same, standard⟩ := exists_isValue_of_translatesTo hκ
    (translatesTo_of_isAbove L.ring.subtype_injective under under') P.isStandardIn
  have link := isValue.isHeckeTranslate
  -- As `z` and `P'` lift one point, some `g` transports `P'` to `z` over the period ring.
  obtain ⟨g, moved⟩ := P'.exists_isParallelTransport (y := z) (by simp [← lifts])
  let G := g.map (DeRhamPlus.ofCris p _).rationalize
  -- Over `B_dR⁺` its image `G` is a transport modulo `ξ`, so it is filtered modulo `ξ`.
  have parallel : c'.bundle.IsParallelTransport (z.map (ofAInf p _)) (G • P'.toDeRhamPlus)
      (.span {fontaineXi p _}) := by
    simpa [G] using moved.map_ofCris (RingHom.ext fun a ↦ by simpa using! congr($lifts a))
  have filtered : G ∈ e.hodge.parabolic _ e.hodge.μ (.span {fontaineXi p _}) :=
    mem_filtered_of_isParallelTransport (isStandardIn_of_isHeckeTranslate (link.map _)) parallel
  -- Hence `g X'` and `X` are period frames of one filtered crystal, so `g X' = X k`.
  have := Fact.mk e.lt_prime
  have frame : e.hodge.IsPeriodFrame _ _ 1 _ :=
    (isPeriodFrame_of_isParallelTransport (standard.mono le_top) moved).of_mem_filtered
      (by simpa [G] using filtered)
  obtain ⟨k, hk, matrix⟩ := frame.exists_eq_mul e.isLargeCharacteristic_hodge
    (by simpa [same] using P.isPeriodFrame)
  exact ⟨k, hk, G, _, link.map _, parallel, by rw [DeRham.map_map_algebraMap, matrix]⟩

/-! ### The matrix of a symmetry -/

/-- Base change along a map `f` of valuation rings: if `ξ` lies above `x`, then each scalar multiple
`ξ'` of `f ξ` (`IsMultiple`) lies above `f x`. -/
theorem _root_.HermitianDatum.CongruenceTower.Point.IsAbove.map_ring {S : Subring _}
    {x : S →+* L.ring} (under : ξ.IsAbove x) (f : L.ring →+* L'.ring) {ξ' : T.Point L'}
    (multiple : ξ'.IsMultiple (ξ.map f.rationalize)) : ξ'.IsAbove (f.comp x) := fun a ↦ by
  convert (under.map f.rationalize).multiple multiple.symm a using 2
  simp

/-- The matrix of `ψ` between period points under `ξ` and `ξ ψ` exists. -/
theorem exists_isHeckeMatrix (under : ξ.IsAbove P.value)
    (under' : (ξ.translate ψ).IsAbove P'.value) :
    ∃ γ, P.IsHeckeMatrix ψ P' γ :=
  have ⟨_, _, source, target⟩ := exists_isAbove_functions_sup under under'
  exists_isHeckeMatrix_of_comp_eq source target

namespace IsHeckeMatrix

variable (h : P.IsHeckeMatrix ψ P' γ)
include h

/-- **The matrix of a symmetry does not depend on the choices.** Let `γ` be a matrix of `ψ` from `P`
to `P'`, over the valuation ring of a complete algebraically closed field `L`. Change the bases of
the fibres by `g` and `G`, and transport them modulo `ξ` to points `w` and `z`. If `z` is a Hecke
translate of `w` under some `χ` that agrees with `ψ` away from `p`, then `g X γ = G X'`. -/
theorem mul_eq {g G : GL _ (DeRhamPlus p L.ring)} {χ w z} (link : c.IsHeckeTranslate c' χ w z)
    (source : c.bundle.IsParallelTransport w (g • P.toDeRhamPlus) (.span {fontaineXi p L.ring}))
    (target : c'.bundle.IsParallelTransport z (G • P'.toDeRhamPlus) (.span {fontaineXi p L.ring}))
    (away : ψ.away p = χ.away p := by rfl) :
    𝔢 g * P.X * 𝔢 γ = 𝔢 G * P'.X := by
  -- The translate that defines `γ` follows the transport to `w`.
  obtain ⟨G', _, link', parallel, eq⟩ := h
  rw [← DeRhamPlus.ker_theta L] at source target parallel
  obtain ⟨z', follows : c.IsHeckeTranslate c' ψ w z', moved⟩ :=
    (link'.smul g).exists_isParallelTransport (DeRhamPlus.theta_surjective L) source.symm
  have target' : c'.bundle.IsParallelTransport z' (g • G' • P'.toDeRhamPlus) _ :=
    moved.of_left parallel.smul
  -- Two translates with one value are equal, and then so are the two transports.
  have value : (theta p L.ring L).comp z'.x = (theta p L.ring L).comp z.x :=
    (RingHom.eqModIdeal_iff_comp_eq rfl).1 (target.eqModIdeal.trans target'.eqModIdeal.symm)
  obtain rfl : z' = z := follows.eq_of_comp_eq link value away
  have same : g • G' • P'.toDeRhamPlus = G • P'.toDeRhamPlus := target.unique target'
  obtain rfl : g * G' = G := by simpa [← mul_assoc] using congr(($same).h)
  rw [mul_assoc, eq, map_mul, mul_assoc]

/-- **The cocycle rule.** If `γ`, `γ'`, `δ` are matrices of `ψ`, `ψ'`, `ψ ψ'` between `P`, `P'` and
`P''`, then `δ = γ γ'`. -/
theorem eq_mul (h' : P'.IsHeckeMatrix ψ' P'' γ') {δ} (h'' : P.IsHeckeMatrix (ψ * ψ') P'' δ) :
    δ = γ * γ' := by
  -- Up to inertia, `ψ'` carries the translate of `P` by `ψ` to that by `ψ ψ'`.
  obtain ⟨G, z, link, parallel, eq⟩ := h
  obtain ⟨G'', z'', link'', parallel'', eq''⟩ := h''
  obtain ⟨κ, hκ, across⟩ := link.symm.exists_trans link''
  have matrix : 𝔢 G * P'.X * 𝔢 γ' = 𝔢 G'' * P''.X :=
    h'.mul_eq across parallel parallel'' (by simp [hκ.2])
  rw [← eq, ← eq'', mul_assoc, mul_right_inj, ← map_mul] at matrix
  exact GeneralLinearGroup.map_injective DeRham.algebraMap_injective matrix.symm

/-- The product of matrices of `ψ` and `ψ'` is a matrix of `ψ ψ'`, if `P` and `P''` lie under some
`ξ` and `ξ ψ ψ'`. -/
theorem trans (under : ξ.IsAbove P.value) (h' : P'.IsHeckeMatrix ψ' P'' γ')
    (last : (ξ.translate (ψ * ψ')).IsAbove P''.value) : P.IsHeckeMatrix (ψ * ψ') P'' (γ * γ') := by
  obtain ⟨δ, h''⟩ := exists_isHeckeMatrix under last
  rwa [← h.eq_mul h' h'']

/-- If `γ` is a matrix of `ψ` and `δ` one of `ψ ψ'`, then `γ⁻¹ δ` is a matrix of `ψ'`, provided that
`P'` and `P''` lie under some `ξ` and `ξ ψ'`. -/
theorem inv_mul (under : ξ.IsAbove P'.value) {δ} (h'' : P.IsHeckeMatrix (ψ * ψ') P'' δ)
    (last : (ξ.translate ψ').IsAbove P''.value) : P'.IsHeckeMatrix ψ' P'' (γ⁻¹ * δ) := by
  obtain ⟨γ', h'⟩ := exists_isHeckeMatrix under last
  rwa [h.eq_mul h' h'', inv_mul_cancel_left]

end IsHeckeMatrix

/-! ### The lattices of the translates -/

variable (P ξ) in
/-- The matrices `γ` of the symmetry `ψ` from `P` to all period points under `ξ ψ`, in all charts.
As `ψ` identifies the fibres at `ξ` and `ξ ψ`, the `X γ` are bases of the lattice at `ξ ψ`. -/
def heckeMatrices (ψ : T.Symmetry) : Set (GL (Fin m) (DeRhamPlus p L.ring)) :=
  {γ | ∃ (c' : e.Chart) (P' : c'.PeriodPoint L.ring),
    (ξ.translate ψ).IsAbove P'.value ∧ P.IsHeckeMatrix ψ P' γ}

/-- A change of the basis of `P` by `k`, and of that at `ξ ψ` by `k'`, both in `G(ℤ_p)`, turns the
matrix `γ` into `k⁻¹ γ k'`. -/
theorem mul_mem_heckeMatrices (mem : γ ∈ P.heckeMatrices ξ ψ) (k k') :
    (𝔮 k.1)⁻¹ * γ * 𝔮 (k' : 𝒢).1 ∈ (P.mul k).heckeMatrices ξ ψ :=
  have ⟨_, P', under, G, z, link, parallel, eq⟩ := mem
  ⟨_, P'.mul k', under, G, z, link, parallel, by simp [PeriodPoint.mul, ← mul_assoc, eq]⟩

/-- If `γ` is a matrix of `ψ` from `P`, under `ξ`, to `P'`, and `γ'` is one of `ψ'` from `P'` to a
period point under `ξ ψ ψ'`, then `γ γ'` is one of `ψ ψ'` from `P`. -/
theorem IsHeckeMatrix.mul_mem_heckeMatrices (h : P.IsHeckeMatrix ψ P' γ) (under : ξ.IsAbove P.value)
    (mem : γ' ∈ P'.heckeMatrices (ξ.translate ψ) ψ') : γ * γ' ∈ P.heckeMatrices ξ (ψ * ψ') := by
  obtain ⟨_, P'', last, h'⟩ := mem
  rw [← Point.translate_mul] at last
  exact ⟨_, P'', last, h.trans under h' last⟩

/-- If `P` lies under `ξ`, each symmetry `ψ` has a matrix from `P` to some period point under `ξ ψ`,
because translates of integral points are integral. -/
theorem exists_mem_heckeMatrices (under : ξ.IsAbove P.value) (ψ) :
    ∃ γ, γ ∈ P.heckeMatrices ξ ψ := by
  obtain ⟨c', x, target⟩ := exists_isAbove_translate_of_mem
    L.valuation_natCast_lt_one under ψ
  obtain ⟨P', rfl⟩ := exists_periodPoint (p := p) x
  exact (exists_isHeckeMatrix under target).imp fun _ h ↦ ⟨c', P', target, h⟩

/-- If `ψ⁻¹ ψ'` is integral at `p`, as for `ψ = ψ'`, then matrices of `ψ` and `ψ'` from `P` differ
by a right factor in `G(ℤ_p)`. So the lattice at `ξ ψ` depends only on the coset of `ψ`. -/
theorem exists_eq_mul (mem : γ ∈ P.heckeMatrices ξ ψ) (mem' : γ' ∈ P.heckeMatrices ξ ψ')
    (integral : ψ⁻¹ * ψ' ∈ T.integralGroup p := by simp [one_mem]) : ∃ k ∈ 𝒢, γ' = γ * 𝔮 k := by
  obtain ⟨⟨_, _, under, h⟩, _, P'', under', h'⟩ := And.intro mem mem'
  obtain ⟨k, hk, change⟩ := exists_isHeckeMatrix_of_mem_integralGroup (P' := P'') integral under
    (by simpa [← Point.translate_mul])
  exact ⟨k, hk, h.eq_mul change (by simpa)⟩

/-- Let `a`, `b` be matrices over `ℚ_p` of symmetries `ψ`, `ψ'` from `P`, with `ψ⁻¹ ψ'` integral at
`p`. Then `a⁻¹ b` lies in `G(ℤ_p)`. -/
theorem inv_mul_mem_of_mem_heckeMatrices {a b} (mem : 𝔮 a ∈ P.heckeMatrices ξ ψ)
    (mem' : 𝔮 b ∈ P.heckeMatrices ξ ψ')
    (integral : ψ⁻¹ * ψ' ∈ T.integralGroup p := by simp [one_mem]) : a⁻¹ * b ∈ 𝒢 := by
  obtain ⟨k, hk, eq⟩ := exists_eq_mul mem mem' integral
  obtain rfl : b = a * k :=
    GeneralLinearGroup.map_injective (RingHom.injective _) (eq.trans (map_mul ..).symm)
  rwa [inv_mul_cancel_left]

/-! ### Crystalline frames -/

variable (P ξ) in
/-- The basis `X` of `P` is *crystalline* at `ξ`: it identifies the lattices `ψ_p ℤ_p ^ m`, which
index the Hecke translates of `ξ` at `p`, with the lattices of Fontaine and Laffaille at these
translates. For an abelian scheme, `X` is the basis of the Tate module that the level structure `ξ`
gives. -/
structure IsCrystalline : Prop where
  /-- The point `ξ` of the tower maps to the point of `P`. -/
  under : ξ.IsAbove P.value
  /-- The lattice at `ξ ψ` has the basis `X ψ_p`, for each `ψ` in the isogeny group. -/
  mem_heckeMatrices ⦃ψ : T.Symmetry⦄ :
    ψ ∈ e.isogenyGroup → 𝔮 (e.hodgeComponent ψ) ∈ P.heckeMatrices ξ ψ

/-- Let `a` be a matrix over `ℚ_p` such that `X a ψ_p` is a basis of the lattice at each translate
`ξ ψ`, where `X` is the basis of `P`. Then below each translate `ξ χ` lies a crystalline period
point. Here `ψ` and `χ` run over the isogeny group. -/
theorem exists_isCrystalline_translate {a χ} (hχ : χ ∈ e.isogenyGroup)
    (mem : ∀ ψ ∈ e.isogenyGroup, 𝔮 (a * e.hodgeComponent ψ) ∈ P.heckeMatrices ξ ψ) :
    ∃ (c' : e.Chart) (P' : c'.PeriodPoint L.ring), P'.IsCrystalline (ξ.translate χ) := by
  obtain ⟨c', P', under, link⟩ := mem χ hχ
  refine ⟨c', P', under, fun ψ hψ ↦ ?_⟩
  -- The matrices of `χ` and `χ ψ` are `a χ_p` and `a χ_p ψ_p`, so that of `ψ` is `ψ_p`.
  obtain ⟨c'', P'', last, composite⟩ := mem _ (mul_mem hχ hψ)
  rw [Point.translate_mul] at last
  exact ⟨c'', P'', last, by simpa [mul_assoc] using link.inv_mul under composite last⟩

namespace IsCrystalline

variable (h : P.IsCrystalline ξ)
include h

/-- Base change along a map `f` of valuation rings preserves crystalline frames: `f P` is
crystalline at each scalar multiple `ξ'` of `f ξ` (`IsMultiple`). -/
theorem map (f : L.ring →+* L'.ring) {ξ' : T.Point L'}
    (multiple : ξ'.IsMultiple (ξ.map f.rationalize)) : (P.map f).IsCrystalline ξ' where
  under := by simpa using h.under.map_ring f multiple
  mem_heckeMatrices ψ hψ :=
    have ⟨_, P', under, compares⟩ := h.mem_heckeMatrices hψ
    ⟨_, P'.map f, by simpa using under.map_ring f (multiple.translate ψ),
      by simpa using compares.map f⟩

/-- **Between crystalline frames the matrix of a symmetry in the isogeny group is its component at
`p`** on the noncompact factors. Such a symmetry is integral on the compact factors
(`isogenyGroup`). For `ψ = 1` this says that two crystalline frames at `ξ` correspond under the
identification of the fibres. -/
theorem isHeckeMatrix (hψ : ψ ∈ e.isogenyGroup) (h' : P'.IsCrystalline (ξ.translate ψ)) :
    P.IsHeckeMatrix ψ P' (𝔮 (e.hodgeComponent ψ)) := by
  -- The matrix is some `ψ_p k`. We show `k = 1`.
  set a := e.hodgeComponent
  obtain ⟨γ, link : P.IsHeckeMatrix ψ P' γ⟩ := exists_isHeckeMatrix h.under h'.under
  obtain ⟨k, -, eq : γ = 𝔮 (a ψ) * 𝔮 k⟩ :=
    exists_eq_mul (h.mem_heckeMatrices hψ) ⟨_, P', h'.under, link⟩
  -- Both `ψ_p k χ_p` and `ψ_p χ_p` give the lattice at `ξ ψ χ`, so `k` fixes the coset `χ_p 𝒢`.
  have fixes_translate (χ) (hχ : χ ∈ e.isogenyGroup) : (a χ)⁻¹ * k * a χ ∈ 𝒢 := by
    have direct : 𝔮 (a (ψ * χ)) ∈ P.heckeMatrices ξ (ψ * χ) := h.mem_heckeMatrices (mul_mem hψ hχ)
    have composite : 𝔮 (a ψ * k * a χ) ∈ P.heckeMatrices ξ (ψ * χ) := by
      simpa [eq] using link.mul_mem_heckeMatrices h.under (h'.mem_heckeMatrices hχ)
    simpa [mul_assoc] using inv_mul_mem_of_mem_heckeMatrices direct composite
  -- Each coset `g 𝒢`, for `g` in the identity component, is some `χ_p 𝒢`.
  have fixes (g) (hg : g ∈ e.hodge.identityComponent ℚ_[p]) : g⁻¹ * k * g ∈ 𝒢 := by
    obtain ⟨χ, hχ, near : g⁻¹ * a χ ∈ 𝒢, -⟩ := exists_mul_hodgeComponent_mem
      (ChevalleyLattice.identityComponent_le_classStabilizer (inv_mem hg))
    simpa [mul_assoc] using mul_mem (mul_mem near (fixes_translate χ hχ)) (inv_mem near)
  -- So `k` fixes the sum of all weight spaces, which contains every vector.
  have fixed : ∀ x ∈ e.hodge.weightSpace ℚ_[p] .univ, k.1 *ᵥ x = x :=
    mulVec_eq_self_of_forall_conj_mem (Λ := ⊤) fun g hg ↦ fixes g hg.1
  obtain rfl : k = 1 :=
    Units.ext (ext_iff_mulVec.2 fun x ↦ by simpa using fixed x fun _ ne ↦ (ne trivial).elim)
  simpa [eq] using link

end IsCrystalline

end PeriodPoint

end HermitianDatum.CongruenceTower.DeRhamPrime.Chart
