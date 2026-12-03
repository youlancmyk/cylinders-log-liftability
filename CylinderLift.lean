import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.KrullDimension

/-!
# Cylinder => log lift: a conditional formalization
Lean 4.19.0 / mathlib v4.19.0. In a matching mathlib project:
    lake env lean CylinderLift.lean

The final theorem takes an explicit input `G : GeometricInputs p x`.
Read it with `#print GeometricInputs`. This file checks the deduction FROM
those inputs. It does not supply their geometric constructions.
A point modification is described by its map, its centre, the isomorphism
off the centre, and its scheme-theoretic exceptional fibre.

The marked-model definition uses the surface criterion for a relative SNC
divisor: smooth relative curves on a smooth relative surface, transverse
pair intersections (smooth of relative dimension zero), no triple points.
The equivalence with an étale-coordinate definition is not proved here.
We work conditionally on the construction inputs for the fixed target; no
del Pezzo classification or Picard-number calculation is a Lean dependency.

Mathematical references for the inputs:
* Resolution away from the open: Stacks Project, Tag 0C5H.
* Pointed curve lifting and lifting a point blowup: Arvidsson--Bernasconi--Lacini,
  doi:10.1112/S0010437X22007394, Proposition 2.9 and the proof of Lemma 3.1.
* The log-liftability convention and question: arXiv:2611.12341, sections 1--2.
-/

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace CylinderLift

universe u

abbrev SpecR (R : Type u) [CommRing R] := Spec (CommRingCat.of R)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Projective space over an affine base, with its structure morphism. -/
def projectiveSpaceMap (R : Type u) [CommRing R] (n : ℕ) :
    Proj (MvPolynomial.homogeneousSubmodule (Fin (n+1)) R) ⟶ SpecR R :=
  Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R _))

def ProjectiveOver {R : Type u} [CommRing R] {Y : Scheme.{u}} (a : Y ⟶ SpecR R) : Prop :=
  ∃ (n : ℕ) (i : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n+1)) R)),
    IsClosedImmersion i ∧ i ≫ projectiveSpaceMap R n = a

variable {k : Type u} [Field k]

/-- The original geometric cylinder, including its map over the ground field. -/
structure Cylinder {X : Scheme.{u}} (x : X ⟶ SpecR k) where
  Z : Scheme.{u}
  z : Z ⟶ SpecR k
  affine : IsAffine Z
  integral : AlgebraicGeometry.IsIntegral Z
  finiteType : LocallyOfFiniteType z
  curve : topologicalKrullDim Z = 1
  j : AffineSpace (Fin 1) Z ⟶ X
  openImm : IsOpenImmersion j
  dense : DenseRange j.base
  overBase : j ≫ x = (AffineSpace (Fin 1) Z ↘ Z) ≫ z

/-- Generic points of irreducible curves on an integral Jacobson surface. -/
def curvePoints (Y : Scheme.{u}) : Set Y :=
  {q | ¬IsClosed ({q} : Set Y) ∧ closure ({q} : Set Y) ≠ Set.univ}

def exceptional {Y X : Scheme.{u}} (f : Y ⟶ X) : Set Y :=
  {q | q ∈ curvePoints Y ∧ IsClosed ({f.base q} : Set X)}

/-- An injective restriction to an open in a Jacobson space cannot send a
nonclosed point of that open to a point closed in the target. -/
theorem closed_of_closed_image_on_open {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [JacobsonSpace A]
    {f : A → B} (hf : Continuous f) {V : Set A} (hV : IsOpen V)
    (hinj : Set.InjOn f V) {q : A} (hq : q ∈ V)
    (hclosed : IsClosed ({f q} : Set B)) : IsClosed ({q} : Set A) := by
  apply isClosed_singleton_of_isLocallyClosed_singleton
  refine ⟨V, f ⁻¹' {f q}, hV, hclosed.preimage hf, ?_⟩
  ext y
  constructor
  · rintro rfl
    exact ⟨hq, rfl⟩
  · rintro ⟨hy, heq⟩
    exact hinj hy hq heq

/-- A smooth projective compactification with the open chart explicitly marked. -/
structure Compactification {U : Scheme.{u}} (a : U ⟶ SpecR k) where
  Y : Scheme.{u}
  y : Y ⟶ SpecR k
  smooth : IsSmoothOfRelativeDimension 2 y
  projective : ProjectiveOver y
  integral : AlgebraicGeometry.IsIntegral Y
  jacobson : JacobsonSpace Y
  i : U ⟶ Y
  openImm : IsOpenImmersion i
  dense : DenseRange i.base
  overBase : i ≫ y = a

def boundary {U : Scheme.{u}} {a : U ⟶ SpecR k} (P : Compactification a) : Set P.Y :=
  {q | q ∈ curvePoints P.Y ∧ q ∉ Set.range P.i.base}

theorem exceptional_subset_boundary {U X : Scheme.{u}} {a : U ⟶ SpecR k}
    (P : Compactification a) {j : U ⟶ X} [IsOpenImmersion j]
    (f : P.Y ⟶ X) (agree : P.i ≫ f = j) : exceptional f ⊆ boundary P := by
  letI := P.jacobson
  letI := P.openImm
  have hinj : Set.InjOn f.base (Set.range P.i.base) := by
    rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ h
    have h' : (P.i ≫ f).base b = (P.i ≫ f).base c := h
    rw [agree] at h'
    exact congrArg (fun t => P.i.base t) (j.isOpenEmbedding.injective h')
  intro q hq
  refine ⟨hq.1, fun hmem => hq.1.1 ?_⟩
  exact closed_of_closed_image_on_open f.base.hom.continuous
    P.i.isOpenEmbedding.isOpen_range hinj hmem hq.2

def residueMap (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] :
    SpecR k ⟶ SpecR (WittVector p k) :=
  Spec.map (CommRingCat.ofHom WittVector.constantCoeff)

variable (p : ℕ) [Fact p.Prime]

/-- A smooth projective Witt model with an identified special fibre over k. -/
structure Model {Y : Scheme.{u}} (y : Y ⟶ SpecR k) where
  total : Scheme.{u}
  map : total ⟶ SpecR (WittVector p k)
  smooth : IsSmoothOfRelativeDimension 2 map
  projective : ProjectiveOver map
  fibre : Y ≅ pullback map (residueMap p k)
  overBase : fibre.hom ≫ pullback.snd _ _ = y

variable {p}
def Model.specialMap {Y : Scheme.{u}} {y : Y ⟶ SpecR k} (M : Model p y) : Y ⟶ M.total :=
  M.fibre.hom ≫ pullback.fst _ _

/-- A lifted branch is a closed smooth relative curve. Its special fibre is
smooth, hence reduced, and its support is the closure of the specified point. -/
structure Branch {Y : Scheme.{u}} {y : Y ⟶ SpecR k} (M : Model p y) (q : Y) where
  total : Scheme.{u}
  inc : total ⟶ M.total
  closedImm : IsClosedImmersion inc
  smooth : IsSmoothOfRelativeDimension 1 (inc ≫ M.map)
  support : M.specialMap.base ⁻¹' Set.range inc.base = closure ({q} : Set Y)

structure Markings {Y : Scheme.{u}} {y : Y ⟶ SpecR k} (M : Model p y) (D : Set Y) where
  finite : D.Finite
  branch : (q : D) → Branch M q.val
  transverse : ∀ (b c : D), b ≠ c →
    IsSmoothOfRelativeDimension 0
      (pullback.fst (branch b).inc (branch c).inc ≫ (branch b).inc ≫ M.map)
  noTriple : ∀ (b c d : D), b ≠ c → b ≠ d → c ≠ d → ∀ t : M.total,
    t ∈ Set.range (branch b).inc.base → t ∈ Set.range (branch c).inc.base →
    t ∉ Set.range (branch d).inc.base

def PairLifts {Y : Scheme.{u}} (y : Y ⟶ SpecR k) (D : Set Y) : Prop :=
  ∃ M : Model p y, Nonempty (Markings M D)

theorem pairLifts_subset {Y : Scheme.{u}} {y : Y ⟶ SpecR k} {D E : Set Y}
    (h : PairLifts (p := p) y D) (sub : E ⊆ D) : PairLifts (p := p) y E := by
  obtain ⟨M, ⟨L⟩⟩ := h
  let embed : E → D := fun z => ⟨z.val, sub z.property⟩
  have inj : Function.Injective embed := fun _ _ eq => Subtype.ext (congrArg (fun z : D => z.val) eq)
  exact ⟨M, ⟨{
    finite := L.finite.subset sub
    branch := fun z => L.branch (embed z)
    transverse := fun b c bc => L.transverse _ _ (fun eq => bc (inj eq))
    noTriple := fun b c d bc bd cd => L.noTriple _ _ _
      (fun eq => bc (inj eq)) (fun eq => bd (inj eq)) (fun eq => cd (inj eq))
  }⟩⟩

def Birational {Y X : Scheme.{u}} (f : Y ⟶ X) : Prop :=
  ∃ (V : Scheme.{u}) (i : V ⟶ Y), IsOpenImmersion i ∧ DenseRange i.base ∧
    IsOpenImmersion (i ≫ f) ∧ DenseRange (i ≫ f).base

variable (p) in
def LogLiftable {X : Scheme.{u}} (x : X ⟶ SpecR k) : Prop :=
  ∃ (Y : Scheme.{u}) (y : Y ⟶ SpecR k) (f : Y ⟶ X),
    AlgebraicGeometry.IsIntegral Y ∧ IsSmoothOfRelativeDimension 2 y ∧ ProjectiveOver y ∧
      IsProper f ∧ Birational f ∧ f ≫ x = y ∧ PairLifts (p := p) y (exceptional f)

/-- A finite tower of steps, including a tower of length zero. -/
inductive Tower {A : Type*} (step : A → A → Prop) (start : A) : A → Prop where
  | nil : Tower step start start
  | next {b c : A} : Tower step start b → step b c → Tower step start c

theorem Tower.propagate {A : Type*} {step : A → A → Prop} {a b : A} {P : A → Prop}
    (tower : Tower step a b) (ha : P a) (preserve : ∀ v w, step v w → P v → P w) : P b := by
  induction tower with
  | nil => exact ha
  | next _ stepBC ih => exact preserve _ _ stepBC ih

abbrev chartMap {X : Scheme.{u}} {x : X ⟶ SpecR k} (c : Cylinder x) :=
  (AffineSpace (Fin 1) c.Z ↘ c.Z) ≫ c.z

/-- The point modifications used in the tower, described on smooth surfaces.
The centre is a closed k-point in the boundary, the map is an isomorphism
off it, and its scheme-theoretic fibre there is a projective line over k. -/
def PointStep {U : Scheme.{u}} {a : U ⟶ SpecR k} (P Q : Compactification a) : Prop :=
  ∃ (g : Q.Y ⟶ P.Y) (centre : SpecR k ⟶ P.Y) (V : P.Y.Opens),
    IsProper g ∧ Q.i ≫ g = P.i ∧ g ≫ P.y = Q.y ∧
    IsClosedImmersion centre ∧ centre ≫ P.y = 𝟙 _ ∧
    (V : Set P.Y) = (Set.range centre.base)ᶜ ∧ Set.range P.i.base ⊆ V ∧
    IsIso (pullback.snd g V.ι) ∧
    ∃ e : pullback g centre ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin (1+1)) k),
      e.hom ≫ projectiveSpaceMap k 1 = pullback.snd g centre

/-- Outstanding geometry. The mathematical starting model is P¹ times the
completed base curve. The resolution input concerns only k-schemes:
it contains no Witt ring, lifting condition or non-cylindricity assumption.
The last input concerns one point modification, never a whole resolution. -/
structure GeometricInputs (p : ℕ) [Fact p.Prime] {X : Scheme.{u}} (x : X ⟶ SpecR k) : Prop where
  start : ∀ c : Cylinder x, ∃ P : Compactification (chartMap c),
    PairLifts (p := p) P.y (boundary P)
  resolve : ∀ (c : Cylinder x) (P : Compactification (chartMap c)),
    ∃ (Q : Compactification (chartMap c)) (f : Q.Y ⟶ X),
      Tower PointStep P Q ∧ IsProper f ∧ Q.i ≫ f = c.j ∧ f ≫ x = Q.y
  liftStep : ∀ (c : Cylinder x) (P Q : Compactification (chartMap c)),
    PointStep P Q → PairLifts (p := p) P.y (boundary P) → PairLifts (p := p) Q.y (boundary Q)

theorem lift_of_cylinder {X : Scheme.{u}} {x : X ⟶ SpecR k}
    (G : GeometricInputs p x) (c : Cylinder x) : LogLiftable p x := by
  obtain ⟨P, hP⟩ := G.start c
  obtain ⟨Q, f, tower, proper, agree, overK⟩ := G.resolve c P
  have hQ := tower.propagate hP (G.liftStep c)
  letI := c.openImm
  have bir : Birational f := by
    refine ⟨_, Q.i, Q.openImm, Q.dense, ?_, ?_⟩
    · rw [agree]
      exact c.openImm
    · rw [agree]
      exact c.dense
  exact ⟨Q.Y, Q.y, f, Q.integral, Q.smooth, Q.projective, proper, bir, overK,
    pairLifts_subset hQ (exceptional_subset_boundary Q f agree)⟩

theorem no_cylinder_of_not_logLiftable {X : Scheme.{u}} {x : X ⟶ SpecR k}
    (G : GeometricInputs p x) (h : ¬ LogLiftable p x) : ¬ Nonempty (Cylinder x) := by
  rintro ⟨c⟩
  exact h (lift_of_cylinder G c)

#print GeometricInputs
#check @no_cylinder_of_not_logLiftable
#print axioms no_cylinder_of_not_logLiftable
end CylinderLift
