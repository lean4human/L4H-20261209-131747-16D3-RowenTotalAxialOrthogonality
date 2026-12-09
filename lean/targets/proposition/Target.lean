import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Set.Countable
import Mathlib.LinearAlgebra.Eigenspace.Basic

open scoped BigOperators

/-- Definition 2.1(3). The product of the indicated linear factors annihilates left multiplication. -/
def RowenAxial.IsAxis {F A : Type} [Field F] [AddCommGroup A] [Module F A]
    (L : A →ₗ[F] Module.End F A) (s : Finset F) (a : A) : Prop :=
  a ≠ 0 ∧ L a a = a ∧
    Polynomial.aeval (L a) (∏ μ ∈ s, (Polynomial.X - Polynomial.C μ)) = 0

/-- Definition 2.1(5). Generation is by multiplication and linear combinations. -/
def RowenAxial.Generates {F A : Type} [Field F] [AddCommGroup A] [Module F A]
    (L : A →ₗ[F] Module.End F A) (X : Set A) : Prop :=
  ∀ B : Submodule F A, X ⊆ B → (∀ x ∈ B, ∀ y ∈ B, L x y ∈ B) → B = ⊤

/-- Definition 3.4. The transfer rule is oriented as in the paper. -/
def RowenAxial.IsOrthogonality {F A : Type} [Field F] [AddCommGroup A] [Module F A]
    (L : A →ₗ[F] Module.End F A) (s : Finset F) (X : Set A) (R : A → A → Prop) : Prop :=
  (∀ a ∈ X, ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν →
    ∀ x ∈ Module.End.eigenspace (L a) μ, ∀ y ∈ Module.End.eigenspace (L a) ν, R x y) ∧
  (∀ x y, R x y ↔ R y x) ∧
  (∀ (n : ℕ) (x : Fin n → A) (t : Fin n → F) (w : A),
    (∀ i, R (x i) w) → R (∑ i, t i • x i) w) ∧
  (∀ u y v, R u (L y v) → R (L y u) v)

/-- Definitions 3.4–3.6. The least orthogonality relation is the intersection of all of them. -/
def RowenAxial.canonicalRadical {F A : Type} [Field F] [AddCommGroup A] [Module F A]
    (L : A →ₗ[F] Module.End F A) (s : Finset F) (X : Set A) : Set A :=
  {x | ∀ y, ∀ R : A → A → Prop, RowenAxial.IsOrthogonality L s X R → R x y}

/-- Rowen, The Axial Radical, arXiv:2611.29405v1, Question 5.1(3). -/
def wishpool_target_prop : Prop :=
  ∃ (F A : Type) (field : Field F) (group : AddCommGroup A),
    letI := field
    letI := group
    ∃ algebraModule : Module F A,
      letI := algebraModule
      ∃ (L : A →ₗ[F] Module.End F A) (s : Finset F) (X : Set A),
        Nontrivial A ∧ FaithfulSMul F A ∧ 0 ∈ s ∧ 1 ∈ s ∧ IsUnit (2 : F) ∧
        (∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν)) ∧
        (∀ x y, L x y = L y x) ∧ X.Countable ∧
        (∀ a ∈ X, RowenAxial.IsAxis L s a) ∧ RowenAxial.Generates L X ∧
        RowenAxial.canonicalRadical L s X = Set.univ
