-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.QuadraticForms.RowenTotalAxialOrthogonality

open scoped BigOperators

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨L, X, hNontrivial, hFaithful, _, hZero, hOne, hTwo, hDiff, hComm,
    hFinite, hGenerates, hAxes, _, hTotal⟩ :=
    D5.S3.QuadraticForms.RowenTotalAxialOrthogonality.result
  let s : Finset ℚ := {0, 1, 2, 3}
  refine ⟨ℚ, Fin 3 → ℚ, inferInstance, inferInstance, inferInstance, L, s, X,
    hNontrivial, hFaithful, hZero, hOne, hTwo, hDiff, hComm, hFinite.countable,
    ?_, hGenerates, hTotal⟩
  intro a ha
  obtain ⟨ha0, haa, hPolynomial⟩ := (hAxes a ha).1
  refine ⟨ha0, haa, ?_⟩
  change Polynomial.aeval (L a) (∏ μ ∈ ({0, 1, 2, 3} : Finset ℚ),
    (Polynomial.X - Polynomial.C μ)) = 0
  rw [Finset.prod_insert (by decide : (0 : ℚ) ∉ ({1, 2, 3} : Finset ℚ)),
    Finset.prod_insert (by decide : (1 : ℚ) ∉ ({2, 3} : Finset ℚ)),
    Finset.prod_insert (by decide : (2 : ℚ) ∉ ({3} : Finset ℚ)),
    Finset.prod_singleton]
  simpa only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, mul_assoc] using hPolynomial
