import Mathlib

open Matrix
open scoped BigOperators ComplexOrder

/-- A finite pair of rank-at-most-one block decompositions, as in Eqs. (30)–(31).
The empty decomposition also represents the zero pair. -/
structure VerhagenFlatPair where
  n : ℕ
  d : Fin n → ℕ
  α : (i : Fin n) → Fin (d i) → ℂ
  β : (i : Fin n) → Fin (d i) → ℂ

abbrev VerhagenFlatPair.Index (x : VerhagenFlatPair) :=
  Σ i : Fin x.n, Fin (x.d i)

noncomputable def VerhagenFlatPair.A (x : VerhagenFlatPair) :
    Matrix x.Index x.Index ℂ :=
  blockDiagonal' fun i => vecMulVec (x.α i) (star (x.α i))

noncomputable def VerhagenFlatPair.B (x : VerhagenFlatPair) :
    Matrix x.Index x.Index ℂ :=
  blockDiagonal' fun i => vecMulVec (x.β i) (star (x.β i))

/-- Eqs. (33)–(34) on each block. -/
def VerhagenFlatPair.IsEverywhereOverlapping (x : VerhagenFlatPair) : Prop :=
  ∀ i, star (x.α i) ⬝ᵥ x.β i ≠ 0 ∨ (x.α i = 0 ∧ x.β i = 0)

noncomputable def VerhagenFlatPair.p (x : VerhagenFlatPair) (i : Fin x.n) : ℝ :=
  (star (x.α i) ⬝ᵥ x.α i).re

noncomputable def VerhagenFlatPair.q (x : VerhagenFlatPair) (i : Fin x.n) : ℝ :=
  (star (x.β i) ⬝ᵥ x.β i).re

noncomputable def VerhagenFlatPair.overlapSq (x : VerhagenFlatPair) (i : Fin x.n) : ℝ :=
  Complex.normSq (star (x.α i) ⬝ᵥ x.β i) / (x.p i * x.q i)

/-- A single completely positive, trace-preserving linear map acts on both matrices. -/
def VerhagenFlatPair.Majorizes (x y : VerhagenFlatPair) : Prop :=
  ∃ E : CompletelyPositiveMap (CStarMatrix x.Index x.Index ℂ)
      (CStarMatrix y.Index y.Index ℂ),
    (∀ R, Matrix.trace (E R) = Matrix.trace R) ∧
      E (CStarMatrix.ofMatrix x.A) = CStarMatrix.ofMatrix y.A ∧
      E (CStarMatrix.ofMatrix x.B) = CStarMatrix.ofMatrix y.B

/-- Eq. (84), with a zero contribution from the zero blocks. -/
noncomputable def VerhagenFlatPair.Phi (a z : ℝ) (x : VerhagenFlatPair) : ℝ :=
  ∑ i, if star (x.α i) ⬝ᵥ x.β i = 0 then 0 else
    x.p i ^ a * x.q i ^ (1 - a) * x.overlapSq i ^ z

/-- Eq. (85), with value zero on the zero pair. -/
noncomputable def VerhagenFlatPair.PhiT (z : ℝ) (x : VerhagenFlatPair) : ℝ :=
  Finset.univ.fold max 0 fun i => if star (x.α i) ⬝ᵥ x.β i = 0 then 0 else x.overlapSq i ^ z

def VerhagenFlatPair.IsMonotone (Φ : VerhagenFlatPair → ℝ) : Prop :=
  ∀ x y : VerhagenFlatPair, x.IsEverywhereOverlapping → y.IsEverywhereOverlapping →
    x.Majorizes y → Φ y ≤ Φ x

def VerhagenFlatPair.IsMonotoneOp (Φ : VerhagenFlatPair → ℝ) : Prop :=
  ∀ x y : VerhagenFlatPair, x.IsEverywhereOverlapping → y.IsEverywhereOverlapping →
    x.Majorizes y → Φ x ≤ Φ y

/-- The pointwise failure of monotonicity suggested in Remark 15.
The real endpoints at z = 0 give trace maps. -/
def wishpool_target_prop : Prop :=
  (∀ a : ℝ, (a = 0 ∨ a = 1) → ∀ z : ℝ, z < 1 → z ≠ 0 →
    ¬ VerhagenFlatPair.IsMonotone (VerhagenFlatPair.Phi a z) ∧
      ¬ VerhagenFlatPair.IsMonotoneOp (VerhagenFlatPair.Phi a z)) ∧
  ∀ z : ℝ, z < 0 → ¬ VerhagenFlatPair.IsMonotone (VerhagenFlatPair.PhiT z)
