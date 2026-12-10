-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.QuantumChannels.FlatPairEndpointHomomorphisms

open D5.S3.QuantumChannels.FlatPairEndpointHomomorphisms (FlatPair Majorizes claim result)

private def toTargetPair (x : FlatPair) : VerhagenFlatPair :=
  ⟨x.n, x.d, x.α, x.β⟩

private theorem toTargetMajorizes {x y : FlatPair} (h : Majorizes x y) :
    (toTargetPair x).Majorizes (toTargetPair y) := by
  obtain ⟨⟨E, hTrace⟩, hA, hB⟩ := h
  exact ⟨E, hTrace, hA, hB⟩

theorem wishpool_solution : wishpool_target_prop := by
  have proved := result
  unfold claim at proved
  unfold wishpool_target_prop
  constructor
  · intro a ha z hz hz0
    have endpoints := proved.1 a ha z hz hz0
    constructor
    · intro h
      apply endpoints.1
      intro x y hx hy hxy
      exact h (toTargetPair x) (toTargetPair y) hx hy (toTargetMajorizes hxy)
    · intro h
      apply endpoints.2
      intro x y hx hy hxy
      exact h (toTargetPair x) (toTargetPair y) hx hy (toTargetMajorizes hxy)
  · intro z hz h
    apply proved.2 z hz
    intro x y hx hy hxy
    exact h (toTargetPair x) (toTargetPair y) hx hy (toTargetMajorizes hxy)
