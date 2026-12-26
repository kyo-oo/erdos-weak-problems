import GainKernel

/-! Exact extra exponents 16 through 20. Each upper bound covers
arbitrary finite increasing lists. The offsets in each application of
certify give a single lower witness for the whole progression. -/

namespace Gain404
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem class_016 : ∀ a, a % 2^17 = 834 → ExactGain a 16 :=
  certify 834 16 18
    [1, 3, 4, 5, 9, 12, 14]
    (by decide +kernel) (by decide +kernel)

theorem realizes_016 : Column 16 :=
  ⟨834, by decide +kernel, class_016⟩

theorem class_017 : ∀ a, a % 2^18 = 8056 → ExactGain a 17 :=
  certify 8056 17 16
    [1, 3, 5, 6, 8, 9, 10, 15]
    (by decide +kernel) (by decide +kernel)

theorem realizes_017 : Column 17 :=
  ⟨8056, by decide +kernel, class_017⟩

theorem class_018 : ∀ a, a % 2^19 = 10008 → ExactGain a 18 :=
  certify 10008 18 20
    [1, 3, 4, 7, 8, 9, 10, 14, 16]
    (by decide +kernel) (by decide +kernel)

theorem realizes_018 : Column 18 :=
  ⟨10008, by decide +kernel, class_018⟩

theorem class_019 : ∀ a, a % 2^20 = 2034 → ExactGain a 19 :=
  certify 2034 19 14
    [1, 3, 7, 8, 10, 11, 13]
    (by decide +kernel) (by decide +kernel)

theorem realizes_019 : Column 19 :=
  ⟨2034, by decide +kernel, class_019⟩

theorem class_020 : ∀ a, a % 2^21 = 3650 → ExactGain a 20 :=
  certify 3650 20 22
    [1, 3, 4, 5, 9, 13, 17, 18, 19, 20]
    (by decide +kernel) (by decide +kernel)

theorem realizes_020 : Column 20 :=
  ⟨3650, by decide +kernel, class_020⟩

theorem band_016 (g : Nat) (lo : 16 ≤ g) (hi : g ≤ 20) : Column g := by
  have hs : g = 16 ∨ g = 17 ∨ g = 18 ∨ g = 19 ∨ g = 20 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact realizes_016
  · exact realizes_017
  · exact realizes_018
  · exact realizes_019
  · exact realizes_020

#print axioms band_016
end Gain404
