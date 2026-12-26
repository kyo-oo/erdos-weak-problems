import GainKernel

/-! Exact extra exponents 11 through 15. Each upper bound covers
arbitrary finite increasing lists. The offsets in each application of
certify give a single lower witness for the whole progression. -/

namespace Gain404
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem class_011 : ∀ a, a % 2^12 = 1560 → ExactGain a 11 :=
  certify 1560 11 12
    [1, 3, 4, 7, 8]
    (by decide +kernel) (by decide +kernel)

theorem realizes_011 : Column 11 :=
  ⟨1560, by decide +kernel, class_011⟩

theorem class_012 : ∀ a, a % 2^13 = 386 → ExactGain a 12 :=
  certify 386 12 14
    [1, 3, 4, 5, 9, 11]
    (by decide +kernel) (by decide +kernel)

theorem realizes_012 : Column 12 :=
  ⟨386, by decide +kernel, class_012⟩

theorem class_013 : ∀ a, a % 2^14 = 4984 → ExactGain a 13 :=
  certify 4984 13 12
    [1, 3, 5, 6, 8]
    (by decide +kernel) (by decide +kernel)

theorem realizes_013 : Column 13 :=
  ⟨4984, by decide +kernel, class_013⟩

theorem class_014 : ∀ a, a % 2^15 = 320 → ExactGain a 14 :=
  certify 320 14 16
    [1, 3, 5, 8, 9, 10, 13, 14]
    (by decide +kernel) (by decide +kernel)

theorem realizes_014 : Column 14 :=
  ⟨320, by decide +kernel, class_014⟩

theorem class_015 : ∀ a, a % 2^16 = 1816 → ExactGain a 15 :=
  certify 1816 15 16
    [1, 3, 4, 7, 8, 9, 10, 15]
    (by decide +kernel) (by decide +kernel)

theorem realizes_015 : Column 15 :=
  ⟨1816, by decide +kernel, class_015⟩

theorem band_011 (g : Nat) (lo : 11 ≤ g) (hi : g ≤ 15) : Column g := by
  have hs : g = 11 ∨ g = 12 ∨ g = 13 ∨ g = 14 ∨ g = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact realizes_011
  · exact realizes_012
  · exact realizes_013
  · exact realizes_014
  · exact realizes_015

#print axioms band_011
end Gain404
