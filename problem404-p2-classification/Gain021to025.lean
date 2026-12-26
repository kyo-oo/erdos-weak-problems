import GainKernel

/-! Exact extra exponents 21 through 25. Each upper bound covers
arbitrary finite increasing lists. The offsets in each application of
certify give a single lower witness for the whole progression. -/

namespace Gain404
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem class_021 : ∀ a, a % 2^22 = 18240 → ExactGain a 21 :=
  certify 18240 21 24
    [1, 3, 5, 8, 9, 10, 12, 13, 15, 19, 20, 21, 22]
    (by decide +kernel) (by decide +kernel)

theorem realizes_021 : Column 21 :=
  ⟨18240, by decide +kernel, class_021⟩

theorem class_022 : ∀ a, a % 2^23 = 18832 → ExactGain a 22 :=
  certify 18832 22 24
    [1, 3, 4, 8, 9, 10, 12, 14, 19, 21]
    (by decide +kernel) (by decide +kernel)

theorem realizes_022 : Column 22 :=
  ⟨18832, by decide +kernel, class_022⟩

theorem class_023 : ∀ a, a % 2^24 = 11288 → ExactGain a 23 :=
  certify 11288 23 24
    [1, 3, 4, 7, 8, 11, 13, 15, 19, 23]
    (by decide +kernel) (by decide +kernel)

theorem realizes_023 : Column 23 :=
  ⟨11288, by decide +kernel, class_023⟩

theorem class_024 : ∀ a, a % 2^25 = 27378 → ExactGain a 24 :=
  certify 27378 24 22
    [1, 3, 6, 8, 11, 12, 14, 15, 16, 21]
    (by decide +kernel) (by decide +kernel)

theorem realizes_024 : Column 24 :=
  ⟨27378, by decide +kernel, class_024⟩

theorem class_025 : ∀ a, a % 2^26 = 18296 → ExactGain a 25 :=
  certify 18296 25 24
    [1, 3, 5, 6, 11, 12, 13, 14, 16, 17, 18, 20, 21, 23]
    (by decide +kernel) (by decide +kernel)

theorem realizes_025 : Column 25 :=
  ⟨18296, by decide +kernel, class_025⟩

theorem band_021 (g : Nat) (lo : 21 ≤ g) (hi : g ≤ 25) : Column g := by
  have hs : g = 21 ∨ g = 22 ∨ g = 23 ∨ g = 24 ∨ g = 25 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact realizes_021
  · exact realizes_022
  · exact realizes_023
  · exact realizes_024
  · exact realizes_025

#print axioms band_021
end Gain404
