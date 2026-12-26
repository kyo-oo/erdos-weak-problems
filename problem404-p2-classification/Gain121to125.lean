import GainKernel

/-! Exact extra exponents 121 through 125. Each upper bound covers
arbitrary finite increasing lists. The offsets in each application of
certify give a single lower witness for the whole progression. -/

namespace Gain404
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem class_121 : ∀ a, a % 2^122 = 41990 → ExactGain a 121 :=
  certify 41990 121 122
    [1, 2, 4, 5, 9, 11, 14, 16, 20, 21, 23, 26, 27, 30, 31, 32, 34, 36, 37, 39, 40, 41, 46, 48, 49, 50, 51, 53, 54, 57, 58, 59, 61, 62, 64, 65, 66, 67, 69, 70, 73, 74, 76, 78, 81, 83, 84, 85, 87, 88, 89, 92, 93, 94, 96, 98, 101, 102, 103, 105, 106, 108, 109, 115, 117, 120]
    (by decide +kernel) (by decide +kernel)

theorem realizes_121 : Column 121 :=
  ⟨41990, by decide +kernel, class_121⟩

theorem class_122 : ∀ a, a % 2^123 = 43110 → ExactGain a 122 :=
  certify 43110 122 122
    [1, 2, 4, 5, 6, 7, 13, 14, 17, 19, 27, 28, 36, 40, 41, 45, 50, 51, 53, 55, 56, 60, 61, 62, 63, 64, 66, 69, 75, 77, 81, 84, 86, 87, 88, 90, 91, 92, 93, 96, 97, 98, 101, 102, 108, 109, 112, 116, 117, 118]
    (by decide +kernel) (by decide +kernel)

theorem realizes_122 : Column 122 :=
  ⟨43110, by decide +kernel, class_122⟩

theorem class_123 : ∀ a, a % 2^124 = 32770 → ExactGain a 123 :=
  certify 32770 123 126
    [1, 3, 4, 5, 9, 10, 13, 15, 17, 18, 20, 23, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 43, 44, 45, 47, 48, 49, 50, 52, 56, 60, 62, 63, 64, 66, 68, 69, 70, 72, 74, 75, 77, 78, 79, 84, 86, 87, 88, 89, 90, 91, 92, 96, 97, 98, 100, 101, 103, 105, 106, 109, 113, 117, 118, 119, 120, 121, 125]
    (by decide +kernel) (by decide +kernel)

theorem realizes_123 : Column 123 :=
  ⟨32770, by decide +kernel, class_123⟩

theorem class_124 : ∀ a, a % 2^125 = 21266 → ExactGain a 124 :=
  certify 21266 124 126
    [1, 3, 7, 9, 10, 13, 14, 19, 21, 23, 24, 27, 30, 33, 35, 36, 39, 40, 43, 45, 48, 49, 50, 52, 54, 61, 62, 63, 64, 65, 66, 71, 72, 75, 76, 78, 79, 82, 83, 86, 87, 88, 90, 94, 96, 97, 100, 101, 102, 106, 108, 113, 118, 119, 120, 122, 124]
    (by decide +kernel) (by decide +kernel)

theorem realizes_124 : Column 124 :=
  ⟨21266, by decide +kernel, class_124⟩

theorem class_125 : ∀ a, a % 2^126 = 19750 → ExactGain a 125 :=
  certify 19750 125 126
    [1, 2, 4, 5, 8, 11, 12, 15, 16, 18, 19, 20, 21, 24, 33, 34, 36, 37, 39, 40, 42, 44, 48, 49, 50, 52, 53, 54, 55, 56, 61, 62, 63, 67, 68, 70, 73, 74, 75, 79, 81, 82, 84, 88, 90, 91, 92, 93, 96, 98, 100, 103, 104, 105, 109, 112, 115, 117, 118, 119, 120, 122]
    (by decide +kernel) (by decide +kernel)

theorem realizes_125 : Column 125 :=
  ⟨19750, by decide +kernel, class_125⟩

theorem band_121 (g : Nat) (lo : 121 ≤ g) (hi : g ≤ 125) : Column g := by
  have hs : g = 121 ∨ g = 122 ∨ g = 123 ∨ g = 124 ∨ g = 125 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact realizes_121
  · exact realizes_122
  · exact realizes_123
  · exact realizes_124
  · exact realizes_125

#print axioms band_121
end Gain404
