import GainKernel

/-! Exact extra exponents 116 through 120. Each upper bound covers
arbitrary finite increasing lists. The offsets in each application of
certify give a single lower witness for the whole progression. -/

namespace Gain404
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem class_116 : ∀ a, a % 2^117 = 35022 → ExactGain a 116 :=
  certify 35022 116 114
    [1, 3, 8, 9, 11, 12, 14, 15, 18, 20, 22, 25, 27, 28, 30, 33, 34, 36, 37, 38, 39, 40, 41, 44, 46, 47, 48, 53, 55, 56, 59, 60, 62, 64, 67, 68, 69, 72, 74, 78, 79, 80, 82, 87, 88, 89, 90, 91, 93, 94, 95, 98, 99, 100, 102, 103, 106, 107, 108, 110, 111, 113]
    (by decide +kernel) (by decide +kernel)

theorem realizes_116 : Column 116 :=
  ⟨35022, by decide +kernel, class_116⟩

theorem class_117 : ∀ a, a % 2^118 = 18024 → ExactGain a 117 :=
  certify 18024 117 120
    [1, 3, 4, 6, 9, 10, 15, 16, 17, 18, 21, 23, 24, 25, 26, 27, 31, 32, 33, 34, 35, 37, 38, 40, 45, 48, 51, 52, 53, 54, 55, 57, 59, 60, 62, 63, 72, 73, 75, 76, 78, 81, 83, 84, 86, 88, 89, 90, 93, 94, 95, 97, 98, 101, 102, 104, 105, 108, 109, 110, 111, 115, 116, 118]
    (by decide +kernel) (by decide +kernel)

theorem realizes_117 : Column 117 :=
  ⟨18024, by decide +kernel, class_117⟩

theorem class_118 : ∀ a, a % 2^119 = 43790 → ExactGain a 118 :=
  certify 43790 118 118
    [1, 3, 8, 9, 11, 12, 17, 21, 22, 23, 24, 25, 29, 30, 31, 34, 35, 37, 38, 40, 41, 42, 43, 44, 45, 48, 49, 50, 52, 53, 55, 57, 61, 64, 66, 67, 69, 72, 73, 74, 75, 76, 77, 79, 85, 86, 87, 88, 89, 90, 93, 94, 95, 97, 98, 102, 103, 104, 105, 106, 107, 108, 109, 110, 113, 114]
    (by decide +kernel) (by decide +kernel)

theorem realizes_118 : Column 118 :=
  ⟨43790, by decide +kernel, class_118⟩

theorem class_119 : ∀ a, a % 2^120 = 6150 → ExactGain a 119 :=
  certify 6150 119 122
    [1, 2, 7, 8, 9, 14, 15, 17, 21, 22, 25, 28, 29, 31, 33, 38, 39, 41, 42, 44, 49, 51, 54, 55, 58, 59, 60, 61, 66, 67, 68, 71, 72, 73, 74, 77, 79, 82, 83, 86, 88, 89, 91, 93, 95, 96, 97, 100, 101, 105, 109, 110, 113, 114, 115, 116, 118, 119]
    (by decide +kernel) (by decide +kernel)

theorem realizes_119 : Column 119 :=
  ⟨6150, by decide +kernel, class_119⟩

theorem class_120 : ∀ a, a % 2^121 = 42398 → ExactGain a 120 :=
  certify 42398 120 118
    [1, 3, 4, 5, 7, 8, 9, 10, 11, 14, 15, 20, 25, 27, 30, 32, 33, 35, 37, 38, 39, 40, 42, 43, 44, 45, 46, 48, 49, 50, 53, 54, 56, 57, 60, 61, 64, 66, 67, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 85, 87, 88, 89, 92, 93, 94, 97, 100, 101, 102, 103, 104, 106, 108, 110, 111, 112, 114]
    (by decide +kernel) (by decide +kernel)

theorem realizes_120 : Column 120 :=
  ⟨42398, by decide +kernel, class_120⟩

theorem band_116 (g : Nat) (lo : 116 ≤ g) (hi : g ≤ 120) : Column g := by
  have hs : g = 116 ∨ g = 117 ∨ g = 118 ∨ g = 119 ∨ g = 120 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact realizes_116
  · exact realizes_117
  · exact realizes_118
  · exact realizes_119
  · exact realizes_120

#print axioms band_116
end Gain404
