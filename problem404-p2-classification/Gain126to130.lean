import GainKernel

/-! Exact extra exponents 126 through 130. Each upper bound covers
arbitrary finite increasing lists. The offsets in each application of
certify give a single lower witness for the whole progression. -/

namespace Gain404
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem class_126 : ∀ a, a % 2^127 = 43648 → ExactGain a 126 :=
  certify 43648 126 128
    [1, 3, 5, 9, 10, 13, 15, 16, 20, 21, 24, 25, 26, 29, 30, 31, 34, 35, 37, 39, 43, 44, 46, 55, 56, 62, 63, 65, 67, 68, 69, 70, 71, 75, 77, 78, 83, 84, 85, 86, 87, 91, 94, 96, 99, 103, 104, 108, 110, 111, 113, 114, 115, 117, 120, 123, 124]
    (by decide +kernel) (by decide +kernel)

theorem realizes_126 : Column 126 :=
  ⟨43648, by decide +kernel, class_126⟩

theorem class_127 : ∀ a, a % 2^128 = 27264 → ExactGain a 127 :=
  certify 27264 127 128
    [1, 3, 5, 9, 10, 12, 14, 16, 17, 20, 21, 24, 27, 28, 29, 30, 33, 34, 39, 43, 45, 47, 48, 49, 52, 53, 56, 57, 58, 60, 62, 64, 65, 67, 68, 71, 75, 76, 77, 78, 80, 81, 82, 83, 99, 104, 106, 111, 114, 118, 123, 127]
    (by decide +kernel) (by decide +kernel)

theorem realizes_127 : Column 127 :=
  ⟨27264, by decide +kernel, class_127⟩

theorem class_128 : ∀ a, a % 2^129 = 48034 → ExactGain a 128 :=
  certify 48034 128 126
    [1, 3, 6, 11, 12, 14, 15, 16, 20, 22, 23, 24, 25, 26, 29, 31, 33, 34, 35, 36, 39, 40, 41, 42, 43, 45, 49, 50, 51, 54, 59, 61, 62, 63, 64, 65, 69, 70, 75, 76, 81, 82, 83, 84, 85, 86, 89, 90, 93, 94, 95, 96, 97, 100, 104, 106, 110, 111, 112, 115, 117, 118, 119, 121]
    (by decide +kernel) (by decide +kernel)

theorem realizes_128 : Column 128 :=
  ⟨48034, by decide +kernel, class_128⟩

theorem class_129 : ∀ a, a % 2^130 = 42086 → ExactGain a 129 :=
  certify 42086 129 130
    [1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 15, 16, 18, 19, 20, 21, 22, 25, 26, 27, 28, 30, 31, 36, 39, 41, 44, 45, 46, 49, 50, 52, 53, 54, 55, 58, 59, 60, 65, 69, 70, 72, 74, 76, 78, 80, 81, 83, 84, 86, 87, 89, 91, 92, 94, 95, 97, 98, 99, 100, 109, 111, 114, 116, 121, 122, 123, 124, 126, 129]
    (by decide +kernel) (by decide +kernel)

theorem realizes_129 : Column 129 :=
  ⟨42086, by decide +kernel, class_129⟩

theorem class_130 : ∀ a, a % 2^131 = 30766 → ExactGain a 130 :=
  certify 30766 130 130
    [1, 3, 8, 9, 11, 12, 14, 17, 18, 19, 20, 21, 24, 27, 28, 32, 33, 36, 37, 38, 39, 40, 41, 46, 47, 48, 51, 55, 57, 58, 59, 60, 61, 67, 68, 69, 72, 74, 77, 78, 82, 85, 86, 88, 92, 95, 96, 100, 101, 102, 104, 105, 107, 109, 110, 111, 112, 115, 117, 118, 121, 122, 123, 124, 125, 126, 129]
    (by decide +kernel) (by decide +kernel)

theorem realizes_130 : Column 130 :=
  ⟨30766, by decide +kernel, class_130⟩

theorem band_126 (g : Nat) (lo : 126 ≤ g) (hi : g ≤ 130) : Column g := by
  have hs : g = 126 ∨ g = 127 ∨ g = 128 ∨ g = 129 ∨ g = 130 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact realizes_126
  · exact realizes_127
  · exact realizes_128
  · exact realizes_129
  · exact realizes_130

#print axioms band_126
end Gain404
