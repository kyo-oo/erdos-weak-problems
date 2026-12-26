import GainKernel

/-! Exact extra exponents 86 through 90. Each upper bound covers
arbitrary finite increasing lists. The offsets in each application of
certify give a single lower witness for the whole progression. -/

namespace Gain404
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem class_086 : ∀ a, a % 2^87 = 7502 → ExactGain a 86 :=
  certify 7502 86 86
    [1, 3, 10, 11, 12, 13, 14, 18, 19, 20, 27, 28, 29, 30, 32, 33, 37, 38, 39, 42, 43, 44, 45, 46, 50, 51, 52, 53, 54, 55, 56, 59, 60, 62, 63, 64, 68, 69, 76, 77, 78, 79, 80, 82]
    (by decide +kernel) (by decide +kernel)

theorem realizes_086 : Column 86 :=
  ⟨7502, by decide +kernel, class_086⟩

theorem class_087 : ∀ a, a % 2^88 = 15070 → ExactGain a 87 :=
  certify 15070 87 86
    [1, 2, 6, 7, 8, 11, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 27, 29, 30, 31, 34, 35, 36, 38, 40, 41, 42, 44, 50, 52, 57, 59, 61, 63, 64, 66, 68, 70, 77, 80, 82]
    (by decide +kernel) (by decide +kernel)

theorem realizes_087 : Column 87 :=
  ⟨15070, by decide +kernel, class_087⟩

theorem class_088 : ∀ a, a % 2^89 = 1912 → ExactGain a 88 :=
  certify 1912 88 88
    [1, 3, 5, 6, 11, 12, 13, 14, 15, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 39, 40, 41, 42, 46, 47, 48, 49, 50, 52, 55, 56, 58, 59, 60, 62, 66, 67, 68, 71, 73, 74, 77, 78, 79, 80, 83, 85]
    (by decide +kernel) (by decide +kernel)

theorem realizes_088 : Column 88 :=
  ⟨1912, by decide +kernel, class_088⟩

theorem class_089 : ∀ a, a % 2^90 = 4390 → ExactGain a 89 :=
  certify 4390 89 90
    [1, 2, 4, 5, 8, 10, 13, 15, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 37, 40, 41, 42, 45, 46, 48, 53, 54, 55, 57, 58, 61, 62, 63, 65, 66, 70, 71, 72, 74, 75, 76, 79, 83, 84, 87]
    (by decide +kernel) (by decide +kernel)

theorem realizes_089 : Column 89 :=
  ⟨4390, by decide +kernel, class_089⟩

theorem class_090 : ∀ a, a % 2^91 = 1126 → ExactGain a 90 :=
  certify 1126 90 90
    [1, 2, 4, 5, 6, 7, 10, 11, 12, 13, 20, 21, 23, 24, 26, 27, 28, 30, 33, 36, 37, 38, 39, 40, 42, 43, 44, 46, 47, 53, 54, 55, 56, 59, 60, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 78, 79, 81, 83, 85, 86, 87]
    (by decide +kernel) (by decide +kernel)

theorem realizes_090 : Column 90 :=
  ⟨1126, by decide +kernel, class_090⟩

theorem band_086 (g : Nat) (lo : 86 ≤ g) (hi : g ≤ 90) : Column g := by
  have hs : g = 86 ∨ g = 87 ∨ g = 88 ∨ g = 89 ∨ g = 90 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact realizes_086
  · exact realizes_087
  · exact realizes_088
  · exact realizes_089
  · exact realizes_090

#print axioms band_086
end Gain404
