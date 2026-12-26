import GainKernel

/-! Exact extra exponents 96 through 100. Each upper bound covers
arbitrary finite increasing lists. The offsets in each application of
certify give a single lower witness for the whole progression. -/

namespace Gain404
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem class_096 : ∀ a, a % 2^97 = 21646 → ExactGain a 96 :=
  certify 21646 96 98
    [1, 3, 4, 5, 7, 8, 9, 10, 11, 15, 16, 17, 21, 22, 25, 28, 29, 30, 31, 32, 33, 34, 37, 43, 44, 46, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 79, 81, 82, 83, 84, 86, 88, 90, 91, 93, 94, 95, 96]
    (by decide +kernel) (by decide +kernel)

theorem realizes_096 : Column 96 :=
  ⟨21646, by decide +kernel, class_096⟩

theorem class_097 : ∀ a, a % 2^98 = 19490 → ExactGain a 97 :=
  certify 19490 97 98
    [1, 3, 7, 8, 9, 11, 15, 19, 21, 27, 28, 30, 31, 32, 37, 38, 40, 41, 42, 43, 45, 46, 49, 54, 56, 58, 60, 64, 70, 73, 74, 75, 76, 78, 79, 82, 84, 87, 91, 92, 94]
    (by decide +kernel) (by decide +kernel)

theorem realizes_097 : Column 97 :=
  ⟨19490, by decide +kernel, class_097⟩

theorem class_098 : ∀ a, a % 2^99 = 5934 → ExactGain a 98 :=
  certify 5934 98 98
    [1, 3, 12, 15, 16, 21, 24, 25, 26, 27, 28, 32, 37, 40, 42, 45, 47, 51, 52, 54, 55, 58, 61, 62, 65, 66, 67, 68, 71, 72, 73, 77, 79, 81, 87, 88, 89, 93, 95]
    (by decide +kernel) (by decide +kernel)

theorem realizes_098 : Column 98 :=
  ⟨5934, by decide +kernel, class_098⟩

theorem class_099 : ∀ a, a % 2^100 = 5230 → ExactGain a 99 :=
  certify 5230 99 98
    [1, 3, 8, 9, 11, 12, 14, 17, 18, 19, 20, 22, 25, 26, 27, 29, 30, 34, 35, 36, 38, 39, 40, 41, 43, 46, 47, 48, 53, 54, 55, 56, 60, 61, 62, 64, 67, 68, 69, 70, 72, 75, 76, 77, 79, 81, 85, 86, 88, 90, 92, 94, 95, 96]
    (by decide +kernel) (by decide +kernel)

theorem realizes_099 : Column 99 :=
  ⟨5230, by decide +kernel, class_099⟩

theorem class_100 : ∀ a, a % 2^101 = 13406 → ExactGain a 100 :=
  certify 13406 100 98
    [1, 3, 12, 13, 16, 17, 18, 21, 22, 23, 24, 25, 26, 28, 30, 32, 34, 35, 36, 38, 39, 45, 46, 48, 49, 51, 52, 53, 56, 60, 64, 67, 69, 72, 74, 75, 76, 77, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 97]
    (by decide +kernel) (by decide +kernel)

theorem realizes_100 : Column 100 :=
  ⟨13406, by decide +kernel, class_100⟩

theorem band_096 (g : Nat) (lo : 96 ≤ g) (hi : g ≤ 100) : Column g := by
  have hs : g = 96 ∨ g = 97 ∨ g = 98 ∨ g = 99 ∨ g = 100 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact realizes_096
  · exact realizes_097
  · exact realizes_098
  · exact realizes_099
  · exact realizes_100

#print axioms band_096
end Gain404
