import GainKernel

/-! Exact extra exponents 91 through 95. Each upper bound covers
arbitrary finite increasing lists. The offsets in each application of
certify give a single lower witness for the whole progression. -/

namespace Gain404
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem class_091 : ∀ a, a % 2^92 = 806 → ExactGain a 91 :=
  certify 806 91 90
    [1, 2, 4, 5, 8, 10, 14, 16, 18, 20, 21, 23, 25, 27, 28, 29, 30, 32, 36, 38, 39, 40, 41, 44, 46, 50, 57, 60, 62, 64, 66, 67, 69, 72, 73, 77, 79, 81, 82, 83, 85, 86, 87, 88]
    (by decide +kernel) (by decide +kernel)

theorem realizes_091 : Column 91 :=
  ⟨806, by decide +kernel, class_091⟩

theorem class_092 : ∀ a, a % 2^93 = 9903520314283042199192992258 → ExactGain a 92 :=
  certify 9903520314283042199192992258 92 94
    [1, 3, 4, 5, 9, 11, 12, 15, 17, 20, 21, 22, 25, 26, 27, 28, 30, 31, 33, 35, 38, 44, 46, 51, 55, 56, 60, 62, 65, 67, 68, 69, 70, 71, 72, 74, 76, 77, 78, 82, 85, 86, 87, 88, 90, 91]
    (by decide +kernel) (by decide +kernel)

theorem realizes_092 : Column 92 :=
  ⟨9903520314283042199192992258, by decide +kernel, class_092⟩

theorem class_093 : ∀ a, a % 2^94 = 23568 → ExactGain a 93 :=
  certify 23568 93 96
    [1, 3, 4, 11, 15, 17, 19, 22, 24, 32, 35, 36, 38, 41, 42, 46, 48, 49, 50, 51, 55, 58, 61, 67, 68, 69, 70, 73, 74, 76, 78, 79, 80, 83, 84, 86, 87, 88, 89, 90, 93]
    (by decide +kernel) (by decide +kernel)

theorem realizes_093 : Column 93 :=
  ⟨23568, by decide +kernel, class_093⟩

theorem class_094 : ∀ a, a % 2^95 = 25442 → ExactGain a 94 :=
  certify 25442 94 94
    [1, 3, 7, 8, 9, 12, 13, 15, 16, 17, 18, 21, 22, 23, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 41, 42, 43, 44, 46, 47, 48, 52, 53, 56, 58, 59, 60, 62, 64, 65, 66, 67, 68, 71, 72, 74, 75, 80, 85, 87, 88, 92]
    (by decide +kernel) (by decide +kernel)

theorem realizes_094 : Column 94 :=
  ⟨25442, by decide +kernel, class_094⟩

theorem class_095 : ∀ a, a % 2^96 = 79228162514264337593543946658 → ExactGain a 95 :=
  certify 79228162514264337593543946658 95 94
    [1, 3, 6, 10, 13, 15, 19, 23, 26, 29, 33, 34, 35, 37, 42, 45, 49, 53, 54, 55, 56, 57, 58, 60, 62, 63, 64, 67, 69, 71, 72, 74, 75, 77, 78, 80, 81, 82, 84, 87, 88, 90, 93]
    (by decide +kernel) (by decide +kernel)

theorem realizes_095 : Column 95 :=
  ⟨79228162514264337593543946658, by decide +kernel, class_095⟩

theorem band_091 (g : Nat) (lo : 91 ≤ g) (hi : g ≤ 95) : Column g := by
  have hs : g = 91 ∨ g = 92 ∨ g = 93 ∨ g = 94 ∨ g = 95 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact realizes_091
  · exact realizes_092
  · exact realizes_093
  · exact realizes_094
  · exact realizes_095

#print axioms band_091
end Gain404
