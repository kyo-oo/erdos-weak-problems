import GainKernel

/-! Exact extra exponents 26 through 30. Each upper bound covers
arbitrary finite increasing lists. The offsets in each application of
certify give a single lower witness for the whole progression. -/

namespace Gain404
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem class_026 : ∀ a, a % 2^27 = 15126 → ExactGain a 26 :=
  certify 15126 26 26
    [1, 2, 6, 9, 13, 14, 15, 17, 18, 19, 20, 24]
    (by decide +kernel) (by decide +kernel)

theorem realizes_026 : Column 26 :=
  ⟨15126, by decide +kernel, class_026⟩

theorem class_027 : ∀ a, a % 2^28 = 514 → ExactGain a 27 :=
  certify 514 27 30
    [1, 3, 4, 5, 9, 11, 12, 14, 15, 16, 17, 20, 25, 29]
    (by decide +kernel) (by decide +kernel)

theorem realizes_027 : Column 27 :=
  ⟨514, by decide +kernel, class_027⟩

theorem class_028 : ∀ a, a % 2^29 = 7746 → ExactGain a 28 :=
  certify 7746 28 30
    [1, 3, 4, 5, 9, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 27, 28]
    (by decide +kernel) (by decide +kernel)

theorem realizes_028 : Column 28 :=
  ⟨7746, by decide +kernel, class_028⟩

theorem class_029 : ∀ a, a % 2^30 = 27266 → ExactGain a 29 :=
  certify 27266 29 30
    [1, 3, 4, 5, 9, 10, 14, 15, 16, 21, 22, 23, 24, 26, 27, 29]
    (by decide +kernel) (by decide +kernel)

theorem realizes_029 : Column 29 :=
  ⟨27266, by decide +kernel, class_029⟩

theorem class_030 : ∀ a, a % 2^31 = 11472 → ExactGain a 30 :=
  certify 11472 30 32
    [1, 3, 4, 6, 7, 11, 13, 14, 19, 20, 21, 22, 23, 27, 29]
    (by decide +kernel) (by decide +kernel)

theorem realizes_030 : Column 30 :=
  ⟨11472, by decide +kernel, class_030⟩

theorem band_026 (g : Nat) (lo : 26 ≤ g) (hi : g ≤ 30) : Column g := by
  have hs : g = 26 ∨ g = 27 ∨ g = 28 ∨ g = 29 ∨ g = 30 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact realizes_026
  · exact realizes_027
  · exact realizes_028
  · exact realizes_029
  · exact realizes_030

#print axioms band_026
end Gain404
