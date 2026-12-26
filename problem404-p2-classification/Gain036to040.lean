import GainKernel

/-! Exact extra exponents 36 through 40. Each upper bound covers
arbitrary finite increasing lists. The offsets in each application of
certify give a single lower witness for the whole progression. -/

namespace Gain404
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem class_036 : ∀ a, a % 2^37 = 6850 → ExactGain a 36 :=
  certify 6850 36 38
    [1, 3, 4, 5, 9, 10, 11, 13, 17, 18, 19, 21, 23, 24, 27, 28, 30, 33, 35]
    (by decide +kernel) (by decide +kernel)

theorem realizes_036 : Column 36 :=
  ⟨6850, by decide +kernel, class_036⟩

theorem class_037 : ∀ a, a % 2^38 = 274877906512 → ExactGain a 37 :=
  certify 274877906512 37 40
    [1, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 19, 20, 22, 25, 26, 30, 35, 39]
    (by decide +kernel) (by decide +kernel)

theorem realizes_037 : Column 37 :=
  ⟨274877906512, by decide +kernel, class_037⟩

theorem class_038 : ∀ a, a % 2^39 = 9496 → ExactGain a 38 :=
  certify 9496 38 40
    [1, 3, 4, 7, 11, 12, 13, 14, 18, 20, 23, 24, 25, 26, 29, 31, 33, 34]
    (by decide +kernel) (by decide +kernel)

theorem realizes_038 : Column 38 :=
  ⟨9496, by decide +kernel, class_038⟩

theorem class_039 : ∀ a, a % 2^40 = 16248 → ExactGain a 39 :=
  certify 16248 39 40
    [1, 3, 5, 6, 8, 9, 10, 12, 22, 25, 27, 28, 30, 35, 39]
    (by decide +kernel) (by decide +kernel)

theorem realizes_039 : Column 39 :=
  ⟨16248, by decide +kernel, class_039⟩

theorem class_040 : ∀ a, a % 2^41 = 2199023251222 → ExactGain a 40 :=
  certify 2199023251222 40 42
    [1, 2, 6, 9, 10, 11, 12, 15, 16, 17, 19, 21, 23, 24, 25, 29, 31, 33, 34, 35, 36, 39]
    (by decide +kernel) (by decide +kernel)

theorem realizes_040 : Column 40 :=
  ⟨2199023251222, by decide +kernel, class_040⟩

theorem band_036 (g : Nat) (lo : 36 ≤ g) (hi : g ≤ 40) : Column g := by
  have hs : g = 36 ∨ g = 37 ∨ g = 38 ∨ g = 39 ∨ g = 40 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact realizes_036
  · exact realizes_037
  · exact realizes_038
  · exact realizes_039
  · exact realizes_040

#print axioms band_036
end Gain404
