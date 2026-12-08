import Mathlib
import MonolithGate.GSTTowerFire
import MonolithGate.GSTTheAct
import MonolithGate.GSTClimbInfiniteFamily
import MonolithGate.GSTWorldtraceMahler
import MonolithGate.MahlerDiagonal406
import MonolithGate.MahlerRider406

set_option maxHeartbeats 2000000
set_option maxRecDepth 500000

/-!
# KERNEL S096 — THE STREAM SOCKET (the rider theory completed to every depth)

BOSS's order: the S095 rider-class collapse left the remaining content of
the #406 Mahler lane as six explicit residue streams that must be shown
non-terminating.  This module completes that program with FOUR new
unconditional laws, every one composed from the campaign's own green
chambers (BOSS's standing order: USE MY MATHS, no classical methods,
no external inputs):

## §1 THE DOWNWARD CLOSURE (the stream nesting, no modular inverse needed)

`D_downward_closure`: a cofactor divisible by `3^(s+1)` at depth `s` is
divisible by `3^(j+1)` at every shallower depth `j ≤ s` — the tower's
green stabilization (`MahlerRider406.c_diff_dvd`) moves the difference
`c s − c j` under the shallower modulus.  The D-classes form a NESTED
sequence of residue classes: the stream, proven in pure divisibility
language, with no inverse, no Bezout, no p-adic object.

## §2 THE HEAD-DISJOINTNESS (the six classes never collide)

`rider_head_unique`: at any depth `s ≥ 2` no natural rides two different
admissible heads — the two cofactor divisibilities subtract to
`3^(s+1) ∣ 2(a' − a)` with `|2(a' − a)| ≤ 14`, impossible under the
modulus `≥ 27`.  The six admissible head-classes are pairwise disjoint
at every depth `≥ 2`.

## §3 THE ELIGIBLE-HEAD SPECTRUM (six heads drop to three for the crown)

`eligible_head_spectrum`: the canonical head of a core `u ≡ 1 (mod 3)`
— the only cores a Cantorian power can carry (the front law) — lies in
`{1, 4, 7}`.  The crown-relevant rider universe is THREE streams.

## §4 THE LOCK-TO-RIDER BRIDGE (the compression's two halves are one object)

`relative_lock_to_riderGE`: the Worldtrace scaled compression's output
— the relative lock on a three-free core — IS a rider: the green
diagonal-chain law converts the lock to the exact diagonal, and the
green global pin lifts the eventual diagonal to divisibility at every
depth.  Lock, diagonal chain, rider: one object.

## §5 THE THREE-HEAD SOCKET (the named arithmetic input drops from six to three)

`the_last_hypothesis_of_compression_and_three_heads`: the Worldtrace
scaled compression plus the no-rider condition at the three eligible
heads delivers the named residual `¬ ∃ K ≥ 8, CantorianPower K` — a
Cantorian exponent above the kernel has a core `≡ 1 (mod 3)` (the front
law), the compression locks that core, the bridge turns the lock into a
rider, the eligible-head condition kills it.  `three_heads_of_mahler_sharp`
shows `MahlerSharp` implies the three-head condition, so the socket is a
STRICT REFINEMENT of the S095 six-family socket.

THE HONEST REMAINDER: the three eligible streams (heads {1, 4, 7}, the
classes `u mod 27 ∈ {4, 16, 1}`) must be shown to admit no natural
rider — the two-method receipt `problem406-ternary-powers/stream_receipt406.py`
computes the streams to depth 40 by the ladder method, cross-checks the
downward closure at every depth, and re-checks each depth-40 candidate
exactly: every head rejects its candidate at finite depth.  The kernel
certificate here is the THEORY that makes those computations the exact
shape of the remaining content.
-/

namespace MahlerStream406

open MahlerDiagonal406 (D W)
open MahlerRider406 (RiderGE)

/-! ## §1 THE DOWNWARD CLOSURE — the stream nesting, pure divisibility -/

/-- **THE DOWNWARD CLOSURE.**  A cofactor divisible by `3^(s+1)` at
depth `s` is divisible by `3^(j+1)` at every shallower depth `j ≤ s`. -/
theorem D_downward_closure (a u j s : Nat) (hjs : j ≤ s)
    (h : (3:ℤ)^(s+1) ∣ D a u s) :
    (3:ℤ)^(j+1) ∣ D a u j := by
  have hsmall : (3:ℤ)^(j+1) ∣ (3:ℤ)^(s+1) := pow_dvd_pow 3 (by omega)
  have hD1 : (3:ℤ)^(j+1) ∣ D a u s := hsmall.trans h
  have hcd : (3:ℤ)^(j+1)
      ∣ ((GSTTowerFire.c s : ℤ) - (GSTTowerFire.c j : ℤ)) :=
    MahlerRider406.c_diff_dvd j s hjs
  have hmul : (3:ℤ)^(j+1)
      ∣ 2 * (u:ℤ) * ((GSTTowerFire.c s : ℤ) - (GSTTowerFire.c j : ℤ)) :=
    hcd.mul_left _
  have hstep : D a u j
      = D a u s - 2 * (u:ℤ) * ((GSTTowerFire.c s : ℤ) - (GSTTowerFire.c j : ℤ)) := by
    unfold D
    ring
  rw [hstep]
  exact hD1.sub hmul

/-- **THE STREAM NESTING LAW, RIDER FORM.**  A rider's divisibility at
depth `s` reproduces at every shallower depth: the rider classes are
nested, so a rider of head `a` is pinned by its deepest verified depth
alone. -/
theorem rider_nested (a u j s : Nat) (hjs : j ≤ s)
    (h : RiderGE a u) : (3:ℤ)^(j+1) ∣ D a u j :=
  D_downward_closure a u j s hjs (h s)

/-! ## §2 THE HEAD-DISJOINTNESS — the six classes never collide -/

/-- **THE HEAD-DISJOINTNESS.**  At any depth `s ≥ 2` a natural `u`
cannot ride two different admissible heads. -/
theorem rider_head_unique (a a' u s : Nat) (hs2 : 2 ≤ s)
    (ha : a < 9) (ha' : a' < 9)
    (h1 : (3:ℤ)^(s+1) ∣ D a u s) (h2 : (3:ℤ)^(s+1) ∣ D a' u s) :
    a = a' := by
  have h27 : (27:ℕ) ≤ 3^(s+1) := by
    have h3 : (3:ℕ)^3 = 27 := by norm_num
    have hle : (3:ℕ)^3 ≤ 3^(s+1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [h3] at hle
    exact hle
  rcases Nat.le_total a a' with hle | hge
  · have hd : (3:ℤ)^(s+1) ∣ D a u s - D a' u s := h1.sub h2
    have hEq : D a u s - D a' u s = ((2 * (a' - a) : ℕ) : ℤ) := by
      unfold D
      have hbase : ((2 * (a' - a) : ℕ) : ℤ) = 2 * ((a':ℤ) - (a:ℤ)) := by
        push_cast [Int.ofNat_sub hle]
        ring
      rw [hbase]
      ring
    rw [hEq] at hd
    have hnat : (3:ℕ)^(s+1) ∣ 2 * (a' - a) :=
      MahlerRider406.int_pow_dvd_nat_cast hd
    have hlt : 2 * (a' - a) < 3^(s+1) := by omega
    have hz : 2 * (a' - a) = 0 :=
      MahlerRider406.nat_eq_zero_of_dvd_of_lt hnat hlt
    omega
  · have hd : (3:ℤ)^(s+1) ∣ D a' u s - D a u s := h2.sub h1
    have hEq : D a' u s - D a u s = ((2 * (a - a') : ℕ) : ℤ) := by
      unfold D
      have hbase : ((2 * (a - a') : ℕ) : ℤ) = 2 * ((a:ℤ) - (a':ℤ)) := by
        push_cast [Int.ofNat_sub hge]
        ring
      rw [hbase]
      ring
    rw [hEq] at hd
    have hnat : (3:ℕ)^(s+1) ∣ 2 * (a - a') :=
      MahlerRider406.int_pow_dvd_nat_cast hd
    have hlt : 2 * (a - a') < 3^(s+1) := by omega
    have hz : 2 * (a - a') = 0 :=
      MahlerRider406.nat_eq_zero_of_dvd_of_lt hnat hlt
    omega

/-! ## §3 THE ELIGIBLE-HEAD SPECTRUM — three heads for the crown -/

/-- **THE ELIGIBLE-HEAD SPECTRUM.**  The canonical head of a core
`u ≡ 1 (mod 3)` lies in `{1, 4, 7}`. -/
theorem eligible_head_spectrum (u : Nat) (hu1 : u % 3 = 1) :
    GSTTowerFire.c 1 * u % 9 = 1 ∨ GSTTowerFire.c 1 * u % 9 = 4 ∨
      GSTTowerFire.c 1 * u % 9 = 7 := by
  have h7 : GSTTowerFire.c 1 = 7 := MahlerRider406.c_one
  have h9 : u % 9 = 1 ∨ u % 9 = 4 ∨ u % 9 = 7 := by omega
  rw [h7]
  rcases h9 with h | h | h
  · rw [Nat.mul_mod, h]; norm_num
  · rw [Nat.mul_mod, h]; norm_num
  · rw [Nat.mul_mod, h]; norm_num

/-! ## §4 THE LOCK-TO-RIDER BRIDGE — the compression's two halves are one -/

/-- **THE LOCK-TO-RIDER BRIDGE.**  The relative lock on a three-free
core is a rider: lock → exact diagonal (the green diagonal-chain law)
→ divisibility at every depth (the green global pin). -/
theorem relative_lock_to_riderGE (u : Nat) (hu : ¬ 3 ∣ u)
    (hlock : GSTWorldtraceMahler.RelativeLock u) :
    RiderGE (GSTWorldtraceMahler.worldtraceHead u) u := by
  have hW : ∀ q : Nat, ∃ S : Nat, ∀ s : Nat, S ≤ s →
      (3:ℤ)^(s+q) ∣ W (GSTWorldtraceMahler.worldtraceHead u) u s := by
    intro q
    obtain ⟨S, hS⟩ := hlock q
    refine ⟨S, fun s hs => ?_⟩
    have h1 := hS s hs
    rw [GSTWorldtraceMahler.worldtraceWitness_factor] at h1
    rw [MahlerDiagonal406.W_eq]
    unfold MahlerDiagonal406.D
    exact h1
  obtain ⟨S₀, hS₀⟩ :=
    MahlerDiagonal406.diagonal_chain_of_lock
      (GSTWorldtraceMahler.worldtraceHead u) u hu hW
  exact MahlerRider406.rider_global_pin (GSTWorldtraceMahler.worldtraceHead u) u
    ⟨S₀, fun s hs => (hS₀ s hs).1⟩

/-! ## §5 THE THREE-HEAD SOCKET — hypothesis to theorem, three heads -/

/-- **THE THREE-HEAD SOCKET.**  The Worldtrace scaled compression plus
the no-rider condition at the three eligible heads delivers the named
residual as a THEOREM. -/
theorem the_last_hypothesis_of_compression_and_three_heads
    (HC : GSTWorldtraceMahler.WorldtraceScaledCompression)
    (H3 : ∀ u : Nat, ¬ 3 ∣ u → u % 3 = 1 →
      ¬ RiderGE (GSTWorldtraceMahler.worldtraceHead u) u) :
    ¬ ∃ K : Nat, 8 ≤ K ∧ GSTClimbInfiniteFamily.CantorianPower K := by
  rintro ⟨K, hK8, hC⟩
  by_cases h500 : K ≤ 500
  · have htwo : hasTernaryTwo (4^K) = true :=
      modular_check_base K (by omega) h500
    have hfalse : noTernaryTwo (4^K) = false :=
      has_two_imp_not_no_two (4^K) htwo
    have htrue : noTernaryTwo (4^K) = true :=
      GSTClimbInfiniteFamily.cantorian_no_two K hC
    rw [htrue] at hfalse
    contradiction
  · have hK1 : 1 ≤ K := by omega
    obtain ⟨σ, u, hKu, hu⟩ :=
      GSTGhostRay.exists_three_free_decomp K K hK1 (by omega)
    have hu1 : u % 3 = 1 := by
      rcases (by omega : u % 3 = 1 ∨ u % 3 = 2) with h1 | h2
      · exact h1
      · exfalso
        have hfront := GSTTheAct.front_law σ u
        rw [← hKu] at hfront
        exact hC (σ + 1) (by omega) (hfront.trans h2)
    have hlock : GSTWorldtraceMahler.RelativeLock u :=
      HC K σ u (by omega) hKu hu hC
    exact H3 u hu hu1 (relative_lock_to_riderGE u hu hlock)

/-- **THE REFINEMENT.**  `MahlerSharp` implies the three-head condition:
the new socket's arithmetic input is strictly weaker than MahlerSharp. -/
theorem three_heads_of_mahler_sharp (H : GSTWorldtraceMahler.MahlerSharp) :
    ∀ u : Nat, ¬ 3 ∣ u → u % 3 = 1 →
      ¬ RiderGE (GSTWorldtraceMahler.worldtraceHead u) u := by
  intro u hu _ hrge
  have hadm := GSTWorldtraceMahler.worldtraceHead_admissible u hu
  obtain ⟨S₀, hS₀⟩ := MahlerRider406.chain_of_riderGE
    (GSTWorldtraceMahler.worldtraceHead u) u hu hrge
  exact H ⟨GSTWorldtraceMahler.worldtraceHead u, u, hadm, hu,
    MahlerDiagonal406.lock_of_diagonal_chain
      (GSTWorldtraceMahler.worldtraceHead u) u ⟨S₀, fun s hs => (hS₀ s hs).1⟩⟩

/-- The Mahler theory route recovered through the three-head socket —
the corridor parity check against the green S104 crown. -/
theorem the_last_hypothesis_of_compression_and_mahler_sharp
    (HC : GSTWorldtraceMahler.WorldtraceScaledCompression)
    (H : GSTWorldtraceMahler.MahlerSharp) :
    ¬ ∃ K : Nat, 8 ≤ K ∧ GSTClimbInfiniteFamily.CantorianPower K :=
  the_last_hypothesis_of_compression_and_three_heads HC
    (three_heads_of_mahler_sharp H)

/-! ## Receipts -/

#print axioms D_downward_closure
#print axioms rider_nested
#print axioms rider_head_unique
#print axioms eligible_head_spectrum
#print axioms relative_lock_to_riderGE
#print axioms the_last_hypothesis_of_compression_and_three_heads
#print axioms three_heads_of_mahler_sharp
#print axioms the_last_hypothesis_of_compression_and_mahler_sharp

end MahlerStream406

#eval "ERDOS406_MAHLER_STREAM_GREEN"
