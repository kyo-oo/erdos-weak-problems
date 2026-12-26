import GainKernel

/-! Finite decisions for arbitrary extra exponents, independent
of the computed initial spectrum. -/

namespace Gain404

def Possible (r M j x : Nat) :=
  ∃ J, Above j J ∧ M ∣ x + coinsum r J

theorem lower_offsets (a j : Nat) (B : List Nat) (h : Above (a+j) B) :
    Above j (B.map (fun i => i-a)) := by
  induction B generalizing j with
  | nil => trivial
  | cons b B ih =>
    rw [Above] at h
    rw [List.map_cons, Above]
    exact ⟨by omega, ih (b-a) (by rw [show a+(b-a)=b by omega]; exact h.2)⟩

theorem raise_offsets (a j : Nat) (B : List Nat) (h : Above j B) :
    Above (a+j) (B.map (fun i => a+i)) := by
  induction B generalizing j with
  | nil => trivial
  | cons b B ih =>
    rw [Above] at h
    exact ⟨Nat.add_lt_add_left h.1 a,ih b h.2⟩

theorem reaches_iff_offsets (a k : Nat) :
    Reaches a k ↔ Possible (a % 2^k) (2^k) 0 1 := by
  constructor
  · rintro ⟨B,hb,u⟩
    exact ⟨_,lower_offsets a 0 B hb,(transfer a _ _ 1 rfl _).mp ((normalize _ _ _ hb).mp u)⟩
  · rintro ⟨B,hb,u⟩
    have h : Above a (B.map (fun i => a+i)) := raise_offsets a 0 B hb
    refine ⟨_,h,(normalize a k _ h).mpr ?_⟩
    simp [Function.comp_def]
    exact (transfer a _ _ 1 rfl B).mpr u

theorem periodic {a b k : Nat} (h : a % 2^k = b % 2^k) :
    Reaches a k ↔ Reaches b k := by
  rw [reaches_iff_offsets,reaches_iff_offsets b,h]

theorem exact_periodic {a b g : Nat} (h : a % 2^(g+1) = b % 2^(g+1)) :
    ExactGain a g ↔ ExactGain b g := by
  have e := congrArg (fun x => x%2^g) h
  simp only [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ g))] at e
  unfold ExactGain
  rw [periodic e, periodic h]

theorem column_iff_exists (g : Nat) : Column g ↔ ∃ a, 0 < a ∧ ExactGain a g := by
  constructor
  · exact fun h => column_unbounded h 0
  · rintro ⟨a,_,h⟩
    refine ⟨a%2^(g+1),Nat.mod_lt _ (Nat.pow_pos (by decide)),?_⟩
    exact fun _ hmod => (exact_periodic hmod).mpr h

theorem possible_step {r M j x : Nat}
    (h : Possible r M (j+1) x ∨ Possible r M (j+1) (x+pt r (j+1))) :
    Possible r M j x := by
  rcases h with ⟨J,hj,d⟩|⟨J,hj,d⟩
  · refine ⟨J,?_,d⟩
    cases J with
    | nil => trivial
    | cons i J =>
      rw [Above] at hj
      exact ⟨by omega,hj.2⟩
  · exact ⟨(j+1)::J,⟨Nat.lt_succ_self _,hj⟩,by rw [coinsum_cons,← Nat.add_assoc]; exact d⟩

/-- At the final step the gcd equals M. If the guard still allows
the partial sum, no more terms are needed. -/
theorem blocked_complete (r M f j x : Nat) (cut : M ∣ pt r (j+f+1))
    (h : blocked M r (f+1) j x = false) : Possible r M j x := by
  induction f generalizing j x with
  | zero =>
    simp only [Nat.add_zero] at cut
    have hg : Nat.gcd M (pt r (j+1)) = M := Nat.gcd_eq_left cut
    simp [blocked,hg] at h
    exact ⟨[],trivial,by simpa [coinsum] using Nat.dvd_of_mod_eq_zero h⟩
  | succ f ih =>
    rw [blocked] at h
    split at h
    · contradiction
    have e : M ∣ pt r (j+1+f+1) := by rwa [show j+1+f+1=j+(f+1)+1 by omega]
    apply possible_step
    cases u : blocked M r (f+1) (j+1) x with
    | false => exact Or.inl (ih _ _ e u)
    | true =>
      rw [u,Bool.true_and] at h
      exact Or.inr (ih _ _ e h)

/-- Consecutive pairs give a universal cutoff. -/
theorem pairs_vanish (r k : Nat) : 2^k ∣ pt r (2*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 2 ∣ pt (r+2*k) 2 := by
      simp only [pt,Nat.one_mul,Nat.add_zero]
      by_cases e : 2 ∣ r+2*k+1
      · exact Nat.dvd_mul_right_of_dvd e _
      · exact Nat.dvd_mul_left_of_dvd (by omega) _
    rw [Nat.mul_succ,pt_split 2 (2*k) r,Nat.pow_succ]
    exact Nat.mul_dvd_mul ih h

def hit (a k : Nat) := !(blocked (2^k) (a%2^k) (2*k+1) 0 1)

theorem hit_correct (a k : Nat) : hit a k = true ↔ Reaches a k := by
  rw [reaches_iff_offsets]
  let r := a%2^k
  unfold hit
  rw [Bool.not_eq_true']
  constructor
  · intro h
    apply blocked_complete r (2^k) (2*k) 0 1 _ h
    rw [Nat.zero_add,pt]
    exact Nat.dvd_mul_right_of_dvd (pairs_vanish r k) _
  · rintro ⟨J,hj,d⟩
    cases e : blocked (2^k) (a%2^k) (2*k+1) 0 1 with
    | false => rfl
    | true =>
      have h := blocked_sound _ _ 0 _ 0 1 J hj e
      simp at h
      exact False.elim (h d)

def occurs (g : Nat) : Bool :=
  (List.range (2^(g+1))).any (fun a => hit a g && !hit a (g+1))

theorem occurs_correct (g : Nat) :
    occurs g = true ↔ ∃ a, 0 < a ∧ ExactGain a g := by
  rw [← column_iff_exists]
  simp only [occurs,List.any_eq_true,List.mem_range,Bool.and_eq_true,
    show ∀ b : Bool, (!b) = true ↔ ¬ b = true by decide,hit_correct]
  constructor
  · rintro ⟨r,hr,h⟩
    refine ⟨r,hr,fun a ha => ?_⟩
    have ha : a % 2^(g+1) = r % 2^(g+1) := ha.trans (Nat.mod_eq_of_lt hr).symm
    exact (exact_periodic ha).mpr h
  · rintro ⟨r,hr,h⟩
    exact ⟨r,hr,h r (Nat.mod_eq_of_lt hr)⟩

#print axioms exact_periodic
#print axioms hit_correct
#print axioms occurs_correct
end Gain404
