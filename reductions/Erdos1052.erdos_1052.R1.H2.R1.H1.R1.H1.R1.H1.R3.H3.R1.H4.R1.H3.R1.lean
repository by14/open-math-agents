import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1


/-!
For a = s*m with m odd, the parent's large-divisor sieve forces s*d+1 to be
prime whenever d is a proper divisor of m and s*d ≥ 100. The small sieve leaves
s = 4 or 8. For s = 4, any five prime factors of m contain a proper subproduct
d with d ≥ 25 and d ≡ 1 modulo 5. For s = 8, any three contain a proper
subproduct d with d ≥ 13 and d ≡ 1 modulo 3. In each case s*d+1 is composite.
The finite checks below include repeated prime factors and the prime 11 below
the first threshold. The large-divisor sieve comes from @drdedge's component
argument (PR #47497). The parent is @survexman's Aurifeuillian reduction (PR #54440).
-/

open Finset

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1

theorem rep4_spec {p : ℕ} (hp : 11 ≤ p) (h0 : p % 5 ≠ 0)
    (h16 : p ≠ 16) (h21 : p ≠ 21) :
    let r := (![11,26,12,13,14] : Fin 5 → ℕ)
    let tag := (fun p : ℕ => if p = 11 then (0 : Fin 5) else if p % 5 = 1 then 1 else if p % 5 = 2 then 2 else if p % 5 = 3 then 3 else 4)
    r (tag p) ≤ p ∧ r (tag p) % 5 = p % 5 := by
  dsimp only
  split_ifs <;> simp <;> omega


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem cert4 (a b c d e : Fin 5) :
    let r := (![11,26,12,13,14] : Fin 5 → ℕ)
    let f : Fin 5 → ℕ := ![r a, r b, r c, r d, r e]
    (∃ s : Finset (Fin 5), s ≠ univ ∧ 100 ≤ 4 * (∏ i ∈ s, f i) ∧
      (4 * (∏ i ∈ s, f i) + 1) % 5 = 0) := by
  revert a b c d e
  decide +kernel

theorem rep8_spec {p : ℕ} (hp : 5 ≤ p) (h0 : p % 3 ≠ 0)
    (h7 : p ≠ 7) (h10 : p ≠ 10) :
    let r := (![13,5] : Fin 2 → ℕ)
    let tag := (fun p : ℕ => if p % 3 = 1 then (0 : Fin 2) else 1)
    r (tag p) ≤ p ∧ r (tag p) % 3 = p % 3 := by
  dsimp only
  split_ifs <;> simp <;> omega


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem cert8 (a b c : Fin 2) :
    let r := (![13,5] : Fin 2 → ℕ)
    let f : Fin 3 → ℕ := ![r a, r b, r c]
    (∃ s : Finset (Fin 3), s ≠ univ ∧ 100 ≤ 8 * (∏ i ∈ s, f i) ∧
      (8 * (∏ i ∈ s, f i) + 1) % 3 = 0) := by
  revert a b c
  decide +kernel

theorem lift_cert {k M scale : ℕ} {f g : Fin k → ℕ}
    (hle : ∀ i, f i ≤ g i) (hmod : ∀ i, f i ≡ g i [MOD M])
    (h : (∃ s : Finset (Fin k), s ≠ univ ∧ 100 ≤ scale * (∏ i ∈ s, f i) ∧
      (scale * (∏ i ∈ s, f i) + 1) % M = 0)) : (∃ s : Finset (Fin k), s ≠ univ ∧ 100 ≤ scale * (∏ i ∈ s, g i) ∧
      (scale * (∏ i ∈ s, g i) + 1) % M = 0) := by
  obtain ⟨s, hs, hfloor, hres⟩ := h
  have hprod : (∏ i ∈ s, f i) ≡ (∏ i ∈ s, g i) [MOD M] :=
    Nat.ModEq.prod (fun i _ => hmod i)
  have hm := ((Nat.ModEq.refl scale).mul hprod).add (Nat.ModEq.refl 1)
  change (_ % M) = (_ % M) at hm
  exact ⟨s, hs, hfloor.trans (Nat.mul_le_mul_left scale (prod_le_prod' fun i _ => hle i)),
    hm.symm.trans hres⟩

theorem obstruction {k scale M m : ℕ} {f : Fin k → ℕ}
    (hM : 2 ≤ M) (hM' : M ≤ 100) (hf : ∀ i, 2 ≤ f i)
    (hd : (∏ i, f i) ∣ m) (odd : Odd m) (h : (∃ s : Finset (Fin k), s ≠ univ ∧ 100 ≤ scale * (∏ i ∈ s, f i) ∧
      (scale * (∏ i ∈ s, f i) + 1) % M = 0))
    (restriction : ∀ d, d ∣ m → d < m → 100 ≤ scale*d → (scale*d+1).Prime) : False := by
  obtain ⟨s,hne,h100,hres⟩ := h
  have ins : ∃ i, i ∉ s := by
    by_contra! bad
    exact hne (eq_univ_of_forall bad)
  obtain ⟨j,hj⟩ := ins
  have comp : 2 ≤ ∏ i ∈ sᶜ, f i :=
    (hf j).trans (single_le_prod' (fun i _ => (by have := hf i; omega))
      (mem_compl.mpr hj))
  have sp : 0 < ∏ i ∈ s, f i := prod_pos (fun i _ => by have := hf i; omega)
  have eqn := prod_mul_prod_compl s f
  have div : (∏ i ∈ s, f i) ∣ m := (Dvd.intro _ eqn).trans hd
  have hm : 0 < m := by obtain ⟨z,hz⟩ := odd; omega
  have floor := Nat.le_of_dvd hm hd
  have lt : (∏ i ∈ s, f i) < m := by
    have inc := Nat.mul_le_mul_left (∏ i ∈ s, f i) comp
    omega
  have prime := restriction _ div lt h100
  have dv := Nat.dvd_of_mod_eq_zero hres
  have e := prime.eq_one_or_self_of_dvd M dv
  omega


theorem take_prime_factors {k m : ℕ} (hm : m ≠ 0) (hk : k ≤ m.primeFactorsList.length) :
    ∃ f : Fin k → ℕ, (∀ i, (f i).Prime ∧ f i ∣ m) ∧ (∏ i, f i) ∣ m := by
  let l := m.primeFactorsList.take k
  have hlen : l.length = k := by simp [l, hk]
  have aux : ∃ g : Fin l.length → ℕ,
      (∀ i, (g i).Prime ∧ g i ∣ m) ∧ (∏ i, g i) ∣ m := by
    refine ⟨fun i => l[i.val], ?_, ?_⟩
    · intro i
      have hi : l[i.val] ∈ m.primeFactorsList :=
        (List.take_sublist k m.primeFactorsList).subset (List.getElem_mem i.isLt)
      exact ⟨Nat.prime_of_mem_primeFactorsList hi, Nat.dvd_of_mem_primeFactorsList hi⟩
    · rw [Fin.prod_univ_getElem]
      refine ⟨(m.primeFactorsList.drop k).prod, ?_⟩
      calc
        m = m.primeFactorsList.prod := (Nat.prod_primeFactorsList hm).symm
        _ = l.prod * (m.primeFactorsList.drop k).prod := by
          dsimp [l]; rw [←List.prod_append, List.take_append_drop]
  rwa [hlen] at aux

theorem divisor_prime {scale m a : ℕ} (hs : 0 < scale)
    (ha : a = scale*m) (hm : Odd m)
    (res : ∀ T, 100 ≤ T → ¬(T+1).Prime → a % (2*T) = T → a ≤ T)
    (d : ℕ) (hd : d ∣ m) (lt : d < m) (big : 100 ≤ scale*d) : (scale*d+1).Prime := by
  obtain ⟨u, hu⟩ := hd
  have hodd : Odd u := (Nat.odd_mul.mp (hu ▸ hm)).2
  obtain ⟨j,hj⟩ := hodd
  have eqn : a = scale*d+(2*(scale*d))*j := by rw [ha,hu,hj]; ring
  have modu : a % (2*(scale*d)) = scale*d := by
    rw [eqn,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  by_contra hn
  have ub := res _ big hn modu
  have lb := Nat.mul_lt_mul_of_pos_left lt hs
  omega
theorem cert4_actual {m : ℕ} (odd : Odd m)
    (exclude : ∀ p : ℕ, p ∈ ({2,3,5,7} : Finset ℕ) → ¬p ∣ m)
    (restriction : ∀ d, d ∣ m → d < m → 100 ≤ 4*d → (4*d+1).Prime) :
    m.primeFactorsList.length ≤ 4 := by
  by_contra! many
  have mpos : 0 < m := by obtain ⟨z, hz⟩ := odd; omega
  obtain ⟨f,hf,hprod⟩ := take_prime_factors (k:=5) mpos.ne' (by omega)
  let rep4 := (![11,26,12,13,14] : Fin 5 → ℕ)
  let tag4 := (fun p : ℕ => if p = 11 then (0 : Fin 5) else if p % 5 = 1 then 1 else if p % 5 = 2 then 2 else if p % 5 = 3 then 3 else 4)
  have attr (i) : rep4 (tag4 (f i)) ≤ f i ∧ rep4 (tag4 (f i)) % 5 = f i % 5 := by
    obtain ⟨pr,dv⟩ := hf i
    generalize he : f i = p at pr dv ⊢
    have ne (q) (hq : q ∈ ({2,3,5,7} : Finset ℕ)) : p ≠ q :=
      fun h => exclude q hq (h ▸ dv)
    have floor : 11 ≤ p := by
      by_contra! low
      interval_cases p <;> norm_num at *
    have n5 : ¬5 ∣ p := fun h => exclude 5 (by decide) (h.trans dv)
    apply rep4_spec floor (fun h => n5 (Nat.dvd_of_mod_eq_zero h))
    · rintro rfl; norm_num at pr
    · rintro rfl; norm_num at pr
  let tags := fun i => tag4 (f i)
  have hc := cert4 (tags 0) (tags 1) (tags 2) (tags 3) (tags 4)
  have eqn : ![rep4 (tags 0),rep4 (tags 1),rep4 (tags 2),rep4 (tags 3),rep4 (tags 4)] =
       (fun i => rep4 (tags i)) := by funext i; fin_cases i <;> rfl
  change (fun f : Fin 5 → ℕ => (∃ s : Finset (Fin 5), s ≠ univ ∧ 100 ≤ 4 * (∏ i ∈ s, f i) ∧
      (4 * (∏ i ∈ s, f i) + 1) % 5 = 0)) ![rep4 (tags 0),rep4 (tags 1),rep4 (tags 2),rep4 (tags 3),rep4 (tags 4)] at hc
  rw [eqn] at hc
  exact obstruction (by decide : 2 ≤ 5) (by decide) (fun i => (hf i).1.two_le) hprod odd
    (lift_cert (fun i => (attr i).1) (fun i => (attr i).2) hc) restriction

theorem cert8_actual {m : ℕ} (odd : Odd m)
    (exclude : ∀ p : ℕ, p ∈ ({2,3,7} : Finset ℕ) → ¬p ∣ m)
    (restriction : ∀ d, d ∣ m → d < m → 100 ≤ 8*d → (8*d+1).Prime) :
    m.primeFactorsList.length ≤ 2 := by
  by_contra! many
  have mpos : 0 < m := by obtain ⟨z, hz⟩ := odd; omega
  obtain ⟨f,hf,hprod⟩ := take_prime_factors (k:=3) mpos.ne' (by omega)
  let rep8 := (![13,5] : Fin 2 → ℕ)
  let tag8 := (fun p : ℕ => if p % 3 = 1 then (0 : Fin 2) else 1)
  have attr (i) : rep8 (tag8 (f i)) ≤ f i ∧ rep8 (tag8 (f i)) % 3 = f i % 3 := by
    obtain ⟨pr,dv⟩ := hf i
    generalize he : f i = p at pr dv ⊢
    have ne (q) (hq : q ∈ ({2,3,7} : Finset ℕ)) : p ≠ q :=
      fun h => exclude q hq (h ▸ dv)
    have floor : 5 ≤ p := by
      by_contra! low
      interval_cases p <;> norm_num at *
    have n3 : ¬3 ∣ p := fun h => exclude 3 (by decide) (h.trans dv)
    apply rep8_spec floor (fun h => n3 (Nat.dvd_of_mod_eq_zero h)) (ne 7 (by decide))
    rintro rfl; norm_num at pr
  let tags := fun i => tag8 (f i)
  have hc := cert8 (tags 0) (tags 1) (tags 2)
  have eqn : ![rep8 (tags 0),rep8 (tags 1),rep8 (tags 2)] =
       (fun i => rep8 (tags i)) := by funext i; fin_cases i <;> rfl
  change (fun f : Fin 3 → ℕ => (∃ s : Finset (Fin 3), s ≠ univ ∧ 100 ≤ 8 * (∏ i ∈ s, f i) ∧
      (8 * (∏ i ∈ s, f i) + 1) % 3 = 0)) ![rep8 (tags 0),rep8 (tags 1),rep8 (tags 2)] at hc
  rw [eqn] at hc
  exact obstruction (by decide : 2 ≤ 3) (by decide) (fun i => (hf i).1.two_le) hprod odd
    (lift_cert (fun i => (attr i).1) (fun i => (attr i).2) hc) restriction
theorem odd_multiple_residue {s m d : ℕ} (hs : 0 < s) (hdpos : 0 < d)
    (odd : Odd m) (hd : d ∣ m) : (s*m) % (2*(s*d)) = s*d := by
  obtain ⟨u,hu⟩ := hd
  have hodd : Odd u := (Nat.odd_mul.mp (hu ▸ odd)).2
  obtain ⟨j,hj⟩ := hodd
  have eqn : s*m = s*d+(2*(s*d))*j := by rw [hu,hj]; ring
  have hpos : 0 < s*d := Nat.mul_pos hs hdpos
  rw [eqn,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

theorem shape {a : ℕ} (four : 4 ∣ a) (nhigh : ¬128 ∣ a)
    (sieve : ∀ t ∈ ({12,16,20,24,28,32,56,64} : Finset ℕ), a % (2*t) ≠ t)
    (res : ∀ t, 100 ≤ t → ¬(t+1).Prime → a % (2*t) = t → a ≤ t) :
    (∃ m, a=4*m ∧ Odd m ∧ m.primeFactorsList.length ≤ 4) ∨
    (∃ m, a=8*m ∧ Odd m ∧ m.primeFactorsList.length ≤ 2) := by
  have h16 := sieve 16 (by decide)
  have h32 := sieve 32 (by decide)
  have h64 := sieve 64 (by decide)
  have rem : a % 8 = 4 ∨ a % 16 = 8 := by omega
  rcases rem with h4|h8
  · let m := a/4
    have eqn : a = 4*m := by dsimp [m]; omega
    have odd : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
    refine Or.inl ⟨m,eqn,odd,cert4_actual odd ?_ (divisor_prime (by decide) eqn odd res)⟩
    intro p hp dv
    have nod2 : ¬ 2 ∣ m := by have := Nat.odd_iff.mp odd; omega
    rw [eqn] at sieve
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact nod2 dv
    · exact sieve 12 (by decide) (odd_multiple_residue (s:=4) (by decide) (by decide) odd dv)
    · exact sieve 20 (by decide) (odd_multiple_residue (s:=4) (by decide) (by decide) odd dv)
    · exact sieve 28 (by decide) (odd_multiple_residue (s:=4) (by decide) (by decide) odd dv)
  · let m := a/8
    have eqn : a = 8*m := by dsimp [m]; omega
    have odd : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
    refine Or.inr ⟨m,eqn,odd,cert8_actual odd ?_ (divisor_prime (by decide) eqn odd res)⟩
    intro p hp dv
    have nod2 : ¬ 2 ∣ m := by have := Nat.odd_iff.mp odd; omega
    rw [eqn] at sieve
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact nod2 dv
    · exact sieve 24 (by decide) (odd_multiple_residue (s:=8) (by decide) (by decide) odd dv)
    · exact sieve 56 (by decide) (odd_multiple_residue (s:=8) (by decide) (by decide) odd dv)

set_option maxRecDepth 8192 in
theorem small_sieve {a : ℕ} (sieve : ∀ d ∈ ({10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) :
    ∀ t ∈ ({12,16,20,24,28,32,56,64} : Finset ℕ), a % (2*t) ≠ t := by
  intro t ht
  apply sieve
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide


def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    (∀ d ∈ ({10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
      (¬128∣padicValNat 2 n ∧
      ∀T : ℕ,100≤T → ¬(T+1).Prime → padicValNat 2 n%(2*T)=T → padicValNat 2 n≤T) →
      (∃ m : ℕ, padicValNat 2 n = 4*m ∧ Odd m ∧ m.primeFactorsList.length ≤ 4) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    (∀ d ∈ ({10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
      (¬128∣padicValNat 2 n ∧
      ∀T : ℕ,100≤T → ¬(T+1).Prime → padicValNat 2 n%(2*T)=T → padicValNat 2 n≤T) →
      (∃ m : ℕ, padicValNat 2 n = 8*m ∧ Odd m ∧ m.primeFactorsList.length ≤ 2) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1.H3 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n perfect repeated seven sieve prior four
  rcases shape four prior.1 (small_sieve sieve) prior.2 with h4|h8
  · exact (hA n perfect repeated seven sieve prior h4).trans (le_max_left _ _)
  · exact (hB n perfect repeated seven sieve prior h8).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1
