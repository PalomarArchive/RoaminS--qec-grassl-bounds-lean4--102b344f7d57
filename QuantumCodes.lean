module
/- Copyright 2026 Romain Kocupyr.
Released under Apache 2.0 license (Apache-2.0).
-/
public import Mathlib
@[expose] public section

namespace QEC
abbrev Letter := Bool × Bool
abbrev WordP (n : ℕ) := Fin n → Letter
variable {n : ℕ}
def plus (x y : Letter) : Letter := (xor x.1 y.1, xor x.2 y.2)
def addP (x y : WordP n) : WordP n := fun i => plus (x i) (y i)
def unitP (n : ℕ) : WordP n := fun _ => (false,false)
def wt (a : Letter) : ℕ := if a = (false,false) then 0 else 1
def pauliWeight (x : WordP n) : ℕ := ∑ i, wt (x i)
def localSign (x y : Letter) : ℤ :=
  if xor (x.1 && y.2) (x.2 && y.1) then -1 else 1
def chi (x y : WordP n) : ℤ := ∏ i, localSign (x i) (y i)
def sympInner (x y : WordP n) : Bool := decide (chi x y ≠ 1)
def Isotropic (S : Finset (WordP n)) : Prop :=
  unitP n ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, addP x y ∈ S) ∧
  ∀ x ∈ S, ∀ y ∈ S, sympInner x y = false
def centralizer (S : Finset (WordP n)) : Finset (WordP n) :=
  Finset.univ.filter fun e => ∀ x ∈ S, sympInner x e = false
def shadow (S : Finset (WordP n)) : Finset (WordP n) :=
  Finset.univ.filter fun e => ∀ x ∈ S, (-1 : ℤ)^pauliWeight x * chi x e = 1
def Code (k d : ℕ) (S : Finset (WordP n)) : Prop :=
  k ≤ n ∧ Isotropic S ∧ S.card = 2^(n-k) ∧
  ∀ e ∈ centralizer S, pauliWeight e < d → e ∈ S
def IsStabilizerCode (n k d : ℕ) : Prop := ∃ S : Finset (WordP n), Code k d S
def IsCSSCode (n k d : ℕ) : Prop :=
  ∃ S : Finset (WordP n), Code k d S ∧
    ∀ x ∈ S, (fun i => ((x i).1,false)) ∈ S ∧ (fun i => (false,(x i).2)) ∈ S
def A (S : Finset (WordP n)) (j : ℕ) : ℤ :=
  ∑ e ∈ S, if pauliWeight e = j then (1 : ℤ) else 0
def B (S : Finset (WordP n)) := A (centralizer S)
def shift (a : ℤ) (f : ℕ → ℤ) (i : ℕ) := f i + a * f (i+1)
def steps (a : ℤ) (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => f
  | m+1 => shift a (steps a f m)
def transform (n i : ℕ) (f : ℕ → ℤ) : ℤ :=
  steps (-1) (steps 3 f (n-i)) i 0
def K (n j i : ℕ) : ℤ := transform n i (fun t => if t = j then 1 else 0)

lemma wt_le (x : WordP n) : pauliWeight x ≤ n := by
  calc
    _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => by unfold wt; split <;> omega
    _ = _ := by simp

lemma isoChi {S : Finset (WordP n)} (h : Isotropic S) {x y : WordP n}
    (hx : x ∈ S) (hy : y ∈ S) : chi x y = 1 := by
  simpa [sympInner] using h.2.2 x hx y hy

lemma chi_add (x y z : WordP n) :
    chi (addP x y) z = chi x z * chi y z := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ =>
    (show ∀ a b c : Letter, localSign (plus a b) c = localSign a c * localSign b c
      by decide) (x i) (y i) (z i)

lemma parity_add (x y : WordP n) :
    (-1 : ℤ)^pauliWeight (addP x y) =
      (-1 : ℤ)^pauliWeight x * (-1 : ℤ)^pauliWeight y * chi x y := by
  unfold chi pauliWeight
  simp only [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ =>
    (show ∀ a b : Letter, (-1 : ℤ)^wt (plus a b) =
      (-1 : ℤ)^wt a * (-1 : ℤ)^wt b * localSign a b by decide) (x i) (y i)

lemma orthog {S : Finset (WordP n)} (h : Isotropic S) (g : WordP n → ℤ)
    (hg : ∀ x ∈ S, ∀ y ∈ S, g (addP x y) = g x * g y) :
    (∑ x ∈ S, g x) = if ∀ x ∈ S, g x = 1 then (S.card : ℤ) else 0 := by
  split
  · rename_i ha
    calc
      _ = ∑ _x ∈ S, (1 : ℤ) := Finset.sum_congr rfl ha
      _ = _ := by simp
  · rename_i ha
    push Not at ha
    obtain ⟨x,hx,hne⟩ := ha
    have inv : ∀ y, addP x (addP x y) = y := by
      intro y
      funext i
      exact (show ∀ a b : Letter, plus a (plus a b) = b by decide) (x i) (y i)
    have eq : g x * (∑ y ∈ S, g y) = ∑ y ∈ S, g y := by
      rw [Finset.mul_sum]
      exact Finset.sum_bij' (fun y _ => addP x y) (fun y _ => addP x y)
        (fun y hy => h.2.1 x hx y hy) (fun y hy => h.2.1 x hx y hy)
        (fun y _ => inv y) (fun y _ => inv y) (fun y hy => (hg x hx y hy).symm)
    exact (mul_eq_zero.mp (show (g x - 1) * (∑ y ∈ S, g y) = 0 by
      rw [sub_mul, one_mul, eq, sub_self])).resolve_left (sub_ne_zero.mpr hne)

lemma commute (a b : ℤ) (f : ℕ → ℤ) (r : ℕ) :
    steps a (shift b f) r = shift b (steps a f r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [steps, ih]
    funext i
    unfold shift
    ring

lemma own (a : ℤ) (f : ℕ → ℤ) (r : ℕ) :
    steps a (shift a f) r = steps a f (r+1) := by rw [commute]; rfl

lemma fourier (x : WordP n) (f : ℕ → ℤ) :
    (∑ e : WordP n, chi x e * f (pauliWeight e)) = transform n (pauliWeight x) f := by
  induction n generalizing f with
  | zero => simp [WordP, pauliWeight, chi, transform, steps]
  | succ n ih =>
    let z : WordP n := Fin.tail x
    let a : ℤ := if x 0 = (false,false) then 3 else -1
    have local_sum (i : ℕ) : (∑ b : Letter, localSign (x 0) b * f (wt b + i)) =
        shift a f i := by
      unfold a
      generalize x 0 = p
      rcases p with ⟨u,v⟩
      cases u <;> cases v <;>
        simp [Letter, Fintype.sum_prod_type, wt, localSign, shift,
          Nat.add_comm] <;> ring
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Letter)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    have eq (b : Letter) (y : WordP n) :
        chi x (e (b,y)) = localSign (x 0) b * chi z y ∧
        pauliWeight (e (b,y)) = wt b + pauliWeight y := by
      simp [e, z, chi, pauliWeight, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.tail]
    calc
      _ = ∑ y : WordP n, chi z y * shift a f (pauliWeight y) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← local_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [(eq b y).1, (eq b y).2]
        ring
      _ = _ := by
        rw [ih z, show pauliWeight x = wt (x 0) + pauliWeight z from
          Fin.sum_univ_succ (fun i => wt (x i))]
        have hz := wt_le z
        unfold transform a wt
        split
        · rw [zero_add, show n+1-pauliWeight z = n-pauliWeight z+1 by omega, own]
        · rw [show n+1-(1+pauliWeight z) = n-pauliWeight z by omega,
              commute, own, Nat.add_comm 1]

lemma mac {S : Finset (WordP n)} (h : Isotropic S) (f : ℕ → ℤ) :
    (∑ x ∈ S, transform n (pauliWeight x) f) =
    (S.card : ℤ) * ∑ e ∈ centralizer S, f (pauliWeight e) := by
  simp only [← fourier]
  rw [Finset.sum_comm, centralizer, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_mul, orthog h (fun x => chi x e) (fun x _ y _ => chi_add x y e)]
  simp [sympInner, ite_mul, mul_ite]

lemma shad {S : Finset (WordP n)} (h : Isotropic S) (f : ℕ → ℤ) :
    (∑ x ∈ S, (-1 : ℤ)^pauliWeight x * transform n (pauliWeight x) f) =
    (S.card : ℤ) * ∑ e ∈ shadow S, f (pauliWeight e) := by
  simp only [← fourier, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm, shadow, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_mul, orthog h (fun x => (-1 : ℤ)^pauliWeight x * chi x e)]
  · simp [ite_mul]
  · intro x hx y hy
    rw [parity_add, isoChi h hx hy, chi_add]
    ring

theorem macWilliams {S : Finset (WordP n)} (h : Isotropic S) (j : ℕ) :
    (∑ x ∈ S, K n j (pauliWeight x)) = (S.card : ℤ) * B S j := by
  exact mac h (fun t => if t = j then 1 else 0)

theorem rains {S : Finset (WordP n)} (h : Isotropic S) (j : ℕ) :
    0 ≤ ∑ x ∈ S, (-1 : ℤ)^pauliWeight x * K n j (pauliWeight x) := by
  unfold K
  rw [shad h]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by split <;> simp)

theorem dualExclude {k d : ℕ} (f g : ℕ → ℤ)
    (hf : ∀ i ≤ n, d ≤ i → f i = 0) (hg : ∀ i ≤ n, 0 ≤ g i)
    (hp : ∀ i ≤ n, (2:ℤ)^(n-k) * f i <
      transform n i f - (-1:ℤ)^i * transform n i g) :
    ¬ IsStabilizerCode n k d := by
  rintro ⟨S,_,h,hc,hd⟩
  have eq : (∑ e ∈ centralizer S, f (pauliWeight e)) = ∑ e ∈ S, f (pauliWeight e) := by
    symm
    apply Finset.sum_subset
    · intro e he
      simp only [centralizer, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun x hx => h.2.2 x hx e he
    · intro e he hn
      exact hf _ (wt_le e) (le_of_not_gt fun lt => hn (hd e he lt))
  have lt := Finset.sum_lt_sum_of_nonempty (show S.Nonempty from ⟨_,h.1⟩)
    (fun x _ => hp (pauliWeight x) (wt_le x))
  rw [Finset.sum_sub_distrib, mac h, shad h, eq, ← Finset.mul_sum, hc,
    Nat.cast_pow, Nat.cast_ofNat] at lt
  exact (not_lt_of_ge (sub_le_self _ (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => hg _ (wt_le i))))) lt

end QEC
