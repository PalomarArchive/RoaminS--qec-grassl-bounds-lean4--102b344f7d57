module
/- Copyright 2026 Romain Kocupyr.
Released under Apache 2.0 license (Apache-2.0).
-/
public import QuantumCodes
@[expose] public section

namespace QEC
variable {n k d : ℕ}

theorem not_code_of_le_d {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    ¬ IsStabilizerCode n k d₁ → ¬ IsStabilizerCode n k d₂ := by
  rintro hn ⟨S,hk,hs,hc,hd⟩
  exact hn ⟨S,hk,hs,hc,fun e he lt => hd e he (lt.trans_le h)⟩

def padP (b : Bool) (x : WordP n) : WordP (n+1) :=
  Fin.cons (false,b) x

lemma padChi (b c : Bool) (x y : WordP n) :
    chi (padP b x) (padP c y) = chi x y := by
  simp [chi, padP, Fin.prod_univ_succ, localSign]

lemma padAdd (b c : Bool) (x y : WordP n) :
    addP (padP b x) (padP c y) = padP (xor b c) (addP x y) := by
  funext i
  cases i using Fin.cases <;> simp [padP, addP, plus]

def enlarged (S : Finset (WordP n)) : Finset (WordP (n+1)) :=
  (Finset.univ ×ˢ S).image (fun t : Bool × WordP n => padP t.1 t.2)

lemma mem_enlarged {S : Finset (WordP n)} {x : WordP (n+1)} :
    x ∈ enlarged S ↔ ∃ b y, y ∈ S ∧ padP b y = x := by
  simp [enlarged, Finset.mem_image]

lemma padZero : padP false (unitP n) = unitP (n+1) := by
  funext i
  cases i using Fin.cases <;> simp [padP, unitP]

theorem not_code_of_next_n :
    ¬ IsStabilizerCode (n+1) k d → ¬ IsStabilizerCode n k d := by
  rintro hn ⟨S,hk,hs,hc,hd⟩
  apply hn
  refine ⟨enlarged S, by omega, ⟨mem_enlarged.mpr ⟨false,_,hs.1,padZero⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨b,u,hu,rfl⟩ := mem_enlarged.mp hx
    obtain ⟨c,v,hv,rfl⟩ := mem_enlarged.mp hy
    exact mem_enlarged.mpr ⟨_,_,hs.2.1 u hu v hv,(padAdd b c u v).symm⟩
  · intro x hx y hy
    obtain ⟨b,u,hu,rfl⟩ := mem_enlarged.mp hx
    obtain ⟨c,v,hv,rfl⟩ := mem_enlarged.mp hy
    simp [sympInner, padChi, isoChi hs hu hv]
  · have inj : Function.Injective (fun t : Bool × WordP n => padP t.1 t.2) := by
      rintro ⟨b,x⟩ ⟨c,y⟩ h
      have hb : b = c := by simpa [padP] using congrFun h 0
      have he : x = y := by
        funext i
        simpa [padP] using congrFun h i.succ
      simp [hb,he]
    rw [enlarged, Finset.card_image_of_injective _ inj, Finset.card_product, hc,
        show n+1-k = n-k+1 by omega, pow_succ]
    simp [Nat.mul_comm]
  · intro e he hw
    have H := (Finset.mem_filter.mp he).2
    have hz := H (padP true (unitP n)) (mem_enlarged.mpr ⟨_,_,hs.1,rfl⟩)
    have h0 : (e 0).1 = false := by
      by_contra! h
      have hh : (e 0).1 = true := by simpa using h
      simp [sympInner, chi, Fin.prod_univ_succ, localSign, padP, unitP, hh] at hz
    let x : WordP n := Fin.tail e
    have eq : padP (e 0).2 x = e := by
      funext i
      cases i using Fin.cases <;> simp [padP, x, Fin.tail]
      exact Prod.ext h0.symm rfl
    have hx : x ∈ centralizer S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro y hy
      have hp := H (padP false y) (mem_enlarged.mpr ⟨_,_,hy,rfl⟩)
      rw [← eq] at hp
      simpa only [sympInner, padChi] using hp
    have hl : pauliWeight x ≤ pauliWeight e := by
      rw [show pauliWeight e = wt (e 0) + pauliWeight x from Fin.sum_univ_succ (fun i => wt (e i))]
      omega
    exact mem_enlarged.mpr ⟨_,_,hd x hx (lt_of_le_of_lt hl hw),eq⟩

lemma shorter {N : ℕ} (h : n ≤ N) (hN : ¬ IsStabilizerCode N k d) :
    ¬ IsStabilizerCode n k d := by
  induction h with
  | refl => exact hN
  | step _ ih => exact ih (not_code_of_next_n hN)

/- The coefficient of highest degree in a truncated base-B expansion is
   tested by a signed modular interval. Lower digits cannot affect its sign. -/
def enc (B : ℤ) (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0
  | m+1 => B * enc B f m + f (m+1)

lemma enc_shift (B a : ℤ) (f : ℕ → ℤ) (m : ℕ) :
    enc B (shift a f) m = (1+a*B)*enc B f m - a*B^(m+1)*f 0 + a*f (m+1) := by
  induction m with
  | zero => simp [enc, shift]; ring
  | succ m ih =>
    simp only [enc, ih, shift, pow_succ B (m+1)]
    ring

def Small (m : ℕ) (f : ℕ → ℤ) (L : ℤ) : Prop :=
  (∀ j, m < j → f j = 0) ∧ ∀ j, |f j| ≤ L

lemma iter_spec {m : ℕ} {a L : ℤ} {f : ℕ → ℤ} (ha : |a| ≤ 3) (_hl : 0 ≤ L)
    (hf : Small m f L) (B : ℤ) (r : ℕ) :
    Small m (steps a f r) (4^r*L) ∧
    ∃ z : ℤ, (1+a*B)^r * enc B f m = enc B (steps a f r) m + z*B^(m+1) := by
  induction r with
  | zero => exact ⟨by simpa [steps] using hf, 0, by simp [steps]⟩
  | succ r ih =>
    obtain ⟨⟨hs,hb⟩,z,hz⟩ := ih
    rw [steps]
    constructor
    · constructor
      · intro j hj
        simp [shift, hs j hj, hs (j+1) (by omega)]
      · intro j
        rw [shift, pow_succ]
        calc
          _ ≤ |steps a f r j| + |a * steps a f r (j+1)| := abs_add_le _ _
          _ ≤ 4^r*L + 3*(4^r*L) := by
            rw [abs_mul]
            exact add_le_add (hb _) (mul_le_mul ha (hb _) (abs_nonneg _) (by norm_num))
          _ = _ := by ring
    · refine ⟨(1+a*B)*z + a*steps a f r 0, ?_⟩
      rw [pow_succ' (1+a*B), mul_assoc, hz, enc_shift, hs (m+1) (by omega)]
      ring

lemma transform_spec {m : ℕ} {L : ℤ} {f : ℕ → ℤ} (hl : 0 ≤ L) (hf : Small m f L)
    (B : ℤ) (i : ℕ) (hi : i ≤ n) :
    ∃ (u : ℕ → ℤ) (z : ℤ), Small m u (4^n*L) ∧ u 0 = transform n i f ∧
      (1-B)^i*(1+3*B)^(n-i)*enc B f m = enc B u m + z*B^(m+1) := by
  obtain ⟨h,z,hz⟩ := iter_spec (a := 3) (by norm_num) hl hf B (n-i)
  obtain ⟨h',w,hw⟩ := iter_spec (a := -1) (by norm_num) (by positivity) h B i
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hi] at h'
  refine ⟨_, (1-B)^i*z+w,h',rfl,?_⟩
  rw [show (1:ℤ)+ -1*B = 1-B by ring] at hw
  rw [mul_assoc, hz, mul_add, hw]
  ring

lemma enc_error {B L : ℤ} (hb : 0 < B) (hl : 8*L+1 ≤ B)
    {f : ℕ → ℤ} (hf : ∀ j, |f j| ≤ L) (m : ℕ) :
    8 * |enc B f m - B^m * f 0| ≤ B^m - 1 := by
  induction m with
  | zero => simp [enc]
  | succ m ih =>
    rw [enc, pow_succ', mul_assoc B (B^m), add_sub_right_comm, ← mul_sub]
    apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num : (0:ℤ) ≤ 8))
    rw [abs_mul, abs_of_pos hb]
    linarith only [mul_le_mul_of_nonneg_left ih hb.le,hf (m+1),hl]

lemma extract_pos {B q L F G U V A J M Z : ℤ}
    (hb : 64*L+1 ≤ B) (hq : 0 < q) (hl : 0 ≤ L)
    (hf : |F| ≤ L) (hg : |G| ≤ L) (_hm : 0 ≤ M) (hml : M ≤ L)
    (hu : 8*|U-q*F| ≤ q-1) (hv : 8*|V-q*G| ≤ q-1)
    (hj : |J| = 1) (he : A = 2*(U-J*V-q*M) + Z*(B*q))
    (h1 : q ≤ A % (B*q)) (h2 : 2*(A % (B*q)) < B*q) :
    M < F-J*G := by
  let D := 2*(U-J*V-q*M)
  have he' : A % (B*q) = D % (B*q) := by
    rw [he, Int.add_mul_emod_self_right]
  rw [he'] at h1 h2
  have huv : 8*|(U-J*V)-q*(F-J*G)| ≤ 2*(q-1) := by
    rw [show U-J*V-q*(F-J*G) = (U-q*F)-J*(V-q*G) by ring]
    have h := abs_add_le (U-q*F) (-(J*(V-q*G)))
    rw [abs_neg,abs_mul,hj,one_mul,← sub_eq_add_neg] at h
    linarith
  have low : -(2*L) ≤ F-J*G := by
    have hg' : |J*G| ≤ L := by rwa [abs_mul,hj,one_mul]
    linarith [(abs_le.mp hf).1, (abs_le.mp hg').2]
  have hw : 0 < B*q := mul_pos (by omega) hq
  have hd : 0 ≤ D := by
    by_contra! neg
    have bnd : -(B*q) < 2*D := by
      unfold D
      linarith only [mul_le_mul_of_nonneg_left low hq.le,
        mul_le_mul_of_nonneg_left hml hq.le, mul_le_mul_of_nonneg_left hb hq.le,
        hq,mul_nonneg hq.le hl,huv,neg_le_abs ((U-J*V)-q*(F-J*G))]
    have hmod : D % (B*q) = D + B*q := by
      have eq : (D + B*q) % (B*q) = D % (B*q) := by
        simpa only [one_mul] using Int.add_mul_emod_self_right D 1 (B*q)
      rw [← eq, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  by_contra! h
  have hd' : D < q := by
    unfold D
    linarith only [mul_le_mul_of_nonneg_left h hq.le, huv, hq,
      le_abs_self ((U-J*V)-q*(F-J*G))]
  rw [Int.emod_eq_of_lt hd (by nlinarith)] at h1
  omega

def checkRows (P : ℕ → Prop) [DecidablePred P] : ℕ → Bool
  | 0 => decide (P 0)
  | r+1 => decide (P (r+1)) && checkRows P r

lemma checked {P : ℕ → Prop} [DecidablePred P] (r : ℕ)
    (h : checkRows P r = true) : ∀ i ≤ r, P i := by
  induction r with
  | zero =>
    simp [checkRows] at h
    simpa using h
  | succ r ih =>
    rw [checkRows, Bool.and_eq_true, decide_eq_true_eq] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with he | hl
    · exact he.symm ▸ h.1
    · exact ih h.2 i (Nat.le_of_lt_succ hl)

def coeff (m : ℕ) (xs : List ℤ) (i : ℕ) : ℤ :=
  if i ≤ m then xs[i]?.getD 0 else 0

def base (n : ℕ) (L : ℤ) := 128 * (4^n * L)
def bounds (n k m : ℕ) (B : ℤ) (f g : ℕ → ℤ) (i : ℕ) : Prop :=
  let q := B^m
  let A := 2*((1-B)^i*(1+3*B)^(n-i)*(enc B f m - (-1:ℤ)^i*enc B g m) -
    q*((2:ℤ)^(n-k)*f i))
  q ≤ A % (B*q) ∧ 2*(A % (B*q)) < B*q

instance (n k m : ℕ) (B : ℤ) (f g : ℕ → ℤ) (i : ℕ) :
    Decidable (bounds n k m B f g i) := by
  unfold bounds
  dsimp only
  infer_instance

def valid (n k d m : ℕ) (L : ℤ) (C Y : List ℤ) : Bool :=
  let f := coeff m C
  let g := coeff m Y
  decide (m ≤ n ∧ 0 < L) &&
    checkRows (fun i => (d ≤ i → f i = 0) ∧ 0 ≤ f i ∧ f i ≤ L ∧ 0 ≤ g i ∧ g i ≤ L) n &&
    checkRows (bounds n k m (base n L) f g) n

theorem from_valid {b m : ℕ} {L : ℤ} {C Y : List ℤ}
    (h : valid n b d m L C Y = true) (hk : b ≤ k) :
    ¬ IsStabilizerCode n k d := by
  unfold valid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hm,hpos⟩,hfg⟩,hb⟩ := h
  have hl := hpos.le
  let f := coeff m C
  let g := coeff m Y
  have H := checked n hfg
  have hf : Small m f L := by
    refine ⟨fun j hj => by simp [f,coeff,not_le.mpr hj],fun j => ?_⟩
    by_cases hj : j ≤ n
    · exact abs_le.mpr ⟨(neg_nonpos.mpr hl).trans (H j hj).2.1,(H j hj).2.2.1⟩
    · simpa [f,coeff,show ¬j ≤ m by omega] using hl
  have hg : Small m g L := by
    refine ⟨fun j hj => by simp [g,coeff,not_le.mpr hj],fun j => ?_⟩
    by_cases hj : j ≤ n
    · exact abs_le.mpr ⟨(neg_nonpos.mpr hl).trans (H j hj).2.2.2.1,(H j hj).2.2.2.2⟩
    · simpa [g,coeff,show ¬j ≤ m by omega] using hl
  refine dualExclude f g (fun i hi => (H i hi).1) (fun i hi => (H i hi).2.2.2.1) ?_
  intro i hi
  let B := base n L
  let D : ℤ := 4^n * L
  have hd' : 0 < D := by unfold D; positivity
  have hd := hd'.le
  have hB : 64*D+1 ≤ B := by change 64*D+1 ≤ 128*D; omega
  have hp : 0 < B := by omega
  obtain ⟨u,z,hu,h0,hz⟩ := transform_spec hl hf B i hi
  obtain ⟨v,w,hv,h1,hw⟩ := transform_spec hl hg B i hi
  rw [← h0, ← h1]
  have hfi : 0 ≤ f i := (H i hi).2.1
  have hfl : f i ≤ L := (H i hi).2.2.1
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) (show n-k ≤ n-b by omega)) hfi)
  have he : (2:ℤ)^(n-b)*f i ≤ D := by
    exact mul_le_mul ((pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2)
      (Nat.sub_le n b)).trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℤ) ≤ 4) n))
      hfl hfi (by positivity)
  have hh := checked n hb i hi
  refine extract_pos (Z := 2*(z-(-1:ℤ)^i*w)) hB (pow_pos hp m) hd (hu.2 0) (hv.2 0)
    (by positivity) he (enc_error hp (by omega) hu.2 m) (enc_error hp (by omega) hv.2 m)
    (by simp) ?_ hh.1 hh.2
  change 2*((1-B)^i*(1+3*B)^(n-i)*(enc B f m - (-1:ℤ)^i*enc B g m) -
    B^m*((2:ℤ)^(n-b)*f i)) = _
  rw [mul_sub ((1-B)^i*(1+3*B)^(n-i)), hz,
      mul_left_comm ((1-B)^i*(1+3*B)^(n-i)) ((-1:ℤ)^i), hw, pow_succ]
  ring

end QEC
