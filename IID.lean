import Limits
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.BigOperators.Fin

/- Exact finite laws. All sums include zero-probability outcomes. -/
noncomputable section
open Finset Rollout
namespace BinaryIID

lemma binStep (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    mix (n+1) f p = mix n (fun j => (1-p)*f j + p*f (j+1)) p := by
  unfold mix
  rw [sum_range_succ' _ (n+1)]
  simp only [mul_add, sum_add_distrib]
  have mid : ∀ j ∈ range (n+1), bin (n+1) (j+1) p * f (j+1) =
      bin n (j+1) p * ((1-p)*f (j+1)) + bin n j p * (p*f (j+1)) := by
    intro j hj
    have hj' : j ≤ n := by simpa using hj
    rcases hj'.eq_or_lt with rfl|h
    · simp [bin, pow_succ]; ring
    · simp only [bin, Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub, Nat.cast_add]
      conv_lhs => rw [show n-j = n-(j+1)+1 by omega]
      rw [show n-j = n-(j+1)+1 by omega]
      simp only [pow_succ]
      ring
  rw [sum_congr rfl mid, sum_add_distrib]
  have shift : ∑ j ∈ range (n+1), bin n (j+1) p * ((1-p)*f (j+1)) +
      bin (n+1) 0 p * f 0 = ∑ j ∈ range (n+1), bin n j p * ((1-p)*f j) := by
    rw [sum_range_succ _ n, sum_range_succ' (fun j => bin n j p * ((1-p)*f j)) n]
    simp [bin, pow_succ]
    ring
  linarith only [shift]

lemma mixOne (n : ℕ) (p : ℝ) : mix n (fun _ => 1) p = 1 := by
  induction n with
  | zero => simp [mix, bin]
  | succ n ih => rw [binStep]; simpa using ih

variable {α : Type} [Fintype α]
structure Law (α : Type) [Fintype α] where
  mass : α → ℝ
  nn : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1
  label : α → Bool
  score : α → ℝ

namespace Law
variable (M : Law α)

def part (b : Bool) (a : α) : ℝ := if M.label a = b then M.mass a else 0
def prob (b : Bool) := ∑ a, M.part b a
def p := M.prob true
def mu (b : Bool) := (∑ a, M.part b a * M.score a) / M.prob b
def noise (b : Bool) := (∑ a, M.part b a * (M.score a - M.mu b)^2) / M.prob b

lemma nnPart (b : Bool) (a : α) : 0 ≤ M.part b a := by
  unfold part
  split
  · exact M.nn a
  · exact le_rfl

lemma nnProb (b : Bool) : 0 ≤ M.prob b := sum_nonneg fun a _ => M.nnPart b a

lemma probFalse : M.prob false = 1-M.p := by
  apply eq_sub_of_add_eq
  unfold p prob
  rw [← sum_add_distrib, ← M.total]
  apply sum_congr rfl
  intro a _
  cases h : M.label a <;> simp [part,h]

lemma bounds : 0 ≤ M.p ∧ M.p ≤ 1 := by
  exact ⟨M.nnProb true, sub_nonneg.mp (M.probFalse ▸ M.nnProb false)⟩

lemma nnNoise (b : Bool) : 0 ≤ M.noise b :=
  div_nonneg (sum_nonneg fun a _ => mul_nonneg (M.nnPart b a) (sq_nonneg _)) (M.nnProb b)

lemma unnormalize (b : Bool) (f : α → ℝ) :
    M.prob b * ((∑ a, M.part b a * f a) / M.prob b) = ∑ a, M.part b a * f a := by
  by_cases h : M.prob b = 0
  · rw [h, zero_mul]
    symm
    exact sum_eq_zero fun a ha => by
      rw [(sum_eq_zero_iff_of_nonneg (fun x _ => M.nnPart b x)).mp h a ha, zero_mul]
  · field_simp

lemma first (b : Bool) : ∑ a, M.part b a * M.score a = M.prob b * M.mu b :=
  (M.unnormalize b M.score).symm

lemma second (b : Bool) : ∑ a, M.part b a * M.score a ^ 2 =
    M.prob b * (M.mu b ^ 2 + M.noise b) := by
  have h : M.prob b * M.noise b =
      ∑ a, M.part b a * (M.score a - M.mu b)^2 := M.unnormalize b _
  have e : (∑ a, M.part b a * (M.score a - M.mu b)^2) =
      (∑ a, M.part b a * M.score a^2) - 2 * M.mu b * (∑ a, M.part b a * M.score a) +
        (∑ a, M.part b a) * M.mu b^2 := by
    rw [mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [e, M.first] at h
  change _ = _ - _ + M.prob b * _ at h
  linarith only [h]

def cnt {n : ℕ} (x : Fin n → α) : ℕ := ∑ i, if M.label (x i) then 1 else 0
def law {n : ℕ} (x : Fin n → α) := ∏ i, M.mass (x i)
def linear {n : ℕ} (x : Fin n → α) (c : Bool → ℝ) :=
  ∑ i, c (M.label (x i)) * M.score (x i)

lemma count_le {n : ℕ} (x : Fin n → α) : M.cnt x ≤ n := by
  calc
    _ ≤ ∑ _i : Fin n, 1 := sum_le_sum fun i _ => by split <;> decide
    _ = n := by simp

def quad (A B C t v : ℝ) := A*(t^2+v) + B*t + C

lemma atom (b : Bool) (A B C t v c : ℝ) :
    ∑ a, M.part b a * quad A B C (t + c*M.score a) v =
      M.prob b * quad A B C (t + c*M.mu b) (v + c^2*M.noise b) := by
  calc
    _ = quad A B C t v * (∑ a, M.part b a) +
        (2*A*t+B)*c * (∑ a, M.part b a * M.score a) +
        A*c^2 * (∑ a, M.part b a * M.score a ^ 2) := by
      rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by unfold quad; ring
    _ = _ := by rw [M.first, M.second]; unfold quad prob; ring

def loc (c : Bool → ℝ) (n j : ℕ) :=
  (j:ℝ)*c true*M.mu true + ((n-j:ℕ):ℝ)*c false*M.mu false
def spread (c : Bool → ℝ) (n j : ℕ) :=
  (j:ℝ)*(c true)^2*M.noise true + ((n-j:ℕ):ℝ)*(c false)^2*M.noise false

lemma integrate (n : ℕ) (c : Bool → ℝ) (A B C t : ℝ) (f : ℕ → ℝ) :
    (∑ x : Fin n → α, M.law x * (f (M.cnt x) *
      quad A B C (t + M.linear x c) 0)) =
    mix n (fun j => f j * quad A B C (t + M.loc c n j) (M.spread c n j)) M.p := by
  induction n generalizing t f with
  | zero => simp [law,cnt,linear,mix,bin,loc,spread]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, law, cnt, linear, Fin.prod_univ_succ,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    let inc (a : α) := if M.label a then 1 else 0
    let bump (a : α) := c (M.label a) * M.score a
    have r (a : α) := ih (t + bump a) (fun j => f (inc a + j))
    have head : (∑ a, ∑ x : Fin n → α, M.mass a * M.law x *
        (f (inc a + M.cnt x) * quad A B C (t + (bump a + M.linear x c)) 0)) =
        ∑ a, M.mass a * mix n (fun j => f (inc a + j) *
          quad A B C (t + bump a + M.loc c n j) (M.spread c n j)) M.p := by
      apply sum_congr rfl
      intro a _
      rw [← r a, mul_sum]
      exact sum_congr rfl fun x _ => by rw [add_assoc t, mul_assoc]
    refine head.trans ?_
    rw [binStep]
    unfold mix
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ n := by simpa using hj
    let F (b : Bool) := f (if b then j+1 else j)
    let Q (b : Bool) (a : α) :=
      quad A B C (t + M.loc c n j + c b * M.score a) (M.spread c n j)
    calc
      _ = bin n j M.p *
          (F false * (∑ a, M.part false a * Q false a) +
           F true * (∑ a, M.part true a * Q true a)) := by
        rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum]
        apply sum_congr rfl
        intro a _
        cases h : M.label a <;>
          simp [inc,bump,F,Q,quad,part,h,Nat.add_comm] <;> ring
      _ = _ := by
        unfold Q
        rw [M.atom, M.atom, M.probFalse]
        simp only [F, Bool.false_eq_true, ↓reduceIte, loc, spread, Nat.succ_sub hj',
          Nat.succ_sub_succ_eq_sub, Nat.cast_succ]
        unfold p quad
        ring

lemma counts (n : ℕ) (f : ℕ → ℝ) :
    (∑ x : Fin n → α, M.law x * f (M.cnt x)) = mix n f M.p := by
  simpa [quad] using M.integrate n (fun _ => 0) 0 0 1 0 f

lemma totalLaw (n : ℕ) : ∑ x : Fin n → α, M.law x = 1 := by
  simpa [mixOne] using M.counts n (fun _ => 1)

-- A count-dependent coefficient is frozen on each event before integration.
lemma integrateByCount (n : ℕ) (c : ℕ → Bool → ℝ) (A B C : ℝ) :
    (∑ x : Fin n → α, M.law x * quad A B C (M.linear x (c (M.cnt x))) 0) =
    mix n (fun j => quad A B C (M.loc (c j) n j) (M.spread (c j) n j)) M.p := by
  calc
    _ = ∑ j ∈ range (n+1), ∑ x : Fin n → α, M.law x *
        ((if M.cnt x = j then 1 else 0) * quad A B C (0 + M.linear x (c j)) 0) := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      have hx := M.count_le x
      simp [ite_mul, mul_ite, hx]
    _ = _ := by
      unfold mix
      refine sum_congr rfl fun j hj => ?_
      have e := M.integrate n (c j) A B C 0 (fun i => if i = j then 1 else 0)
      simpa [mix,ite_mul,mul_ite,hj] using e

def gap := M.mu true - M.mu false
def coeff (n j : ℕ) (w : ℝ) (b : Bool) :=
  if b then w / (j:ℝ) else -w / ((n-j:ℕ):ℝ)

lemma locCoeff (n j : ℕ) (w : ℝ) (zero : j = 0 ∨ j = n → w = 0) (hj : j ≤ n) :
    M.loc (coeff n j w) n j = M.gap * w := by
  by_cases e : j = 0 ∨ j = n
  · simp [loc,coeff,zero e]
  · have hj' : (j:ℝ) ≠ 0 := by exact_mod_cast (not_or.mp e).1
    have hn : ((n-j:ℕ):ℝ) ≠ 0 := by exact_mod_cast (show n-j ≠ 0 by omega)
    simp [loc,coeff,gap]
    field_simp
    ring

lemma spreadCoeff (n j : ℕ) (w : ℝ) :
    M.spread (coeff n j w) n j = w^2 *
      (M.noise true * (j:ℝ)⁻¹ + M.noise false * ((n-j:ℕ):ℝ)⁻¹) := by
  have term (x : ℝ) : x * (w/x)^2 = w^2 * x⁻¹ := by
    by_cases h : x = 0
    · simp [h]
    · field_simp
  simp only [spread,coeff,↓reduceIte,Bool.false_eq_true,neg_div,neg_sq,term]
  ring

def update {n : ℕ} (w : ℕ → ℝ) (x : Fin n → α) :=
  M.linear x (coeff n (M.cnt x) (w (M.cnt x))) / 2

def group (n : ℕ) (w : ℕ → ℝ) (f : ℝ → ℝ) :=
  ∑ x : Fin n → α, M.law x * f (M.update w x)

lemma groupFirst {n : ℕ} (w : ℕ → ℝ) (z : ∀ j, j = 0 ∨ j = n → w j = 0) :
    2 * M.group n w id = M.gap * mix n w M.p := by
  have t := M.integrateByCount n (fun j => coeff n j (w j)) 0 1 0
  simp only [quad,zero_mul,one_mul,zero_add,add_zero] at t
  unfold group update
  rw [mul_sum]
  refine Eq.trans (sum_congr rfl fun x _ => ?_) (t.trans ?_)
  · simp only [id_eq]; ring
  · unfold mix
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    dsimp only
    rw [M.locCoeff n j (w j) (z j) (by simpa using hj)]
    ring

lemma groupSecond {n : ℕ} (w : ℕ → ℝ) (z : ∀ j, j = 0 ∨ j = n → w j = 0) :
    4 * M.group n w (fun x => x^2) =
      mix n (fun j => w j ^ 2 * (M.gap^2 + M.noise true * (j:ℝ)⁻¹ +
        M.noise false * ((n-j:ℕ):ℝ)⁻¹)) M.p := by
  have t := M.integrateByCount n (fun j => coeff n j (w j)) 1 0 0
  simp only [quad,zero_mul,one_mul,add_zero] at t
  unfold group update
  rw [mul_sum]
  refine Eq.trans (sum_congr rfl fun x _ => ?_) (t.trans ?_)
  · ring
  · unfold mix
    apply sum_congr rfl
    intro j hj
    dsimp only
    rw [M.locCoeff n j (w j) (z j) (by simpa using hj), M.spreadCoeff]
    ring
end Law

-- Sizes are sampled before any answer. S is the positive support.
structure Rule (g : ℕ) where
  S : Finset ℕ
  q : ℕ → ℝ
  pos : ∀ n ∈ S, 0 < q n
  norm : ∑ n ∈ S, q n = 1
  sizes : ∀ n ∈ S, 2 ≤ n ∧ n ≤ g
  w : ℕ → ℕ → ℝ
  pure : ∀ n ∈ S, ∀ j, j = 0 ∨ j = n → w n j = 0

abbrev Cell := Σ _ : ℕ, ℕ

namespace Rule
variable {g : ℕ} (R : Rule g)

def cells : Finset Cell := R.S.sigma (fun n => range (n+1))
def W (i : Cell) := R.w i.1 i.2
def cellProb (p : ℝ) (i : Cell) := R.q i.1 * bin i.1 i.2 p
def expectation (M : Law α) (f : ℝ → ℝ) :=
  ∑ n ∈ R.S, R.q n * M.group n (R.w n) f
def variance (M : Law α) :=
  R.expectation M (fun x => x^2) - (R.expectation M id)^2
def E (p : ℝ) (f : Cell → ℝ) := av R.cells (R.cellProb p) f
def V (p : ℝ) := R.E p (fun i => R.W i ^ 2) - (R.E p R.W)^2

lemma reduce (p : ℝ) (f : Cell → ℝ) :
    R.E p f = ∑ n ∈ R.S, R.q n * mix n (fun j => f ⟨n,j⟩) p := by
  unfold E av cells
  rw [sum_sigma]
  simp only [cellProb,mix,mul_sum,mul_assoc]

theorem mean (M : Law α) :
    2 * R.expectation M id = M.gap * R.E M.p R.W := by
  rw [R.reduce]
  unfold expectation W
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro n hn
  rw [mul_left_comm, M.groupFirst _ (R.pure n hn), mul_left_comm]

theorem varianceFormula (M : Law α) :
    4 * R.variance M = M.gap^2 * R.V M.p +
      M.noise true * R.E M.p (fun i => R.W i^2 * (i.2:ℝ)⁻¹) +
      M.noise false * R.E M.p (fun i => R.W i^2 * ((i.1-i.2:ℕ):ℝ)⁻¹) := by
  refine Eq.trans ?_ (splitVariance R.cells (R.cellProb M.p) R.W
    (fun i => (i.2:ℝ)⁻¹) (fun i => ((i.1-i.2:ℕ):ℝ)⁻¹)
    M.gap (M.noise true) (M.noise false))
  change 4 * R.variance M = R.E M.p _ - (M.gap * R.E M.p R.W)^2
  rw [← R.mean, R.reduce]
  unfold variance
  rw [mul_sub, mul_pow, show (2:ℝ)^2 = 4 by norm_num]
  apply congrArg (fun z => z - 4 * R.expectation M id ^ 2)
  unfold expectation W
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  rw [mul_left_comm, M.groupSecond _ (R.pure n hn)]
end Rule

-- The row indexed by k is defined independently of p, even on null events.
def hyper (g n k j : ℕ) : ℝ :=
  (k.choose j : ℝ) * ((g-k).choose (n-j) : ℝ) / (g.choose n : ℝ)

lemma hyperNN (g n k j : ℕ) : 0 ≤ hyper g n k j := by unfold hyper; positivity

lemma hyperPos {g n k j : ℕ} (hn : n ≤ g) (hj : j ≤ k) (ht : n-j ≤ g-k) :
    0 < hyper g n k j := by
  have a : 0 < (k.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have b : 0 < ((g-k).choose (n-j) : ℝ) := by exact_mod_cast Nat.choose_pos ht
  have d : 0 < (g.choose n : ℝ) := by exact_mod_cast Nat.choose_pos hn
  exact div_pos (mul_pos a b) d

lemma hyperTotal {g n k : ℕ} (hn : n ≤ g) (hk : k ≤ g) :
    ∑ j ∈ range (n+1), hyper g n k j = 1 := by
  have e := Nat.add_choose_eq k (g-k) n
  rw [Nat.add_sub_of_le hk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
  unfold hyper
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv]
  have h : 0 < (g.choose n : ℝ) := by exact_mod_cast Nat.choose_pos hn
  apply (div_eq_one_iff_eq h.ne').mpr
  exact_mod_cast e.symm

lemma permuteChoose {g n k j : ℕ} (hn : n ≤ g) (hk : k ≤ g) (hj : j ≤ n) (hj' : j ≤ k) :
    g.choose k * (k.choose j * (g-k).choose (n-j)) =
    g.choose n * (n.choose j * (g-n).choose (k-j)) := by
  by_cases h : n-j ≤ g-k
  · have e (a b c : ℕ) (ha : a ≤ c) (hb : b ≤ c) (h : b ≤ c-a) :
        c.choose a * (c-a).choose b = c.choose b * (c-b).choose a := by
      rw [← Nat.choose_symm ha, Nat.choose_mul h]
      congr 1
      exact Nat.choose_symm_of_eq_add (by omega)
    rw [← mul_assoc, ← mul_assoc, Nat.choose_mul hj', Nat.choose_mul hj, mul_assoc, mul_assoc]
    congr 1
    simpa only [show g-j-(k-j) = g-k by omega, show g-j-(n-j) = g-n by omega] using
      e (k-j) (n-j) (g-j) (by omega) (by omega) (by omega)
  · rw [Nat.choose_eq_zero_of_lt (show g-k < n-j by omega),
        Nat.choose_eq_zero_of_lt (show g-n < k-j by omega)]
    simp

lemma jointMass {g n k j : ℕ} (hn : n ≤ g) (hk : k ≤ g) (hj : j ≤ n) (hj' : j ≤ k)
    (p : ℝ) :
    bin g k p * hyper g n k j = bin n j p * bin (g-n) (k-j) p := by
  by_cases h : n-j ≤ g-k
  · have e : (g.choose k : ℝ) * (k.choose j * ((g-k).choose (n-j) : ℝ)) =
        g.choose n * (n.choose j * ((g-n).choose (k-j) : ℝ)) := by
      exact_mod_cast permuteChoose hn hk hj hj'
    have d : 0 < (g.choose n : ℝ) := by exact_mod_cast Nat.choose_pos hn
    have t : p^k = p^j * p^(k-j) := by rw [← pow_add,Nat.add_sub_of_le hj']
    have u : (1-p)^(g-k) = (1-p)^(n-j) * (1-p)^(g-n-(k-j)) := by
      rw [← pow_add,show n-j+(g-n-(k-j)) = g-k by omega]
    unfold bin hyper
    rw [t,u]
    field_simp
    calc
      _ = ((g.choose k:ℝ) * ((k.choose j:ℝ) * (g-k).choose (n-j))) *
          (p^j * p^(k-j) * (1-p)^(n-j) * (1-p)^(g-n-(k-j))) := by ring
      _ = _ := by rw [e]; ring
  · simp [bin,hyper,Nat.choose_eq_zero_of_lt (show g-k < n-j by omega),
        Nat.choose_eq_zero_of_lt (show g-n < k-j by omega)]

lemma disintegrate {g n j : ℕ} (hn : n ≤ g) (hj : j ≤ n) (p : ℝ) (f : ℕ → ℝ) :
    (∑ k ∈ range (g+1), bin g k p * hyper g n k j * f k) =
      bin n j p * mix (g-n) (fun r => f (j+r)) p := by
  let a (k : ℕ) := bin g k p * hyper g n k j * f k
  have lo : ∑ k ∈ range j, a k = 0 := by
    apply sum_eq_zero
    intro k hk
    simp [a,hyper,Nat.choose_eq_zero_of_lt (mem_range.mp hk)]
  have hi : ∑ r ∈ range (g-j+1), a (j+r) = ∑ r ∈ range (g-n+1), a (j+r) := by
    symm
    apply sum_subset (range_mono (by omega))
    intro r hr hn'
    simp only [mem_range] at hr hn'
    simp [a,hyper,Nat.choose_eq_zero_of_lt (show g-(j+r)<n-j by omega)]
  change (∑ k ∈ range (g+1), a k) = _
  rw [show g+1 = j+(g-j+1) by omega, sum_range_add, lo,zero_add,hi]
  unfold mix
  rw [mul_sum]
  apply sum_congr rfl
  intro r hr
  simp only [mem_range] at hr
  unfold a
  rw [jointMass hn (by omega) hj (by omega), Nat.add_sub_cancel_left, mul_assoc]

lemma binTotal (n : ℕ) (p : ℝ) : ∑ j ∈ range (n+1), bin n j p = 1 := by
  simpa [mix] using mixOne n p

lemma binNN {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (n j : ℕ) :
    0 ≤ bin n j p := by
  have : 0 ≤ 1-p := sub_nonneg.mpr hu
  unfold bin
  positivity

namespace Law
variable (M : Law α)

-- Sum over actual finite answer vectors and read the first n positions.
theorem joint (n r : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ z : Fin (n+r) → α, M.law z *
      f (M.cnt (fun i : Fin n => z (Fin.castAdd r i))) (M.cnt z)) =
    mix (n+r) (fun k => ∑ j ∈ range (n+1), hyper (n+r) n k j * f j k) M.p := by
  rw [← (Fin.appendEquiv n r).sum_comp, Fintype.sum_prod_type]
  calc
    _ = ∑ x : Fin n → α, M.law x * (∑ y : Fin r → α, M.law y *
        f (M.cnt x) (M.cnt x + M.cnt y)) := by
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      change M.law (Fin.append x y) * f _ (M.cnt (Fin.append x y)) = _
      have a : M.law (Fin.append x y) = M.law x * M.law y := by
        simp [law, Fin.prod_univ_add]
      have b : M.cnt (Fin.append x y) = M.cnt x + M.cnt y := by
        simp only [cnt,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
      rw [a,b,mul_assoc]
      have e : (fun i : Fin n => (Fin.appendEquiv n r (x,y)) (Fin.castAdd r i)) = x := by
        funext i
        exact Fin.append_left x y i
      rw [e]
    _ = mix n (fun j => mix r (fun t => f j (j+t)) M.p) M.p := by
      rw [← M.counts n]
      apply sum_congr rfl
      intro x _
      rw [← M.counts r]
    _ = _ := by
      unfold mix
      simp only [mul_sum]
      rw [sum_comm (s := range (n+r+1))]
      apply sum_congr rfl
      intro j hj
      have e := disintegrate (g := n+r) (n := n) (j := j) (by omega)
        (by simpa using hj) M.p (fun k => f j k)
      rw [Nat.add_sub_cancel_left] at e
      simpa only [mix, mul_sum, mul_assoc] using e.symm
end Law

namespace Rule
variable {g : ℕ} (R : Rule g)
def row (k : ℕ) (i : Cell) := R.q i.1 * hyper g i.1 k i.2
def elevated (k : ℕ) := av R.cells (R.row k) R.W

lemma cellMem (i : Cell) : i ∈ R.cells ↔ i.1 ∈ R.S ∧ i.2 ≤ i.1 := by
  simp [cells]

lemma rowTotal {k : ℕ} (hk : k ≤ g) : ∑ i ∈ R.cells, R.row k i = 1 := by
  unfold cells row
  rw [sum_sigma]
  refine Eq.trans (sum_congr rfl ?_) R.norm
  intro n hn
  simp only [← mul_sum, hyperTotal (R.sizes n hn).2 hk,mul_one]

lemma rowNN (k : ℕ) (i : Cell) (hi : i ∈ R.cells) : 0 ≤ R.row k i :=
  mul_nonneg (R.pos _ ((R.cellMem i).mp hi).1).le (hyperNN _ _ _ _)

lemma marginal (p : ℝ) (i : Cell) (hi : i ∈ R.cells) :
    mix g (fun k => R.row k i) p = R.cellProb p i := by
  obtain ⟨hn,hj⟩ := (R.cellMem i).mp hi
  have d := disintegrate (R.sizes _ hn).2 hj p (fun _ => 1)
  simp only [mixOne,mul_one] at d
  unfold mix row cellProb
  rw [← d, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma elevate (p : ℝ) (f : Cell → ℝ) :
    mix g (fun k => av R.cells (R.row k) f) p = R.E p f := by
  unfold mix av E
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← R.marginal p i hi]
  unfold mix
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => by ring

def ref (g : ℕ) (hg : 2 ≤ g) (h : ℕ → ℝ) (hz : ∀ j, j=0 ∨ j=g → h j = 0) : Rule g where
  S := {g}
  q := fun _ => 1
  pos := by simp
  norm := by simp
  sizes := by simp [hg]
  w := fun _ => h
  pure := by simp only [mem_singleton]; rintro n rfl; exact hz

lemma refE (hg : 2 ≤ g) (h : ℕ → ℝ) (hz : ∀ j, j=0 ∨ j=g → h j = 0)
    (p : ℝ) (f : ℝ → ℝ) :
    let T := ref g hg h hz
    T.E p (fun i => f (T.W i)) = mix g (fun j => f (h j)) p := by
  dsimp only
  rw [reduce]
  simp [ref,W]

def test (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) : Law Bool where
  mass b := if b then p else 1-p
  nn b := by cases b <;> simp [hp,hu]
  total := by simp
  label := id
  score b := if b then 1 else 0

lemma testP (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) : (test p hp hu).p = p := by
  simp [Law.p,Law.prob,Law.part,test]

lemma testGap (p : ℝ) (hp : 0 < p) (hu : p ≤ 1) :
    (test p hp.le hu).gap = 1 := by
  simp [Law.gap,Law.mu,Law.prob,Law.part,test,hp.ne']

lemma testNoise (p : ℝ) (hp : 0 < p) (hu : p ≤ 1) (b : Bool) :
    (test p hp.le hu).noise b = 0 := by
  cases b <;> simp [Law.noise,Law.mu,Law.prob,Law.part,test,hp.ne']

lemma mixZero (n : ℕ) (f : ℕ → ℝ) : mix n f 0 = f 0 := by
  unfold mix
  rw [sum_eq_single_of_mem 0 (by simp)]
  · simp [bin]
  intro j _ hj
  simp [bin, zero_pow hj]

lemma edge : R.E 0 R.W = 0 := by
  rw [R.reduce]
  exact sum_eq_zero fun n hn => by rw [mixZero]; simp [W, R.pure n hn 0 (Or.inl rfl)]

def ExactMean (T : Rule g) :=
  ∀ (α : Type) [Fintype α] (M : Law α), R.expectation M id = T.expectation M id

lemma weights_eq (T : Rule g) :
    R.ExactMean T ↔ ∀ p : ℝ, 0 ≤ p → p ≤ 1 → R.E p R.W = T.E p T.W := by
  constructor
  · intro h p hp hu
    rcases hp.eq_or_lt with he|hpos
    · rw [← he, R.edge, T.edge]
    let M := test p hp hu
    have u := R.mean M
    have v := T.mean M
    rw [h Bool M] at u
    have e := u.symm.trans v
    simpa only [M, testGap p hpos hu, testP,one_mul] using e
  · intro h β _ M
    apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
    rw [R.mean, T.mean,h M.p M.bounds.1 M.bounds.2]

theorem rows_iff (hg : 2 ≤ g) (h : ℕ → ℝ) (hz : ∀ j, j=0 ∨ j=g → h j = 0) :
    R.ExactMean (ref g hg h hz) ↔ ∀ k ≤ g, R.elevated k = h k := by
  rw [weights_eq, ← ident]
  have e (p : ℝ) := refE hg h hz p id
  simp only [id_eq] at e
  have eq (p : ℝ) : mix g R.elevated p = R.E p R.W := R.elevate p R.W
  simp only [eq, e]

theorem forced (hg : 2 ≤ g) (h : ℕ → ℝ) (hz : ∀ j, j=0 ∨ j=g → h j = 0)
    (unb : R.ExactMean (ref g hg h hz)) {B : ℝ} (cap : ∀ i ∈ R.cells, R.W i ≤ B)
    {k : ℕ} (hk : k ≤ g) (sat : h k = B)
    {n j : ℕ} (hn : n ∈ R.S) (hj : j ≤ n) (hj' : j ≤ k) (ht : n-j ≤ g-k) :
    R.w n j = B := by
  have e := (ident _ _ _).mpr ((R.rows_iff hg h hz).mp unb)
  exact peak g k hk R.cells R.row R.W h B (R.rowTotal hk) (R.rowNN k)
    cap sat e ⟨n,j⟩ ((R.cellMem _).mpr ⟨hn,hj⟩)
      (mul_pos (R.pos n hn) (hyperPos (R.sizes n hn).2 hj' ht))

-- If a positive peak is attained, neither pure event may be compatible
-- with its row. No parity or variance condition is needed.
theorem support_gt (hg : 2 ≤ g) (h : ℕ → ℝ) (hz : ∀ j, j=0 ∨ j=g → h j = 0)
    (unb : R.ExactMean (ref g hg h hz)) {B : ℝ} (cap : ∀ i ∈ R.cells, R.W i ≤ B)
    {k : ℕ} (hk : k ≤ g) (sat : h k = B) (nonzero : B ≠ 0)
    {n : ℕ} (hn : n ∈ R.S) : k < n ∧ g-k < n := by
  constructor
  · by_contra! le
    have e := R.forced hg h hz unb cap hk sat hn (le_refl n) le (by omega)
    exact nonzero (e.symm.trans (R.pure n hn n (Or.inr rfl)))
  · by_contra! le
    have e := R.forced hg h hz unb cap hk sat hn (Nat.zero_le n) (Nat.zero_le k) le
    exact nonzero (e.symm.trans (R.pure n hn 0 (Or.inl rfl)))

def cost := ∑ n ∈ R.S, R.q n * (n:ℝ)
def Budget (T : Rule g) (η : ℝ) :=
  ∀ (β : Type) [Fintype β] (M : Law β),
    R.cost * R.variance M ≤ (1+η) * (g:ℝ) * T.variance M

lemma varianceTest (p : ℝ) (hp : 0 < p) (hu : p ≤ 1) :
    4 * R.variance (test p hp.le hu) = R.V p := by
  simp only [R.varianceFormula, testGap p hp hu, testNoise p hp hu, testP]
  ring

lemma vNN (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) : 0 ≤ R.V p := by
  have total : ∑ i ∈ R.cells, R.cellProb p i = 1 := by
    have t := R.reduce p (fun _ => 1)
    simpa [E,av,mixOne,R.norm] using t
  let a := R.E p R.W
  have h : 0 ≤ R.E p (fun i => (R.W i - a)^2) := by
    apply sum_nonneg
    intro i hi
    exact mul_nonneg (mul_nonneg (R.pos _ ((R.cellMem i).mp hi).1).le
      (binNN hp hu _ _)) (sq_nonneg _)
  have e : R.E p (fun i => (R.W i - a)^2) = R.E p (fun i => R.W i^2) -
      2*a*R.E p R.W + (∑ i ∈ R.cells, R.cellProb p i)*a^2 := by
    unfold E av
    rw [mul_sum,sum_mul,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [e,total] at h
  unfold V
  dsimp [a] at h
  linarith only [h]

lemma halfCost (hg : 2 ≤ g) (h : ℕ → ℝ) (hz : ∀ j, j=0 ∨ j=g → h j = 0)
    (unb : R.ExactMean (ref g hg h hz)) (cap : ∀ i ∈ R.cells, R.W i ≤ 1)
    {k : ℕ} (even : g = 2*k) (sat : h k = 1) :
    (g:ℝ) ≤ 2 * R.cost := by
  have gt (n : ℕ) (hn : n ∈ R.S) : k < n :=
    (R.support_gt hg h hz unb cap (k := k) (by omega) sat one_ne_zero hn).1
  have eq : ∑ n ∈ R.S, R.q n * (g:ℝ) = g := by rw [← sum_mul,R.norm,one_mul]
  refine eq.symm.le.trans ?_
  unfold cost
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (R.pos n hn).le
  exact_mod_cast (show g ≤ 2*n by have := gt n hn; omega)

lemma gapBound (T : Rule g) (η : ℝ) (budget : R.Budget T η)
    (hg : 0 < g) (cost : (g:ℝ) ≤ 2 * R.cost)
    (p : ℝ) (hp : 0 < p) (hu : p ≤ 1) :
    R.V p ≤ 2*(1+η)*T.V p := by
  have e := budget Bool (test p hp.le hu)
  have a := R.varianceTest p hp hu
  have b := T.varianceTest p hp hu
  have u : R.cost * R.V p ≤ (1+η) * g * T.V p := by
    rw [← a, ← b]
    linarith only [e]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < g by exact_mod_cast hg)
  linarith only [mul_le_mul_of_nonneg_right cost (R.vNN p hp.le hu),u]

-- A single finite space carries both counts. The second coordinate in U
-- is only a dummy. It gives every copy of a compatible cell positive mass.
abbrev State := Cell × ℕ
def space := R.cells ×ˢ range (g+1)
def jointProb (p : ℝ) (i : State) := bin g i.2 p * R.row i.2 i.1
def U (k : ℕ) (i : State) := R.row k i.1 * bin g i.2 (1/2)

lemma avU (k : ℕ) (f : Cell → ℝ) :
    av R.space (R.U k) (fun i => f i.1) = av R.cells (R.row k) f := by
  unfold av space U
  rw [sum_product]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [← sum_mul, ← mul_sum,binTotal,mul_one]

lemma normU {k : ℕ} (hk : k ≤ g) : ∑ i ∈ R.space, R.U k i = 1 := by
  simpa [av,R.rowTotal hk] using R.avU k (fun _ => 1)

lemma avFull (p : ℝ) (f : ℕ → ℝ) :
    av R.space (R.jointProb p) (fun i => f i.2) = mix g f p := by
  unfold av space jointProb mix
  rw [sum_product_right]
  apply sum_congr rfl
  intro k hk
  dsimp only
  rw [← sum_mul,← mul_sum,R.rowTotal (by simpa using hk),mul_one]

lemma avObserved (p : ℝ) (f : Cell → ℝ) :
    av R.space (R.jointProb p) (fun i => f i.1) = R.E p f := by
  unfold av space jointProb E
  rw [sum_product]
  apply sum_congr rfl
  intro i hi
  dsimp only
  rw [← sum_mul]
  exact congrArg (fun x => x * f i) (R.marginal p i hi)

lemma avSize (p : ℝ) (f : ℕ → ℝ) :
    av R.space (R.jointProb p) (fun i => f i.1.1) = ∑ n ∈ R.S, R.q n * f n := by
  rw [R.avObserved p (fun i => f i.1),R.reduce]
  apply sum_congr rfl
  intro n _
  unfold mix
  dsimp only
  rw [← sum_mul,binTotal,one_mul]

lemma normJoint (p : ℝ) : ∑ i ∈ R.space, R.jointProb p i = 1 := by
  simpa [av,mixOne] using R.avFull p (fun _ => 1)

lemma jointNN {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (i : State) (hi : i ∈ R.space) :
    0 ≤ R.jointProb p i :=
  mul_nonneg (binNN hp hu _ _) (R.rowNN _ _ (mem_product.mp hi).1)

lemma mixWalk (n : ℕ) (p c : ℝ) (f : ℝ → ℝ) :
    mix n (fun j => f (c*((j:ℝ)-n*p))) p = walk p c n f := by
  induction n generalizing f with
  | zero => simp [mix,bin,walk]
  | succ n ih =>
    rw [binStep,walk,← ih]
    congr 1
    funext j
    push_cast
    have e : c * (j - ((n:ℝ)+1)*p) = c*(j-n*p)-c*p := by ring
    have u : c * ((j:ℝ)+1-((n:ℝ)+1)*p) = c*(j-n*p)+c*(1-p) := by ring
    rw [e,u]

def tilt (L : ℝ) (i : ℕ) := (1-((i:ℝ)+1)/L)/2
def x (L : ℝ) (n j : ℕ) := (2*(j:ℝ)-n)/L

lemma prefixWalk (L : ℝ) (l : 0 < L) (i : ℕ) (f : ℝ → ℝ) (n : ℕ) :
    mix n (fun j => f (x L n j + (n:ℝ)/L^2*((i:ℝ)+1))) (tilt L i) =
      walk (tilt L i) (2/L) n f := by
  rw [← mixWalk]
  congr 1
  funext j
  congr 1
  unfold x tilt
  field_simp
  ring

lemma tilt_bounds (L : ℝ) (l : 0 < L) (i : ℕ) (hi : 2*((i:ℝ)+1) ≤ L) :
    0 < tilt L i ∧ tilt L i ≤ 1 := by
  have u : ((i:ℝ)+1)/L < 1 := (div_lt_one l).mpr (by linarith)
  have a : 0 ≤ ((i:ℝ)+1)/L := by positivity
  unfold tilt
  constructor <;> linarith

lemma observedWalk (L : ℝ) (l : 0 < L) (i : ℕ) (f : ℝ → ℝ) :
    av R.space (R.jointProb (tilt L i))
      (fun a => f (x L a.1.1 a.1.2 + (a.1.1:ℝ)/L^2*((i:ℝ)+1))) =
    av R.space (R.jointProb (1/2)) (fun a => walk (tilt L i) (2/L) a.1.1 f) := by
  rw [R.avObserved _ (fun a => f (x L a.1 a.2 + (a.1:ℝ)/L^2*((i:ℝ)+1))),
      R.avSize _ (fun n => walk (tilt L i) (2/L) n f),R.reduce]
  exact sum_congr rfl fun n _ => congrArg (fun y => R.q n * y) (prefixWalk L l i f n)

lemma fullWalk (L : ℝ) (l : 0 < L) (lg : (g:ℝ) = L^2) (i : ℕ) (f : ℝ → ℝ) :
    av R.space (R.jointProb (tilt L i)) (fun a => f (x L g a.2 + ((i:ℝ)+1))) =
      walk (tilt L i) (2/L) g f := by
  rw [R.avFull _ (fun k => f (x L g k + ((i:ℝ)+1)))]
  simpa only [lg, div_self (pow_ne_zero 2 l.ne'),one_mul] using prefixWalk L l i f g

lemma scaledMean (p u : ℝ) :
    R.E p (fun i => u * (1 - R.W i)) = u * (1 - R.E p R.W) := by
  have total : ∑ i ∈ R.cells, R.cellProb p i = 1 := by
    have t := R.reduce p (fun _ => 1)
    simpa [E,av,mixOne,R.norm] using t
  unfold E av
  conv_rhs => rw [← total]
  rw [← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma scaledVar (p u : ℝ) :
    R.E p (fun i => (u * (1-R.W i) - u*(1-R.E p R.W))^2) = u^2 * R.V p := by
  have total : ∑ i ∈ R.cells, R.cellProb p i = 1 := by
    have t := R.reduce p (fun _ => 1)
    simpa [E,av,mixOne,R.norm] using t
  let a := R.E p R.W
  have e : R.E p (fun i => (u * (1-R.W i) - u*(1-a))^2) =
      u^2 * (R.E p (fun i => R.W i^2) - 2*a * R.E p R.W +
        (∑ i ∈ R.cells, R.cellProb p i)*a^2) := by
    unfold E av
    rw [mul_sum _ _ (2*a),sum_mul,← sum_sub_distrib,← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [e,total]
  unfold V
  dsimp [a]
  ring

-- Use the GRPO population-standard-deviation row, expressed via imbalance.
def grpo (g k : ℕ) : ℝ := 2 * Real.sqrt ((k:ℝ) * ((g:ℝ)-k)) / g

lemma grpoZero (g j : ℕ) (hj : j = 0 ∨ j = g) : grpo g j = 0 := by
  rcases hj with rfl|rfl <;> simp [grpo]

lemma grpoTop {k : ℕ} (he : g = 2*k) (hg : 2 ≤ g) : grpo g k = 1 := by
  have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  unfold grpo
  rw [he, Nat.cast_mul,Nat.cast_ofNat,show 2*(k:ℝ)-k = k by ring,
    ← sq, Real.sqrt_sq hk.le]
  exact div_self (by positivity)

lemma grpoShape (L : ℝ) (l : 0 < L) (lg : (g:ℝ) = L^2) (j : ℕ) (hj : j ≤ g) :
    0 ≤ grpo g j ∧ L^2 * grpo g j ^ 2 = L^2 - x L g j ^ 2 := by
  have h : 0 ≤ (j:ℝ) * (g-j:ℝ) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hj))
  unfold grpo x
  constructor
  · positivity
  · rw [div_pow,mul_pow,Real.sq_sqrt h,lg]
    field_simp
    ring

lemma rowCompat {k : ℕ} (he : g = 2*k) (L : ℝ) (l : 0 < L)
    (a : State) (ha : a ∈ R.space)
    (lo : -((g:ℝ)-a.1.1) ≤ L * x L a.1.1 a.1.2)
    (hi : L * x L a.1.1 a.1.2 ≤ (g:ℝ)-a.1.1) :
    0 < R.U k a := by
  obtain ⟨hm,hu⟩ := mem_product.mp ha
  obtain ⟨hn,hj⟩ := (R.cellMem a.1).mp hm
  have h : L * x L a.1.1 a.1.2 = 2*(a.1.2:ℝ) - a.1.1 := by
    unfold x
    field_simp
  rw [h] at lo hi
  have e : (g:ℝ) = 2*k := by exact_mod_cast he
  have b : a.1.2 ≤ k := by
    exact_mod_cast (show (a.1.2:ℝ) ≤ k by linarith)
  have c : a.1.1 ≤ a.1.2+k := by
    exact_mod_cast (show (a.1.1:ℝ) ≤ a.1.2+k by linarith)
  have v : 0 < (g.choose a.2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (show a.2 ≤ g by simpa using hu)
  have pp : 0 < bin g a.2 (1/2) := by
    have u : (0:ℝ) < 1-1/2 := by norm_num
    unfold bin
    positivity
  exact mul_pos (mul_pos (R.pos _ hn)
    (hyperPos (R.sizes _ hn).2 b (by omega))) pp

def blocks (L : ℝ) (g n : ℕ) := ⌊((g:ℝ)-n)/(2*L)⌋₊

lemma rounded (L : ℝ) (l : 0 < L) (lg : (g:ℝ) = L^2) (n : ℕ) (hn : n ≤ g) :
    blocks L g n ≤ ⌊L/2⌋₊ ∧ 2*L*(blocks L g n:ℝ) ≤ (g:ℝ)-n ∧
    (g:ℝ)-n ≤ 2*L*((blocks L g n:ℝ)+1) := by
  have d : 0 < 2*L := by positivity
  have nn : 0 ≤ (g:ℝ)-n := sub_nonneg.mpr (by exact_mod_cast hn)
  unfold blocks
  refine ⟨Nat.floor_mono ((div_le_iff₀ d).mpr ?_), ?_, ?_⟩
  · nlinarith
  · rw [mul_comm]
    exact (le_div_iff₀ d).mp (Nat.floor_le (div_nonneg nn d.le))
  · rw [mul_comm]
    exact (div_le_iff₀ d).mp (Nat.lt_floor_add_one _).le

def baseline (g : ℕ) (hg : 2 ≤ g) := ref g hg (grpo g) (grpoZero g)

lemma refJoint (hg : 2 ≤ g) (p : ℝ) (f : ℝ → ℝ) :
    av R.space (R.jointProb p) (fun i => f (grpo g i.2)) =
      (baseline g hg).E p (fun a => f ((baseline g hg).W a)) :=
  (R.avFull p (fun j => f (grpo g j))).trans (refE hg (grpo g) (grpoZero g) p f).symm

theorem strictIID {k : ℕ} (he : g = 2*k) (hg : 4 ≤ g) (η : ℝ) (hη : 0 ≤ η)
    (cap : ∀ i ∈ R.cells, R.W i ≤ 1)
    (unb : R.ExactMean (baseline g (by omega)))
    (budget : R.Budget (baseline g (by omega)) η) :
    (g:ℝ) - R.cost ≤ 2*Real.sqrt g*(2*(4*(64*(2*(1+η)))+1)+1) := by
  let L := Real.sqrt (g:ℝ)
  let m := ⌊L/2⌋₊
  let T := baseline g (by omega)
  have lg : (g:ℝ) = L^2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  have l : 2 ≤ L := by
    have hl : 0 ≤ L := Real.sqrt_nonneg _
    have gg : (4:ℝ) ≤ g := by exact_mod_cast hg
    nlinarith
  have lp : 0 < L := by linarith
  have hm : 2*(m:ℝ) ≤ L := by
    have e : (m:ℝ) ≤ L/2 := Nat.floor_le (by positivity)
    linarith
  have ok (i : ℕ) (hi : i < m) : 0 < tilt L i ∧ tilt L i ≤ 1 := by
    have : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
    exact tilt_bounds L lp i (by linarith)
  have ht := grpoTop he (show 2 ≤ g by omega)
  have cost := R.halfCost (by omega) (grpo g) (grpoZero g) unb cap he ht
  have we := (R.weights_eq T).mp unb
  have eq : av R.space (R.jointProb (1/2)) (fun a => (g:ℝ)-a.1.1) =
      (g:ℝ) - R.cost := by
    rw [R.avSize _ (fun n => (g:ℝ)-n)]
    simp only [mul_sub,sum_sub_distrib,← sum_mul,R.norm,one_mul,Rule.cost]
  rw [← eq]
  refine strictCeiling R.space (R.jointProb (1/2)) (fun a => R.W a.1)
    (fun a => grpo g a.2) (fun a => x L a.1.1 a.1.2) (fun a => x L g a.2)
    (fun a => (g:ℝ)-a.1.1) (fun a => blocks L g a.1.1) (fun a => a.1.1)
    (fun i => R.jointProb (tilt L i)) R.U (grpo g) g k m L (2*(1+η))
    l lg (by linarith) hm (by omega) ht (R.normU (by omega)) ?_ ?_ ?_ (R.rowCompat he L lp)
    (R.jointNN (by norm_num) (by norm_num)) (R.normJoint _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a ha
    exact mul_nonneg (R.rowNN k _ (mem_product.mp ha).1) (binNN (by norm_num) (by norm_num) _ _)
  · exact fun a ha => cap _ (mem_product.mp ha).1
  · apply (ident _ _ _).mpr
    intro r hr
    rw [R.avU r R.W]
    exact (R.rows_iff (by omega) (grpo g) (grpoZero g)).mp unb r hr
  · exact fun a ha => rounded L lp lg _ (R.sizes _
      ((R.cellMem a.1).mp (mem_product.mp ha).1).1).2
  · intro a ha
    rw [← lg]
    exact_mod_cast (R.sizes _ ((R.cellMem a.1).mp (mem_product.mp ha).1).1).2
  · exact fun i hi => R.jointNN (ok i hi).1.le (ok i hi).2
  · exact fun i _ => R.normJoint _
  · intro i _
    let f := fun n => if i < blocks L g n then (1:ℝ) else 0
    exact (R.avSize _ f).trans (R.avSize _ f).symm
  · exact fun a ha => grpoShape L lp lg a.2 (by simpa using (mem_product.mp ha).2)
  · exact fun i _ => R.fullWalk L lp lg i
  · exact fun i _ => R.observedWalk L lp i
  · intro i hi
    rw [R.avObserved _ (fun a => L^2*(1-R.W a)),
        R.refJoint (by omega) _ (fun y => L^2*(1-y))]
    rw [R.scaledMean,T.scaledMean,we _ (ok i hi).1.le (ok i hi).2]
  · intro i hi
    dsimp only
    rw [R.avObserved _ (fun a => L^2*(1-R.W a)),R.scaledMean]
    let b := L^2 * (1-R.E (tilt L i) R.W)
    rw [R.avObserved _ (fun a => (L^2*(1-R.W a)-b)^2),
        R.refJoint (by omega) _ (fun y => (L^2*(1-y)-b)^2)]
    unfold b
    rw [R.scaledVar,we _ (ok i hi).1.le (ok i hi).2,T.scaledVar]
    have vb := R.gapBound T η budget (by omega) cost _ (ok i hi).1 (ok i hi).2
    linarith only [mul_le_mul_of_nonneg_left vb (sq_nonneg (L^2))]

end Rule
namespace Law
variable (M : Law α)

-- Relate the per-answer coefficients to the two literal class means.
def classSum {n : ℕ} (x : Fin n → α) (b : Bool) :=
  ∑ i, if M.label (x i) = b then M.score (x i) else 0

def contrast {n : ℕ} (x : Fin n → α) :=
  let j := M.cnt x
  if j = 0 ∨ j = n then 0 else
    M.classSum x true / (j:ℝ) - M.classSum x false / ((n-j:ℕ):ℝ)

lemma literal {n : ℕ} (w : ℕ → ℝ) (hz : ∀ j, j=0 ∨ j=n → w j = 0)
    (x : Fin n → α) : M.update w x = w (M.cnt x) * M.contrast x / 2 := by
  unfold update contrast
  dsimp only
  split
  · rename_i he
    simp [hz _ he,linear,coeff]
  · apply congrArg (fun t : ℝ => t/2)
    unfold linear classSum
    simp only [div_eq_mul_inv,sum_mul,mul_sub,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    cases M.label (x i) <;> simp [coeff] <;> ring

lemma cellMoment (n j : ℕ) (hj : j ≤ n) (c : Bool → ℝ) (A B C : ℝ) :
    (∑ x : Fin n → α, if M.cnt x = j then
      M.law x * quad A B C (M.linear x c) 0 else 0) =
    bin n j M.p * quad A B C (M.loc c n j) (M.spread c n j) := by
  have e := M.integrate n c A B C 0 (fun t => if t=j then 1 else 0)
  simpa [mix,ite_mul,mul_ite,hj] using e

lemma conditional (n j : ℕ) (hj : j ≤ n) (hp : 0 < bin n j M.p)
    (c : Bool → ℝ) (A B C : ℝ) :
    (∑ x : Fin n → α, if M.cnt x = j then
      M.law x * quad A B C (M.linear x c) 0 else 0) / bin n j M.p =
      quad A B C (M.loc c n j) (M.spread c n j) := by
  rw [M.cellMoment n j hj,mul_div_cancel_left₀ _ hp.ne']

lemma jointCell (n r j k : ℕ) (hj : j ≤ n) (hk : k ≤ n+r) :
    (∑ z : Fin (n+r) → α, if M.cnt (fun i : Fin n => z (Fin.castAdd r i)) = j ∧
        M.cnt z = k then M.law z else 0) =
      bin (n+r) k M.p * hyper (n+r) n k j := by
  have e := M.joint n r (fun a b => if a=j ∧ b=k then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,mix] at e
  rw [e, sum_eq_single_of_mem k (mem_range_succ_iff.mpr hk)]
  · simp [hj]
  · intro i _ hi
    simp [hi]

lemma conditionalCount (n r j k : ℕ) (hj : j ≤ n) (hk : k ≤ n+r)
    (hp : 0 < bin (n+r) k M.p) :
    (∑ z : Fin (n+r) → α, if M.cnt (fun i : Fin n => z (Fin.castAdd r i)) = j ∧
        M.cnt z = k then M.law z else 0) / bin (n+r) k M.p =
      hyper (n+r) n k j := by
  rw [M.jointCell _ _ _ _ hj hk,mul_div_cancel_left₀ _ hp.ne']
end Law

namespace Rule
variable {g : ℕ} (R : Rule g)

def term (p : ℝ) (b : Bool) : ℝ :=
  R.E p (fun i => R.W i^2 * (if b then (i.2:ℝ)⁻¹ else ((i.1-i.2:ℕ):ℝ)⁻¹))

lemma varianceTerms (M : Law α) :
    4 * R.variance M = M.gap^2 * R.V M.p + M.noise true * R.term M.p true +
      M.noise false * R.term M.p false := by
  simpa only [term, Bool.false_eq_true, ↓reduceIte] using R.varianceFormula M

lemma edgeE (p : ℝ) (hp : p=0 ∨ p=1) (f : Cell → ℝ)
    (zero : ∀ n ∈ R.S, ∀ j, j=0 ∨ j=n → f ⟨n,j⟩ = 0) : R.E p f = 0 := by
  rw [R.reduce]
  apply sum_eq_zero
  intro n hn
  rcases hp with rfl|rfl
  · rw [mixZero,zero n hn _ (Or.inl rfl),mul_zero]
  · unfold mix
    rw [sum_eq_single_of_mem n (by simp)]
    · simp [zero n hn n (Or.inr rfl)]
    · intro j hj he
      have ht : j ≤ n := mem_range_succ_iff.mp hj
      simp [bin,zero_pow (show n-j ≠ 0 by omega)]

lemma edgeVariance (M : Law α) (hp : M.p = 0 ∨ M.p = 1) : R.variance M = 0 := by
  have e : R.E M.p R.W = 0 := R.edgeE _ hp _ R.pure
  have u : R.V M.p = 0 := by
    unfold V
    rw [e, R.edgeE _ hp]
    · norm_num
    · intro n hn j hj
      simp [W,R.pure n hn j hj]
  have v (b : Bool) : R.term M.p b = 0 := by
    apply R.edgeE _ hp
    intro n hn j hj
    simp [W,R.pure n hn j hj]
  have t := R.varianceTerms M
  rw [u,v,v] at t
  linarith only [t]

-- Three bounded tests suffice. One is the label itself. The other two put
-- a symmetric sign on just one label, independently for each draw.
def signLaw (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) (b : Bool) : Law (Bool × Bool) where
  mass a := (if a.1 then p else 1-p) / 2
  nn a := by cases a with | mk y z => cases y <;> simp <;> linarith
  total := by simp [Fintype.sum_prod_type]
  label a := a.1
  score a := if a.1=b then (if a.2 then 1 else -1) else 0

lemma signP (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) (b : Bool) :
    (signLaw p hp hu b).p = p := by
  simp [Law.p,Law.prob,Law.part,signLaw,Fintype.sum_prod_type]

lemma signMu (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) (b y : Bool) :
    (signLaw p hp hu b).mu y = 0 := by
  cases b <;> cases y <;> simp [Law.mu,Law.part,signLaw,Fintype.sum_prod_type]

lemma signNoise (p : ℝ) (hp : 0 < p) (hu : p < 1) (b y : Bool) :
    (signLaw p hp.le hu.le b).noise y = if y=b then 1 else 0 := by
  unfold Law.noise
  simp only [signMu]
  have pp : 0 < 1-p := by linarith
  cases b <;> cases y <;>
    simp [Law.prob,Law.part,signLaw,Fintype.sum_prod_type,hp.ne',pp.ne']

lemma signTest (p : ℝ) (hp : 0 < p) (hu : p < 1) (b : Bool) :
    4 * R.variance (signLaw p hp.le hu.le b) = R.term p b := by
  rw [R.varianceTerms]
  cases b <;> simp [Law.gap,signMu,signNoise p hp hu,signP]

theorem budget_iff (T : Rule g) (η : ℝ) :
    R.Budget T η ↔ ∀ p : ℝ, 0 < p → p < 1 →
      R.cost * R.V p ≤ (1+η)*g*T.V p ∧
      ∀ b : Bool, R.cost * R.term p b ≤ (1+η)*g*T.term p b := by
  constructor
  · intro h p hp hu
    constructor
    · rw [← R.varianceTest _ hp hu.le,← T.varianceTest _ hp hu.le]
      linarith only [h Bool (test p hp.le hu.le)]
    · intro b
      rw [← R.signTest _ hp hu b, ← T.signTest _ hp hu b]
      linarith only [h (Bool × Bool) (signLaw p hp.le hu.le b)]
  · intro h β _ M
    rcases M.bounds.1.eq_or_lt with h0|hp
    · rw [R.edgeVariance _ (Or.inl h0.symm),T.edgeVariance _ (Or.inl h0.symm)]
      simp
    rcases M.bounds.2.eq_or_lt with h1|hu
    · rw [R.edgeVariance _ (Or.inr h1),T.edgeVariance _ (Or.inr h1)]
      simp
    obtain ⟨a,d⟩ := h M.p hp hu
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<4 by norm_num)
    rw [mul_left_comm (4:ℝ),mul_left_comm (4:ℝ) ((1+η)*g),R.varianceTerms,T.varianceTerms]
    linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg M.gap),
      mul_le_mul_of_nonneg_left (d true) (M.nnNoise true),
      mul_le_mul_of_nonneg_left (d false) (M.nnNoise false)]
end Rule

namespace Law
variable (M : Law α)

lemma lawNN {n : ℕ} (x : Fin n → α) : 0 ≤ M.law x :=
  prod_nonneg fun i _ => M.nn (x i)
end Law

namespace Rule
variable {g : ℕ} (R : Rule g)

lemma unitMass (M : Law α) : R.expectation M (fun _ => 1) = 1 := by
  simp [expectation,Law.group,M.totalLaw,R.norm]

-- Couple the observed prefix to a full list without sampling the suffix in practice.
def coupled (M : Law α) (f : State → ℝ) :=
  ∑ n ∈ R.S, R.q n * (∑ z : Fin (n+(g-n)) → α, M.law z *
    f (⟨n,M.cnt (fun i : Fin n => z (Fin.castAdd (g-n) i))⟩,M.cnt z))

theorem jointObserve (M : Law α) (f : State → ℝ) :
    R.coupled M f = av R.space (R.jointProb M.p) f := by
  unfold coupled av space cells
  rw [sum_product,sum_sigma]
  apply sum_congr rfl
  intro n hn
  rw [M.joint n (g-n) (fun j k => f (⟨n,j⟩,k)),Nat.add_sub_of_le (R.sizes n hn).2]
  unfold mix
  simp only [jointProb,row,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

-- Conditional law of the size and prefix count, as a test-function identity.
-- Setting f = R.W gives the row in (5) before imposing exactness.
theorem conditionalCell (M : Law α) {k : ℕ} (hk : k ≤ g)
    (hp : 0 < bin g k M.p) (f : Cell → ℝ) :
    R.coupled M (fun i => if i.2=k then f i.1 else 0) / bin g k M.p =
      av R.cells (R.row k) f := by
  rw [R.jointObserve]
  unfold av space jointProb
  rw [sum_product_right, sum_eq_single_of_mem k (mem_range_succ_iff.mpr hk)]
  · simp only [↓reduceIte,mul_assoc,← mul_sum]
    exact mul_div_cancel_left₀ _ hp.ne'
  · intro i _ hi
    simp [hi]

theorem sizeIndependent (M : Law α) {k : ℕ} (hk : k ≤ g)
    (hp : 0 < bin g k M.p) (f : ℕ → ℝ) :
    R.coupled M (fun i => if i.2=k then f i.1.1 else 0) / bin g k M.p =
      ∑ n ∈ R.S, R.q n * f n := by
  rw [R.conditionalCell M hk hp (fun a => f a.1)]
  unfold av cells row
  rw [sum_sigma]
  apply sum_congr rfl
  intro n hn
  dsimp only
  rw [← sum_mul,← mul_sum,hyperTotal (R.sizes n hn).2 hk,mul_one]

lemma cross (hg : 2 ≤ g) (h : ℕ → ℝ) (hz : ∀ j, j=0 ∨ j=g → h j = 0)
    (unb : R.ExactMean (ref g hg h hz)) (p : ℝ) (f : ℕ → ℝ) :
    av R.space (R.jointProb p) (fun i => R.W i.1 * f i.2) =
      mix g (fun k => h k * f k) p := by
  unfold av space mix
  rw [sum_product_right]
  apply sum_congr rfl
  intro k hk
  dsimp only
  rw [← (R.rows_iff hg h hz).mp unb k (by simpa using hk)]
  unfold elevated av jointProb
  rw [sum_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

-- Equation (6), including endpoints. No variance budget or cap is used.
theorem excess (hg : 2 ≤ g) (h : ℕ → ℝ) (hz : ∀ j, j=0 ∨ j=g → h j = 0)
    (unb : R.ExactMean (ref g hg h hz)) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    R.V p = (ref g hg h hz).V p +
      av R.space (R.jointProb p) (fun i => (R.W i.1 - h i.2)^2) := by
  have q := R.avObserved p (fun i => R.W i ^ 2)
  have t := R.avFull p (fun k => h k ^ 2)
  have r := R.cross hg h hz unb p h
  simp only [← sq] at r
  have a := refE hg h hz p (fun y => y^2)
  dsimp only at a
  have e : av R.space (R.jointProb p) (fun i => (R.W i.1 - h i.2)^2) =
      av R.space (R.jointProb p) (fun i => R.W i.1^2) -
      2 * av R.space (R.jointProb p) (fun i => R.W i.1 * h i.2) +
      av R.space (R.jointProb p) (fun i => h i.2^2) := by
    unfold av
    rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  unfold V
  rw [e,q,r,t,a,(R.weights_eq _).mp unb p hp hu]
  ring
end Rule

namespace Law
variable (M : Law α)

def scoreMean := ∑ a, M.mass a * M.score a
def shift (t : ℝ) : Law α := { M with score := fun a => M.score a - t }

lemma centered : (M.shift M.scoreMean).scoreMean = 0 := by
  change (∑ a, M.mass a * (M.score a - M.scoreMean)) = 0
  rw [show (∑ a, M.mass a * (M.score a - M.scoreMean)) =
    M.scoreMean - (∑ a, M.mass a) * M.scoreMean by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,scoreMean]]
  rw [M.total,one_mul,sub_self]

lemma partition {n : ℕ} (x : Fin n → α) (c : Bool → ℝ) :
    ∑ i, c (M.label (x i)) =
      (M.cnt x:ℝ)*c true + ((n-M.cnt x:ℕ):ℝ)*c false := by
  rw [Nat.cast_sub (M.count_le x)]
  have h : (M.cnt x:ℝ) =
      ∑ i, if M.label (x i) then (1:ℝ) else 0 := by
    simp [cnt]
  rw [h,show (n:ℝ) = ∑ _i : Fin n, (1:ℝ) by simp,
    ← sum_sub_distrib,sum_mul,sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by cases M.label (x i) <;> simp

lemma shiftUpdate {n : ℕ} (w : ℕ → ℝ) (hz : ∀ j, j=0 ∨ j=n → w j = 0)
    (x : Fin n → α) (t : ℝ) : (M.shift t).update w x = M.update w x := by
  let j := M.cnt x
  let c := coeff n j (w j)
  have z : ∑ i, c (M.label (x i)) = 0 := by
    rw [M.partition x c]
    change (j:ℝ)*c true + ((n-j:ℕ):ℝ)*c false = 0
    by_cases h : j=0 ∨ j=n
    · simp [c,coeff,hz j h]
    have le : j ≤ n := M.count_le x
    have u : (j:ℝ) ≠ 0 := by exact_mod_cast (not_or.mp h).1
    have v : ((n-j:ℕ):ℝ) ≠ 0 := by exact_mod_cast (show n-j ≠ 0 by omega)
    simp only [c,coeff,Bool.false_eq_true,↓reduceIte]
    field_simp
    ring
  change (∑ i, c (M.label (x i)) * (M.score (x i)-t)) / 2 =
      (∑ i, c (M.label (x i)) * M.score (x i)) / 2
  simp only [mul_sub,sum_sub_distrib,← sum_mul,z,zero_mul,sub_zero]
end Law

namespace Rule
variable {g : ℕ} (R : Rule g)

lemma shiftExpectation (M : Law α) (t : ℝ) (f : ℝ → ℝ) :
    R.expectation (M.shift t) f = R.expectation M f := by
  unfold expectation Law.group
  apply sum_congr rfl
  intro n hn
  simp only [M.shiftUpdate (R.w n) (R.pure n hn)]
  rfl

lemma shiftVariance (M : Law α) (t : ℝ) :
    R.variance (M.shift t) = R.variance M := by
  simp only [variance, R.shiftExpectation]

theorem centered_iff (T : Rule g) (η : ℝ) :
    (R.ExactMean T ∧ R.Budget T η) ↔
    ∀ (β : Type) [Fintype β] (M : Law β), M.scoreMean = 0 →
      R.expectation M id = T.expectation M id ∧
      R.cost * R.variance M ≤ (1+η) * (g:ℝ) * T.variance M := by
  constructor
  · exact fun ⟨e,v⟩ β _ M _ => ⟨e β M,v β M⟩
  · intro h
    constructor
    · intro β _ M
      simpa only [shiftExpectation] using (h β _ M.centered).1
    · intro β _ M
      simpa only [shiftVariance] using (h β _ M.centered).2
end Rule

-- A difficulty oracle can evade a saturated row. This checks only mean
-- preservation. It makes no claim about the variance budget.
namespace Oracle
open Rule

def shortMass (p : ℝ) :=
  (2 - Real.sqrt 3)*(1 - 2*(p*(1-p))) / (1 - p*(1-p))

lemma valid (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    0 < shortMass p ∧ shortMass p < 1 := by
  have b := mul_nonneg hp (sub_nonneg.mpr hu)
  have t : p*(1-p) ≤ 1/4 := by nlinarith [sq_nonneg (p-1/2)]
  have e := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have u := Real.sqrt_nonneg (3:ℝ)
  have a : 0 < 2 - Real.sqrt 3 := by nlinarith
  have c : 2 - Real.sqrt 3 < 1 := by nlinarith
  have v : 0 < 1 - 2*(p*(1-p)) := by linarith
  have d : 0 < 1 - p*(1-p) := by linarith
  unfold shortMass
  exact ⟨div_pos (mul_pos a v) d, (div_lt_one d).mpr
    (by linarith only [b, mul_lt_mul_of_pos_right c v])⟩

def rule (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) : Rule 4 where
  S := {2,4}
  q := fun n => if n=2 then shortMass p else 1-shortMass p
  pos n _ := by split <;> have := valid p hp hu <;> linarith
  norm := by simp
  sizes := by simp
  w := fun n j => if j=0 ∨ j=n then 0 else 1
  pure := by intros n _ j h; simp [h]

lemma capped (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) (i : Cell) :
    0 ≤ (rule p hp hu).W i ∧ (rule p hp hu).W i ≤ 1 := by
  simp only [W,rule]
  split <;> norm_num

lemma matching (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    (rule p hp hu).E p (rule p hp hu).W =
    (baseline 4 (by decide)).E p (baseline 4 (by decide)).W := by
  have d : 0 < 1-p*(1-p) := by nlinarith [sq_nonneg (p-1/2)]
  rw [Rule.reduce,Rule.reduce]
  norm_num [rule,baseline,ref,Rule.W,mix,sum_range_succ,bin,Nat.choose,grpo,
    show Real.sqrt 4 = 2 by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)],shortMass]
  field_simp
  ring

theorem pointwise (α : Type) [Fintype α] (M : Law α) :
    (rule M.p M.bounds.1 M.bounds.2).expectation M id =
      (baseline 4 (by decide)).expectation M id := by
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [Rule.mean,Rule.mean,matching]

theorem noFixed (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    ¬ (rule p hp hu).ExactMean (baseline 4 (by decide)) := by
  intro h
  have e := (rule p hp hu).forced (by decide) (grpo 4) (grpoZero 4) h
    (fun i _ => (capped p hp hu i).2) (k := 2) (by decide)
    (grpoTop (by decide) (by decide)) (n := 2) (j := 0)
    (by simp [rule]) (by decide) (by decide) (by decide)
  norm_num [rule] at e
end Oracle

-- Axiom report
end BinaryIID
#print axioms BinaryIID.binStep
#print axioms BinaryIID.mixOne
#print axioms BinaryIID.Law.nnPart
#print axioms BinaryIID.Law.nnProb
#print axioms BinaryIID.Law.probFalse
#print axioms BinaryIID.Law.bounds
#print axioms BinaryIID.Law.nnNoise
#print axioms BinaryIID.Law.unnormalize
#print axioms BinaryIID.Law.first
#print axioms BinaryIID.Law.second
#print axioms BinaryIID.Law.count_le
#print axioms BinaryIID.Law.atom
#print axioms BinaryIID.Law.integrate
#print axioms BinaryIID.Law.counts
#print axioms BinaryIID.Law.totalLaw
#print axioms BinaryIID.Law.integrateByCount
#print axioms BinaryIID.Law.locCoeff
#print axioms BinaryIID.Law.spreadCoeff
#print axioms BinaryIID.Law.groupFirst
#print axioms BinaryIID.Law.groupSecond
#print axioms BinaryIID.Rule.reduce
#print axioms BinaryIID.Rule.mean
#print axioms BinaryIID.Rule.varianceFormula
#print axioms BinaryIID.hyperNN
#print axioms BinaryIID.hyperPos
#print axioms BinaryIID.hyperTotal
#print axioms BinaryIID.permuteChoose
#print axioms BinaryIID.jointMass
#print axioms BinaryIID.disintegrate
#print axioms BinaryIID.binTotal
#print axioms BinaryIID.binNN
#print axioms BinaryIID.Law.joint
#print axioms BinaryIID.Rule.cellMem
#print axioms BinaryIID.Rule.rowTotal
#print axioms BinaryIID.Rule.rowNN
#print axioms BinaryIID.Rule.marginal
#print axioms BinaryIID.Rule.elevate
#print axioms BinaryIID.Rule.refE
#print axioms BinaryIID.Rule.testP
#print axioms BinaryIID.Rule.testGap
#print axioms BinaryIID.Rule.testNoise
#print axioms BinaryIID.Rule.mixZero
#print axioms BinaryIID.Rule.edge
#print axioms BinaryIID.Rule.weights_eq
#print axioms BinaryIID.Rule.rows_iff
#print axioms BinaryIID.Rule.forced
#print axioms BinaryIID.Rule.support_gt
#print axioms BinaryIID.Rule.varianceTest
#print axioms BinaryIID.Rule.vNN
#print axioms BinaryIID.Rule.halfCost
#print axioms BinaryIID.Rule.gapBound
#print axioms BinaryIID.Rule.avU
#print axioms BinaryIID.Rule.normU
#print axioms BinaryIID.Rule.avFull
#print axioms BinaryIID.Rule.avObserved
#print axioms BinaryIID.Rule.avSize
#print axioms BinaryIID.Rule.normJoint
#print axioms BinaryIID.Rule.jointNN
#print axioms BinaryIID.Rule.mixWalk
#print axioms BinaryIID.Rule.prefixWalk
#print axioms BinaryIID.Rule.tilt_bounds
#print axioms BinaryIID.Rule.observedWalk
#print axioms BinaryIID.Rule.fullWalk
#print axioms BinaryIID.Rule.scaledMean
#print axioms BinaryIID.Rule.scaledVar
#print axioms BinaryIID.Rule.grpoZero
#print axioms BinaryIID.Rule.grpoTop
#print axioms BinaryIID.Rule.grpoShape
#print axioms BinaryIID.Rule.rowCompat
#print axioms BinaryIID.Rule.rounded
#print axioms BinaryIID.Rule.refJoint
#print axioms BinaryIID.Rule.strictIID
#print axioms BinaryIID.Law.literal
#print axioms BinaryIID.Law.cellMoment
#print axioms BinaryIID.Law.conditional
#print axioms BinaryIID.Law.jointCell
#print axioms BinaryIID.Law.conditionalCount
#print axioms BinaryIID.Rule.varianceTerms
#print axioms BinaryIID.Rule.edgeE
#print axioms BinaryIID.Rule.edgeVariance
#print axioms BinaryIID.Rule.signP
#print axioms BinaryIID.Rule.signMu
#print axioms BinaryIID.Rule.signNoise
#print axioms BinaryIID.Rule.signTest
#print axioms BinaryIID.Rule.budget_iff
#print axioms BinaryIID.Law.lawNN
#print axioms BinaryIID.Rule.unitMass
#print axioms BinaryIID.Rule.jointObserve
#print axioms BinaryIID.Rule.conditionalCell
#print axioms BinaryIID.Rule.sizeIndependent
#print axioms BinaryIID.Rule.cross
#print axioms BinaryIID.Rule.excess
#print axioms BinaryIID.Law.centered
#print axioms BinaryIID.Law.partition
#print axioms BinaryIID.Law.shiftUpdate
#print axioms BinaryIID.Rule.shiftExpectation
#print axioms BinaryIID.Rule.shiftVariance
#print axioms BinaryIID.Rule.centered_iff
#print axioms BinaryIID.Oracle.valid
#print axioms BinaryIID.Oracle.capped
#print axioms BinaryIID.Oracle.matching
#print axioms BinaryIID.Oracle.pointwise
#print axioms BinaryIID.Oracle.noFixed
