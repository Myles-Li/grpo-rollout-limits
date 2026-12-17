import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Finite real certificates for the arguments in the paper.
   A row is the law of observable cells conditional on a full count.
   No floating-point computations, custom axioms or proof placeholders. -/
noncomputable section
open Finset Polynomial
namespace Rollout

def bin (g k : ℕ) (p : ℝ) := (g.choose k : ℝ) * p^k * (1-p)^(g-k)
def mix (g : ℕ) (a : ℕ → ℝ) (p : ℝ) := ∑ k ∈ range (g+1), bin g k p * a k
def odds (g : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ k ∈ range (g+1), C ((g.choose k : ℝ) * a k) * X^k

lemma odds_eval (g : ℕ) (a : ℕ → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    eval t (odds g a) = (1+t)^g * mix g a (t/(1+t)) := by
  unfold odds mix bin
  rw [eval_finsetSum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have h : k ≤ g := by simpa using hk
  have hp : 0 < 1+t := by linarith
  have he : 1-t/(1+t) = 1/(1+t) := by field_simp; ring
  rw [eval_mul, eval_C, eval_pow, eval_X, he, div_pow, div_pow, one_pow,
      show (1+t)^g = (1+t)^k * (1+t)^(g-k) from by rw [← pow_add, Nat.add_sub_of_le h]]
  field_simp

theorem ident (g : ℕ) (a b : ℕ → ℝ) :
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → mix g a p = mix g b p) ↔
    ∀ k ≤ g, a k = b k := by
  constructor
  · intro e
    have he : odds g a = odds g b := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.Ici_infinite (0:ℝ)).mono
      intro t ht
      change 0 ≤ t at ht
      have hp : 0 < 1+t := by linarith
      change eval t _ = eval t _
      rw [odds_eval _ _ _ ht, odds_eval _ _ _ ht,
        e _ (div_nonneg ht hp.le) ((div_le_one hp).mpr (by linarith))]
    intro k hk
    have h := congrArg (fun f : ℝ[X] => f.coeff k) he
    have hmem : k ∈ range (g+1) := by simpa using hk
    simp only [odds, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, ite_eq_left hmem] at h
    have hpos : 0 < (g.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
    exact mul_left_cancel₀ hpos.ne' h
  · intro e p _ _
    exact sum_congr rfl fun k hk => by rw [e k (by simpa using hk)]

variable {ι : Type*}

def av (s : Finset ι) (P f : ι → ℝ) := ∑ i ∈ s, P i * f i

lemma av_const {s : Finset ι} {P : ι → ℝ} (h : ∑ i ∈ s, P i = 1) (b : ℝ) :
    av s P (fun _ => b) = b := by unfold av; rw [← sum_mul, h, one_mul]

theorem peak (g k : ℕ) (hk : k ≤ g) (s : Finset ι)
    (P : ℕ → ι → ℝ) (w : ι → ℝ) (h : ℕ → ℝ) (B : ℝ)
    (prob : ∑ i ∈ s, P k i = 1) (pos : ∀ i ∈ s, 0 ≤ P k i)
    (cap : ∀ i ∈ s, w i ≤ B) (full : h k = B)
    (unbiased : ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      mix g (fun l => av s (P l) w) p = mix g h p) :
    ∀ i ∈ s, 0 < P k i → w i = B := by
  have e : av s (P k) w = B := ((ident _ _ _).mp unbiased k hk).trans full
  have d : ∑ i ∈ s, P k i * (B - w i) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, prob, one_mul]
    exact sub_eq_zero.mpr e.symm
  have z := (sum_eq_zero_iff_of_nonneg
    (fun i hi => mul_nonneg (pos i hi) (sub_nonneg.mpr (cap i hi)))).mp d
  intro i hi hp
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (z i hi)).resolve_left hp.ne')).symm

theorem splitVariance (s : Finset ι) (P w A B : ι → ℝ) (d u v : ℝ) :
    av s P (fun i => w i ^ 2 * (d^2 + u * A i + v * B i)) - (d * av s P w)^2 =
    d^2 * (av s P (fun i => w i ^ 2) - (av s P w)^2) +
      u * av s P (fun i => w i ^ 2 * A i) + v * av s P (fun i => w i ^ 2 * B i) := by
  unfold av
  rw [mul_sub, mul_pow d, sub_add_eq_add_sub, sub_add_eq_add_sub]
  apply congrArg (fun t => t - d ^ 2 * (∑ i ∈ s, P i * w i)^2)
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem allDirections (a b c : ℝ) :
    (∀ d u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ d^2*a + u*b + v*c) ↔
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c := by
  constructor
  · intro f
    exact ⟨by simpa using f 1 0 0 le_rfl le_rfl,
      by simpa using f 0 1 0 zero_le_one le_rfl,
      by simpa using f 0 0 1 le_rfl zero_le_one⟩
  · rintro ⟨ha,hb,hc⟩ d u v hu hv
    positivity


/- The tests below use t = i+1, p = (1 - t / sqrt G)/2.
   D is an integer number of whole blocks of 2 sqrt G omitted.
   F = G (1-W), x = (2j-n)/sqrt G, b = n/G.
   Only the laws of the cells change with the test. -/
def tail (D : ι → ℕ) (i : ℕ) (j : ι) : ℝ := if i < D j then 1 else 0

lemma tailPoint (D i : ℕ) (f x b t μ : ℝ)
    (ht : 1 ≤ t) (hb : 0 ≤ b) (hb' : b ≤ 1) (hm : t^2 ≤ 2*μ)
    (forced : i < D → -2*t ≤ x → x ≤ 2*t → f = 0) :
    (if i < D then (1:ℝ) else 0) * t^4 ≤
      4 * (f-μ)^2 + (x+b*t)^2 * t^2 := by
  split
  · rename_i hi
    have ht0 : 0 ≤ t := by linarith
    by_cases h : -2*t ≤ x ∧ x ≤ 2*t
    · rw [forced hi h.1 h.2]
      have u := mul_self_le_mul_self (sq_nonneg t) hm
      nlinarith [mul_nonneg (sq_nonneg (x+b*t)) (sq_nonneg t)]
    · have u : t^2 ≤ (x+b*t)^2 := by
        by_cases h' : -2*t ≤ x
        · have v : t ≤ x+b*t := by
            have := not_le.mp (fun hx => h ⟨h',hx⟩)
            nlinarith
          nlinarith [mul_self_le_mul_self ht0 v]
        · have v : t ≤ -(x+b*t) := by nlinarith
          nlinarith [mul_self_le_mul_self ht0 v]
      nlinarith [mul_le_mul_of_nonneg_right u (sq_nonneg t), sq_nonneg (f-μ)]
  · rw [zero_mul]; positivity

lemma massBound (s : Finset ι) (P F x b : ι → ℝ) (D : ι → ℕ)
    (i : ℕ) (t μ A : ℝ)
    (hp : ∀ j ∈ s, 0 ≤ P j) (ht : 1 ≤ t)
    (hb : ∀ j ∈ s, 0 ≤ b j ∧ b j ≤ 1)
    (hm : t^2 ≤ 2*μ)
    (var : av s P (fun j => (F j - μ)^2) ≤ A * t^2)
    (noise : av s P (fun j => (x j + b j*t)^2) ≤ 1)
    (forced : ∀ j ∈ s, i < D j → -2*t ≤ x j → x j ≤ 2*t → F j = 0) :
    av s P (tail D i) * t^2 ≤ 4*A+1 := by
  have h : av s P (tail D i) * t^4 ≤ 4 * av s P (fun j => (F j - μ)^2) +
        av s P (fun j => (x j + b j*t)^2) * t^2 := by
    unfold av
    rw [sum_mul, mul_sum, sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    have u := mul_le_mul_of_nonneg_left
      (tailPoint (D j) i (F j) (x j) (b j) t μ ht (hb j hj).1 (hb j hj).2 hm
        (forced j hj)) (hp j hj)
    unfold tail
    linarith only [u]
  have pos : 0 < t := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < t^2 by positivity)
  linarith only [h,var,mul_le_mul_of_nonneg_right noise (sq_nonneg t)]

lemma layer (m d : ℕ) (hd : d ≤ m) :
    (∑ i ∈ range m, if i < d then (1:ℝ) else 0) = d := by
  induction m with
  | zero => simp [show d = 0 by omega]
  | succ m ih =>
    rw [sum_range_succ]
    by_cases e : d ≤ m
    · rw [ih e, ite_eq_right (by omega), add_zero]
    · have he : d = m+1 := by omega
      subst d
      have e' : (∑ i ∈ range m, if i < m+1 then (1:ℝ) else 0) = ∑ _i ∈ range m, (1:ℝ) :=
        sum_congr rfl fun i hi => ite_eq_left (by have := mem_range.mp hi; omega)
      rw [e']
      simp

lemma series (m : ℕ) (a : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (bound : ∀ i < m, a i * ((i:ℝ)+1)^2 ≤ K) :
    ∑ i ∈ range m, a i ≤ 2*K := by
  let f : ℕ → ℝ := fun i => -(2*K/((i:ℝ)+1))
  have h : ∑ i ∈ range m, a i ≤ ∑ i ∈ range m, (f (i+1)-f i) := by
    apply sum_le_sum
    intro i hi
    have b := bound i (mem_range.mp hi)
    have z : 0 ≤ (i:ℝ) := by positivity
    apply le_trans ((le_div_iff₀ (show 0 < ((i:ℝ)+1)^2 by positivity)).mpr b)
    unfold f
    push_cast
    field_simp
    nlinarith
  rw [sum_range_sub] at h
  unfold f at h
  simp only [Nat.cast_zero, zero_add, div_one] at h
  linarith [show 0 ≤ 2*K / ((m:ℝ)+1) by positivity]

/-- Finite square-root bound under local moment tests. No restriction on
the number of sizes or the number of cells per size. -/
theorem strictSaving (s : Finset ι) (Q F b x R : ι → ℝ) (D : ι → ℕ)
    (P : ℕ → ι → ℝ) (μ : ℕ → ℝ) (m : ℕ) (L A : ℝ)
    (hL : 0 < L) (ha : 0 ≤ A) (hq : ∀ j ∈ s, 0 ≤ Q j)
    (hq1 : ∑ j ∈ s, Q j = 1)
    (block : ∀ j ∈ s, D j ≤ m ∧ 2*L*(D j:ℝ) ≤ R j ∧ R j ≤ 2*L*((D j:ℝ)+1))
    (hb : ∀ j ∈ s, 0 ≤ b j ∧ b j ≤ 1)
    (off : ∀ j ∈ s, -R j ≤ L*x j → L*x j ≤ R j → F j = 0)
    (hp : ∀ i < m, ∀ j ∈ s, 0 ≤ P i j)
    (same : ∀ i < m, av s (P i) (tail D i) = av s Q (tail D i))
    (hm : ∀ i < m, ((i:ℝ)+1)^2 ≤ 2*μ i)
    (var : ∀ i < m, av s (P i) (fun j => (F j - μ i)^2) ≤ A * ((i:ℝ)+1)^2)
    (noise : ∀ i < m, av s (P i) (fun j => (x j + b j*((i:ℝ)+1))^2) ≤ 1) :
    av s Q R ≤ 2*L*(2*(4*A+1)+1) := by
  have tm : ∀ i < m, av s Q (tail D i) * ((i:ℝ)+1)^2 ≤ 4*A+1 := by
    intro i hi
    rw [← same i hi]
    apply massBound s (P i) F x b D i _ (μ i) A (hp i hi) (by simp)
      hb (hm i hi) (var i hi) (noise i hi)
    intro j hj hij lo up
    have u : (i:ℝ)+1 ≤ (D j:ℝ) := by exact_mod_cast hij
    have a := (block j hj).2.1
    apply off j hj <;> nlinarith
  have hs := series m (fun i => av s Q (tail D i)) (4*A+1) (by positivity) tm
  unfold av at hs ⊢
  rw [sum_comm] at hs
  have hu : (∑ j ∈ s, Q j * (D j:ℝ)) ≤ 2*(4*A+1) := by
    refine le_trans (le_of_eq ?_) hs
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_sum, ← layer m _ (block j hj).1]
    rfl
  calc
    _ ≤ ∑ j ∈ s, Q j * (2*L*((D j:ℝ)+1)) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (block j hj).2.2 (hq j hj)
    _ = 2*L*((∑ j ∈ s, Q j * (D j:ℝ))+1) := by
      conv => rhs; arg 2; arg 2; rw [← hq1]
      rw [← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left hu _) (by positivity)


-- Centered binomial walk. Each increment is (Y-p) times the scale c.
def walk (p c : ℝ) : ℕ → (ℝ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => walk p c n (fun z => (1-p)*f (z-c*p) + p*f (z+c*(1-p)))

lemma walk_const (p c : ℝ) (n : ℕ) (a : ℝ) :
    walk p c n (fun _ => a) = a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [walk, ih]; ring

lemma walk_add (p c : ℝ) (n : ℕ) (f g : ℝ → ℝ) :
    walk p c n (fun z => f z + g z) = walk p c n f + walk p c n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [walk]
    rw [← ih]
    congr 1; funext z; ring

lemma walk_smul (p c : ℝ) (n : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    walk p c n (fun z => a*f z) = a * walk p c n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [walk]
    rw [← ih]
    congr 1; funext z; ring

def v (p c : ℝ) := c^2*p*(1-p)
lemma moments (p c : ℝ) (n : ℕ) :
    walk p c n (fun z => z) = 0 ∧
    walk p c n (fun z => z^2) = n*v p c ∧
    walk p c n (fun z => z^4) =
      3*((n:ℝ)*v p c)^2 + n*v p c*(c^2 - 6*v p c) := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    have e₁ : (fun z : ℝ => (1-p)*(z-c*p) + p*(z+c*(1-p))) = fun z => z := by
      funext; ring
    have e₂ : (fun z : ℝ => (1-p)*(z-c*p)^2 + p*(z+c*(1-p))^2) =
        fun z => z^2 + v p c := by funext; unfold v; ring
    have e₄ : (fun z : ℝ => (1-p)*(z-c*p)^4 + p*(z+c*(1-p))^4) =
        fun z => z^4 + (6*v p c)*z^2 + (4*v p c*c*(1-2*p))*z +
          v p c*(c^2 - 3*v p c) := by funext; unfold v; ring
    refine ⟨?_,?_,?_⟩
    · rw [walk,e₁,ih.1]
    · rw [walk,e₂,walk_add,walk_const,ih.2.1]; push_cast; ring
    · rw [walk,e₄,walk_add,walk_const,walk_add,walk_add,walk_smul,walk_smul,
        ih.1,ih.2.1,ih.2.2]
      push_cast; ring

theorem scaledMoments (p L : ℝ) (n : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hL : 2 ≤ L) (hn : (n:ℝ) ≤ L^2) :
    walk p (2/L) n (fun z => z^2) ≤ 1 ∧ walk p (2/L) n (fun z => z^4) ≤ 4 := by
  have pos : 0 < L := by linarith
  have hv : 0 ≤ v p (2/L) := by
    have : 0 ≤ 1-p := by linarith
    unfold v; positivity
  have u : (n:ℝ)*v p (2/L) ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_right hn hv)
    unfold v
    field_simp
    nlinarith [sq_nonneg (2*p-1)]
  have c : (2/L)^2 ≤ 1 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith
  rw [(moments p (2/L) n).2.1,(moments p (2/L) n).2.2]
  have nn : 0 ≤ (n:ℝ)*v p (2/L) := by positivity
  refine ⟨u,?_⟩
  nlinarith only [u, mul_self_le_mul_self nn u,
    mul_le_mul_of_nonneg_left (show (2/L)^2 - 6*v p (2/L) ≤ 1 by linarith) nn]

-- If h^2 = 1 - (z-t)^2/G and a^2 = 1 - t^2/G,
-- the scaled difference y = G*(a-h) has y*(a+h) = z*(z-2t).
lemma flatPoint (z t y d : ℝ) (hd : 1 ≤ 2*d) (e : y*d = z*(z-2*t)) :
    y^2 ≤ 8*z^4 + 32*t^2*z^2 := by
  have u : 1 ≤ 4*d^2 := by nlinarith
  have l := mul_le_mul_of_nonneg_left u (sq_nonneg y)
  have eq := congrArg (fun x : ℝ => x^2) e
  nlinarith only [l,eq,sq_nonneg (z^2+2*z*t)]

theorem localBound (s : Finset ι) (P z y d : ι → ℝ) (t : ℝ) (ht : 1 ≤ t)
    (hp : ∀ i ∈ s, 0 ≤ P i) (hd : ∀ i ∈ s, 1 ≤ 2*d i)
    (eq : ∀ i ∈ s, y i*d i = z i*(z i-2*t))
    (h₂ : av s P (fun i => z i ^ 2) ≤ 1)
    (h₄ : av s P (fun i => z i ^ 4) ≤ 4) :
    av s P (fun i => y i ^ 2) ≤ 64*t^2 := by
  have h : av s P (fun i => y i ^ 2) ≤ 8 * av s P (fun i => z i ^ 4) +
        (32*t^2)*av s P (fun i => z i ^ 2) := by
    unfold av
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    linarith only [mul_le_mul_of_nonneg_left (flatPoint _ _ _ _ (hd i hi) (eq i hi)) (hp i hi)]
  nlinarith only [h, h₄, mul_le_mul_of_nonneg_left h₂ (sq_nonneg t),
    show 1 ≤ t^2 by nlinarith]

lemma moveCenter {α : Type*} (s : Finset α) (P f : α → ℝ) (m a : ℝ)
    (prob : ∑ i ∈ s, P i = 1) (mean : av s P f = m) :
    av s P (fun i => (f i - a)^2) = av s P (fun i => (f i - m)^2) + (m-a)^2 := by
  have h : av s P (fun i => (f i - a)^2) - av s P (fun i => (f i - m)^2) =
      2*(m-a)*av s P f + (a^2-m^2)*(∑ i ∈ s, P i) := by
    unfold av
    rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [mean,prob] at h
  linarith

theorem transfer {α : Type*} (s : Finset ι) (q : Finset α)
    (P F : ι → ℝ) (U H : α → ℝ) (m a C t : ℝ)
    (ps : ∑ i ∈ s, P i = 1) (pq : ∑ j ∈ q, U j = 1)
    (e : av s P F = m) (e' : av q U H = m) (hc : 1 ≤ C)
    (vbound : av s P (fun i => (F i - m)^2) ≤ C*av q U (fun j => (H j - m)^2))
    (flat : av q U (fun j => (H j - a)^2) ≤ 64*t^2) :
    av s P (fun i => (F i - a)^2) ≤ (64*C)*t^2 := by
  rw [moveCenter _ _ _ _ a ps e]
  rw [moveCenter _ _ _ _ a pq e'] at flat
  linarith only [vbound,mul_le_mul_of_nonneg_left flat (show 0 ≤ C by linarith),
    mul_le_mul_of_nonneg_right hc (sq_nonneg (m-a))]


-- Partial mass on all short branches, pooled over their possible counts.
def repair (q h u : ℝ) := (h-u)/(1-q)

lemma rowFeasible (q h u B : ℝ) (hq : q < 1) (lo : u ≤ h)
    (gap : q*B-u ≤ B-h) :
    0 ≤ repair q h u ∧ repair q h u ≤ B ∧ u + (1-q)*repair q h u = h := by
  have hq' : 0 < 1-q := by linarith
  unfold repair
  refine ⟨div_nonneg (by linarith) hq'.le,(div_le_iff₀ hq').mpr (by linarith),?_⟩
  rw [mul_div_cancel₀ _ hq'.ne']; ring

lemma weightedSquare (s : Finset ι) (P f : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ P i) :
    (av s P f)^2 ≤ (∑ i ∈ s, P i)*av s P (fun i => (f i)^2) := by
  let q := ∑ i ∈ s, P i
  have nn : 0 ≤ q := sum_nonneg hp
  rcases nn.eq_or_lt with zero | pos
  · have e := (sum_eq_zero_iff_of_nonneg hp).mp zero.symm
    have : av s P f = 0 := sum_eq_zero fun i hi => by rw [e i hi, zero_mul]
    rw [this, ← show 0 = ∑ i ∈ s, P i from zero]; simp
  let u := av s P f
  have z : 0 ≤ ∑ i ∈ s, P i * (q*f i - u)^2 :=
    sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)
  have e : ∑ i ∈ s, P i * (q*f i - u)^2 =
      q^2*av s P (fun i => (f i)^2) - 2*q*u*av s P f + u^2*(∑ i ∈ s, P i) := by
    unfold av
    rw [mul_sum, mul_sum _ _ (2*q*u),mul_sum _ _ (u^2),← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [e] at z
  apply le_of_mul_le_mul_left _ pos
  change 0 ≤ q^2*av s P (fun i => (f i)^2) - 2*q*u*u + u^2*q at z
  change q*u^2 ≤ q*(q*_)
  linarith only [z]

/-- Simultaneous multiscale correction, including the variance of the
residual branch. P is the conditional sub-probability of all short cells. -/
theorem correctedRow (s : Finset ι) (P w : ι → ℝ) (h q B : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ P i) (mass : ∑ i ∈ s, P i = q) (hq : q < 1)
    (lo : av s P w ≤ h) (gap : av s P (fun i => B-w i) ≤ B-h) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ B ∧ av s P w + (1-q)*z = h ∧
      (1-q)*(av s P (fun i => (w i-h)^2) + (1-q)*(z-h)^2)
        ≤ av s P (fun i => (w i-h)^2) := by
  have g : q*B-av s P w ≤ B-h := by
    unfold av at gap ⊢
    simp only [mul_sub,sum_sub_distrib,← sum_mul,mass] at gap
    exact gap
  obtain ⟨h₁,h₂,h₃⟩ := rowFeasible _ _ _ _ hq lo g
  refine ⟨_,h₁,h₂,h₃,?_⟩
  have e : av s P (fun i => w i-h) = -(1-q)*(repair q h (av s P w)-h) := by
    have a : av s P (fun i => w i-h) = av s P w - q*h := by
      unfold av; simp only [mul_sub,sum_sub_distrib,← sum_mul,mass]
    rw [a]; linarith only [h₃]
  have a := weightedSquare s P (fun i => w i-h) hp
  rw [mass,e] at a
  linarith only [a]

/-- Change of measure on a good sub-event. P is zero off this event,
U is a reference law, f a nonnegative deficit from the cap. -/
theorem softTail (s : Finset ι) (P U f : ι → ℝ) (m v D slack : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ P i) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hd : 0 ≤ D) (hm : 0 ≤ m)
    (lr : ∀ i ∈ s, P i ≤ D*U i)
    (peakGap : av s U f ≤ slack)
    (noise : av s P (fun i => (f i-m)^2) ≤ v) :
    (∑ i ∈ s, P i)*m^2 ≤ v + 2*m*D*slack := by
  have a : av s P f ≤ D * av s U f := by
    unfold av; rw [mul_sum]; apply sum_le_sum
    intro i hi; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (lr i hi) (hf i hi)
  have b : (∑ i ∈ s, P i)*m^2 ≤ av s P (fun i => (f i-m)^2) + 2*m*av s P f := by
    unfold av; rw [sum_mul,mul_sum,← sum_add_distrib]
    apply sum_le_sum; intro i hi
    linarith only [mul_nonneg (hp i hi) (sq_nonneg (f i))]
  have c := mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left peakGap hd))
    (show 0 ≤ 2*m by positivity)
  linarith only [b,c,noise]

lemma occupation (q k M η : ℝ)
    (he : 0 ≤ η) (info : q*M ≤ (1+η)*(q*M-k)) :
    k ≤ η/(1+η)*(q*M) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [info]


lemma singleTest (s : Finset ι) (P F H X : ι → ℝ) (g : ℕ) (L C t : ℝ)
    (l : 2 ≤ L) (lg : (g:ℝ) = L^2) (hc : 1 ≤ C)
    (ht : 1 ≤ t) (ht' : 2*t ≤ L)
    (hp : ∀ j ∈ s, 0 ≤ P j) (prob : ∑ j ∈ s, P j = 1)
    (full : ∀ f : ℝ → ℝ, av s P (fun j => f (X j + t)) =
      walk ((1-t/L)/2) (2/L) g f)
    (shape : ∀ j ∈ s, 0 ≤ H j ∧ L^2*(H j)^2 = L^2-(X j)^2)
    (mean : av s P F = av s P (fun j => L^2*(1-H j)))
    (vb : av s P (fun j => (F j-av s P F)^2) ≤
      C*av s P (fun j => (L^2*(1-H j)-av s P F)^2)) :
    t^2 ≤ 2*(L^2*(1-Real.sqrt (1-(t/L)^2))) ∧
    av s P (fun j => (F j-L^2*(1-Real.sqrt (1-(t/L)^2)))^2) ≤ (64*C)*t^2 := by
  let a := Real.sqrt (1-(t/L)^2)
  have lp : 0 < L := by linarith
  have u : 0 ≤ t/L := by exact div_nonneg (by linarith) lp.le
  have v' : t/L ≤ 1/2 := (div_le_iff₀ lp).mpr (by linarith)
  have hsq : a^2 = 1-(t/L)^2 := Real.sq_sqrt (by nlinarith)
  have aa : 0 ≤ a := Real.sqrt_nonneg _
  have low : 1 ≤ 2*a := by nlinarith
  have rel : L^2*a^2 = L^2-t^2 := by rw [hsq]; field_simp
  have moments' := scaledMoments ((1-t/L)/2) L g (by linarith) (by linarith) l lg.le
  rw [← full, ← full] at moments'
  constructor
  · change t^2 ≤ 2*(L^2*(1-a))
    nlinarith only [rel,mul_nonneg (sq_nonneg L) (sq_nonneg (1-a))]
  · refine transfer s s P F P (fun j => L^2*(1-H j)) (av s P F) _ C t
      prob prob rfl mean.symm hc vb ?_
    apply localBound s P (fun j => X j + t) _ (fun j => a + H j) t ht hp
      _ _ moments'.1 moments'.2
    · intro j hj
      have := (shape j hj).1
      linarith
    · intro j hj
      change (L^2*(1-H j)-L^2*(1-a))*(a+H j) = (X j+t)*(X j+t-2*t)
      linarith only [rel,(shape j hj).2]

/-- A finite strict-cap upper theorem with joint cell laws. P i is the
coupled law of the observed cell and the latent full sample at test i.
Q is any reference law with the same size distribution. The row data U are
the laws of observed cells at each full count (duplicates are allowed).
Compatibility records support at the balanced count on positive cells.
The variance assumption uses only constant-within-class scores.
F is the scaled deficit. -/
theorem strictCeiling (s : Finset ι) (Q W H x X R : ι → ℝ) (D n : ι → ℕ)
    (P U : ℕ → ι → ℝ) (h : ℕ → ℝ) (g k m : ℕ) (L C : ℝ)
    (l : 2 ≤ L) (lg : (g:ℝ) = L^2) (hc : 1 ≤ C) (hm : 2*(m:ℝ) ≤ L)
    (hk : k ≤ g) (top : h k = 1)
    (row : ∑ i ∈ s, U k i = 1) (pos : ∀ i ∈ s, 0 ≤ U k i)
    (cap : ∀ i ∈ s, W i ≤ 1)
    (unbiased : ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      mix g (fun r => av s (U r) W) p = mix g h p)
    (compatible : ∀ j ∈ s, -R j ≤ L*x j → L*x j ≤ R j → 0 < U k j)
    (hq : ∀ j ∈ s, 0 ≤ Q j) (hq1 : ∑ j ∈ s, Q j = 1)
    (block : ∀ j ∈ s, D j ≤ m ∧ 2*L*(D j:ℝ) ≤ R j ∧ R j ≤ 2*L*((D j:ℝ)+1))
    (ns : ∀ j ∈ s, (n j:ℝ) ≤ L^2)
    (hp : ∀ i < m, ∀ j ∈ s, 0 ≤ P i j)
    (prob : ∀ i < m, ∑ j ∈ s, P i j = 1)
    (same : ∀ i < m, av s (P i) (tail D i) = av s Q (tail D i))
    (shape : ∀ j ∈ s, 0 ≤ H j ∧ L^2*(H j)^2 = L^2-(X j)^2)
    (full : ∀ i < m, ∀ f : ℝ → ℝ, av s (P i) (fun j => f (X j + ((i:ℝ)+1))) =
      walk ((1-((i:ℝ)+1)/L)/2) (2/L) g f)
    (sub : ∀ i < m, ∀ f : ℝ → ℝ,
      av s (P i) (fun j => f (x j + (n j:ℝ)/L^2*((i:ℝ)+1))) =
        av s Q (fun j => walk ((1-((i:ℝ)+1)/L)/2) (2/L) (n j) f))
    (mean : ∀ i < m, av s (P i) (fun j => L^2*(1-W j)) = av s (P i) (fun j => L^2*(1-H j)))
    (vb : ∀ i < m, let a := av s (P i) (fun j => L^2*(1-W j))
        av s (P i) (fun j => (L^2*(1-W j)-a)^2) ≤
          C*av s (P i) (fun j => (L^2*(1-H j)-a)^2)) :
    av s Q R ≤ 2*L*(2*(4*(64*C)+1)+1) := by
  have lp : 0 < L := by linarith
  have p := peak g k hk s U W h 1 row pos cap top unbiased
  have tm : ∀ i < m, 2*((i:ℝ)+1) ≤ L := by
    intro i hi
    have : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
    linarith
  have st := fun i hi => singleTest s (P i) (fun j => L^2*(1-W j)) H X g L C ((i:ℝ)+1)
      l lg hc (by simp) (tm i hi) (hp i hi) (prob i hi) (full i hi) shape (mean i hi) (vb i hi)
  refine strictSaving s Q (fun j => L^2*(1-W j)) (fun j => (n j:ℝ)/L^2) x R D P
    (fun i => L^2*(1-Real.sqrt (1-(((i:ℝ)+1)/L)^2))) m L (64*C) lp (by linarith)
    hq hq1 block ?_ ?_ hp same (fun i hi => (st i hi).1) (fun i hi => (st i hi).2) ?_
  · intro j hj
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (ns j hj)⟩
  · intro j hj hl hr
    simp [p j hj (compatible j hj hl hr)]
  · intro i hi
    rw [sub i hi (fun z => z^2)]
    have u : 0 ≤ ((i:ℝ)+1)/L := by positivity
    have w : ((i:ℝ)+1)/L ≤ 1 := (div_le_one lp).mpr (by linarith [tm i hi])
    apply le_trans _ (av_const hq1 1).le
    apply sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left
      (scaledMoments _ L (n j) (by linarith) (by linarith) l (ns j hj)).1 (hq j hj)


-- A dyadic family can spend a comparable amount at every scale.
-- This potential telescopes even if the list is truncated.
def pot (s x : ℝ) := s*x/(s+x)
lemma stepPot (s x : ℝ) (hs : 0 < s) (hx : 0 < x) :
    min (s^2) (x^2) / s ≤ 6 * (pot (2*s) x - pot s x) := by
  unfold pot
  rcases le_total s x with h|h
  · rw [min_eq_left (by nlinarith)]
    field_simp
    nlinarith [mul_self_le_mul_self hs.le h]
  · rw [min_eq_right (by nlinarith)]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left (show (2*s+x)*(s+x) ≤ 6*s^2 by
      nlinarith [mul_self_le_mul_self hx.le h]) (show 0 ≤ x by positivity)]

theorem dyadic (m : ℕ) (x : ℝ) (hx : 0 < x) :
    ∑ i ∈ range m, min (((2:ℝ)^i)^2) (x^2) / 2^i ≤ 6*x := by
  let f : ℕ → ℝ := fun i => pot (2^i) x
  have h : ∑ i ∈ range m, min (((2:ℝ)^i)^2) (x^2) / 2^i ≤
      ∑ i ∈ range m, 6*(f (i+1)-f i) := by
    apply sum_le_sum
    intro i _
    unfold f; rw [show (2:ℝ)^(i+1) = 2*2^i from pow_succ' _ _]
    exact stepPot (2^i) x (by positivity) hx
  rw [← mul_sum, sum_range_sub] at h
  have e : f m ≤ x := by
    unfold f pot
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have : 0 ≤ f 0 := by unfold f pot; positivity
  linarith

-- Cap slack can always be exchanged for a common relative bias.
theorem scaling (s : Finset ι) (P w : ι → ℝ) (a : ℝ) (ha : 1 ≤ a)
    (hw : ∀ i ∈ s, w i ≤ a) :
    (∀ i ∈ s, w i/a ≤ 1) ∧ av s P (fun i => w i/a) = av s P w/a ∧
    av s P (fun i => (w i/a - av s P w/a)^2) =
      av s P (fun i => (w i - av s P w)^2)/a^2 := by
  refine ⟨fun i hi => (div_le_one (by linarith)).mpr (hw i hi),?_,?_⟩
  · unfold av; simp only [div_eq_mul_inv]; rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
  · simp only [← sub_div,div_pow]
    unfold av; simp only [div_eq_mul_inv]; rw [sum_mul]; exact sum_congr rfl fun i _ => by ring


-- Score noise at the overwhelmingly common class, divided by p as p decreases to zero.
-- f is w(n,1). L is twice the square root of G-1.
theorem rare (s : Finset ι) (P n f : ι → ℝ) (c a L η : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ P i) (hn : ∀ i ∈ s, 1 < n i)
    (hc : 0 ≤ c) (hal : 0 ≤ a*L)
    (drift : a*L ≤ av s P (fun i => n i*f i))
    (bound : c*av s P (fun i => n i*(f i)^2/(n i-1)) ≤ 4*(1+η)) :
    c*(a*L)^2 ≤ av s P (fun i => n i*(n i-1)) * (4*(1+η)) := by
  let M := fun i => P i*(n i*(n i-1))
  have hm : ∀ i ∈ s, 0 ≤ M i := by
    intro i hi
    exact mul_nonneg (hp i hi) (mul_nonneg (by linarith [hn i hi]) (by linarith [hn i hi]))
  have e := weightedSquare s M (fun i => f i/(n i-1)) hm
  have left : av s M (fun i => f i/(n i-1)) = av s P (fun i => n i*f i) := by
    refine sum_congr rfl fun i hi => ?_
    have : 0 < n i-1 := by linarith [hn i hi]
    unfold M; field_simp
  have right : av s M (fun i => (f i/(n i-1))^2) =
      av s P (fun i => n i*(f i)^2/(n i-1)) := by
    refine sum_congr rfl fun i hi => ?_
    have : 0 < n i-1 := by linarith [hn i hi]
    unfold M; field_simp
  rw [left,right] at e
  have u := mul_le_mul_of_nonneg_left ((show (a*L)^2 ≤ _ by
    simpa [sq] using mul_self_le_mul_self hal drift).trans e) hc
  change c*(a*L)^2 ≤ (∑ i ∈ s, M i) * (4*(1+η))
  linarith only [u,mul_le_mul_of_nonneg_left bound (sum_nonneg hm)]

theorem fixedEight (n : ℝ) (hn : 1 < n) (h7 : n ≤ 7)
    (test : n*((199:ℝ)/200)^2*28 ≤ n*(n-1)*(4*(1+1/10))) : False := by
  nlinarith [mul_le_mul_of_nonneg_left h7 (show 0 ≤ n by linarith)]

-- Algebra inside the within-class comparison. x,y are retained fractions
-- of the two classes, b = m/G, u = sqrt(x), v = sqrt(y).
lemma retention (b u v : ℝ) (hb : 3/4 ≤ b) (hb' : b ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (v/b-u)^2 ≤ 6*((1-v^2)+(1-b)+(1-u^2)) := by
  have h : 0 < b := by linarith
  have e : b^2 ≤ 1 := by nlinarith
  have z : (v-b*u)^2 ≤ 3*((1-v)^2+(1-b)^2+b^2*(1-u)^2) := by
    nlinarith only [sq_nonneg ((v-1)-(1-b)),sq_nonneg ((v-1)-b*(1-u)),
      sq_nonneg ((1-b)-b*(1-u))]
  have y : (v-b*u)^2 ≤ 3*((1-v^2)+(1-b)+(1-u^2)) := by
    nlinarith [mul_le_mul_of_nonneg_right e (sq_nonneg (1-u)),
      show u^2 ≤ u by nlinarith,show v^2 ≤ v by nlinarith]
  have nn : 0 ≤ (1-v^2)+(1-b)+(1-u^2) := by nlinarith
  rw [div_sub' (by linarith : b ≠ 0),div_pow,div_le_iff₀ (by positivity)]
  nlinarith only [y,mul_le_mul_of_nonneg_right (show 3 ≤ 6*b^2 by nlinarith) nn]

-- Fifth-power truncation at the central test. x is the nonnegative
-- omission in units of sqrt G, clipped to one.
theorem fifth (s : Finset ι) (P x : ι → ℝ) (t A : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ P i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (h1 : ∑ i ∈ s, P i = 1) (ht : 0 < t)
    (hb : av s P (fun i => x i ^ 5) ≤ A*t^5) :
    av s P x ≤ (1+A)*t := by
  have pt : ∀ i ∈ s, x i * t^4 ≤ t^5 + x i^5 := by
    intro i hi
    rcases le_total (x i) t with le|le
    · linarith only [mul_le_mul_of_nonneg_right le (pow_nonneg ht.le 4),
        pow_nonneg (hx i hi) 5]
    · linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le le 4) (hx i hi),
        pow_nonneg ht.le 5]
  have e : av s P x * t^4 ≤ (∑ i ∈ s, P i)*t^5 + av s P (fun i => x i ^ 5) := by
    unfold av
    rw [sum_mul,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    linarith only [mul_le_mul_of_nonneg_left (pt i hi) (hp i hi)]
  rw [h1] at e
  apply le_of_mul_le_mul_right _ (show 0 < t^4 by positivity)
  linarith only [hb,e]


-- Integrate conditional correction certificates against an arbitrary full law.
theorem integrated {α : Type*} (s : Finset ι) (r : Finset α)
    (P H Z : ι → ℝ) (Q U : ι → α → ℝ) (q m η : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ P i) (hq : q < 1)
    (mass : ∀ i ∈ s, ∑ j ∈ r, Q i j = q)
    (mean : ∀ i ∈ s, av r (Q i) (U i) + (1-q)*Z i = H i)
    (row : ∀ i ∈ s, (1-q)*(av r (Q i) (fun j => (U i j-H i)^2) +
       (1-q)*(Z i-H i)^2) ≤ av r (Q i) (fun j => (U i j-H i)^2))
    (budget : av s P (fun i => av r (Q i) (fun j => (U i j-H i)^2)) ≤
       η*(1-q)*av s P (fun i => (H i-m)^2)) :
    av s P (fun i => av r (Q i) (fun j => (U i j-m)^2) +
         (1-q)*(Z i-m)^2) ≤ (1+η)*av s P (fun i => (H i-m)^2) := by
  have e : (1-q) * av s P (fun i => av r (Q i) (fun j => (U i j-m)^2) +
         (1-q)*(Z i-m)^2) ≤ (1-q)*av s P (fun i => (H i-m)^2) +
      av s P (fun i => av r (Q i) (fun j => (U i j-H i)^2)) := by
    unfold av
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have a : av r (Q i) (fun j => (U i j-m)^2) - av r (Q i) (fun j => (U i j-H i)^2) =
        2*(H i-m)*av r (Q i) (U i) + (H i^2-m^2)*(-(∑ j ∈ r, Q i j)) := by
      unfold av
      rw [← sum_sub_distrib,mul_neg,← sub_eq_add_neg,mul_sum,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [mass i hi, show av r (Q i) (U i) = H i - (1-q)*Z i by linarith [mean i hi]] at a
    have b := mul_le_mul_of_nonneg_left (row i hi) (hp i hi)
    unfold av at a b
    linarith only [b, congrArg (fun z => (1-q)*P i*z) a]
  apply le_of_mul_le_mul_left _ (show 0 < 1-q by linarith)
  linarith only [e,budget]

-- Each scale makes the same contribution to the number saved.
theorem dyadicSaving (m : ℕ) (b G L : ℝ) (r : ℕ → ℝ)
    (hb : 0 ≤ b)
    (size : ∀ i < m, 2^i * (G/L) ≤ r i) :
    (m:ℝ) * (b*(G/L)) ≤ ∑ i ∈ range m, (b/2^i)*r i := by
  calc
    _ = ∑ _i ∈ range m, b*(G/L) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have t := mul_le_mul_of_nonneg_left (size i (mem_range.mp hi))
        (show 0 ≤ b/2^i by positivity)
      rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)] at t
      exact t

-- A fixed-composition batch removes the between-size variance.
theorem stratified (s : Finset ι) (P a v : ι → ℝ) (m : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ P i) :
    av s P v ≤ av s P (fun i => v i + (a i-m)^2) := by
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (hp i hi)

#print axioms odds_eval
#print axioms ident
#print axioms av_const
#print axioms peak
#print axioms splitVariance
#print axioms allDirections
#print axioms tailPoint
#print axioms massBound
#print axioms layer
#print axioms series
#print axioms strictSaving
#print axioms walk_const
#print axioms walk_add
#print axioms walk_smul
#print axioms moments
#print axioms scaledMoments
#print axioms flatPoint
#print axioms localBound
#print axioms moveCenter
#print axioms transfer
#print axioms rowFeasible
#print axioms weightedSquare
#print axioms correctedRow
#print axioms softTail
#print axioms occupation
#print axioms singleTest
#print axioms strictCeiling
#print axioms stepPot
#print axioms dyadic
#print axioms scaling
#print axioms rare
#print axioms fixedEight
#print axioms retention
#print axioms fifth
#print axioms integrated
#print axioms dyadicSaving
#print axioms stratified


-- Explicit finite constants from Proposition 4. Averages in the first
-- lemma are under any coupling of the short and reference samples.
theorem shortError (s : Finset ι) (P u h T : ι → ℝ) (a V : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ P i)
    (band : av s P (fun i => (u i - h i)^2) ≤ 272*V)
    (short : av s P (fun i => (h i - a)^2) ≤ 128*V)
    (long : av s P (fun i => (T i - a)^2) ≤ 128*V) :
    av s P (fun i => (u i-T i)^2) ≤ 1568*V := by
  have e : av s P (fun i => (u i-T i)^2) ≤
      2*av s P (fun i => (u i-h i)^2) + 4*av s P (fun i => (h i-a)^2) +
        4*av s P (fun i => (T i-a)^2) := by
    unfold av
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    linarith only [mul_nonneg (hp i hi) (sq_nonneg (u i-2*h i+T i)),
      mul_nonneg (hp i hi) (sq_nonneg (h i+T i-2*a))]
  linarith only [e,band,short,long]

lemma explicitClass (q η U Z B : ℝ) (hq : 0 ≤ q) (small : q ≤ 1/8)
    (tol : 2000*q ≤ η) (pos : 0 ≤ B)
    (short : 3*U ≤ 16*B) (long : (1-q)^2*Z ≤ B) :
    q*U+(1-q)*Z ≤ (1+η)*B := by
  have u := mul_le_mul_of_nonneg_left short hq
  have z : (1-q)*Z ≤ (1+2*q)*B := by
    apply le_of_mul_le_mul_left _ (show 0 < 1-q by linarith)
    linarith only [long,mul_nonneg (show 0 ≤ q-2*q^2 by nlinarith) pos]
  linarith only [u,z,mul_le_mul_of_nonneg_right (show 22*q ≤ 3*η by linarith) pos]

lemma explicitSlack (a q d e : ℝ) (ha : 0 < a) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (small : q ≤ a/(2*a+1)) (deficit : e ≤ (2+1/a)*d) : q*e ≤ d := by
  have h := (le_div_iff₀ (show 0 < 2*a+1 by positivity)).mp small
  have u : q*(2+1/a) ≤ 1 := by field_simp; linarith
  linarith only [mul_le_mul_of_nonneg_left deficit hq,mul_le_mul_of_nonneg_right u hd]

/-- Simultaneous feasibility for every count, and the gap variance at any
law of full counts. The input error is a joint second moment on the short
branch, with q included in the mass of each conditional row. -/
theorem finiteRecipe {α : Type*} (s : Finset ι) (r : Finset α)
    (P H : ι → ℝ) (Q U : ι → α → ℝ) (q B m η : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ P i)
    (nonneg : 0 ≤ q) (small : q ≤ 1/8) (tol : 2000*q ≤ η)
    (pos : ∀ i ∈ s, ∀ j ∈ r, 0 ≤ Q i j)
    (mass : ∀ i ∈ s, ∑ j ∈ r, Q i j = q)
    (lo : ∀ i ∈ s, av r (Q i) (U i) ≤ H i)
    (gap : ∀ i ∈ s, av r (Q i) (fun j => B-U i j) ≤ B-H i)
    (cost : av s P (fun i => av r (Q i) (fun j => (U i j-H i)^2)) ≤
        1568*q*av s P (fun i => (H i-m)^2)) :
    ∃ Z : ι → ℝ,
      (∀ i ∈ s, 0 ≤ Z i ∧ Z i ≤ B ∧ av r (Q i) (U i) + (1-q)*Z i = H i) ∧
      av s P (fun i => av r (Q i) (fun j => (U i j-m)^2) +
         (1-q)*(Z i-m)^2) ≤ (1+η)*av s P (fun i => (H i-m)^2) := by
  classical
  have hq : q < 1 := by linarith
  let Z := fun i => repair q (H i) (av r (Q i) (U i))
  have t := fun i hi => correctedRow r (Q i) (U i) (H i) q B
      (pos i hi) (mass i hi) hq (lo i hi) (gap i hi)
  have eq : ∀ i ∈ s, 0 ≤ Z i ∧ Z i ≤ B ∧ av r (Q i) (U i) + (1-q)*Z i = H i ∧
      (1-q)*(av r (Q i) (fun j => (U i j-H i)^2) + (1-q)*(Z i-H i)^2)
        ≤ av r (Q i) (fun j => (U i j-H i)^2) := by
    intro i hi
    obtain ⟨z,a,b,e,c⟩ := t i hi
    have hz : Z i = z := by
      unfold Z repair
      rw [div_eq_iff (by linarith : 1-q ≠ 0)]
      linarith only [e]
    rw [hz]
    exact ⟨a,b,e,c⟩
  refine ⟨Z, fun i hi => ⟨(eq i hi).1,(eq i hi).2.1,(eq i hi).2.2.1⟩,?_⟩
  apply integrated s r P H Z Q U q m η hp hq mass (fun i hi => (eq i hi).2.2.1)
    (fun i hi => (eq i hi).2.2.2)
  have nn : 0 ≤ av s P (fun i => (H i-m)^2) :=
    sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)
  apply cost.trans
  apply mul_le_mul_of_nonneg_right _ nn
  nlinarith [mul_le_mul_of_nonneg_right small (show 0 ≤ η by linarith)]

#print axioms shortError
#print axioms explicitClass
#print axioms explicitSlack
#print axioms finiteRecipe


-- One comparison for both tests in (20). P is the event-restricted
-- law, possibly after projection to prefix cells and conditional Jensen.
-- u is a lower bound on the target deficit, f the observed deficit.
theorem jointTransfer (s : Finset ι) (P U f g : ι → ℝ) (u D v slack : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ P i) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hu : 0 ≤ u) (hg : ∀ i ∈ s, u ≤ g i)
    (hd : 0 ≤ D) (lr : ∀ i ∈ s, P i ≤ D*U i)
    (peakGap : av s U f ≤ slack)
    (excess : av s P (fun i => (g i-f i)^2) ≤ v) :
    (∑ i ∈ s, P i)*u^2 ≤ v + 2*u*D*slack := by
  have a : av s P f ≤ D * av s U f := by
    unfold av; rw [mul_sum]; apply sum_le_sum
    intro i hi; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (lr i hi) (hf i hi)
  have b : (∑ i ∈ s, P i)*u^2 ≤ av s P (fun i => (g i-f i)^2) + 2*u*av s P f := by
    unfold av; rw [sum_mul,mul_sum,← sum_add_distrib]
    apply sum_le_sum; intro i hi
    have point : u^2 ≤ (g i - f i)^2 + 2*u*f i := by
      by_cases h : f i ≤ u
      · nlinarith only [sq_nonneg (f i),mul_self_le_mul_self (sub_nonneg.mpr h)
          (show u - f i ≤ g i - f i by linarith [hg i hi])]
      · nlinarith [sq_nonneg (g i-f i)]
    linarith only [mul_le_mul_of_nonneg_left point (hp i hi)]
  have c := mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left peakGap hd))
    (show 0 ≤ 2*u by positivity)
  linarith only [b,c,excess]

-- The normalized lower bound on the mean deficit of a full group
-- conditional on a fair prefix in the central window.
lemma fairCompletion (s : Finset ι) (P z h : ι → ℝ) (y r G B : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ P i) (prob : ∑ i ∈ s, P i = 1)
    (mean : av s P z = 0) (var : av s P (fun i => z i ^ 2) = r)
    (peak : ∀ i ∈ s, (y+z i)^2-1 ≤ 2*G^2*(B-h i)) :
    y^2+r-1 ≤ 2*G^2*av s P (fun i => B-h i) := by
  have e : (y^2-1)*(∑ i ∈ s, P i) + 2*y*av s P z + av s P (fun i => z i ^ 2) ≤
      2*G^2*av s P (fun i => B-h i) := by
    unfold av
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum; intro i hi
    linarith only [mul_le_mul_of_nonneg_left (peak i hi) (hp i hi)]
  rw [prob,mean,var] at e
  linarith

lemma windowFifth (mass tailProb t η C : ℝ) (ht : 0 < t) (ht' : t ≤ 4)
    (hm : t*tailProb ≤ mass) (hη : 0 ≤ η) (hc : 0 ≤ C)
    (transferBound : mass*(t^2)^2 ≤ C*η + 2*t^2*C*η) :
    tailProb*t^5 ≤ 33*C*η := by
  have h := mul_le_mul_of_nonneg_right hm (sq_nonneg (t^2))
  have k := mul_le_mul_of_nonneg_right (show t^2 ≤ 16 by nlinarith)
      (mul_nonneg hc hη)
  linarith only [k,h,transferBound]

#print axioms jointTransfer
#print axioms fairCompletion
#print axioms windowFifth


-- On the event that exactly n groups fit, the first n observations
-- have exchangeable first and second moments. d is the diagonal moment
-- and a the off-diagonal moment of the first two potential observations.
theorem quotaRow (s : Finset ι) (P : ι → ℝ) (x : ι → ℕ → ℝ)
    (n : ℕ) (hn : 0 < n) (m d a : ℝ)
    (first : ∀ j ∈ range n, av s P (fun i => x i j) = m)
    (pair : ∀ j ∈ range n, ∀ k ∈ range n,
      av s P (fun i => x i j*x i k) = if k=j then d else a) :
    av s P (fun i => (∑ j ∈ range n, x i j)/n) = m ∧
    av s P (fun i => ((∑ j ∈ range n, x i j)/n)^2) = a+(d-a)/n := by
  have nz : (n:ℝ) ≠ 0 := by positivity
  have e : ∑ i ∈ s, P i*(∑ j ∈ range n, x i j) = n*m := by
    simp only [mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ _j ∈ range n, m := sum_congr rfl first
      _ = _ := by simp
  have f : ∑ i ∈ s, P i*(∑ j ∈ range n, x i j)^2 =
      (n:ℝ)*(n*a + (d-a)) := by
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ _j ∈ range n, ((n:ℝ)*a + (d-a)) := by
        apply sum_congr rfl
        intro j hj
        rw [sum_comm]
        calc
          _ = ∑ k ∈ range n, (a + if k=j then d-a else 0) := by
            apply sum_congr rfl
            intro k hk
            have t := pair k hk j hj
            simp only [av] at t
            rw [t]
            by_cases hjk : j = k
            · subst k; simp
            · simp [hjk,Ne.symm hjk]
          _ = _ := by simp [sum_add_distrib,hj]
      _ = _ := by simp [mul_add]
  constructor
  · unfold av
    simp only [div_eq_mul_inv,← mul_assoc,← sum_mul]
    rw [e]; field_simp
  · have b : av s P (fun i => ((∑ j ∈ range n, x i j)/n)^2) =
        (∑ i ∈ s, P i*(∑ j ∈ range n, x i j)^2) / (n:ℝ)^2 := by
      unfold av
      rw [div_eq_mul_inv, sum_mul]
      exact sum_congr rfl fun i _ => by simp only [div_pow]; ring
    rw [b,f]; field_simp

theorem quotaVariance (r : Finset ℕ) (q d a : ℕ → ℝ) (m : ℝ)
    (cross : av r q a = m^2) :
    av r q (fun n => a n+(d n-a n)/n) - m^2 =
       av r q (fun n => (d n-a n)/n) := by
  rw [← cross]
  unfold av
  simp only [mul_add,sum_add_distrib]
  ring

#print axioms quotaRow
#print axioms quotaVariance
end Rollout
