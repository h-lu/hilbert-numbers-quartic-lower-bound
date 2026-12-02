module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic

/-! Exact sparse rational polynomials in x, v and t, with a coefficient majorant
on |x|,|v| ≤ 1, |t| ≤ 9. Equal exponents combine before the rational norm is taken. -/

@[expose] public section

namespace QuarticProbe.BoxPolynomial

structure Powers where
  x : ℕ
  v : ℕ
  t : ℕ
deriving DecidableEq

abbrev Poly := List (Powers × ℚ)

def insert (e : Powers) (q : ℚ) : Poly → Poly
  | [] => [(e,q)]
  | (f,r) :: p => if e = f then (f,q+r) :: p else (f,r) :: insert e q p

def add : Poly → Poly → Poly
  | [], q => q
  | (e,c) :: p, q => insert e c (add p q)

def neg (p : Poly) : Poly := p.map (fun (e,c) => (e,-c))

def timesTerm (e : Powers) (c : ℚ) (p : Poly) : Poly :=
  p.map (fun (f,r) => (⟨e.x+f.x,e.v+f.v,e.t+f.t⟩,c*r))

def mul : Poly → Poly → Poly
  | [], _ => []
  | (e,c) :: p, q => add (timesTerm e c q) (mul p q)

def const (c : ℚ) : Poly := [(⟨0,0,0⟩,c)]
def X : Poly := [(⟨1,0,0⟩,1)]
def V : Poly := [(⟨0,1,0⟩,1)]
def T : Poly := [(⟨0,0,1⟩,1)]

def pow (p : Poly) : ℕ → Poly
  | 0 => const 1
  | k+1 => mul (pow p k) p

def dv (p : Poly) : Poly := p.map (fun (e,c) => (⟨e.x,e.v-1,e.t⟩,c * e.v))
def dt (p : Poly) : Poly := p.map (fun (e,c) => (⟨e.x,e.v,e.t-1⟩,c * e.t))

noncomputable def mon (e : Powers) (x v t : ℝ) : ℝ := x^e.x * v^e.v * t^e.t
noncomputable def eval (x v t : ℝ) : Poly → ℝ
  | [] => 0
  | (e,c) :: p => (c : ℝ) * mon e x v t + eval x v t p

@[simp] theorem eval_const (x v t : ℝ) (c : ℚ) : eval x v t (const c) = c := by simp [eval,const,mon]
@[simp] theorem eval_X (x v t : ℝ) : eval x v t X = x := by simp [eval,X,mon]
@[simp] theorem eval_V (x v t : ℝ) : eval x v t V = v := by simp [eval,V,mon]
@[simp] theorem eval_T (x v t : ℝ) : eval x v t T = t := by simp [eval,T,mon]

private theorem eval_insert (x v t : ℝ) (e : Powers) (c : ℚ) (p : Poly) :
    eval x v t (insert e c p) = (c : ℝ) * mon e x v t + eval x v t p := by
  induction p with
  | nil => rfl
  | cons er p ih =>
    rcases er with ⟨f,r⟩
    by_cases h : e = f
    · subst f; simp [insert,eval,add_mul,add_assoc]
    · simp [insert,h,eval,ih]; ring

@[simp] theorem eval_add (x v t : ℝ) (p q : Poly) :
    eval x v t (add p q) = eval x v t p + eval x v t q := by
  induction p with
  | nil => simp [eval,add]
  | cons ec p ih => rcases ec with ⟨e,c⟩; simp [add,eval,eval_insert,ih,add_assoc]

@[simp] theorem eval_neg (x v t : ℝ) (p : Poly) :
    eval x v t (neg p) = -eval x v t p := by
  induction p with
  | nil => simp [neg,eval]
  | cons ec p ih =>
    rcases ec with ⟨e,c⟩
    change ((-c : ℚ) : ℝ) * mon e x v t + eval x v t (neg p) = -(c * mon e x v t + _)
    rw [ih, Rat.cast_neg]
    ring

private theorem eval_timesTerm (x v t : ℝ) (e : Powers) (c : ℚ) (p : Poly) :
    eval x v t (timesTerm e c p) = (c : ℝ) * mon e x v t * eval x v t p := by
  induction p with
  | nil => simp [timesTerm,eval]
  | cons fr p ih =>
    rcases fr with ⟨f,r⟩
    change _ + eval x v t (timesTerm e c p) = _ * (_ + _)
    rw [ih]
    simp [mon,pow_add]
    ring

@[simp] theorem eval_mul (x v t : ℝ) (p q : Poly) :
    eval x v t (mul p q) = eval x v t p * eval x v t q := by
  induction p with
  | nil => simp [mul,eval]
  | cons ec p ih =>
    rcases ec with ⟨e,c⟩; simp [mul,eval,eval_timesTerm,ih,add_mul]

@[simp] theorem eval_pow (x v t : ℝ) (p : Poly) (n : ℕ) :
    eval x v t (pow p n) = (eval x v t p)^n := by
  induction n with
  | zero => simp [pow]
  | succ k ih => simp [pow,ih,pow_succ]

/-- The exact absolute coefficient sum, weighting only t powers by 9. -/
def mass : Poly → ℚ
  | [] => 0
  | (e,c) :: p => |c| * 9^e.t + mass p

theorem abs_eval_le_mass (p : Poly) {x v t : ℝ} (hx : |x| ≤ 1) (hv : |v| ≤ 1) (ht : |t| ≤ 9) :
    |eval x v t p| ≤ (mass p : ℝ) := by
  induction p with
  | nil => simp [eval,mass]
  | cons ec p ih =>
    rcases ec with ⟨e,c⟩
    have habs : |mon e x v t| ≤ 9^e.t := by
      rw [mon,abs_mul,abs_mul,abs_pow,abs_pow,abs_pow]
      calc
        _ ≤ 1^e.x * 1^e.v * (9:ℝ)^e.t := by gcongr
        _ = _ := by simp
    simp only [eval,mass,Rat.cast_add,Rat.cast_mul,Rat.cast_abs,Rat.cast_pow,Rat.cast_ofNat]
    exact (abs_add_le _ _).trans <| add_le_add (by rw [abs_mul]; gcongr) ih

theorem hasDerivAt_v (p : Poly) (x v t : ℝ) :
    HasDerivAt (fun z => eval x z t p) (eval x v t (dv p)) v := by
  induction p with
  | nil => simpa [dv, eval] using hasDerivAt_const v (0:ℝ)
  | cons ec p ih =>
    rcases ec with ⟨e,c⟩
    have h := (((((hasDerivAt_id v).pow e.v).const_mul (x^e.x)).mul_const (t^e.t)).const_mul (c:ℝ)).add ih
    convert h using 1
    · rfl
    · change ((c * e.v : ℚ) : ℝ) * (x^e.x * v^(e.v-1) * t^e.t) + eval x v t (dv p) =
        c * (x^e.x * ((e.v:ℝ) * v^(e.v-1) * 1) * t^e.t) + eval x v t (dv p)
      push_cast
      ring

theorem hasDerivAt_t (p : Poly) (x v t : ℝ) :
    HasDerivAt (fun z => eval x v z p) (eval x v t (dt p)) t := by
  induction p with
  | nil => simpa [dt, eval] using hasDerivAt_const t (0:ℝ)
  | cons ec p ih =>
    rcases ec with ⟨e,c⟩
    have h := ((((hasDerivAt_id t).pow e.t).const_mul (x^e.x * v^e.v)).const_mul (c:ℝ)).add ih
    convert h using 1
    · rfl
    · change ((c * e.t : ℚ) : ℝ) * (x^e.x * v^e.v * t^(e.t-1)) + eval x v t (dt p) =
        c * ((x^e.x * v^e.v) * ((e.t:ℝ) * t^(e.t-1)*1)) + eval x v t (dt p)
      push_cast
      ring

end QuarticProbe.BoxPolynomial
