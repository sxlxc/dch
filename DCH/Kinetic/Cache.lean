module

public import DCH.Kinetic.Register

/-! Persistent per-block answer records. Expiry comparisons live in the
tournament; this second tree changes only the leaves that were popped. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic.Tournament

open Cslib.Algorithms.Lean

inductive Cache (α : Type) : ℕ → Type
  | leaf : α → Cache α 0
  | node {h} : Cache α h → Cache α h → Cache α (h+1)

def Cache.get {α h} : Cache α h → Route h → α
  | .leaf a,.endPath => a
  | .node l _,.left i => l.get i
  | .node _ r,.right i => r.get i

def Cache.put {α h} : Cache α h → Route h → α → TimeM ℕ (Cache α h)
  | .leaf _,.endPath,a => ⟨.leaf a,1⟩
  | .node l r,.left i,a => let e := l.put i a; ⟨.node e.ret r,e.time+3⟩
  | .node l r,.right i,a => let e := r.put i a; ⟨.node l e.ret,e.time+3⟩

theorem Cache.get_put {α h} (c : Cache α h) (i j : Route h) (a) :
    (c.put i a).ret.get j = if j = i then a else c.get j := by
  induction i with
  | endPath => cases c; cases j; rfl
  | left i ih => cases c; cases j <;> simp [put,get,ih]
  | right i ih => cases c; cases j <;> simp [put,get,ih]

theorem Cache.put_time {α h} (c : Cache α h) (i : Route h) (a) : (c.put i a).time = 3*h+1 := by
  induction i with
  | endPath => cases c; rfl
  | left i ih => cases c; simp only [put,ih]; omega
  | right i ih => cases c; simp only [put,ih]; omega

def Cache.install {α h} (c : Cache α h) (fresh : Route h → α) : List (Route h) → TimeM ℕ (Cache α h)
  | [] => pure c
  | i::is => do let c' ← c.put i (fresh i); c'.install fresh is

theorem Cache.install_spec {α h} (c : Cache α h) (fresh : Route h → α) (rs : List (Route h)) :
    (∀ j, (c.install fresh rs).ret.get j = if j ∈ rs then fresh j else c.get j) ∧
      (c.install fresh rs).time = (3*h+1)*rs.length := by
  induction rs generalizing c with
  | nil => simp [install]
  | cons i rs ih =>
    obtain ⟨hm,ht⟩ := ih (c.put i (fresh i)).ret
    simp only [install,TimeM.time_bind,TimeM.ret_bind,hm,ht,put_time,List.length_cons,Nat.mul_add,Nat.mul_one]
    refine ⟨fun j => ?_,Nat.add_comm ..⟩
    rw [get_put]
    by_cases e : j = i
    · subst j; simp
    · simp [e]

/-- A cached line and its endpoint suffice to recover every proof field
of a right-active answer from its invariant. -/
abbrev Record := Point × WithTop ℝ

def record {B t} (a : RightAnswer B t) : Record := (a.line,a.expires)

def Slots.payload {ι h} (s : Slots ι h) (f : ι → Record) (r : Route h) := (s.owner r).map f

theorem record_reuse {B t u} (a : RightAnswer B t) (forward : t ≤ u) (valid : ↑u < a.expires) :
    record (a.reuse forward valid) = record a := rfl

end DCH.Kinetic.Tournament
