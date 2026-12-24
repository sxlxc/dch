module

public import DCH.Hull.ChartLineReuse
import Mathlib.Tactic

/-! The previous next-ticket exponent distinguishes a new ticket from a returning point. Read it directly from the current ticket, normalizing the initial null counter. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Lines
open PointerMachine HeapFrame IntervalTree Parametric Incidence
open IntervalTree.Registry.Native (Lane loc moreExtra fresh fresh_free register addKey)
open BucketMemory.Native (storage loc_mem)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {c b : Config} {h k m frame : Rows 6} {i r a : ℕ} {db : Links}
  {p : Point} {v : Record} {s t : Mem} {d : Book}


open Outer.Catalog (TicketBook)
abbrev Panel := PointerMachine.Store (15+2) 6
abbrev Code17 := Routine (15+2) 6
abbrev Script17 := Script (15+2) 6

def power (i : ℕ) := Word.scalar (Perturb.serialExponent 3 i)
def Number (w : Word) (n : ℕ) := (n=0 ∧ w=.nil) ∨ w=power n

def normalize : Script17 := .seq (.atom (.read 14 3 16))
  (.seq (assign (.clear 4)) (.branch (.equal 15 4) (assign (.constant 3 15)) .skip))

def loaded (s : Panel) (i n : ℕ) := ((s.put 16 (power i)).put 4 .nil).put 15 (power n)

theorem read_power (s : Panel) (arg : s.reg 14=.ptr a) (rd : s.heap.lookup a=some v)
    (val : v 3=power i) (counter : Number (s.reg 15) r) :
    (normalize.code 0).Runs s (loaded s i r) 6 s.size := by
  apply (normalize.sound 0 ?_).1
  rcases counter with ⟨rfl,z⟩|used
  · simp [normalize,Script.exec,Atom.exec,Assignment.eval,Comparison.target,assign,
      arg,rd,val,z,power,Perturb.serialExponent,loaded,Store.put]
  · simp [normalize,Script.exec,Atom.exec,Assignment.eval,Comparison.target,assign,
      arg,rd,val,used,loaded,Store.put,power]


def freshTest : Comparison 17 := .equal 15 16

theorem power_inj : Function.Injective power := by
  intro i j eq
  have pow : (3:ℕ)^i=3^j := by
    have z : Perturb.serialExponent 3 i=Perturb.serialExponent 3 j := by
      exact_mod_cast Word.scalar.inj eq
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<3) z
  exact (pow_right_strictMono₀ (by decide : (1:ℕ)<3)).injective pow

end DCH.Primal.Physical.ChartIndex.Buckets.Lines
