module
public import DCH.Unified.Merger.DisjointCore.ShadowInput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore.Shadow
open PointerMachine DCH.Merger.Physical.BridgeCode PerturbCmp
open scoped Classical

open Perturb.Fixed MvPolynomial
variable {k : ℕ} (ports : Fin k → Slot)
abbrev Index (k : ℕ) := Fin (13*k)
def Loaded (s : State) (ps : Fin k → TaggedPoint) := ∀ i, Has s (ports i) (ps i)
variable {ports} {s t : State} {ps : Fin k → TaggedPoint}

theorem Loaded.move (h : Loaded ports s ps) (e : Stable s t) : Loaded ports t ps :=
  fun i => (h i).move e

def fetch (ports : Fin k → Slot) (j : Index k) :=
  variableCode (ports ⟨j.val/13,by have := j.isLt;omega⟩) ⟨j.val%13,Nat.mod_lt _ (by decide)⟩

def times (ports : Fin k → Slot) : List (Index k) → Code
  | [] => .skip
  | i::xs => .seq (fetch ports i) (.seq (arithmetic .mul 9 8 9) (times ports xs))

theorem times_exec (h : Loaded ports s ps) (xs : List (Index k)) {x : ℝ}
    (m : s.reg 9 = .scalar x) :
    ∃ t, (times ports xs).exec s = some t ∧ Stable s t ∧
      t.reg 9 = .scalar (x * (xs.map (packArgs ps)).prod) ∧ t.reg 10 = s.reg 10 := by
  induction xs generalizing x s with
  | nil => exact ⟨s,rfl,Stable.refl _,by simpa using m,rfl⟩
  | cons i xs ih =>
    obtain ⟨u,go,keep,out,n,q⟩ := variable_exec
      (h ⟨i.val/13,by have := i.isLt;omega⟩) ⟨i.val%13,Nat.mod_lt _ (by decide)⟩
    let y := x * packArgs ps i
    have mul : (arithmetic .mul 9 8 9).exec u = some (u.put 9 (.scalar y)) := by
      simp [arithmetic,assign,Script.exec,Atom.exec,Assignment.eval,n,m,out];rfl
    have same := keep.put 9 (.scalar y) (by decide)
    obtain ⟨v,run,eq,p,r⟩ := ih (h.move same) (x:=y) rfl
    exact ⟨v,by rw [times,Script.exec,fetch,go,Option.bind_some,Script.exec,mul,Option.bind_some,run],
      same.trans eq,by simpa [y,mul_assoc] using p,r.trans q⟩

def Adds (ports : Fin k → Slot) (p : Scalar (13*k)) (xs : List (Index k)) (c : Code) :=
  ∀ (s : State) (ps : Fin k → TaggedPoint), Loaded ports s ps → ∀ x, s.reg 10 = .scalar x →
    ∃ t, c.exec s = some t ∧ Stable s t ∧
      t.reg 10 = .scalar (x + eval (packArgs ps) p * (xs.map (packArgs ps)).prod)

/-- Distribute multiplication over addition at compile time. The product
and running sum occupy two registers regardless of the tape length. -/
theorem compile (ports : Fin k → Slot) (p : Scalar (13*k)) :
    ∀ xs, ∃ c, Adds ports p xs c := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro xs
    refine ⟨.seq (literal a 9) (.seq (times ports xs) (arithmetic .add 10 9 10)),?_⟩
    intro s ps h x m
    have keep := (Stable.refl s).put 9 (.scalar a) (by decide)
    obtain ⟨u,go,same,out,save⟩ := times_exec (h.move keep) xs (x:=a) rfl
    rw [eval_C]
    refine ⟨_,?_,(keep.trans same).put 10 (.scalar (x+a*(xs.map (packArgs ps)).prod)) (by decide),rfl⟩
    change ((some (s.put 9 (.scalar a))).bind (Script.exec (.seq (times ports xs) _))) = _
    have e : u.reg 10 = .scalar x := save.trans m
    simp [Script.exec,go,arithmetic,assign,Atom.exec,Assignment.eval,e,out,Arithmetic.eval]
  | add a b ia ib =>
    intro xs
    obtain ⟨l,hl⟩ := ia xs
    obtain ⟨r,hr⟩ := ib xs
    refine ⟨.seq l r,?_⟩
    intro s ps h x m
    obtain ⟨u,one,same,out⟩ := hl s ps h x m
    obtain ⟨v,two,eq,ans⟩ := hr u ps (h.move same) _ out
    exact ⟨v,by rw [Script.exec,one,Option.bind_some,two],same.trans eq,
      by rw [map_add,add_mul,← add_assoc];exact ans⟩
  | mul_X a i ih =>
    intro xs
    obtain ⟨c,ok⟩ := ih (i::xs)
    exact ⟨c,by simpa only [Adds,map_mul,eval_X,List.map_cons,List.prod_cons,mul_assoc] using ok⟩

def coeff (ports : Fin k → Slot) (p : Scalar (13*k)) : Code :=
  .seq (literal 0 10) (compile ports p []).choose

theorem coeff_exec (h : Loaded ports s ps) (p : Scalar (13*k)) :
    ∃ t, (coeff ports p).exec s = some t ∧ Stable s t ∧
      t.reg 10 = .scalar (eval (packArgs ps) p) := by
  have a := (Stable.refl s).put 10 (.scalar 0) (by decide)
  obtain ⟨t,go,e,out⟩ := (compile ports p []).choose_spec _ ps (h.move a) 0 rfl
  exact ⟨_,go,a.trans e,by simpa using out⟩

end DCH.Unified.Merger.DisjointCore.Shadow
