module

public import DCH.JoinDelete.ExtractorRouteFresh
public import DCH.JoinDelete.ExtractorFunded
import Mathlib.Tactic

/-! The saved parent locator and a constant-time instruction sequence that presents the child's actual return as a parent packet. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Routed
open ForkPath.Borrowed.Compact
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open Books (ResidentState)
open History
open Zig

local notation "cap_" => bound Books.rate
variable {s : Cache} {g : Point → ℕ} {π : Equiv.Perm ℕ}
  {a : CallResult ResidentState}

open ExtractorMove (Local)
variable {D : Physical.Directory} {h : Storage} {dir l r i : ℕ}
  {u t : Local} {w z : History.State} {b : Port.Store}
  {book : LocatorTable} {e : Request} {fields : Port.Table a.state}

variable {k : Storage} {x : Cell} {xs A B : List Cell} {es : List Item}
open ExtractorInstall (cacheRows ready_copy)
open ForkPath.Borrowed

namespace Site
variable {x y : Site}

open Merger.Physical.BridgeCode (Script assign exclusive)

/-- Register ten belongs to the caller. Hold the parent slot there
through the lower call and route its packet head to register one. -/
def pass : Script (10+1) 9 :=
  .seq (assign (.copy 0 1)) (assign (.copy 10 0))

def resume (t : Local) (j : ℕ) : Store (10+1) 9 :=
  ((t.extend (fun _ : Fin 1 => .ptr j)).put 1 (t.reg 0)).put 0 (.ptr j)

def nextEntry (t : Local) (j : ℕ) : Local :=
  Store.base (K:=1) (resume t j)

theorem pass_runs (t : Local) (j : ℕ) :
    (pass.code 0).Runs (t.extend (fun _ : Fin 1 => .ptr j)) (resume t j) 3 t.size ∧
    (nextEntry t j).heap=t.heap ∧ (nextEntry t j).reg 0=.ptr j ∧
    (nextEntry t j).reg 1=t.reg 0 := by
  have r0 : (t.extend (fun _ : Fin 1 => .ptr j)).reg 0=t.reg 0 :=
    rfl
  have r10 : (t.extend (fun _ : Fin 1 => .ptr j)).reg 10=.ptr j :=
    rfl
  have go : pass.exec (t.extend (fun _ : Fin 1 => .ptr j))=some (resume t j) := by
    simp [pass,assign,Script.exec,Merger.Physical.BridgeCode.Atom.exec,Assignment.eval,
      resume,Store.put,Function.update,r0,r10]
  exact ⟨(pass.sound 0 go).1,rfl,rfl,rfl⟩

def parent (x : Site) (e : Request) (d : Bool) (t : Local) : Request :=
  ⟨d,e.point,e.output x.input,t.reg 0⟩

def Step (D : Physical.Directory) (x : Site) (e : Request) (u t : Local)
    (i : ℕ) (x' : Site) (ans : CallResult Cache) : Prop :=
  ∃a fields z, Returned D x.frame x.dir x.l x.r x.current x.manager x.slots e a fields z u t i ans ∧
    x'=updated x e a fields z

variable {ans : CallResult Cache} {x' y' : Site} {j : ℕ}

theorem Step.valid (call : Step D x e u t i x' ans) :
    Valid D x' ∧ ans.state=x'.data ∧ x'.input=e.next x.input ∧ t.heap=x'.heap := by
  obtain ⟨a,fields,z,call,rfl⟩ := call
  exact ⟨call.fresh.widen,call.returned,call.executed.update,call.executed.output⟩

theorem Step.time (call : Step D x e u t i x' ans) :
    ans.time+credit x'.data≤credit x.data+Port.revised Books.rate*e.units x.input := by
  obtain ⟨a,fields,z,call,rfl⟩ := call
  have h := call.work
  rw [call.returned] at h
  exact h

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
