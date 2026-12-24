module

public import DCH.JoinDelete.ExtractorRouteOpen
public import DCH.JoinDelete.PaidLeaf
import Mathlib.Tactic

/-! Decrement, splice and reclaim the leaf slot while preserving the two caller handles. The leaf returns an empty packet. -/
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

open Paper.Refresh

open Merger.Physical.BridgeCode (Script assign)
variable {j l₀ : ℕ} {pre post : List Cell} {pivot : Cell}
  {live : Point → Bool} {time units_ : ℕ}
local notation "leaf_" => pre++pivot::post
local notation "without_" => pre++post

def saved (i j : ℕ) : Fin 2 → Word := fun k => if k=0 then .ptr j else .ptr i

def enter : Script (10+2) 9 := .seq (assign (.copy 11 0)) (assign (.clear 1))

def prepared (t : Local) (i j : ℕ) : Store (10+2) 9 :=
  ((t.extend (saved i j)).put 0 (.ptr i)).put 1 .nil

def args (t : Local) (i j : ℕ) : Local := Store.base (K:=2) (prepared t i j)

theorem enter_runs (t : Local) (i j : ℕ) :
    (enter.code 0).Runs (t.extend (saved i j)) (prepared t i j) 3 t.size ∧
    Store.base (R:=11) (K:=1) (prepared t i j)=(args t i j).extend (fun _ : Fin 1 => .ptr j) ∧
    (args t i j).reg 0=.ptr i ∧ (args t i j).reg 1=.nil ∧ (args t i j).heap=t.heap := by
  have r11 : (t.extend (saved i j)).reg 11=.ptr i := rfl
  have go : enter.exec (t.extend (saved i j))=some (prepared t i j) := by
    simp [enter,assign,Script.exec,Merger.Physical.BridgeCode.Atom.exec,
      Assignment.eval,prepared,Store.put,r11]
  refine ⟨(enter.sound 0 go).1,?_,rfl,rfl,rfl⟩
  let m : Store (10+1) 9 := Store.base (K:=1) (prepared t i j)
  have base : Store.base (R:=10) (K:=1) m=args t i j := rfl
  have extra : Store.extra (R:=10) (K:=1) m=(fun _ => .ptr j) := by
    funext z
    fin_cases z
    rfl
  change m=_
  rw [←base,←extra,Store.extend_base]

theorem leaf_edit (old : OpenPair D h x y)
    (entry : u.heap=x.heap) (leaf : Promote.Leaf D u.heap l₀ (leaf_))
    (inside : ∀j∈l₀::(leaf_).map Cell.addr,j∈h.keys)
    (base : u.reg 0=.ptr pivot.base) (node : u.reg 1=.ptr l₀) (i j : ℕ) :
    ∃t : Local,
      (Promote.program.bank 2).Runs (u.extend (saved i j)) (t.extend (saved i j)) 39 u.size ∧
      t.size+1=u.size ∧ Promote.Leaf D t.heap l₀ (without_) ∧
      (∀j∉l₀::(leaf_).map Cell.addr,t.heap.lookup j=u.heap.lookup j) ∧
      Preserved h x.heap t.heap ∧ OpenPair D h (x.movedTo t.heap) (y.movedTo t.heap) := by
  obtain ⟨t,go,size,done_,keep,coords,_⟩ := Promote.run leaf base node
  have fixed : Preserved h x.heap t.heap := by
    rw [←entry]
    exact ⟨fun i miss => keep i (fun hit => miss (inside _ hit)),coords⟩
  exact ⟨t,Promote.program.bank_runs (saved i j) go,size,done_,keep,fixed,old.after fixed⟩

def atLeaf (xs : List Cell) (time units_ : ℕ) : TraversalState Cache :=
  ⟨.leaf (xs.map Cell.point),time,units_⟩

theorem leaf_valid (leaf : Promote.Leaf D h l₀ xs) :
    (atLeaf xs time units_).tree.Valid layout := leaf.points

theorem paid_leaf (leaf : Promote.Leaf D h l₀ (leaf_))
    (live : Point → Bool) (time units_ : ℕ) :
    PaidAt live .leaf (atLeaf (leaf_) time units_) pivot.point
      (atLeaf (without_) time (units_+1)) [] := by
  have step : CheckedRun.atForm ops live .leaf (atLeaf (leaf_) time units_) pivot.point
      (atLeaf (without_) time (units_+1)) [] := by
    simp only [atLeaf,List.map_append,List.map_cons]
    exact .finish (.leaf ..) .nil (.keep (by simp [Form.Needs]))
  exact ⟨step,(paid_leaf_of_run (φ:=credit) (C:=cap_) (leaf_valid leaf) step).2⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
