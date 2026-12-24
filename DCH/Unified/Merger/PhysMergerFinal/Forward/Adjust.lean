module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Stack
import Mathlib.Tactic

/-! The two kinds of split have opposite traversal orders. In either
case, the new sibling cell holds the two fingers of the second child. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}


variable {a b : Loc} {east : Bool}

open FingerTree24Mut (Item Tree24Model)
variable {vs : List Loc} {xs : List Item} {o : Heap} {d : Span}

open Contact (Bank)
open GuardWindowBridge Schedule


variable {z : Aux} {u v : Triple} {k m limit : ℕ} {extra : Contact.Bank}

open TieBookWrapper (Row)
variable {ds : List Span} {ids : List ℕ} {frame : Heap} {inv : Bool}


abbrev zero := main (primary (slot (arg 9)))
def drop : Step Width 10 := .seqList [
  .read (aux 3) 0 (aux 1),.read (aux 3) 1 (aux 2),.read (aux 3) 2 (aux 7),
  .free (aux 3),.copy (aux 7) (aux 3)]

def store (inv : Bool) : Step Width 10 := .seqList [
  .alloc (aux 7), .write (aux 7) 0 (aux (if inv then 4 else 1)),
  .write (aux 7) 1 (aux (if inv then 2 else 5)), .write (aux 7) 2 (aux 3),
  .copy (aux 7) (aux 3), if inv then .copy (aux 5) (aux 2) else .copy (aux 4) (aux 1)]

def adjust : Step Width 10 := .ifEq (aux 6) zero
  (.ifEq (aux 3) zero .skip drop)
  (.seq (.const 2 (aux 7)) (.ifEq (aux 6) (aux 7) (store true) (store false)))

def pushRegs (z : Aux) (n : ℕ) (inv : Bool) : Aux :=
  let t := Function.update (Function.update z 7 (.ptr n)) 3 (.ptr n)
  if inv then Function.update t 2 (z 5) else Function.update t 1 (z 4)

def popRegs (z : Aux) (xs : List Item) (d : Span) (ids : List ℕ) : Aux :=
  Function.update (Function.update (Function.update (Function.update z 1
    (Exact.leaf xs d.lo)) 2 (Exact.leaf xs d.hi)) 7 (pointer ids)) 3 (pointer ids)

private theorem put_aux (u : Triple) (z : Aux) (i : Fin 9) (w : Word) :
    (u.extend z).put (aux i) w = u.extend (Function.update z i w) := put_right ..

private theorem aux_heap (u : Triple) (z : Aux) : (u.extend z).heap = u.heap := rfl
private theorem aux_change (u : Triple) (z : Aux) (g : Heap) :
    ({u.extend z with heap := g} : Mem) = (replace u g).extend z := rfl

theorem adjust_empty (nil : u.reg (primary (slot (arg 9))) = .nil)
    (top : z 3 = .nil) :
    adjust.exec (u.extend (record z xs .pause)) = some (u.extend (record z xs .pause)) := by
  simp +decide [adjust,Step.exec,record,zero,nil,top]

theorem adjust_pop (nil : u.reg (primary (slot (arg 9))) = .nil)
    (top : z 3 = .ptr i) (read : u.heap.lookup i = some (savedRow xs d ids)) :
    adjust.exec (u.extend (record z xs .pause)) =
      some ((replace u (u.heap.erase i)).extend (popRegs (record z xs .pause) xs d ids)) := by
  have live := Finmap.mem_of_lookup_eq_some read
  simp +decide [adjust,Step.exec,record,zero,nil,top,drop,Step.seqList,put_aux,aux_heap,read,
    live,aux_change,popRegs]
  rfl

private theorem aux_alloc (u : Triple) (z : Aux) :
    (Step.alloc (F:=10) (aux 7)).exec (u.extend z) =
      some ((replace u (u.heap.insert (u.heap.keys.sup Nat.succ) (fun _ => .nil))).extend
        (Function.update z 7 (.ptr (u.heap.keys.sup Nat.succ)))) := by
  let p := Word.ptr (u.heap.keys.sup Nat.succ)
  have h := congrArg Store.reg (put_aux u z 7 p)
  exact congrArg (fun reg => some (⟨reg,u.heap.insert (u.heap.keys.sup Nat.succ) (fun _ => .nil)⟩ : Mem)) h

private theorem store_alloc (u : Triple) (z : Aux) (inv : Bool) :
    (store inv).exec (u.extend z) =
      (Step.seqList [Step.write (aux 7) 0 (aux (if inv then 4 else 1)),
        .write (aux 7) 1 (aux (if inv then 2 else 5)), .write (aux 7) 2 (aux 3),
        .copy (aux 7) (aux 3), if inv then .copy (aux 5) (aux 2) else .copy (aux 4) (aux 1)]).exec
      ((replace u (u.heap.insert (u.heap.keys.sup Nat.succ) (fun _ => .nil))).extend
        (Function.update z 7 (.ptr (u.heap.keys.sup Nat.succ)))) := by
  rw [store,Step.seqList,Step.exec,aux_alloc]
  rfl
  simp

private theorem replace_heap (u : Triple) (g : Heap) : (replace u g).heap = g := rfl
private theorem replace_twice (u : Triple) (g h : Heap) : replace (replace u g) h = replace u h := rfl

def stored (d : Span) (m : ℕ) (inv : Bool) := if inv then d.right m else d.left m

theorem adjust_push (nil : u.reg (primary (slot (arg 9))) = .nil)
    (top : z 3 = pointer ids) (lead : Leads z xs d) (inv : Bool) (m : ℕ) :
    let n := u.heap.keys.sup Nat.succ
    let z' := record z xs (.split inv m)
    adjust.exec (u.extend z') =
      some ((replace u (u.heap.insert n (savedRow xs (stored d m inv) ids))).extend (pushRegs z' n inv)) := by
  obtain ⟨lo,hi⟩ := lead
  have one : (1 : ℝ) ≠ 2 := by norm_num
  cases inv <;> simp only [adjust,Step.exec,record,zero,nil,put_aux,main_get',aux_get,
    Option.bind_some,Function.update_self] <;>
    simp +decide [Step.exec,Step.seqList,store_alloc,put_aux,aux_heap,aux_change,replace_heap,
      replace_twice,one,top,lo,hi,pushRegs,stored]
  all_goals congr 3;funext k;fin_cases k <;> rfl

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
