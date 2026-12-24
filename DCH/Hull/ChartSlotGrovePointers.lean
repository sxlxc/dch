module

public import DCH.Merger.Machine.BridgeInitial
import Mathlib.Tactic

/-! Read merger handles directly from the upper occurrence thread. Field three carries the private locator, so no temporary output cells or reallocation of surviving handles is needed. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
open PointerMachine Merger Merger.Physical Merger.Physical.BridgeCode FingerTree.Code
open Merger.Physical.SourceSplice
open scoped Classical

variable {h k : Storage} {w : Word} {ids xs : List ℕ}

/-- Analogous to merger output Nodes, except the caller owns the rows
and the locator already resides in field three. -/
inductive Pointers (h : Storage) : Word → List ℕ → List ℕ → Prop
  | nil : Pointers h .nil [] []
  | cons {i p : ℕ} {tail : Word} {is ps : List ℕ}
      (at_ : FingerTree.Code.read h i 3=some (.ptr p))
      (next : FingerTree.Code.read h i 1=some tail)
      (rest : Pointers h tail is ps) :
      Pointers h (.ptr i) (i::is) (p::ps)

theorem Pointers.frame (src : Pointers h w ids xs)
    (same : ∀i∈ids,k.lookup i=h.lookup i) : Pointers k w ids xs := by
  induction src with
  | nil => exact .nil
  | cons at_ next _ ih =>
    exact .cons (by rw [FingerTree.Code.read,same _ List.mem_cons_self];exact at_)
      (by rw [FingerTree.Code.read,same _ List.mem_cons_self];exact next)
      (ih (fun i hi => same _ (.tail _ hi)))

theorem outside (i : ℕ) (h : Storage) (edits : List Edit) (away : ∀e∈edits,i∉e.addr) :
    (applyEdits h edits).lookup i=h.lookup i := by
  induction edits generalizing h with
  | nil => rfl
  | cons e es ih =>
    exact (ih (e.apply h) (fun _ he => away _ (.tail _ he))).trans
      (e.outside h i (away _ List.mem_cons_self))

def takeRow : Code :=
  .seq (load 0 3 34) <| .seq (load 0 1 0) <|
  .seq (optionalWrite 33 6 34) <| .seq (putField 34 1 33) <|
  .seq (putField 34 2 34) <| .seq (assign (.copy 34 33)) checkEnd

def linkLoop : Routine R F := .repeatWhile (.less 19 18) 5 (takeRow.code 5)

theorem takeRow_exec {s : Mem} {i p : ℕ} {tail : Word} {prev : Option ℕ} (cur : s.reg 0=.ptr i)
    (data_ : read s.heap i 3=some (.ptr p)) (next : read s.heap i 1=some tail)
    (left : s.reg 33=name prev) (nul : s.reg 5=.nil) (stop : s.reg 1=.nil)
    (pv : p∈s.heap.keys) (lv : ∀ a∈prev,a∈s.heap.keys) :
    ∃ u,takeRow.exec s=some u ∧ u.heap=applyEdits s.heap (rowEdits prev p) ∧
      u.reg 0=tail ∧ u.reg 33=.ptr p ∧ collecting u ∧
      ∀ k,k≠0 → k≠18 → k≠33 → k≠34 → u.reg k=s.reg k := by
  let m := s.put 34 (.ptr p)
  let n := m.put 0 tail
  have rd : (load 0 3 34).exec s=some m := read_exec cur data_
  have nx : (load 0 1 0).exec m=some n := read_exec cur next
  let a : Mem := {n with heap:=(Edit.mk prev 6 (.ptr p)).apply s.heap}
  have link : (optionalWrite 33 6 34).exec n=some a := optional_exec left nul lv
  let b : Mem := {a with heap:=setField a.heap p 1 (name prev)}
  have live : p∈a.heap.keys := by simpa [a] using pv
  have prev_ : (putField 34 1 33).exec a=some b := by
    have out := putField_exec (s:=a) (b:=34) (v:=33) (f:=1) (a:=p) (by simp [a,n,m,Store.put,Function.update]) live
    simpa only [b,show a.reg 33=name prev from left] using out
  let c : Mem := {b with heap:=setField b.heap p 2 (.ptr p)}
  have flag : (putField 34 2 34).exec b=some c := putField_exec (by simp [b,a,n,m,Store.put,Function.update]) (by simpa [b,set_keys] using live)
  let d := c.put 33 (.ptr p)
  let u := d.put 18 (.scalar (if tail=.nil then 0 else 1))
  have finish : checkEnd.exec d=some u := by simpa [u,show d.reg 0=tail from rfl,show d.reg 1=.nil from stop] using checked d
  refine ⟨u,?_,rfl,rfl,rfl,?_,?_⟩
  · simp only [takeRow,Script.exec,rd,nx,link,prev_,flag,Option.bind_some,assign,Atom.exec,Assignment.eval]
    exact finish
  · simp [collecting,u,Store.put,Function.update,show d.reg 0=tail from rfl,show d.reg 1=.nil from stop]
  · intro k h0 h18 h33 h34
    simp [u,d,c,b,a,n,m,Store.put,Function.update_of_ne,h0,h18,h33,h34]


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
