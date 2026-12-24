module
public import DCH.Unified.Merger.SpineCore.OwnerRead
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Cross
open Overlay Historical Seeding Axis DisjointCoreFront
open Set
variable {S T : Finset Point} {G K : Finset Shortcut} {τ : Params} {A I : Inputs}
  {x : Data} {g base h f : Heap} {r : ℕ} {tab : IncidentTable}
  {d : Bool} {c : Columns} {z : SiteData} {o : OwnerRec}

def follow (high : Bool) : Micro := .seqList [.read 4 2 6,.read 6 (index high) 6,
  .read 6 6 6,.read 6 6 6,.read 6 (port high) 6]
def setLink (high : Bool) : Micro := .ifEq 6 2 .skip (.write 6 (field high) 1)
def visit (high : Bool) : Micro := .seq (.read 1 (col high) 4) (.seq (.read 4 0 5)
  (.ifEq 5 3 (.seq (follow high) (setLink high)) .skip))

variable {s : Mem} {high : Bool} {b : BoundRec} {dst : Option ℕ}

theorem follow_exec (path : Route s.heap high b dst) (cur : s.reg 4 = .ptr b.addr)
    (bound : Compare.Bound s.heap b) :
    (follow high).exec s = some (s.put 6 (optPtr dst)) := by
  obtain ⟨l,_,_,_,_,_,_,_,ml,line,a,cache,v,loc,i,rec_,o⟩ := path
  obtain ⟨_,rd,_,_,ptr,_⟩ := bound
  simp [follow,Step.seqList,Step.exec,Store.put,cur,rd,ptr,ml,optPtr,line,a,cache,v,loc,i,rec_,o]

theorem set_exec (high : Bool) (ptr : s.reg 6 = optPtr dst) (nil : s.reg 2 = .nil)
    (cur : s.reg 1 = .ptr z.addr) (ok : Valid s.heap dst) :
    (setLink high).exec s = some {s with heap := updField s.heap dst (field high) (.ptr z.addr)} := by
  cases dst with
  | none => simp [setLink,Step.exec,ptr,nil,optPtr,updField]
  | some j =>
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (ok j rfl))
    simp [setLink,Step.exec,ptr,nil,optPtr,cur,lk,updField]

theorem visit_exec (live : LiveGraph x r base g tab) (mask : Mask g h (schedule x))
    (sp : Split s.heap h f) (m : Model τ A I x c) (mz : z ∈ spine x)
    (cur : s.reg 1 = .ptr z.addr) (nil : s.reg 2 = .nil) (zero : s.reg 3 = .scalar 0)
    (high : Bool) :
    ∃ y, (visit high).exec s = some y ∧ y.heap = paint tab high s.heap z ∧
      y.reg 1 = .ptr z.addr ∧ y.reg 2 = .nil ∧ y.reg 3 = .scalar 0 ∧
      y.reg 0 = s.reg 0 ∧ y.reg 9 = s.reg 9 := by
  obtain ⟨⟨⟨_,lk,p⟩,bound⟩,hit⟩ := route live mask sp m mz high
  obtain ⟨_,rd,k,_⟩ := id bound
  let b := Pin.edge high z
  let u := (s.put 4 (.ptr b.addr)).put 5 (.scalar b.kind.code)
  have pre : (visit high).exec s = if b.kind.code = 0 then
      ((follow high).exec u).bind (setLink high).exec else some u := by
    by_cases e : (Pin.edge high z).kind.code = 0 <;>
      simp +decide [visit,Step.exec,Store.put,cur,lk,p,rd,k,zero,u,b,e]
  rw [pre]
  by_cases e : (Pin.edge high z).kind = .equality
  · let y := u.put 6 (optPtr (target tab high z))
    have run := follow_exec (s:=u) (hit e) rfl bound
    rw [ite_eq_left (by simp [b,e,Kind.code]),run,Option.bind_some,
      set_exec (s:=y) high rfl nil cur (active mask sp (allowed live mz high))]
    exact ⟨_,rfl,rfl,cur,nil,zero,rfl,rfl⟩
  have miss : target tab high z = none := by simp [target,sourceOf,e]
  have ne : b.kind.code ≠ 0 := by
    change b.kind ≠ .equality at e
    cases h : b.kind <;> first | exact (e h).elim | norm_num [Kind.code]
  rw [ite_eq_right ne]
  exact ⟨_,rfl,by rw [paint,miss];rfl,cur,nil,zero,rfl,rfl⟩

end Cross

end DCH.Unified.Merger.SpineCore.Init
