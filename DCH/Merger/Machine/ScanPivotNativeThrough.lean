module

public import DCH.Merger.Machine.ScanPivotNativeBoundary
import Mathlib.Tactic

/-! When the right guard exists, the directory register can hold the old left guard during the search. Recover the directory by a single read from the new packet's last handle before committing the bridge. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Crossing

def shift : Small := ops [.assignment (.copy 4 9),.assignment (.copy 8 4),
  .assignment (.copy 5 1),.assignment (.clear 7)]
def restore : Small := .seq (assign (.copy 9 4)) (load 2 8 9)

def through : Routine 10 9 := .seq 0 (shift.code 0) (.seq 0 Tangent.walk
  (.seq 0 Tangent.extract (.seq 0 (restore.code 0) Mark.connect)))

theorem through_runs {b : Point} {g : Bool} (st : Staged w J dir l r A B loc L) (dis : exclusive J)
    (cut : J.visible=left++arc++b::right) (src : b∈J.side g) (one : ∀q∈arc,q∈J.side g)
    (nil_ : w.regs 0=.nil) (base : w.regs 8=Publish.encode loc left.getLast?) (ne : left≠[])
    (stop_ : w.regs 5=.ptr (loc b)) :
    ∃t,through.Runs ⟨w.regs,w.heap⟩ ⟨t.regs,t.heap⟩ (141+76*arc.length) w.heap.keys.card ∧
      Mark.Linked w t J loc left arc (b::right) := by
  let s : Local := ⟨w.regs,w.heap⟩
  let a := (((s.put 9 (s.reg 4)).put 4 (s.reg 8)).put 1 (s.reg 5)).put 7 .nil
  have initial := (shift.sound 0 (s:=s) (t:=a) rfl).1
  obtain ⟨u,go,f,entry⟩ := Tangent.walk_runs (s:=a) st rfl dis cut src one nil_ stop_ base rfl
  obtain ⟨v,get,g,lo,head_,last_⟩ := Tangent.extract_runs (s:=u) st f.heap dis cut src one
    ((f.preserved 0 (by decide)).trans nil_) entry
    ((f.preserved 4 (by decide)).trans base) ((f.preserved 5 (by decide)).trans stop_)
  have fr := f.trans g
  let z := (v.put 4 (v.reg 9)).put 9 (s.reg 9)
  have prev : v.reg 2=Publish.encode loc left.getLast? := lo.trans ((f.preserved 4 (by decide)).trans base)
  have at_ : v.reg 2=.ptr (loc (left.getLast ne)) := by rw [prev,List.getLast?_eq_some_getLast ne];rfl
  have hit : left.getLast ne∈J.visible :=
    cut ▸ List.mem_append_left _ (List.mem_append_left _ (List.getLast_mem ne))
  have saved : (load 2 8 9).exec (v.put 4 (v.reg 9))=some z := by
    have parent := (st.refs _ (st.mem_visible hit)).2.2.1
    have rd : FingerTree.Code.read v.heap (loc (left.getLast ne)) 8=some (s.reg 9) := by
      rw [fr.heap,show s.reg 9=.ptr dir from st.roots.current]
      exact parent
    exact load_exec (i:=loc (left.getLast ne)) at_ rd
  have back := (restore.sound 0 (s:=v) (t:=z) (by
    have start : (assign (.copy 9 4)).exec v=some (v.put 4 (v.reg 9)) := rfl
    simp only [restore,Script.exec,start,saved,Option.bind_some])).1
  have fixed (j : Fin 10) (hj : j∈[0,4,5,9]) : z.reg j=w.regs j := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact fr.preserved 0 (by decide)
    · exact (show z.reg 4=v.reg 9 by simp [z,Store.put]).trans (fr.preserved 9 (by decide))
    · exact fr.preserved 5 (by decide)
    · simp [z,s,Store.put]
  obtain ⟨t,run,out⟩ := Mark.connect_runs (s:=z) st cut fr.heap fixed prev
    ((fixed 5 (by decide)).trans stop_) head_ last_ ((fixed 0 (by decide)).trans nil_)
  refine ⟨t,(Routine.seq_runs 0 initial (Routine.seq_runs 0 go
    (Routine.seq_runs 0 get (Routine.seq_runs 0 back run)))).mono ?_ ?_,out⟩
  · have paid : shift.cost+1+(Tangent.walkCost 0+1+(Tangent.extractCost+1+(restore.cost+1+Mark.connectCost)))≤141 := by decide
    simp only [Tangent.walkCost,show Tangent.bodyCost=74 by decide,add_mul,one_mul,zero_mul] at paid ⊢
    omega
  · change max s.size (max s.size (max u.size (max v.size v.size)))≤s.size
    rw [fr.size,f.size]
    change max s.size (max s.size (max s.size (max s.size s.size)))≤s.size
    simp

end Crossing

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
