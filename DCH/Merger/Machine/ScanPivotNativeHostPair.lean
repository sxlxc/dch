module

public import DCH.Merger.Machine.ScanPivotNativeHostCarry
import Mathlib.Tactic

/-! A single physical zip iteration chases the two shell backlinks, installs the coded-base and compact-handle references and advances both cursors. -/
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

namespace Zig.Port.Host
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {tick : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}
variable {name : Point → ℕ} {stop head_ : ℕ}

variable {endA endB prev cur : Word}

namespace Zip
structure File where
  local_ : Point → ℕ
  coded : Point → ℕ
  base : Point → ℕ
  user : Point → ℕ
  ref : Point → ℕ

variable {f : File}

structure Row (f : File) (h : Storage) (q : Point) : Prop where
  local_ : FingerTree.Code.read h (f.local_ q) 2=some (.ptr (f.user q))
  coded : FingerTree.Code.read h (f.coded q) 2=some (.ptr (f.ref q))
  base : FingerTree.Code.read h (f.coded q) 0=some (.ptr (f.base q))
  base_live : f.base q∈h.keys
  handle_live : f.user q∈h.keys

def step : Small := .seq (load 7 2 1) (.seq (load 6 2 2) (.seq (load 6 0 3)
  (.seq (.atom (.write 3 2 1)) (.seq (.atom (.write 1 7 2))
  (.seq (load 7 1 7) (load 6 1 6))))))

def write (f : File) (h : Storage) (q : Point) :=
  setField (setField h (f.base q) 2 (.ptr (f.user q))) (f.user q) 7 (.ptr (f.ref q))

def fixed (s t : Local) := ∀j : Fin 10,j∈[0,4,5,8,9] → t.reg j=s.reg j

theorem store {r j : Fin 10} {field : Fin 9} (cur : s.reg r=.ptr i) (live : i∈s.heap.keys) :
    (.atom (.write r field j) : Small).exec s=some {s with heap:=setField s.heap i field (s.reg j)} := by
  obtain ⟨_,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live))
  simp [Script.exec,Atom.exec,cur,lk,setField]

theorem step_exec (row : Row f s.heap q)
    (here : s.reg 7=.ptr (f.local_ q)) (there : s.reg 6=.ptr (f.coded q))
    (a : FingerTree.Code.read s.heap (f.local_ q) 1=some endA)
    (b : FingerTree.Code.read s.heap (f.coded q) 1=some endB) :
    ∃t,step.exec s=some t ∧ t.heap=write f s.heap q ∧
      t.reg 7=endA ∧ t.reg 6=endB ∧ fixed s t := by
  let x := s.put 1 (.ptr (f.user q))
  let y := x.put 2 (.ptr (f.ref q))
  let z := y.put 3 (.ptr (f.base q))
  let u : Local := {z with heap:=setField s.heap (f.base q) 2 (.ptr (f.user q))}
  let v : Local := {z with heap:=write f s.heap q}
  let e := v.put 7 endA
  have one : (load 7 2 1).exec s=some x := load_exec here row.local_
  have two : (load 6 2 2).exec x=some y := load_exec (s:=x) there row.coded
  have three : (load 6 0 3).exec y=some z := load_exec (s:=y) there row.base
  have four : (.atom (.write 3 2 1) : Small).exec z=some u := by
    exact store (field:=2) (s:=z) (r:=3) (j:=1) (i:=f.base q) rfl row.base_live
  have key : f.user q∈u.heap.keys := by
    change _∈(setField _ _ _ _).keys;rw [set_keys];exact row.handle_live
  have five : (.atom (.write 1 7 2) : Small).exec u=some v := by
    exact Memo.store (s:=u) (r:=1) (j:=2) (i:=f.user q) rfl key
  have link (i : ℕ) : FingerTree.Code.read v.heap i 1=FingerTree.Code.read s.heap i 1 := by
    have alive : f.user q∈(setField s.heap (f.base q) 2 (.ptr (f.user q))).keys := key
    simp [v,write,set_read alive,set_read row.base_live]
  have six : (load 7 1 7).exec v=some e := load_exec (s:=v) here ((link _).trans a)
  have seven : (load 6 1 6).exec e=some (e.put 6 endB) :=
    load_exec (s:=e) there ((link _).trans b)
  refine ⟨e.put 6 endB,?_,rfl,rfl,rfl,?_⟩
  · simp only [Script.exec] at four five
    simp only [step,Script.exec,one,two,three,four,five,six,seven,Option.bind_some]
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl <;> rfl

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
