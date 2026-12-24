module

public import DCH.Merger.Machine.ScanPivotNativePortFinite
public import DCH.Machine.Until
import Mathlib.Tactic

/-! A finite routine walks the visible coded thread and follows each coded handle and coded base to the compact locator. No point dictionary or free locator lookup is used. -/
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

variable {name : Point → ℕ}

variable {stop : ℕ}

def Pair (h : Storage) (j i : ℕ) :=
  ∃b,FingerTree.Code.read h j 0=some (.ptr b) ∧
    FingerTree.Code.read h b 2=some (.ptr i)

def Stream (h : Storage) (name loc : Point → ℕ) (stop : ℕ) : List Point → Prop
  | [] => True
  | x::xs => name x≠stop ∧ Pair h (name x) (loc x) ∧
    FingerTree.Code.read h (name x) 6=some (nextAt (xs.map name) (.ptr stop)) ∧
    Stream h name loc stop xs

theorem Stream.frame (old : Stream h name loc stop arc)
    (same : ∀i,∀f : Fin 9,f∈[0,2,6] → FingerTree.Code.read k i f=FingerTree.Code.read h i f) :
    Stream k name loc stop arc := by
  induction arc with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨ne,⟨b,f,p⟩,next,rest⟩ := old
    exact ⟨ne,⟨b,(same _ _ (by decide)).trans f,
      (same _ _ (by decide)).trans p⟩,(same _ _ (by decide)).trans next,ih rest⟩

def fetch : Small := .seq (load 6 0 1) (load 1 2 1)

theorem fetch_exec (pair : Pair s.heap j i) (cur : s.reg 6=.ptr j) :
    fetch.exec s=some (s.put 1 (.ptr i)) := by
  obtain ⟨b,p,r⟩ := pair
  let y := s.put 1 (.ptr b)
  have one : (load 6 0 1).exec s=some y := load_exec cur p
  have two : (load 1 2 1).exec y=some (y.put 1 (.ptr i)) := load_exec (s:=y) (i:=b) rfl r
  simp only [fetch,Script.exec,one,Option.bind_some,two]
  simp [y,PointerMachine.Store.put]

def backlink : Small :=
  .seq fetch (.seq (.atom (.write 1 7 6)) (load 6 6 6))

theorem backlink_exec (pair : Pair s.heap j i) (cur : s.reg 6=.ptr j)
    (live : i∈s.heap.keys) {next : Word} (follow : FingerTree.Code.read s.heap j 6=some next) :
    ∃t,backlink.exec s=some t ∧ t.heap=setField s.heap i 7 (.ptr j) ∧
      t.reg 6=next ∧ ∀a : Fin 10,a∈[0,4,5,7,8,9] → t.reg a=s.reg a := by
  let x := s.put 1 (.ptr i)
  let y : Local := {x with heap:=setField s.heap i 7 (.ptr j)}
  have one : fetch.exec s=some x := fetch_exec pair cur
  have two : (.atom (.write 1 7 6) : Small).exec x=some y := by
    have address : x.reg 6=.ptr j := cur
    simpa only [address,y,show x.heap=s.heap from rfl] using
      Memo.store (s:=x) (r:=1) (j:=6) (i:=i) rfl live
  have three : (load 6 6 6).exec y=some (y.put 6 next) := load_exec (s:=y) cur (by
    change FingerTree.Code.read (setField s.heap _ _ _) _ _=_;simp [set_read live,follow])
  refine ⟨y.put 6 next,?_,rfl,rfl,?_⟩
  · simp only [Script.exec] at two
    simp only [backlink,Script.exec,one,Option.bind_some,two,three]
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
