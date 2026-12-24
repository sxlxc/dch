module

public import DCH.Merger.Machine.ScanPivotNativeZigAdvance
import Mathlib.Tactic

/-! After the opposing cursor passes the left guard, all remaining vertices lie on the current source. Erase any old boundary link and run the one-source tangent routine through the rest of the interval. -/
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

namespace Zig
open March
variable {x y z q : Point} {edge prior : Option Point} {P Q seen skipped : List Point} {t : Local}

def erase : Small := .atom (.write 1 5 0)
def enter : Small := ops [.assignment (.copy 5 4),.assignment (.clear 7)]
def join_ : Routine 10 9 := .seq 0 ((assign (.copy 4 2)).code 0) Mark.write
def end_ : Routine 10 9 := .seq 0 (enter.code 0) (.seq 0 Tangent.walk join_)
def close : Routine 10 9 := .seq 0 (erase.code 0) (.seq 0 end_ ((assign (.copy 1 2)).code 0))

def Blank (h : Storage) (loc : Point → ℕ) (arc : List Point) :=
  ∀x∈arc,FingerTree.Code.read h (loc x) 5=some .nil

theorem join_runs (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (dis : exclusive J) (cut : J.visible=left++arc++right)
    (one : ∀x∈arc,x∈J.side d) (blank : Blank w.heap loc arc)
    (nil_ : s.reg 0=.nil) (cur : s.reg 1=Publish.encode loc arc.head?)
    (base : s.reg 4=Publish.encode loc left.getLast?) :
    ∃t,join_.Runs s t (2+Mark.edge.cost) s.size ∧ Wired w.heap t.heap J loc arc ∧
      Stayed s t ∧ t.reg 1=s.reg 1 := by
  let b := s.put 2 (s.reg 4)
  have setup := ((assign (.copy 4 2)).sound 0 (s:=s) (t:=b) rfl).1
  have before x (hx : x∈left.getLast?) : x∈J.visible := cut ▸ List.mem_append_left _
    (List.mem_append_left _ (List.mem_of_mem_getLast? hx))
  have after x (hx : x∈arc.head?) : x∈J.visible := cut ▸ List.mem_append_left _
    (List.mem_append_right _ (List.mem_of_mem_head? hx))
  have inc : Membership b.heap J loc := by change Membership s.heap _ _;rw [heap];exact Mark.members st
  obtain ⟨t,go,f⟩ := Mark.write_runs (s:=b) inc before after nil_ cur base
  have size : t.heap.keys=w.heap.keys := f.size.trans (congrArg _ heap)
  have frame i field (safe : field≠5 ∨ i∉arc.head?.map loc) :
      FingerTree.Code.read t.heap i field=FingerTree.Code.read w.heap i field :=
    (f.frame i field safe).trans (congrArg (fun k => FingerTree.Code.read k i field) heap)
  let n : Memory := ⟨Function.update w.regs 8 (Publish.encode loc (left++arc).getLast?), t.heap⟩
  have wrote : Crossing.Started w n J loc left arc := by
    refine ⟨size,?_,by simp [n],frame,f.hit⟩
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl <;> rfl
  refine ⟨t,(Routine.seq_runs 0 setup go).mono le_rfl (max_self _).le,⟨size,?_,
    Crossing.leading_correct st dis wrote cut blank one⟩,
    ⟨f.regs _ (by decide),f.regs _ (by decide),f.regs _ (by decide)⟩,f.regs _ (by decide)⟩
  intro i field safe
  apply frame
  exact safe.imp_right fun no hit => by
    obtain ⟨x,hx,eq⟩ := Option.mem_map.mp hit
    exact no (List.mem_map.mpr ⟨x,List.mem_of_mem_head? hx,eq⟩)

theorem end_runs (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (site : Slice J left arc right d P Q y) (closed : ¬openLeft left.getLast? P)
    (blank : Blank w.heap loc (arc++[y])) (arg : Args s loc left P y) :
    ∃t,end_.Runs s t (135+76*arc.length) s.size ∧ Wired w.heap t.heap J loc (arc++[y]) ∧
      Stayed s t ∧ t.reg 1=Publish.encode loc (arc++[y]).head? := by
  let a := (s.put 4 (s.reg 5)).put 7 .nil
  have init := (enter.sound 0 (s:=s) (t:=a) rfl).1
  have one := site.single closed
  obtain ⟨u,run,f,first⟩ := Tangent.walk_runs (s:=a) st heap site.dis site.cut site.own_y one
    arg.zero arg.cur arg.base rfl
  have all_ : ∀x∈arc++[y],x∈J.side (!d) := by
    intro x hx
    rcases List.mem_append.mp hx with body|last
    · exact one _ body
    · exact List.mem_singleton.mp last ▸ site.own_y
  obtain ⟨t,go,wired,stay,same⟩ := join_runs (left:=left) (right:=right) st (f.heap.trans heap)
    site.dis (by simpa using site.cut) all_ blank ((stayed f).nil_.trans arg.zero) first
    ((f.preserved 4 (by decide)).trans arg.base)
  rw [f.size] at go
  have fixed : Stayed s a := ⟨rfl,rfl,rfl⟩
  refine ⟨t,(Routine.seq_runs 0 init (Routine.seq_runs 0 run go)).mono ?_ ?_,wired,
    (fixed.trans (stayed f)).trans stay,same.trans first⟩
  · have cap : enter.cost+1+(77+1+(2+Mark.edge.cost))≤135 := by decide
    simp only [Tangent.walkCost,show Tangent.bodyCost=74 by decide,add_mul,one_mul]
    omega
  · have sz : a.size=s.size := rfl
    simp [sz]

end Zig

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
