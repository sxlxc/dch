module

public import DCH.Merger.Machine.ScanPivotNativeTrimPlan
import Mathlib.Tactic

/-! Read the transient left bypass marker through the current handle’s directory. When the candidate reaches the marker, switch directly to the homogeneous tangent walk. -/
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

namespace Zig.Trim
open March
variable {x y z q : Point} {edge barrier : Option Point} {P Q seen skipped U V : List Point} {t : Local}

def Marker (h : Storage) (dir : ℕ) (loc : Point → ℕ) (barrier : Option Point) :=
  FingerTree.Code.read h dir 5=some (Publish.encode loc barrier)

def readMarker : Small := .seq (load 1 8 3) (load 3 5 3)
def endNow : Routine 10 9 := .seq 0 ((assign (.clear 4)).code 0) close
def inspect : Routine 10 9 := .seq 0 (readMarker.code 0)
  (.branch (.equal 4 3) endNow Zig.body)

def search : Routine 10 9 := .repeatWhile (.equal 2 0) 0 inspect

theorem Marker.keep (m : Marker w.heap dir loc barrier) (st : Staged w J dir l r A B loc seen)
    (vis : y∈J.visible) (wire : Wired w.heap k J loc [y]) : Marker k dir loc barrier := by
  have ne := (st.privateHeaders _ (st.mem_visible vis)).2.2
  exact (wire.frame dir 5 (.inr (by simp [Ne.symm ne]))).trans m

theorem read_exec (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (m : Marker w.heap dir loc barrier) (site : Slice J left arc right d P Q y)
    (arg : Zig.Args s loc left P y)
    (valid : ∀z∈barrier,z∈J.points) :
    ∃u,readMarker.exec s=some u ∧ u.heap=s.heap ∧ Stayed s u ∧ Zig.Args u loc left P y ∧
      (Comparison.equal 4 3).target u=some (decide (P.getLast?=barrier)) := by
  let b := s.put 3 (.ptr dir)
  let u := b.put 3 (Publish.encode loc barrier)
  have first : (load 1 8 3).exec s=some b := load_exec arg.cur
    (heap ▸ (st.refs _ (st.mem_visible site.visible)).2.2.1)
  have next : (load 3 5 3).exec b=some u := load_exec (i:=dir) rfl
    (by change FingerTree.Code.read s.heap _ _=_;rw [heap];exact m)
  refine ⟨u,by simp only [readMarker,Script.exec,first,Option.bind_some,next],rfl,⟨rfl,rfl,rfl⟩,
    ⟨arg.zero,arg.cur,arg.cand,arg.base⟩,?_⟩
  have at_ (x : Point) (mem : x∈J.points) : x∈(A++B).map Cell.point := by
    rw [List.map_append,st.left,st.right]
    exact List.mem_append.mpr ((Finset.mem_union.mp mem).imp List.mem_toFinset.mp List.mem_toFinset.mp)
  rw [Comparison.target,show u.reg 3=Publish.encode loc barrier from rfl,
    show u.reg 4=Publish.encode loc P.getLast? from arg.cand]
  cases e : P.getLast? <;> cases barrier <;> simp [Publish.encode]
  exact ⟨st.unique _ (at_ _ (site.member (List.mem_of_getLast? e))) _ (at_ _ (valid _ rfl)),congrArg loc⟩

theorem marker_valid (site : Slice J left arc right d P Q y)
    (guard_ : Stop J arc P Q barrier) : ∀z∈barrier,z∈J.points := by
  intro z hz
  rcases List.mem_append.mp (guard_ _ hz).1 with a|b
  · exact site.member a
  · obtain ⟨_,cut⟩ := site.own
    exact Tangent.side_subset J (!d) (List.mem_toFinset.mpr (cut ▸ List.mem_append_left _ b))

theorem active (site : Slice J left arc right d (P++[x]) Q y)
    (live : Live left.getLast? x) (st : Staged w J dir l r A B loc seen)
    (heap : s.heap=w.heap) (arg : Zig.Args s loc left (P++[x]) y)
    (guard_ : Stop J arc (P++[x]) Q barrier) (m : Marker w.heap dir loc barrier)
    (ne : barrier≠some x) :
    ∃u,u.heap=s.heap ∧ Stayed s u ∧ Zig.Args u loc left (P++[x]) y ∧
      ∀t,round.exec u=some t → inspect.Runs s t 318 s.size := by
  obtain ⟨b,ev,same,fr,atB,test⟩ := read_exec st heap m site arg (marker_valid site guard_)
  obtain ⟨u,f,atU,can⟩ := Zig.active site live st (same.trans heap) atB
  refine ⟨u,f.heap.trans same,fr.trans (stayed f),atU,?_⟩
  intro t go
  have no : (Comparison.equal 4 3).target b=some false := by simp [test,Ne.symm ne]
  have act := Routine.branch_runs (P:=endNow) (Q:=Zig.body) no (can t go)
  have size : b.size=s.size := congrArg (fun h => h.keys.card) same
  rw [size] at act
  exact (Routine.seq_runs 0 (readMarker.sound 0 ev).1 act).mono (by decide +kernel) (by simp)

end Zig.Trim

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
