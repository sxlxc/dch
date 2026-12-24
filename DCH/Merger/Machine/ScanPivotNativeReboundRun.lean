module

public import DCH.Merger.Machine.ScanPivotNativeReboundTerminal
import Mathlib.Tactic

/-! Run the repositioned scan after the existing memo and tangent preparation. A last edited candidate incurs no skipped-suffix charge. -/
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

namespace Zig.Rebound
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

def charge (trigger : Prop) (skipped : List Point) := if trigger then 0 else skipped.length

theorem scan (walk : Trail J left arc right g P Q y skipped)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (blank : Blank w.heap loc arc) (arg : Zig.Args s loc left P y) (start_ : s.reg 2=.nil)
    (guard_ : Stop J arc P Q barrier) (m : Marker w.heap dir loc barrier) :
    ∃t,(search d).Runs s t (1500+500*(arc.length+charge (Last J d g left P barrier)
      (clip barrier skipped))) s.size ∧ Wired w.heap t.heap J loc (arc++[y]) ∧
      Stayed s t ∧ t.reg 1=Publish.encode loc (arc++[y]).head? := by
  by_cases last : Last J d g left P barrier
  · obtain ⟨u,go,rest⟩ := cheap walk st heap blank arg start_ guard_ m last
    exact ⟨u,go.mono (by simp [work,charge,last];omega) le_rfl,rest⟩
  · obtain ⟨u,go,rest⟩ := sweep_runs (d:=d) walk st heap blank arg start_ guard_ m
    exact ⟨u,go.mono (by simp [work,charge,last,Nat.mul_add]) le_rfl,rest⟩

def run (d : Bool) : Routine 10 9 := .seq 0 (Swing.entry d) (.seq 0 (search d) (restore.code 0))

theorem run_search (seed : Seeded J d U L V left arc right g Q y)
    (split : J.side d=bounded U L V++V.tail)
    (path : Memo.Route J f d U L V left arc right g Q y P cold_ F)
    (shift : Swing.Plan J d g left P Q y T j)
    (walk : Trail J left arc right g T Q y skipped) (old : Law J f) (tab : Table s.heap J loc f)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (blank : Blank w.heap loc arc) (nil_ : s.reg 0=.nil) (cur : s.reg 1=.ptr (loc y))
    (base : s.reg 4=Publish.encode loc left.getLast?) (root : s.reg 9=.ptr dir)
    (link : Link w.heap loc V (s.reg 8)) (tag : Marker w.heap dir loc U.dropLast.getLast?) :
    ∃t,(run d).Runs s t (2600+150*j+500*(arc.length+cold_.length+charge (Last J d g left T U.dropLast.getLast?) (clip U.dropLast.getLast? skipped))) s.size ∧
      ∃k,Writes w.heap k J loc ∧ Table k J loc F ∧ Done s t k J loc (arc++[y]) := by
  obtain ⟨b,pre,init,arg,far_,frame,table⟩ := Swing.entry_runs path shift seed split old tab st heap nil_ cur base root link
  have stage := PaperReplace.SourceFrame.staged st (k:=b.heap) frame.source
  have site := shift.chosen path seed split
  have clean : Blank b.heap loc arc := fun _ h => (frame.frame _ _ (by decide)).trans (blank _ h)
  have kept : Marker b.heap dir loc U.dropLast.getLast? := (frame.frame _ _ (by decide)).trans tag
  obtain ⟨u,go,wired,f,head_⟩ := scan (d:=d) (s:=b) walk stage rfl clean arg init site.barrier kept
  obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp
    (show (arc++[y]).head?≠none by simp)
  have vis : q∈J.visible := by
    have pos : J.visible=left++(arc++[y])++right := by simpa using walk.site.cut
    exact pos ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_of_head? hq))
  have code : u.reg 1=.ptr (loc q) := by rw [head_,hq];rfl
  have read := (wired.frame _ _ (.inl (by decide : (8 : Fin 9)≠5))).trans (stage.refs _ (st.mem_visible vis)).2.2.1
  let v := (u.put 4 (u.reg 5)).put 5 (u.reg 9)
  let t := v.put 9 (.ptr dir)
  have last : restore.exec u=some t := by
    have a : (ops [.assignment (.copy 5 4),.assignment (.copy 9 5)] : Small).exec u=some v := rfl
    have b : (load 1 8 9).exec v=some t := load_exec code read
    simp only [restore,Script.exec,a,Option.bind_some,b]
  have act := Routine.seq_runs 0 pre (Routine.seq_runs 0 go (restore.sound 0 last).1)
  have size : u.size=s.size := congrArg Finset.card ((wired.keys.trans frame.size).trans (congrArg _ heap.symm))
  have initSize : b.size=s.size := congrArg Finset.card (frame.size.trans (congrArg _ heap.symm))
  rw [initSize,size] at act
  refine ⟨t,act.mono ?_ (by simp),_,frame,table,wired,?_⟩
  · have bound : restore.cost≤32 := by decide +kernel

    omega
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact (f.nil_.trans arg.zero).trans nil_.symm
    · exact (f.base.trans arg.base).trans base.symm
    · exact f.far_.trans far_
    · exact root.symm



end Zig.Rebound

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
