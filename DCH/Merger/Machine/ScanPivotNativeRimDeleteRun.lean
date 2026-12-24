module

public import DCH.Merger.Machine.ScanPivotNativeRimDeletePrepare
import Mathlib.Tactic

/-! Run the two-direction scan outside memo lookup when no right guard survives. -/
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

namespace Zig.RimDelete
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}
def run (d : Bool) : Routine 10 9 := .seq 0 ((Trim.setup d).code 0) (.seq 0 (Rebound.search d) (restore.code 0))

theorem run_search (seed : Seeded J d U [] [] left arc right g Q y)
    (split : J.side d=bounded U [] []++([].tail : List Point))
    (high : J.visible.getLast?=some y)
    (signal_ : (∃b∈left.getLast?,b∈J.side (!d)) ∨ ∀q∈arc++[y],q∉J.side d)
    (walk : Trail J left arc right g (prefixOf J d g U [] []) Q y skipped)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (blank : Blank w.heap loc arc) (nil_ : s.reg 0=.nil) (cur : s.reg 1=.ptr (loc y))
    (base : s.reg 4=Publish.encode loc left.getLast?) (root : s.reg 9=.ptr dir)
    (link : Link w.heap loc [] (s.reg 8)) (tag : Marker w.heap dir loc U.dropLast.getLast?) :
    ∃t,(run d).Runs s t (1550+500*arc.length) s.size ∧
      Done s t w.heap J loc (arc++[y]) := by
  obtain ⟨m,first,fr,me,cand⟩ := select_exec st heap seed split cur nil_ root link
  let b := (((m.put 9 (m.reg 5)).put 5 (m.reg 4)).put 4 (m.reg 7)).put 2 .nil
  have ev : (Trim.setup d).exec s=some b := by rw [Trim.setup,Script.exec,first];rfl
  have start := (Trim.setup d).sound 0 ev
  obtain ⟨u,go,wired,f,head_⟩ := scan (s:=b) seed (by simpa [bounded] using split) high signal_ walk st (fr.heap.trans heap) blank
    ⟨(fr.preserved 0 (by decide)).trans nil_,me.trans cur,cand,(fr.preserved 4 (by decide)).trans base⟩
    rfl tag
  obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp
    (show (arc++[y]).head?≠none by simp)
  have vis : q∈J.visible := by
    have pos : J.visible=left++(arc++[y])++right := by simpa using walk.site.cut
    exact pos ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_of_head? hq))
  have code : u.reg 1=.ptr (loc q) := by rw [head_,hq];rfl
  have read := (wired.frame _ _ (.inl (by decide : (8 : Fin 9)≠5))).trans (st.refs _ (st.mem_visible vis)).2.2.1
  let v := (u.put 4 (u.reg 5)).put 5 (u.reg 9)
  let t := v.put 9 (.ptr dir)
  have last : restore.exec u=some t := by
    have a : (ops [.assignment (.copy 5 4),.assignment (.copy 9 5)] : Small).exec u=some v := rfl
    have b : (load 1 8 9).exec v=some t := load_exec code read
    simp only [restore,Script.exec,a,Option.bind_some,b]
  have act := Routine.seq_runs 0 start.1 (Routine.seq_runs 0 go (restore.sound 0 last).1)
  have size : u.size=s.size := congrArg Finset.card (wired.keys.trans (congrArg _ heap.symm))
  rw [start.2,size] at act
  refine ⟨t,act.mono ?_ (by simp),wired,?_⟩
  · have bound : (Trim.setup d).cost+1+(220+1+restore.cost)≤270 := by cases d <;> decide +kernel
    omega
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact f.nil_.trans (fr.preserved 0 (by decide))
    · exact f.base.trans (fr.preserved 4 (by decide))
    · exact f.far_.trans (fr.preserved 5 (by decide))
    · exact root.symm

end Zig.RimDelete

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
