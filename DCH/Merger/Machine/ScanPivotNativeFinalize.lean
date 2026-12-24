module

public import DCH.Merger.Machine.ScanPivotNativeResident
import Mathlib.Tactic

/-! The exact edits made during publication restore all visibility flags, source tables, incoming bridges and both public neighbors. -/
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
variable {loc : Point → ℕ} {left arc right : List Point}

theorem resident_of_stitch (state : Staged m I dir l r A B loc L)
    (bases : BasesFrom D A B)
    (cut : I.visible=left++arc++right) (fresh : arc=I.visible.filter (fun q => decide (q∉L)))
    (prior : Doubly h (left.map loc++[loc p]++right.map loc))
    (saved : ∀q∈left++right,∀f : Fin 9,f=1 ∨ f=6 →
      FingerTree.Code.read m.heap (loc q) f=FingerTree.Code.read h (loc q) f)
    (installed : Incoming m.heap I loc) :
    Resident D dir l r A B I loc (stitched m.heap loc left arc right) := by
  have names : I.visible.map loc=left.map loc++arc.map loc++right.map loc := by simp [cut]
  have unique : I.visible.Nodup := (upperChain_increasing I.points).imp (fun h e => h.ne (congrArg Prod.fst e))
  have nd : (I.visible.map loc).Nodup := unique.map_on
    (fun x hx y hy => state.unique x (state.mem_visible hx) y (state.mem_visible hy))
  have unchanged (a : ℕ) (ha : a∈left.map loc++right.map loc) (f : Fin 9) (field : f=1 ∨ f=6) :
      FingerTree.Code.read m.heap a f=FingerTree.Code.read h a f := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (show a∈(left++right).map loc by simpa using ha)
    exact saved q hq f field
  have live (a : ℕ) (ha : a∈left.map loc++arc.map loc++right.map loc) : a∈m.heap.keys := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (names ▸ ha)
    obtain ⟨_,va⟩ := (state.refs _ (state.mem_visible hq)).1
    exact Retained.read_live va.primary
  obtain ⟨dbl,flags⟩ := stitch_doubly_preserved prior unchanged (names ▸ nd) live
  rw [List.getLast?_map,List.head?_map] at dbl flags
  have index := PaperReplace.after_stitch state left arc right cut fresh
    (fun _ h => flags _ (List.mem_map_of_mem h))
  refine ⟨⟨m.regs,index⟩,bases,names ▸ dbl,?_⟩
  intro q hq
  obtain ⟨b,read_,eq⟩ := installed q hq
  exact ⟨b,(stitch_frame _ _ _ _ _ _ (by intro e;contradiction) (by intro e;contradiction) (by intro e;contradiction)).trans read_,eq⟩

def deliver : Routine 10 9 := .seq 0 launch MergerOutput.adapter
def deliveryCost (n : ℕ) := launchCost n+1+(7*n+4)

theorem deliver_runs (state : Staged m I dir l r A B loc L) (bases : BasesFrom D A B)
    (cut : I.visible=left++arc++right) (fresh : arc=I.visible.filter (fun q => decide (q∉L)))
    (prior : Doubly h (left.map loc++[loc p]++right.map loc))
    (saved : ∀q∈left++right,∀f : Fin 9,f=1 ∨ f=6 →
      FingerTree.Code.read m.heap (loc q) f=FingerTree.Code.read h (loc q) f)
    (installed : Incoming m.heap I loc)
    (empty : m.regs 0=.nil) (lo : m.regs 4=Publish.encode loc left.getLast?)
    (hi : m.regs 5=Publish.encode loc right.head?) :
    ∃ t,deliver.Runs ⟨m.regs,m.heap⟩ t (deliveryCost arc.length) (m.heap.keys.card+arc.length) ∧
      t.size=m.heap.keys.card+arc.length ∧
      Resident D dir l r A B I loc t.heap ∧
      Transfer D t.heap arc (t.reg 0) (publicTable loc t.heap) (Resident D dir l r A B I loc) ∧
      Extends (stitched m.heap loc left arc right) t.heap := by
  obtain ⟨v,ns,run,owned,packet⟩ := launch_runs (s:=⟨m.regs,m.heap⟩) state cut rfl
    state.roots.current installed empty lo hi
  let k := stitched m.heap loc left arc right
  have house := resident_of_stitch state bases cut fresh prior saved installed
  have removed : ∀i,k.lookup i=if i∈ns then none else v.heap.lookup i := by
    intro i
    rw [←MergerOutput.erased_lookup,owned.erase]
  obtain ⟨t,cells,adapter,ext,keys,out,chain,names,data,ids⟩ :=
    MergerOutput.adapter_runs v k D arc loc ns packet owned.nodup removed
      (fun _ h => house.point (cut ▸ List.mem_append_left _ (List.mem_append_right _ h)))
  refine ⟨t,(Routine.seq_runs 0 run adapter).mono le_rfl (max_le le_rfl run.output_size),?_,
    house.extended ext,⟨k,cells,house,ext,out,chain,names,data,?_⟩,ext⟩
  · have len : ns.length=arc.length := by simp [←ids,←names]
    rw [Store.size,keys,owned.size,len]
    simp [stitched]
  · rw [ids];exact new_cells owned

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
