module

public import DCH.Merger.Machine.ScanPivotNativeTrimSequence
import Mathlib.Tactic

/-! Ownership of output shells. Their addresses are determined by the returned head and avoid the pre-publication heap. -/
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

theorem same_ids {f : Fin 9} (a : Chain h f xs) (b : Chain h f ys) (e : head xs=head ys) :
    xs.map Cell.addr=ys.map Cell.addr := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [head]
  | cons q qs ih =>
    cases ys with
    | nil => simp [head] at e
    | cons p ps =>
      obtain ⟨r,look,_,next,_,tail⟩ := a
      obtain ⟨r',look',_,next',_,tail'⟩ := b
      have eq : q.addr=p.addr := by simpa [head] using e
      rw [eq,look'] at look
      obtain rfl := Option.some.inj look
      simp only [List.map_cons,eq,ih tail tail' (next.symm.trans next')]

def OutputOwned (s t : Local) (dir l r : ℕ) (A B : List Cell) (es : List Item) :=
  ∀xs : List Cell,t.reg 0=head xs → Chain t.heap 1 xs →
    ∀i∈xs.map Cell.addr,i∉s.heap.keys ∨ i∈owned dir l r A B es

theorem deliver_reserve (state : Staged m I dir l r A B loc L) (bases : BasesFrom D A B)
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
      Extends (stitched m.heap loc left arc right) t.heap ∧
      ∀xs : List Cell,t.reg 0=head xs → Chain t.heap 1 xs → ∀i∈xs.map Cell.addr,i∉m.heap.keys := by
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
    house.extended ext,⟨k,cells,house,ext,out,chain,names,data,?_⟩,ext,?_⟩
  · have len : ns.length=arc.length := by simp [←ids,←names]
    rw [Store.size,keys,owned.size,len]
    simp [stitched]
  · rw [ids];exact new_cells owned

  · intro xs pos ch i hi
    rw [same_ids ch chain (pos.symm.trans out),ids] at hi
    exact fun live => new_cells owned i hi (by simpa [stitched] using live)

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
