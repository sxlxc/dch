module

public import DCH.Merger.Machine.ScanPivotNativeFork
import Mathlib.Tactic

/-! Attach the initialized merger to a physical fork using the existing sixteen-register JoinLevel routine and its actual root record. The live cache is available on the resulting heap. -/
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

namespace Init

variable {S T : Finset Point}

def fork : Routine 16 9 := .seq 0 pair JoinLevel.program

theorem fork_runs (m : ExtractorMove.Mem)
    (lhs : Thread m.heap l A) (rhs : Thread m.heap r B)
    (a : JoinVisibility.HullList D m.heap S A) (b : JoinVisibility.HullList D m.heap T B)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r) :
    ∃n node dir out,fork.Runs m n (170*(A.length+B.length)+204) (m.size+3*(A.length+B.length)+4) ∧
      JoinLevel.Root n.heap node dir l r out ∧ JoinVisibility.HullList D n.heap (S∪T) out ∧
      Nonempty (Primed m.heap n.heap D (inputsAt false S T) dir out) ∧ Extends m.heap n.heap ∧ node∉m.heap.keys ∧
      n.reg 13=.ptr node ∧ n.reg 0=head out ∧ n.reg 9=.ptr dir ∧ n.reg 12=.ptr l ∧ n.reg 15=.ptr r := by
  obtain ⟨k,dir,out,run,hull,⟨c⟩,res,at_,left_,right_⟩ := pair_runs m lhs rhs a b leftReg rightReg
  obtain ⟨n,node,level,root,free,_,same,fields,node_,front,finalDir,leftEnd,rightEnd⟩ :=
    JoinLevel.program_runs k out dir l r hull.chain res at_ left_ right_
  have outer : Extends c.retained.heap n.heap := by
    intro i row lk
    have live := Finmap.mem_of_lookup_eq_some lk
    have ne : i≠node := fun eq => free (eq ▸ Finmap.mem_of_lookup_eq_some (c.after_ i row lk))
    exact (same i ne (fun hi => c.output i hi live)).trans (c.after_ i row lk)
  have old : Extends m.heap n.heap := c.before.trans outer
  have published : LocatorPublication.Published n.heap (locate c.entries) out := by
    intro v hv
    have ne : v.addr≠node := fun eq => free (eq ▸ hull.chain.live _ (List.mem_map_of_mem hv))
    exact (fields _ _ ne (by decide)).trans (c.locators v hv)
  have count := visible_length (inputsAt false S T)
  rw [inputsAt_visible] at count
  have outLen := congrArg List.length hull.points
  have leftLen := congrArg List.length a.points
  have rightLen := congrArg List.length b.points
  simp only [List.length_map] at outLen leftLen rightLen
  change (UpperChain (S∪T)).length≤(UpperChain S).length+(UpperChain T).length at count
  exact ⟨n,node,dir,out,(Routine.seq_runs 0 run level).mono (by omega) (by have sz := run.output_size;omega),
    root,⟨root.level.cells,hull.points,hull.handles⟩,
    ⟨⟨c.retained,c.l,c.r,c.a,c.b,c.entries,c.before,outer,c.ready,c.stored,c.fresh,c.output,published⟩⟩,
    old,fun seen => free (c.after_.keys (c.before.keys seen)),node_,front,finalDir,leftEnd,rightEnd⟩

theorem Primed.current (c : Primed h k D I dir xs) :
    Stored D dir c.l c.r c.a c.b I (locate c.entries) k :=
  Stored_copy c.stored c.after_

theorem Primed.durable (c : Primed h k D I dir xs) (live : ∀q∈L,D.base q∈h.keys) :
    ∀q∈L,D.base q∉[dir,c.l,c.r] := fun _ hq inside =>
  c.fresh _ (List.mem_append_left _ (List.mem_append_left _ inside)) (live _ hq)

theorem Primed.known (c : Primed h k D I dir xs) :
    Ready ⟨c.retained.regs,k⟩ I dir c.l c.r c.a c.b c.entries := by
  have src := c.ready
  have ext := c.after_
  have data : SharedHandle.Directory k dir (headers c.l c.r) :=
    ⟨fun d => Extends.read ext (src.directory.header d),fun d => Extends.read ext (src.directory.parent d)⟩
  refine ⟨src.legal,⟨src.roots.current,data.header false,data.header true,
    src.roots.leftSource.extend ext,src.roots.rightSource.extend ext⟩,
    data,src.left,src.right,src.shells,src.handles,src.points,src.side,?_,src.reserved,src.separate,src.privateHeaders⟩
  intro e he
  obtain ⟨⟨b,v⟩,back,parent,flag⟩ := src.refs e he
  exact ⟨⟨b,⟨⟨Extends.read ext v.primary,fun d => Extends.read ext (v.shell d)⟩,v.owned,fun d c own =>
    ⟨(v.rows d c own).1,Extends.read ext (v.rows d c own).2.1,extended_base ext (v.rows d c own).2.2⟩⟩⟩,
    fun d q own => Extends.read ext (back d q own),Extends.read ext parent,Extends.read ext flag⟩

end Init

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
