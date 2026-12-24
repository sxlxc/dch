module

public import DCH.Merger.Machine.ScanPivotNativeZigCall
public import DCH.Merger.Machine.ScanPivotNativeTrimDispatchOwned
import Mathlib.Tactic

/-! Strengthen the native Zig call by retaining its frame and the freshness of every returned occurrence. -/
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

theorem end_with_ownership (initial : Stored D dir l r A B I start s.heap)
    (ready : Ready a I dir l r A B es) (same : s.heap=a.heap)
    (align_ : ∀p∈(A++B).map Cell.point,locate es p=start p)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (gone : p∉L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (cut : I.visible=left++p::right)
    (bridge : Routine 10 9) (cost : ℕ)
    (resolve : ∀w pre old post xs loc,
      Updated D d a w I dir l r A B es p L pre old post xs loc →
      Snapshot D a.heap w dir l r (RemovalModel.chain d A B pre xs post false) (RemovalModel.chain d A B pre xs post true) I d p L left right loc →
      ∃m : Memory,bridge.Runs ⟨w.regs,w.heap⟩ ⟨m.regs,m.heap⟩ cost w.heap.keys.card ∧
        Repaired w m target_ loc) :
    ∃t loc,(replace bridge d).Runs s t (clock L.length cost (fresh_).length)
      (s.size+2*L.length+(fresh_).length) ∧ Result D s t dir l r A B es I d p L start loc ∧
      OutputOwned s t dir l r A B es := by
  have arg_ : s.reg 0=.ptr (locate es p) := by
    rw [align_ _ (points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp legal.exposed)))]
    exact arg
  obtain ⟨w,pre,old,post,xs,loc,first,size,updated⟩ :=
    call ready same arg_ root packet legal gone away dis initial.1.bases private_
  obtain ⟨snap,stable⟩ :=
    snapshot ready align_ (same ▸ initial.1) (same ▸ initial.2) legal gone away updated cut
  obtain ⟨m,run,repair⟩ := resolve w pre old post xs loc updated snap
  obtain ⟨t,last,done_,owned_,_⟩ := finish_reserve snap legal (absent ready legal gone away) repair
  rw [←same] at size
  change w.heap.keys.card+2=s.size+2*L.length at size
  refine ⟨t,loc,(Routine.seq_runs 0 first (Routine.seq_runs 0 run last)).mono le_rfl (by omega),⟨?_,stable,
    done_.valid,done_.output,⟨_,_,done_.next,done_.packet,same ▸ private_change updated stable⟩,?_⟩,?_⟩
  · rw [done_.size];omega
  · intro i live outside
    rw [same] at live ⊢
    have field := updated.frame i live outside
    have present : i∈w.heap.keys := by
      rw [Finmap.mem_keys,←Finmap.lookup_isSome,field]
      exact Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live)
    suffices off : i∉(target_).visible.map loc from (done_.frame i present off).trans field
    intro hit
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hit
    by_cases h : q∈L
    · rw [←updated.inserts] at h
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
      exact updated.registered _ hc live
    · have member := points_of_ready ready (was (upperVertices_subset _ (mem_upperChain.mp hq)) h)
      obtain ⟨e,he,_,at_⟩ := ready.item member
      rw [updated.stable _ member,←at_] at outside
      exact outside (List.mem_append_right _ (List.mem_map_of_mem he))

  · intro cells ref chain i hi
    by_cases live : i∈s.heap.keys
    · refine .inr ?_
      by_contra outside
      rw [same] at live
      apply owned_ cells ref chain i hi
      rw [Finmap.mem_keys,←Finmap.lookup_isSome,updated.frame i live outside]
      exact Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live)
    · exact .inl live

namespace Zig
open March
variable {x y z q : Point} {edge prior : Option Point} {P Q seen skipped : List Point} {t : Local}

theorem actual_reserved (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (path : Receipt I d p L skipped) (gone : p∉L) :
    ∃t es loc,(replace repair d).Runs s t (440+37*L.length+351*(fresh_).length+300*skipped.length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es := by
  obtain ⟨reg,es,ready,align_⟩ := initial.1.expose
  obtain ⟨_,left,right,cut,plan⟩ := path.resolve_left (fun h => gone h.1)
  obtain ⟨t,loc,run,result⟩ := end_with_ownership initial ready rfl align_ arg root packet legal gone away
    dis private_ cut repair (300+300*((fresh_).length+skipped.length))
    (fun _ _ _ _ _ _ _ snap => repair_runs snap legal (absent ready legal gone away) dis plan)
  rw [clock_closed] at run
  exact ⟨t,es,loc,run.mono (by omega) le_rfl,⟨reg,ready⟩,result⟩

theorem runs_with_reserve (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (path : Receipt I d p L skipped) :
    ∃t es loc,(algorithm d).Runs s t (457+37*L.length+351*(fresh_).length+300*skipped.length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es := by
  obtain ⟨t,es,loc,go,ready,result⟩ := Clip.select_owned
    (budget:=440+37*L.length+351*(fresh_).length+300*skipped.length)
    (idle:=replace repair d) (repair:=repair) initial arg root packet legal (by omega)
    (fun rep lo hi pkt eq => actual_reserved rep lo hi pkt legal away dis private_ path (by simp [eq]))
    (fun rep lo hi pkt gone _ => actual_reserved rep lo hi pkt legal away dis private_ path gone)
  exact ⟨t,es,loc,go.mono (by omega) le_rfl,ready,result⟩

theorem runs_reserved (initial : Stored D dir l r A B I start s.heap)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) :
    ∃skipped t es loc,Receipt I d p L skipped ∧
      (algorithm d).Runs s t (457+37*L.length+351*(fresh_).length+300*skipped.length)
        (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es := by
  obtain ⟨_,_,ready,_⟩ := initial.1.expose
  obtain ⟨skipped,path⟩ := receipt ready legal away dis
  obtain ⟨t,es,loc,go,ok,out⟩ := runs_with_reserve initial arg root packet legal away dis private_ path
  exact ⟨skipped,t,es,loc,path,go,ok,out⟩

end Zig

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
