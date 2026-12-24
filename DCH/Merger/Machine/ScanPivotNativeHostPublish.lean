module

public import DCH.Merger.Machine.ScanPivotNativeHostJoin
import Mathlib.Tactic

/-! The merged sweep and publication routine returns a complete compact representation including every physical backlink. -/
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

theorem Stamped.outside (act : Stamped h k J name loc arc)
    (i : ℕ) (live : i∈h.keys) (off : i∉arc.map loc) : k.lookup i=h.lookup i := by
  obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live))
  have key : i∈k.keys := act.writes.size ▸ live
  obtain ⟨u,here⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp key))
  have same (f : Fin 9) : FingerTree.Code.read k i f=FingerTree.Code.read h i f := by
    by_cases h : f=7
    · subst f;exact act.off _ off
    exact act.writes.frame _ _ h
  have eq : u=row := funext fun f => by simpa [FingerTree.Code.read,here,lk] using same f
  rw [here,lk,eq]

def publish : Routine 10 9 := .seq 0 run Compact.deliver

def Retains (h : Storage) (I J : Inputs) (name loc : Point → ℕ) : Prop :=
  ∀q∈I.visible,q∈J.visible → FingerTree.Code.read h (loc q) 7=some (.ptr (name q))

theorem publish_runs (snap : Snapshot D h w dir l r A B I d p L left right loc)
    (legal : LegalReplace I d p L) (missing : p∉(target_).points) (dis : exclusive target_)
    (end_ : w.regs 7=.ptr stop) (slot : w.regs 6=nextAt ((fresh_).map name) (.ptr stop))
    (stream : Stream w.heap name loc stop fresh_)
    (retains : Retains w.heap I target_ name loc) :
    ∃t,publish.Runs ⟨w.regs,w.heap⟩ t (86*(fresh_).length+93)
      (w.heap.keys.card+(fresh_).length) ∧
      Compact.Done D dir l r A B I target_ loc w t ∧ Back t.heap name loc (target_).visible ∧
      ∀xs : List Cell,t.reg 0=head xs → Chain t.heap 1 xs → ∀i∈xs.map Cell.addr,i∉w.heap.keys := by
  obtain ⟨k,m,go,act,repair⟩ := execute snap legal missing dis end_ slot stream
  have post_ := act.writes.snapshot snap
  obtain ⟨t,last,done_,reserved,kept⟩ := finish_reserve post_ legal missing repair
  change deliver.Runs _ _ _ (k.keys.card+_) at last
  rw [act.writes.size] at last
  have same : k.keys=w.heap.keys := act.writes.size
  refine ⟨t,(Routine.seq_runs 0 go last).mono ?_ (by omega),
    ⟨?_,done_.next,done_.valid,done_.output,done_.packet,?_⟩,?_,?_⟩
  · have cost := clock_closed 0 0 (fresh_).length
    unfold Compact.clock at cost
    omega
  · rw [done_.size];exact congrArg (·+(fresh_).length) (congrArg Finset.card same)
  · intro i live off
    have away : i∉(fresh_).map loc := by
      intro hit
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hit
      exact off (List.mem_map_of_mem (List.mem_filter.mp hq).1)
    exact (done_.frame _ (show i∈k.keys by rwa [same]) off).trans (act.outside _ live away)
  · intro q hq
    apply kept
    by_cases hit : q∈fresh_
    · exact act.set _ hit
    have old : q∈I.visible := by
      by_contra absent
      exact hit (List.mem_filter.mpr ⟨hq,decide_eq_true absent⟩)
    have off : loc q∉(fresh_).map loc := by
      intro has
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp has
      have same_ := snap.staged.unique _ (snap.staged.mem_visible (List.mem_filter.mp hx).1) _
        (snap.staged.mem_visible hq) eq
      exact hit (same_ ▸ hx)
    exact (act.off _ off).trans (retains q old hq)
  · intro xs hx chain i hi
    rw [←same];exact reserved _ hx chain i hi

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
