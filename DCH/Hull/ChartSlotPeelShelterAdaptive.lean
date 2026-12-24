module

public import DCH.Hull.ChartSlotPeelShelterChoose
import Mathlib.Tactic

/-! Adaptive repair charges the initial visible-chain pass at most once per pair. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

local notation "left_" => (v.leftBlock.lines.erase p)
local notation "right_" => (v.rightBlock.lines.erase p)


def adapt : Routine 16 9 := .seq 0 probe (.branch cold climb forecastBranch)
def adaptiveCharge (v : Layer hs ranks d p H) (skip : List Point) :=
  fastCharge v (liable v skip)+pendingCredit v.pair+217

theorem first_scratch (pending : Dormant v s.heap w)
    (curr : s.reg 8=.ptr v.y.addr) (win : Window d p v.chosen.lines v.nodeOf s)
    (active : From v.prior s.heap v.nodeOf p) (old : Old v)
    (run : climb.Runs s c (charge v skipped) c.size) :
    Wire.word c.heap v.child 7=Wire.word H v.child 7 ∧
    Wire.word c.heap v.root 7=Wire.word H v.root 7 := by
  obtain ⟨Z,a,_,init,_,pkt,_,arg,parent,feed⟩ :=
    relay_args pending curr win
      (active _ v.selected_tree.current.thread) old
  obtain ⟨_,b,first,res,_,_⟩ := resolve_runs parent arg pkt feed
  obtain ⟨_,_,_,_,_,_,_,_,edits⟩ := res.edits
  obtain ⟨m,_,last,put⟩ := patch_runs res edits
  obtain ⟨e,links,_,scan,_⟩ := ReturnLinks.code_runs_keep res put
  have issued := Routine.seq_runs 0 init (Routine.seq_runs 0 (Routine.seq_runs 0 first last) links)
  rw [SlotSplice.Scratch.same run issued]
  obtain ⟨bot,top⟩ := patch_scratch res edits last
  have pass (i) (hi : i∈publicNodes v) :
      Wire.word b.heap i 7=Wire.word H i 7 :=
    (active_rows res _ hi 7).trans (res.old.records _ (categories v hi).1 7 (.inl (by decide)))
  exact ⟨(scan.2.2 _ 7 (by decide) (by decide)).trans
      (bot.trans (pass _ (List.mem_append_left _ List.mem_cons_self))),
    (scan.2.2 _ 7 (by decide) (by decide)).trans
      (top.trans (pass _ (List.mem_append_right _ List.mem_cons_self)))⟩


theorem adapt_runs (known : CountPair v s.heap) (record : InstalledPair v.pair) (pending : Dormant v s.heap w)
    (curr : s.reg 8=.ptr v.y.addr) (win : Window d p v.chosen.lines v.nodeOf s)
    (active : From v.prior s.heap v.nodeOf p) (old : Old v) :
    ∃skip c,adapt.Runs s c (adaptiveCharge v skip) c.size ∧ Went v w s c skip ∧
      Wire.word c.heap v.child 7=Wire.word H v.child 7 ∧
      Wire.word c.heap v.root 7=Wire.word H v.root 7 := by
  obtain ⟨r,scan,result⟩ := probe_runs record pending curr
  let a := tested s r
  have sleep : Dormant v a.heap w := pending
  have enter : Window d p v.chosen.lines v.nodeOf a := by
    obtain ⟨pre,xs,post,cn,hu,pts,pr,enm⟩ := win.stored
    exact ⟨win.header,pre,xs,post,cn,hu,pts,pr,enm⟩
  have held := active _ v.selected_tree.current.thread
  have same : a.size=s.size := rfl
  have transfer {skip c} (ret : Went v w a c skip) : Went v w s c skip :=
    ⟨ret.receipt,ret.window,ret.parent,ret.survivors,ret.size,ret.caches,ret.record⟩
  rcases result with ⟨no,price⟩|⟨yes,hot⟩
  · obtain ⟨skip,c,run,ret⟩ := climb_runs sleep curr enter held old
    have kept := first_scratch sleep curr enter active old run
    have go := Routine.branch_runs (Q:=forecastBranch) no run
    refine ⟨skip,c,(Routine.seq_runs 0 scan go).mono ?_ ?_,transfer ret,kept⟩
    · have lim := cold_cost ret.receipt price
      rw [charge,stepCost_exact,adaptiveCharge,fastCharge]
      omega
    exact max_le (same ▸ run.input_size) (max_le run.input_size le_rfl)
  obtain ⟨skip,c,run,ret,kept⟩ := forecastBranch_runs hot sleep curr enter active old known
  have go := Routine.branch_runs (P:=climb) yes run
  refine ⟨skip,c,(Routine.seq_runs 0 scan go).mono ?_ ?_,transfer ret,kept⟩
  · unfold adaptiveCharge;omega
  exact max_le (same ▸ run.input_size) (max_le run.input_size le_rfl)

open RecordFields

theorem adapt_growing : Growing adapt := by
  have skip : Growing (Routine.skip 16 9) := by intro;trivial
  have probe_ : Growing probe := (script_effect true _ _).seq
    (skip.branch (script_effect true _ _) _) _
  exact probe_.seq (climb_growing.branch forecast_growing _) _

variable {D : Rows 9}

theorem adaptive_return (known : CountPair v s.heap) (record : InstalledPair v.pair) (pending : Dormant v s.heap w)
    (curr : s.reg 8=.ptr v.y.addr) (win : Window d p v.chosen.lines v.nodeOf s)
    (active : From v.prior s.heap v.nodeOf p)
    (childHull : JoinVisibility.HullList d s.heap (v.chosen.lines.erase p) Z)
    (rows : Thread s.heap v.nodeOf Z) (prior : Extends D s.heap)
    (away : ∀i∈v.pair.issued.ownedRows,i∉D.keys) :
    ∃skip c,adapt.Runs s c (adaptiveCharge v skip) c.size ∧ Went v w s c skip ∧
      ∃q : Wire.Mounted D c.heap d left_ right_ (Left v Z) (Right v Z)
        v.leftNode v.rightNode v.child v.leaf v.root, InstalledPair q ∧ Online q ∧
        (∀i∈q.fork.ownedRows,i∈s.heap.keys → i∈v.pair.issued.ownedRows) ∧
        adaptiveCharge v skip+pendingCredit q≤pendingCredit v.pair+
          2753+376*(packet v.chosen.lines p).length+1183*(packet v.lines p).length+
          320*(liable v skip).length := by
  obtain ⟨skip,c,run,returned,scratch⟩ :=
    adapt_runs known record pending curr win active record.1.current
  obtain ⟨q,index,linked,kept⟩ := returned.update active scratch childHull rows prior away
  refine ⟨_,_,run,returned,q,⟨index,.inr linked⟩,linked,kept,?_⟩
  have paid : pendingCredit q=0 := ite_eq_left linked
  rw [paid,adaptiveCharge,fastCharge]
  omega


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
