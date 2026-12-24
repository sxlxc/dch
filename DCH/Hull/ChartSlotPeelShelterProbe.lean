module

public import DCH.Hull.ChartSlotPeelShelterInstalled
import Mathlib.Tactic

/-! Decide whether to initialize the merger by reading the second lower public handle. -/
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


open Merger.Physical.SharedHandle.Alignment (locate)
open JoinDelete (inputsAt)

def probeHead : Script 16 9 :=
  ops [.read 8 2 10,.read 10 1 10,.read 10 1 10,.assignment (.clear 11)]
def probeLink : Script 16 9 := ops [.read 10 3 10,.read 10 1 10]
def cold : Comparison 16 := .equal 10 11
def probe : Routine 16 9 :=
  .seq 0 (probeHead.code 0) (.branch cold (.skip ..) (probeLink.code 0))

def tested (s : Store 16 9) (ptr : Word) := (s.put 10 ptr).put 11 .nil
theorem head_runs (pending : Dormant v s.heap w) (curr : s.reg 8=.ptr v.y.addr)
    (split : v.pair.fork.lower=x::X) :
    (probeHead.code 0).Runs s (tested s (head X)) 8 s.size := by
  obtain ⟨front,first,_⟩ := pending.forward
  rw [split] at first
  have thread := pending.lowerLevel.level
  rw [split] at thread
  have nxt : FingerTree.Code.read s.heap x.addr 1=some (head X) := by
    have go := thread.forward.2.1
    cases X <;> exact go
  obtain ⟨e,lk,h⟩ := Option.map_eq_some_iff.mp front
  obtain ⟨f,rd,j⟩ := Option.map_eq_some_iff.mp first
  obtain ⟨r,read_,eq⟩ := Option.map_eq_some_iff.mp nxt
  have act : probeHead.exec s=some (tested s (head X)) := by
    change f 1=.ptr x.addr at j
    simp [probeHead,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,tested,
      curr,lk,h,rd,j,read_,eq]
  exact (probeHead.sound 0 act).1

theorem link_runs (pending : Dormant v s.heap w) (hit : y∈v.pair.fork.lower)
    (prev : Wire.word s.heap (locate v.pair.fork.lowerCache.entries y.point) 1=some lo) :
    (probeLink.code 0).Runs (tested s (.ptr y.addr)) (tested s lo) 4 s.size := by
  have found := lower_fields pending y hit
  obtain ⟨row,lk,eq⟩ := Option.map_eq_some_iff.mp prev
  obtain ⟨r,rd,arg⟩ := Option.map_eq_some_iff.mp found
  have act : probeLink.exec (tested s (.ptr y.addr))=some (tested s lo) := by
    simp [probeLink,ops,Script.exec,Atom.exec,Store.put,tested,lk,eq,rd,arg]
    funext f
    fin_cases f <;> rfl
  exact (probeLink.sound 0 act).1

def pendingCredit (q : Wire.Mounted H J d S T A B i j child leaf root) :=
  if Online q then 0 else 392*(UpperChain (S∪T)).length

theorem probe_runs (record : InstalledPair v.pair)
    (pending : Dormant v s.heap w) (curr : s.reg 8=.ptr v.y.addr) :
    ∃r,probe.Runs s (tested s r) 14 s.size ∧
      ((cold.target (tested s r)=some true ∧
        392*(UpperChain v.lines).length≤pendingCredit v.pair+392) ∨
       (cold.target (tested s r)=some false ∧ Online v.pair)) := by
  have mem := v.middle
  have vis : v.pair.fork.lower.map Merger.Physical.Cell.point=v.before.visible := by
    rw [v.pair.fork.lowerHull.points,Layer.before,JoinDelete.inputsAt_visible]
  have order : v.pair.fork.lower.map Merger.Physical.Cell.point=UpperChain v.lines :=
    v.pair.fork.lowerHull.points
  cases split : v.pair.fork.lower with
  | nil => rw [split] at mem;cases mem
  | cons x xs =>
    have test := head_runs pending curr split
    cases xs with
    | nil =>
      have no : cold.target (tested s .nil)=some true := by simp [cold,Comparison.target,tested,Store.put]
      have go := Routine.branch_runs (P:=.skip ..) (Q:=probeLink.code 0) no (Routine.skip_runs _)
      change (probeHead.code 0).Runs s (tested s .nil) 8 s.size at test
      refine ⟨.nil,(Routine.seq_runs 0 test go).mono (by decide) ?_,.inl ⟨no,?_⟩⟩
      · exact max_le le_rfl (max_le le_rfl le_rfl)
      rw [←order,split];simp
    | cons y ys =>
      have hit : y∈v.pair.fork.lower := by rw [split];simp
      have ready : cold.target (tested s (.ptr y.addr))=some false := by
        simp [cold,Comparison.target,tested,Store.put]
      change (probeHead.code 0).Runs s (tested s (.ptr y.addr)) 8 s.size at test
      have useful : y.point∈v.before.visible := by rw [←vis];exact List.mem_map_of_mem hit
      let loc := locate v.pair.fork.lowerCache.entries
      have saved : Wire.word s.heap (loc y.point) 1=Wire.word H (loc y.point) 1 :=
        pending.records _ (v.pair.private_ (List.mem_append_left _
          (private_addr pending.lower_ready (List.mem_map_of_mem useful)))) _ (.inl (by decide))
      have step (a) (at_ : Wire.word H (loc y.point) 1=some a) :
          probe.Runs s (tested s a) 14 s.size := by
        have go := Routine.branch_runs (P:=.skip ..) ready (link_runs pending hit (saved.trans at_))
        exact (Routine.seq_runs 0 test go).mono (by decide) (max_le le_rfl (max_le le_rfl le_rfl))
      by_cases warm : Online v.pair
      · have links : Merger.Physical.BridgeCode.Doubly H (v.before.visible.map loc) := warm.1.near
        rw [←vis,split,List.map_cons,List.map_cons,List.map_cons,List.map_cons] at links
        have prev := Merger.Physical.BridgeCode.Doubly.guards (pre:=[loc x.point])
          (post:=(ys.map Merger.Physical.Cell.point).map loc) (p:=loc y.point) links
        exact ⟨.ptr (loc x.point),step _ prev.1,.inr ⟨by
          simp [cold,Comparison.target,tested,Store.put],warm⟩⟩
      have prior := record.2.resolve_right warm
      refine ⟨.nil,step _ (prior _ useful),.inl ⟨by simp [cold,Comparison.target,tested,Store.put],?_⟩⟩
      unfold pendingCredit
      rw [ite_eq_right warm]
      exact Nat.le_add_right ..

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
