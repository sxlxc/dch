module

public import DCH.Hull.ChartSlotPeelPostorderLoop
public import DCH.Hull.ChartSlotPeelMintPair
public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! A single postfix stream on six-word rows builds arbitrarily deep primary trees.
Each entry uses its last three words for the result pointer, the stack link and the base handle. -/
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

open Parametric
open Outer (Block)


variable {L D : Rows 9} {n : ℕ} {out prior : Block rep} {z : Vertex}
  {Sound : Rows 9 → Rows 9 → Finset Point → Prop}


variable {l : Block rep}
open JoinDelete.Physical.JoinFork (extends_mem)
variable {work : ℕ} {xs : List (Finset Point)}

open Descent (Machine Untouched marker Search)
open Lift (Kept)
open SingletonEdit.Join (potential)
variable {src dst end_ : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {e : Destination hs ranks d p K}

open Upward (reports)

open Upward (price prepaid activation)
open JoinDelete.ReplyPath (remaining credit balance)
variable {coins : ℕ} {a₁ a₂ : ExtractorMove.Mem}

open JoinDelete.ReplyPath (credit)
variable {funds held leftCash rightCash reserve : ℕ}

open Peeling
variable {r : Block rep} {src_ dst_ : Lift.Host 16}
local notation "indexJoin" => Prepare.Operand.Index.join

variable {a₀ b₀ : LinkedState hs ranks d frame node}

namespace Postorder
open Descent (Fragment Program)
open Cleanup (frame_read)
variable {p q : Point} {ps qs : List Point} {fr : Rows 6}
  {row : Slot.Row} {tail prev : Word} {peak cost len level : ℕ}
structure Retains (frame fr : Rows 6) (U : Finset ℕ) : Prop where
  off : ∀i∉U,fr.lookup i=frame.lookup i
  same : fr.keys=frame.keys

theorem reframe (ok : Descent.Ready src H mate m frame)
    (hit : frame.lookup i=some row) (z : Slot.Row)
    (part : dst.heap=src.heap.insert i z) (release : dst.reg 25=src.reg 25) :
    Descent.Ready dst H mate m (frame.insert i z) ∧ Retains frame (frame.insert i z) {i} := by
  have live := Finmap.mem_of_lookup_eq_some hit
  have dis : m.Disjoint (frame.insert i z) := by
    intro a ha hi
    rcases Finmap.mem_insert.mp hi with rfl|h
    · exact ok.dis _ ha live
    exact ok.dis _ ha h
  refine ⟨⟨?_,dis,ok.packed_,release.symm ▸ ok.release⟩,?_,?_⟩
  · rw [part,ok.heap]
    apply Finmap.ext_lookup;intro a
    by_cases h : a=i
    · subst a;rw [Finmap.lookup_union_right (fun ha => ok.dis _ ha live)];simp
    rw [Finmap.lookup_insert_of_ne _ h]
    by_cases g : a∈m
    · rw [Finmap.lookup_union_left g,Finmap.lookup_union_left g]
    rw [Finmap.lookup_union_right g,Finmap.lookup_union_right g,Finmap.lookup_insert_of_ne _ h]
  · intro a ha
    exact Finmap.lookup_insert_of_ne _ (by simpa using ha)
  ext a
  simp [Finmap.mem_keys,Finmap.mem_insert]
  grind

structure Control (s : Machine) (pos prev : Word) : Prop where
  command : s.reg 27=pos
  stack : s.reg 28=prev
  zero : s.reg 29=.nil

def saved (s : Machine) (i node : ℕ) (r : Slot.Row) :=
  let h := s.heap.insert i (stamp r node (s.reg 28) (s.reg 3))
  let u := {s with heap:=h}
  ((u.put 28 (.ptr i)).put 27 (r 2)).put 29 .nil

theorem commit_runs (ok : Descent.Ready src H mate m frame)
    {x y : Word} (entry : Entry frame i x y tail) (current : src.reg 27=.ptr i)
    (root : src.reg 4=.ptr node) :
    ∃u k,(commit.code 0).Runs src u 12 src.size ∧ u.size=src.size ∧
      Descent.Ready u H mate m k ∧ Retains frame k {i} ∧
      Top k i node (src.reg 28) (src.reg 3) ∧ Control u tail (.ptr i) ∧ u.reg 4=.ptr node := by
  obtain ⟨r,hit,_,_,nxt⟩ := entry.read
  have ev : commit.exec src=some (saved src i node r) := by
    simp [commit,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,current,
      frame_read ok hit,root,saved,stamp]
  obtain ⟨run,size⟩ := commit.sound 0 ev
  obtain ⟨ready_,ret⟩ := reframe (dst:=saved src i node r) ok hit
    (stamp r node (src.reg 28) (src.reg 3)) rfl rfl
  exact ⟨_,_,run,size,ready_,ret,⟨_,Finmap.lookup_insert _,rfl,rfl,rfl⟩,
    ⟨nxt,rfl,rfl⟩,root⟩


end Postorder
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
