module

public import DCH.Hull.ChartSlotGroveBothReports
import Mathlib.Tactic

/-! The two returned packets can splice into their respective occurrence lists in sequence. Each preserves the other counted thread. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ}


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

open SingletonEdit.Upper (side)
open JoinDelete.Physical.ReplyCopy (Passed)
variable {b : Store 16 9} {name : Point → ℕ}

local notation "report_" => (packet v.lines p)
local notation "input_" => (packet v.chosen.lines p)

open SingletonEdit (Counted)
open SingletonEdit.Upper (scope)
open SingletonEdit.Patch (Installed)
open Merger.Physical.SourceSplice (build_chain Chain.hasPayload firstWord ptr headAddr)
open Merger.Physical.SharedHandle (base_copy)

variable {pre post Xs Ys : List Merger.Physical.Cell} {ls : List Point}

open SingletonEdit.Patch (program program_runs)
open Merger.Physical.BridgeCode (Script Atom ops)

structure Edits (v : Layer hs ranks d p H) (w : Word) (s u : Store 16 9)
    (X Y : List Merger.Physical.Cell) (loc name : Point → ℕ)
    (A B C D : List Merger.Physical.Cell) : Prop where
  returned : Reports v w s u X Y loc name
  bottom : v.pair.fork.lower=A++v.y::B
  top : v.pair.fork.upper=C++v.x::D
  first : SingletonEdit.Counted u.heap v.child (A++v.y::B)
  second : SingletonEdit.Counted u.heap v.root (C++v.x::D)
  disjoint₁ : (X.map Merger.Physical.Cell.addr).Disjoint (scope v.child (A++v.y::B))
  disjoint₂ : (Y.map Merger.Physical.Cell.addr).Disjoint (scope v.root (C++v.x::D))
  separate : (scope v.child (A++v.y::B)++X.map Merger.Physical.Cell.addr).Disjoint
    (scope v.root (C++v.x::D)++Y.map Merger.Physical.Cell.addr)

variable {Y E F : List Merger.Physical.Cell}

theorem Resolved.edits (res : Resolved v w s u skipped) :
    ∃X Y loc name A B E F,Edits v w s u X Y loc name A B E F := by
  obtain ⟨X,Y,loc,name,parts⟩ := res.reports
  obtain ⟨A,B,first⟩ := List.append_of_mem v.middle
  obtain ⟨E,F,second⟩ := List.append_of_mem v.top
  obtain ⟨src,dst⟩ := res.levels
  have safe (i : ℕ) (hi : i∈publicNodes v) := parts.fresh i (shield_prior res.old hi)
  refine ⟨X,Y,loc,name,A,B,E,F,parts,first,second,first ▸ src,second ▸ dst,?_,?_,?_⟩
  · rw [←first]
    exact fun i a b => safe i (List.mem_append_left _ b) (List.mem_append_left _ a)
  · rw [←second]
    exact fun i a b => safe i (List.mem_append_right _ b) (List.mem_append_right _ a)
  rw [←first,←second]
  intro i a b
  rcases List.mem_append.mp a with a|a <;> rcases List.mem_append.mp b with b|b
  · exact disjoint_public v a b
  · exact safe i (List.mem_append_left _ a) (List.mem_append_right _ b)
  · exact safe i (List.mem_append_right _ b) (List.mem_append_left _ a)
  · exact parts.apart a b

theorem Edits.second_ready (parts : Edits v w s u X Y loc name A B E F)
    (pass : Installed u.heap K v.child A B X v.y) :
    SingletonEdit.Counted K v.root (E++v.x::F) ∧ Piece d K report_ (u.reg 0) Y name := by
  have read_ {i} (inside : i∈scope v.root (E++v.x::F)++Y.map Merger.Physical.Cell.addr) :
      ∀f,Wire.word K i f=Wire.word u.heap i f :=
    pass.away i (fun m => parts.separate (List.mem_append_left _ m) inside)
      (fun m => parts.separate (List.mem_append_right _ m) inside)
  have kept {Z : List Merger.Physical.Cell} (chain : Merger.Physical.Chain u.heap 1 Z) (z) (hz : z∈Z) :=
    pass.base parts.first.chain parts.returned.low.chain
      (Merger.Physical.SourceSplice.Chain.hasPayload chain hz).2
  exact ⟨copy_level parts.second (fun _ hi => read_ (List.mem_append_left _ hi))
    (kept parts.second.chain.cells),
    parts.returned.high.move (fun _ hi => read_ (List.mem_append_right _ hi))
      (kept parts.returned.high.chain)⟩

theorem Edits.lower_ready (parts : Edits v w s u X Y loc name A B E F)
    (first : Installed u.heap K v.child A B X v.y)
    (last : Installed K J v.root E F Y v.x) :
    SingletonEdit.Counted J v.child (A++X++B) := by
  have sub {i} (hi : i∈scope v.child (A++X++B)) :
      i∈scope v.child (A++v.y::B)++X.map Merger.Physical.Cell.addr := by
    simp only [scope,List.map_append,List.map_cons,List.mem_append,List.mem_cons] at hi ⊢
    tauto
  have high := (parts.second_ready first).2
  refine copy_level ⟨first.thread,first.count⟩ (fun i hi => last.away i
    (fun m => parts.separate (sub hi) (List.mem_append_left _ m))
    (fun m => parts.separate (sub hi) (List.mem_append_right _ m))) ?_
  intro x hx
  exact last.base (parts.second_ready first).1.chain high.chain
    (Merger.Physical.SourceSplice.Chain.hasPayload first.thread.cells hx).2

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
