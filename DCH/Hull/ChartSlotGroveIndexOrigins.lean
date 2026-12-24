module

public import DCH.Hull.ChartSlotGroveIndexReissue
import Mathlib.Tactic

/-! Every retained and newly issued occurrence is separated from the headers and the two source caches. -/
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

open Merger.Physical (Cell)

theorem distinct_levels (one : OverLevel J i A) (two : OverLevel J j B)
    (ne : i≠j) : (A.map Cell.addr).Disjoint (B.map Cell.addr) := by
  intro k hk hit
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
  obtain ⟨y,hy,name⟩ := List.mem_map.mp hit
  have eq := (two.2 y hy).1.level
  rw [name] at eq
  exact ne (Word.ptr.inj (Option.some.inj ((one.2 _ hx).1.level.symm.trans eq)))

variable {lo up : Point → ℕ} {pre post lhs rhs : List Vertex}
  (res : Resolved v w s u skipped) (put : Patched v w s u t X Y lo up pre post lhs rhs K)
  (scan : Scanned t.heap c.heap (X++Y))

include put

theorem row_origin
    (hi : i∈((pre++X++post)++(lhs++Y++rhs)).map Cell.addr) :
    i∈(v.pair.fork.lower++v.pair.fork.upper).map Cell.addr ∨ i∈(X++Y).map Cell.addr := by
  simp only [List.map_append,List.mem_append] at hi ⊢
  have lo := put.input.bottom
  have up := put.input.top
  rw [lo,up]
  simp only [List.map_append,List.map_cons,List.mem_append,List.mem_cons]
  tauto

include res in
theorem header_clear : [v.root,v.child,v.leaf].Disjoint
    (((pre++X++post)++(lhs++Y++rhs)).map Cell.addr) := by
  intro i hi member
  rcases row_origin put member with old|fresh
  · exact v.pair.fork.headerApart hi old
  have protected_ : shield v s i :=
    ⟨pending_live res.old (v.pair.header hi),header_private v hi⟩
  rw [List.map_append] at fresh
  exact put.input.returned.fresh i protected_ fresh

theorem cache_clear
    (saved : Caches v s.heap c.heap X Y A B P Q U V loc name)
    (owned : bottomRows v P Q loc i ∨ topRows v U V name i) :
    i∉((pre++X++post)++(lhs++Y++rhs)).map Cell.addr := by
  intro hi
  obtain ⟨off,sep⟩ := saved.reserved _ owned
  rcases row_origin put hi with old|h
  · apply off
    rw [List.map_append] at old
    exact (List.mem_append.mp old).elim
      (fun h => List.mem_append_left _ (.tail _ h))
      (fun h => List.mem_append_right _ (.tail _ h))
  exact sep h

theorem slot_origin (live : i∈s.heap.keys)
    (hi : i∈((pre++X++post)++(lhs++Y++rhs)).map Cell.addr) : i∈v.pair.issued.ownedRows := by
  rcases row_origin put hi with old|fresh
  · exact List.mem_append_right _ old
  by_cases group : i∈sleeping v
  · exact v.pair.private_ group
  rw [List.map_append] at fresh
  exact False.elim (put.input.returned.fresh _ ⟨live,group⟩ fresh)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
