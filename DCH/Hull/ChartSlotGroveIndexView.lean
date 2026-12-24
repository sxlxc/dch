module

public import DCH.Hull.ChartSlotGroveIndexInstalled
import Mathlib.Tactic

/-! Expose both the current shared-handle directory and its exact set of occupied rows. -/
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

open Merger.Physical.SharedHandle.Alignment (addresses Item locate locate_mem)
open Merger.Physical.SharedHandle.Retained (side_in)
open Wire (SourcesAt)

def CacheView (cache : SourcesAt J I dir) (l r : ℕ) (P Q : List Vertex) (loc : Point → ℕ) :=
  cache.l=l ∧ cache.r=r ∧ cache.a=P ∧ cache.b=Q ∧
    ∀q∈I.points,locate cache.entries q=loc q

theorem source_view (active : Compact.Stored d dir ll rr P Q I loc J) :
    ∃cache : SourcesAt J I dir,CacheView cache ll rr P Q loc := by
  obtain ⟨regs,es,stored,align⟩ := active.1.expose
  have named (q : Point) (hq : q∈I.points) : locate es q=loc q :=
    align q ((map_points active).mpr hq)
  have hidden (q : Point) (hq : q∈I.points) (off : q∉I.visible) :
      Wire.word J (locate es q) 5=some .nil := by
    rw [named _ hq]
    exact active.2 _ hq off
  exact ⟨⟨regs,ll,rr,P,Q,es,stored,hidden⟩,rfl,rfl,rfl,rfl,named⟩

theorem CacheView.rows {cache : SourcesAt J I dir} (view : CacheView cache ll rr P Q loc) :
    i∈cache.rows ↔ Internal dir ll rr P Q I loc i := by
  obtain ⟨rfl,rfl,rfl,rfl,named⟩ := view
  simp only [Wire.SourcesAt.rows,List.mem_append,or_assoc,Internal]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor
  · intro hi
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    obtain ⟨_,valid⟩ := (cache.ready.refs _ he).1
    obtain ⟨b,x,hx,_⟩ := valid.owned
    have side : x∈if b then cache.b else cache.a := by
      rw [←cache.ready.side b]
      exact List.mem_filterMap.mpr ⟨e,he,hx⟩
    have src : x.point∈(cache.a++cache.b).map Merger.Physical.Cell.point :=
      List.mem_map_of_mem (f:=Merger.Physical.Cell.point) (side_in (d:=b) side)
    rw [List.map_append,cache.ready.left,cache.ready.right] at src
    have seen : e.group.primary.point∈I.points := by
      rw [←(valid.rows b x hx).1]
      exact Finset.mem_union.mpr ((List.mem_append.mp src).imp List.mem_toFinset.mpr List.mem_toFinset.mpr)
    exact ⟨_,seen,(named _ seen).symm.trans (locate_mem cache.ready.points he)⟩
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨e,he,_,name⟩ := Wire.handle_mem cache.ready hq
    rw [←named _ hq,name]
    exact List.mem_map_of_mem he

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
