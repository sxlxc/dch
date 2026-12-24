module

public import DCH.Incremental.BaseQueries
import Mathlib.Tactic

/-! A resident chart's persistent data independently of the caller's
scratch registers. Its three stored roots suffice to restore every entry
invariant for an update or query. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.ResidentBase
open PointerMachine HeapFrame
open InputRows (Cell Mem)
open scoped Classical

structure Image where
  inputs : List Cell
  chart : Chart

def Image.points (v : Image) := InputRows.points v.inputs
def Image.rows (v : Image) := footprint v.inputs v.chart
def Image.credit (v : Image) := v.chart.credit v.points
def Image.compact (v : Image) := v.chart.rows.length≤6*v.inputs.length
def Image.root (v : Image) := Columns.TreeMachine.root v.chart.tree
def Image.head (v : Image) := Arena.front v.chart.rows .nil
def Image.list (v : Image) := InputRows.front v.inputs

structure Stored (h : Rows 6) (v : Image) : Prop where
  input : InputRows.ListRep h v.inputs
  index : TrackedChain.Index h v.chart.rows v.chart.ids v.chart.read v.chart.tree
  geometry : Rep (Columns.TreeMachine.contents v.chart.read v.chart.tree) v.points
  apart : Disjoint (InputRows.names v.inputs) v.chart.rows.toFinset
  compact : v.compact

theorem BaseAt.stored {s : Mem} {xs c} (ok : BaseAt s xs c) (compact : c.rows.length≤6*xs.length) :
    Stored s.heap ⟨xs,c⟩ := ⟨ok.list,ok.chart.index,ok.chart.geometry,ok.apart,compact⟩

theorem Stored.restore {s : Mem} {v} (ok : Stored s.heap v) (root : s.reg 0=v.root) (head : s.reg 26=v.head)
    (zero : s.reg 29=.nil) (list : s.reg 30=v.list) : BaseAt s v.inputs v.chart :=
  ⟨ok.input,list,⟨ok.index,ok.geometry,root,head,zero⟩,ok.apart⟩

theorem Stored.mono {h k v} (ok : Stored h v) (rows : ∀i∈v.rows,k.lookup i=h.lookup i) : Stored k v :=
  ⟨ok.input.mono (fun i hi => rows i (Finset.mem_union_left _ hi)),
    ok.index.mono (fun i hi => rows i (Finset.mem_union_right _ (List.mem_toFinset.mpr hi))),ok.geometry,ok.apart,ok.compact⟩

theorem Stored.live {h v} (ok : Stored h v) : v.rows⊆h.keys := Finset.union_subset ok.input.cells.live ok.index.managed.live

theorem Stored.space {h v} (ok : Stored h v) : v.rows.card≤7*v.points.card := by
  have names : (InputRows.names v.inputs).card=v.inputs.length := by simp [InputRows.names,List.toFinset_card_of_nodup ok.input.unique]
  rw [Image.rows,footprint,Finset.card_union_of_disjoint ok.apart,names,List.toFinset_card_of_nodup ok.index.managed.nodup,Image.points,points_card ok.input]
  have bound := ok.compact;unfold Image.compact at bound;omega

def emptyImage : Image := ⟨[],emptyChart⟩
theorem Stored.empty (h : Rows 6) : Stored h emptyImage :=
  ⟨InputRows.ListRep.nil _,TrackedChain.Index.empty ..,empty_geometry,by simp [emptyImage],by simp [Image.compact,emptyImage,emptyChart]⟩

end DCH.Incremental.ResidentBase
