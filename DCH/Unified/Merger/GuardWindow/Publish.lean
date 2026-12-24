module

public import DCH.Unified.Merger.GuardWindow.Double
public import DCH.Unified.Merger.PhysMergerWindow.Publish
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

open PhysMergerWindow
open Arena (front back)

structure Publication (d : Directory) (I J : Inputs) (loc : LocatorTable) where
  shell : Rows 10
  roof : Rows 10
  frame : Rows 10
  ids : List ℕ
  ports : Fin 16 → Word
  pre : List Point
  post : List Point
  cs : List Cell
  arc : Hull.Exposed d I J loc pre post cs shell
  inj : Set.InjOn d.base (↑J.points : Set Point)
  dis : shell.Disjoint frame
  sep : roof.Disjoint (shell ∪ frame)
  keys : roof.keys = ids.toFinset
  nd : ids.Nodup
  path : Spine 4 roof (ports 2) ids
  prev : ports 10 = back (pre.map loc.locate) .nil
  cur : ports 0 = head cs
  after : ports 12 = front (post.map loc.locate) .nil

def publish : CertRefine.Program := .seq 8 (freeSpine 4 2 3 8) Hull.publish

variable {d : Directory} {I J : Inputs} {loc : LocatorTable} (p : Publication d I J loc)

def Publication.rest := p.roof ∪ (p.shell ∪ p.frame)
def Publication.next := Update.nextTable I J loc p.cs
def Publication.cost := 7*p.ids.length+4+(49*(I.report J).length+26)

structure Published (p : Publication d I J loc) (extra : Rows 10)
    (h : Rows 10) (w : Word) (ads : List ℕ) : Prop where
  isolated : ∃ g out, h = g ∪ out ∪ (p.frame ∪ extra) ∧ g.Disjoint (p.frame ∪ extra) ∧
    out.Disjoint (p.frame ∪ extra) ∧ g.Disjoint out ∧
    out.keys = ads.toFinset ∧ ads.Nodup ∧ ads.length = (I.report J).length ∧
    Update.Shells d g p.next J ∧ DirectLinks.DLL g 8 9 .nil (J.visible.map p.next.locate) ∧
    Hull.Edit p.shell g (J.visible.map p.next.locate)
  packet : ReportPacket10 d h p.next w (I.report J) ads
  valid : p.next.Valid J
  stable : ∀ q ∈ I.visible, q ∈ J.visible → p.next.locate q = loc.locate q

theorem publish_runs {h extra : Rows 10} (heap : h = extra ∪ p.rest)
    (sep : extra.Disjoint p.rest) :
    ∃ t ads, publish.Runs ⟨p.ports,h⟩ t p.cost (h.keys.card+2*(I.report J).length) ∧
      Published p extra t.heap (t.reg 0) ads := by
  rw [heap,rows_union_comm sep,Publication.rest,rows_union_assoc,rows_union_assoc]
  obtain ⟨dr,d⟩ := rows_disjoint_union_right.mp sep
  obtain ⟨ds,_⟩ := rows_disjoint_union_right.mp d
  have gap := rows_disjoint_union_right.mpr ⟨p.sep,rows_disjoint_comm dr⟩
  rw [rows_union_assoc] at gap
  obtain ⟨u,free,eq,_,_,keep⟩ := freeSpine_runs (s:=⟨p.ports,_⟩) 4 2 3 8
    (by decide) (by decide) (by decide) rfl gap p.keys p.nd p.path
  obtain ⟨t,g,out,ads,go,ht,dg,df,apart,k,nd,len,_,pkt,valid,same,sh,dll,edit⟩ :=
    Hull.publish_runs p.arc p.inj eq (rows_disjoint_union_right.mpr ⟨p.dis,rows_disjoint_comm ds⟩)
      ((keep 10 (by decide) (by decide) (by decide)).trans p.prev)
      ((keep 0 (by decide) (by decide) (by decide)).trans p.cur)
      ((keep 12 (by decide) (by decide) (by decide)).trans p.after)
  have le := free.output_size
  exact ⟨t,ads,(Routine.seq_runs 8 free go).mono (by unfold Publication.cost;omega)
    (max_le (Nat.le_add_right ..) (Nat.add_le_add_right le _)),
    ⟨g,out,ht,dg,df,apart,k,nd,len,sh,dll,edit⟩,pkt,valid,same⟩

end DCH.Unified.Merger.GuardWindow
