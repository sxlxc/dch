module

public import DCH.Unified.Merger.GuardWindowBridge.Ports
public import DCH.Unified.Merger.GuardWindowBridge.Clip
public import DCH.Unified.Merger.GuardWindowBridge.Budget
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Dispatch
open Schedule Queue
open BridgeCode (exclusive)

structure Edit (I : Inputs) (side : Bool) (p : Point) (L : List Point) : Prop where
  legal : I.Legal
  edit : LegalReplace I side p L
  gp : GeneralPosition I.points
  gp' : GeneralPosition (I.replace side p L).points
  dis : exclusive I
  dis' : exclusive (I.replace side p L)

structure Job (I J : Inputs) (a : Damage) where
  xs : List Event
  label : ℕ → Point
  moved : Finset Point
  labels : Labels I J xs label moved a
  base : Rows 10
  pool : Finset Point
  left : Views.Input
  right : Views.Input
  r : Fin 16 → Word
  cur : r 0 = headE xs
  nil : r 8 = .nil
  empty : r 6 = .nil
  off : ∀ e ∈ xs, e.slot ∉ base

variable {I J : Inputs} {a : Damage} {s : Mem} {xs : List Removal.Site} {e : Update.Edit}
    {bs : List Cut.Boundary} {t : Store Front.Width 10}

structure Layout (j : Job I J a) (xs : List Removal.Site) (h : Rows 10) : Prop where
  ownership : ∃ saved f, h = saved ∪ f ∧ saved.Disjoint f ∧
    saved.keys = (Removal.ids (Removal.tape a xs)).toFinset ∧
    Stream f j.base j.pool (Removal.tape a xs) j.xs ∧ Seed.Contains j.base f ∧
    Seed.Contains j.left.base f ∧ Seed.Contains j.right.base f

abbrev Width := Front.Width+ServedWidth
def program := Banks.feed Front.program serve Front.savedHead Ports.saved
def cost (n : ℕ) (rs : List SearchResult) := Front.cost n+476*n+3796+Queue.cost rs
def Job.args (j : Job I J a) := Ports.args j.r j.left j.right

structure Done (j : Job I J a) (qs : List Ticket) (rs : List SearchResult)
    (w : Store ServedWidth 10) : Prop where
  events : Events I J qs (j.label ∘ Ticket.slot) j.moved
  records : qs.map unpack = j.xs.reverse
  rows : ∃ h, Tape h j.base j.pool qs
  result : ∃ f, Output j.left j.right f j.base j.pool qs rs w

variable {side : Bool} {p : Point} {L : List Point}
local notation "K" => I.replace side p L

theorem execute {u : Store Front.Width 10} (j : Job I K a) (edit : Edit I side p L)
    (go : Front.program.Runs u t (Front.cost L.length) s.size)
    (out : Front.Prepared s a xs e bs t) (layout : Layout j xs t.heap)
    (size : Views.size j.left j.right ≤ 2*L.length+52) :
    ∃ (w : Store ServedWidth 10) (qs : List Ticket) (rs : List SearchResult), program.Runs (Banks.store u.reg j.args u.heap)
        (Banks.store t.reg w.reg w.heap) (cost L.length rs) (s.size+4*L.length+64) ∧
      Done j qs rs w ∧ qs.length ≤ 2*L.length+12 ∧
      w.heap.keys.card+(Removal.tape a xs).length =
        t.heap.keys.card+Views.size j.left j.right := by
  obtain ⟨⟨saved,f,heap,sep,keys,src,sub,left,right⟩⟩ := layout
  let v := (⟨j.r,t.heap⟩ : Mem).put 9 (t.reg Front.savedHead)
  obtain ⟨y,qs,build,built,slots,record,events,small,_⟩ :=
    buildTicketsAndRenewViewsRoutine_runs (s:=v) j.left j.right edit.legal edit.edit edit.gp
      edit.gp' edit.dis edit.dis' j.labels src sep heap
      (by simpa [v,Store.put] using out.saved) keys
      (by simp +decide [v,Store.put,j.cur]) (by simp +decide [v,Store.put,j.nil])
      (by simp +decide [v,Store.put,j.empty]) left right size
  have off (q) (m : q ∈ qs) : q.slot ∉ j.base := by
    have mem : q.slot ∈ qs.map Ticket.slot := List.mem_map_of_mem m
    rw [slots,List.mem_map] at mem
    obtain ⟨y',k,eq⟩ := mem
    rw [← eq];exact j.off _ (List.mem_reverse.mp k)
  obtain ⟨w,rs,drain,done⟩ := Dispatch.run build built sub off
  have next : serve.Runs (Store.put ⟨j.args,t.heap⟩ Ports.saved (t.reg Front.savedHead))
      w (476*L.length+3790+3+Queue.cost rs) (t.size+4*L.length+64) := by
    unfold Store.put Job.args
    rw [Ports.forward]
    exact drain
  have le := go.output_size
  refine ⟨w,qs,rs,(Banks.feed_runs Front.savedHead Ports.saved go next).mono
    (by unfold cost;omega) (by omega),⟨events,record,⟨_,built.queue⟩,f,done⟩,small,?_⟩
  obtain ⟨k,g,h,_,dg,dh,_,l,r,_,eq⟩ := done.views
  have hg := (rows_disjoint_union_right.mp dh).1
  have hf := (rows_disjoint_union_right.mp (rows_disjoint_union_right.mp dh).2).2
  have gf := (rows_disjoint_union_right.mp dg).2
  have sep' := rows_disjoint_union_left.mpr (show h.Disjoint f ∧ g.Disjoint f from ⟨hf,gf⟩)
  have nd := out.saved.unique
  unfold Removal.ids at keys
  rw [eq,← Finmap.keys_union,← Finmap.keys_union,rows_union_card sep',rows_union_card hg,
    heap,rows_union_card sep,keys,List.toFinset_card_of_nodup nd,List.length_map,l.count,r.count,
    Views.size]
  omega

end Dispatch

end DCH.Unified.Merger.GuardWindowBridge
