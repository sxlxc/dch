module
public import DCH.Unified.Merger.DisjointCoreBack.Endpoint
public import DCH.Unified.Merger.DisjointCoreBack.ReindexLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open DisjointCoreCreate Archive Anchor

structure Segment where
  root : ℕ
  pre : Option ℕ
  post : Option ℕ
  fresh : List SiteData
  updates : List Reindex.Update

def Segment.ends (z : Segment) : Ends :=
  ⟨z.root,z.pre,z.post,firstId z.fresh,(z.fresh.map SiteData.addr).getLast?⟩

def Segment.args (z : Segment) := Function.update (fun _ : Fin 16 => Word.nil) 0 (top z.fresh)
def Segment.input (z : Segment) := (Banks.store z.args z.ends.regs ∅).reg
def Segment.result (z : Segment) (field : Fin 10) (h : Heap) :=
  z.ends.patch field (applyAll (Reindex.apply h z.updates) (batch z.fresh))

def bindSites (field : Fin 10) := Banks.join (Routine.seq 8 Reindex.scan scan) (Ends.routine field) 8
def spliceSitesCoreRoutine := Banks.join (bindSites 4) (bindSites 5) (Fin.castAdd 16 8)

variable {z l r : Segment} {h : Heap}

structure Segment.Ready (z : Segment) (h : Heap) : Prop where
  slots : Reindex.Path h z.fresh z.updates
  path : Anchor.Path (Reindex.apply h z.updates) z.fresh
  links : z.ends.Ready h

theorem Segment.domain (z : Segment) (field : Fin 10) (h : Heap) :
    (z.result field h).keys = h.keys := by rw [result,Ends.keys,Anchor.keys,Reindex.keys]

theorem bindSites_runs (field : Fin 10) (a : z.Ready h) :
    ∃ u, (bindSites field).Runs ⟨z.input,h⟩ u (173*z.fresh.length+25) h.keys.card ∧
      u.heap = z.result field h := by
  obtain ⟨x,one,hp,_,_⟩ := Reindex.scan_runs (s:=⟨z.args,h⟩) a.slots rfl rfl
  obtain ⟨two,eq₀⟩ := Anchor.scan_runs x z.fresh
  let y := x
  have go : (Routine.seq 8 Reindex.scan Anchor.scan).Runs ⟨z.args,h⟩ y
      (173*z.fresh.length+10) h.keys.card :=
    (Routine.seq_runs 8 one two).mono (by omega) (max_le le_rfl one.output_size)
  have eq : y.heap = applyAll (Reindex.apply h z.updates) (batch z.fresh) :=
    eq₀.trans (congrArg (fun g => applyAll g (batch z.fresh)) hp)
  have dom : y.heap.keys = h.keys := by rw [eq,Anchor.keys,Reindex.keys]
  have links : z.ends.Ready y.heap := by
    exact (show z.ends.Ready y.heap from
      ⟨by simpa only [Live,dom] using a.links.pre,by simpa only [Live,dom] using a.links.post,
      by simpa only [Live,dom] using a.links.first,by simpa only [Live,dom] using a.links.last,
      by rw [dom];exact a.links.root⟩)
  have run := Ends.runs field links
  rw [dom] at run
  exact ⟨_,(Banks.runs 8 go run).mono le_rfl (max_le le_rfl le_rfl),
    congrArg (z.ends.patch field) eq⟩

def siteArgs (l r : Segment) := (Banks.store l.input r.input ∅).reg
def siteHeap (l r : Segment) (h : Heap) := r.result 5 (l.result 4 h)

theorem spliceSitesCoreRoutine_runs (left : l.Ready h) (right : r.Ready (l.result 4 h)) :
    ∃ t, spliceSitesCoreRoutine.Runs ⟨siteArgs l r,h⟩ t
      (173*(l.fresh.length+r.fresh.length)+51) h.keys.card ∧
      t.heap = siteHeap l r h ∧ t.heap.keys = h.keys := by
  obtain ⟨u,go,eq⟩ := bindSites_runs 4 left
  rw [← eq] at right
  obtain ⟨t,run,out⟩ := bindSites_runs 5 right
  have dom : u.heap.keys = h.keys := by rw [eq,Segment.domain]
  rw [dom] at run
  exact ⟨_,(Banks.runs (Fin.castAdd 16 8) go run).mono (by omega) (max_le le_rfl le_rfl),
    out.trans (congrArg (r.result 5) eq),by change t.heap.keys = _;rw [out,Segment.domain,dom]⟩

end DCH.Unified.Merger.DisjointCoreBack
