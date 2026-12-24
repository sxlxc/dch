module

public import DCH.Unified.Merger.GuardWindowBridge.Crossings
public import DCH.Unified.Merger.GuardWindowBridge.Locate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Front
open SymbolicApply Cut

abbrev Width := 16+(ApplyRegs+16)
def program := Banks.join locate (Banks.join applyShortcutsRoutine splitPatchCrossingsRoutine 8)
  (Banks.right ApplyRegs 16 8)
def cost (n : ℕ) := applyLinearConst*(n+3)+12*n+1770

structure Patch (e : Update.Edit) (bs : List Cut.Boundary) (z : Word) (L : List Point) where
  pool : Finset Point
  y : Fin ApplyRegs → Word
  x : Fin 16 → Word
  order : e.patch.Pairwise (fun a b => a.2.pt.1 < b.2.pt.1)
  ord : bs.Pairwise (fun a b => a.x ≤ b.x)
  unique : (bs.map Cut.Boundary.addr).Nodup
  dis : List.Disjoint (bs.map Cut.Boundary.addr) (e.patch.map Prod.fst)
  cur : x 0 = patchNextWord e.patch
  site : x 1 = first z bs
  last : x 3 = z
  nil : x 8 = .nil
  length : e.patch.length ≤ L.length+2

variable {s : Mem} {a : Damage} {xs : List Removal.Site} {e : Update.Edit}
    {bs : List Cut.Boundary} {z : Word} {L : List Point}

def Patch.reg (p : Patch e bs z L) := (Banks.store p.y p.x ∅).reg
def savedHead := Fin.castAdd (ApplyRegs+16) (6 : Fin 16)

structure Prepared (s : Mem) (a : Damage) (xs : List Removal.Site) (e : Update.Edit)
    (bs : List Cut.Boundary) (t : Store Width 10) : Prop where
  inventory : t.heap.keys =
    ((s.heap.keys \ ((Removal.picked a xs).map Removal.Bridge.addr).toFinset) \
      (discarded e).toList.toFinset) \ e.retired.toFinset
  saved : Saved.Snapshot a t.heap (t.reg savedHead) (Removal.tape a xs)
  prior : ∃ u, Removed s a xs u ∧ ∀ᶠ param in levels, Update.Applied e u.heap t.heap param
  edges : ∀ b ∈ bs, ∃ r, t.heap.lookup b.addr = some r ∧
    r 7 = patchNextWord (rest b.x e.patch) ∧
    ∀ i j, (r 6 = .ptr i ∧ r 7 = .ptr j) ↔ Crossing.SpansEdge e.patch b.x i j

structure Compatible (u : Mem) (a : Damage) (xs : List Removal.Site)
    (p : Patch e bs z L) : Prop where
  ready : e.Ready p.pool ⟨p.y,u.heap⟩
  path : Path (e.heap u.heap) z bs
  apart : ∀ d ∈ Removal.tape a xs, d.row ∉ bs.map Cut.Boundary.addr ∧
    (e.heap u.heap).lookup d.row = u.heap.lookup d.row ∧ d.origin.addr ∈ e.heap u.heap

theorem run (src : Source s a xs) (p : Patch e bs src.stop L)
    (same : bs.map Cut.Boundary.addr = xs.map Removal.Site.addr)
    (input : ∀ u, locate.Runs s u 1140 s.size → Removed s a xs u → Compatible u a xs p) :
    ∃ t, program.Runs (Banks.store s.reg p.reg s.heap) t (cost L.length) s.size ∧
      Prepared s a xs e bs t := by
  obtain ⟨u,go,rm⟩ := located src
  obtain ⟨ready,path,off⟩ := input u go rm
  let m : Store ApplyRegs 10 := ⟨p.y,u.heap⟩
  obtain ⟨v,app,eq,geom⟩ := applyShortcutsRoutine_sound p.pool m e.patch e.c0 e.c1 e.c2
    e.retired e.hdr ready.points ready.candidates ready.first ready.old ready.header ready.left
    ready.mid ready.right ready.rows ready.unique ready.owns ready.dis ready.away ready.outside ready.bound
  change v.heap = e.heap u.heap at eq
  rw [eq] at geom
  have small : bs.length ≤ 24 := by
    have len := congrArg List.length same
    simpa using (show (bs.map Cut.Boundary.addr).length ≤ 24 by rw [len,List.length_map];exact src.short)
  obtain ⟨w,cut,keys,_,_,frame,marks,applied⟩ :=
    splitPatchCrossingsRoutine_runs (s:=⟨p.x,e.heap u.heap⟩) (initial:=u.heap)
      ready.roof p.order path p.ord p.unique p.dis p.cur p.site p.last p.nil small p.length geom
  change w.heap.keys = (e.heap u.heap).keys at keys
  have part : splitPatchCrossingsRoutine.Runs ⟨p.x,v.heap⟩ w (12*L.length+627) v.size := by
    rw [Store.size,eq];exact cut
  have seq := Banks.runs (Banks.right ApplyRegs 16 8) go (Banks.runs 8 app part)
  have pay := Nat.mul_le_mul_left applyLinearConst
    (show e.patch.length+1 ≤ L.length+3 by have := p.length;omega)
  have snap := rm.snap
  have size : v.size ≤ u.size := app.output_size
  refine ⟨_,seq.mono (by unfold cost;omega) (max_le le_rfl (max_le go.output_size
    (size.trans go.output_size))),?_,?_,⟨u,rm,applied⟩,?_⟩
  · change w.heap.keys = _
    rw [keys,Update.Edit.heap,applyResultHeap,clipRoofHeap_keys,retireCenterHeap_keys,
      patchMarkedHeap_keys,rm.keys];rfl
  · rw [savedHead,Banks.left_reg]
    refine ⟨snap.rows.change (fun d h => (frame _ (off d h).1).trans (off d h).2.1),
      snap.unique,snap.pairs,snap.distinct,?_⟩
    intro d h
    exact ⟨Finmap.mem_keys.mp (keys.symm ▸ Finmap.mem_keys.mpr (off d h).2.2),(snap.sources d h).2⟩
  intro b h
  obtain ⟨r,lk,k,x,_⟩ := marks b h
  exact ⟨r,lk,k,x⟩

end Front

end DCH.Unified.Merger.GuardWindowBridge
