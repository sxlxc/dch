module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSuppliedState
import Mathlib.Tactic

/-! Read each boundary and its support directly through placement, overlays, and compression. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open SpineCore SpineCore.Init Overlay
variable {J : Inputs} {G : Finset Point} {name : TieBookWrapper.Name} {tab : IncidentTable}
  {outer : Heap} {zz : SiteData}

open TwoPhaseEngine
variable {src : Data} {z y : SiteData} {e : BoundRec}
  {pre_ post_ : List SiteData} {job : Job}

structure EndRows (x : Data) (d : Bool) (g : Heap) (e : BoundRec) : Prop where
  ref : Refine.EndAt x d e
  bound : ∃ row, g.lookup e.addr = some row ∧ ∀ n : Fin 10, n.val < 6 → row n = boundRow e .nil n
  line : ∀ l ∈ e.line, ∃ row, g.lookup l.addr = some row ∧ ∀ n : Fin 10, n.val < 6 → row n = lineRow l n

theorem EndRows.vertex (a : EndRows x d g e) : e.vertex ∈ x.lane d :=
  a.ref.elim (fun m => m.1) (fun m => m.2.1.1)

namespace Supplied

theorem read (live : LiveGraph x root base outer tab) (ov : SpineOverlay x outer h)
    (mask : Compressed x h g) (mz : z ∈ x.archive d)
    (mi : i ∈ z.ids) (rd : base.lookup i = some row) :
    ∃ q, g.lookup i = some q ∧ ∀ n : Fin 10, n.val < 6 → q n = row n := by
  have m : z ∈ x.both := by cases d <;> simp [Data.both,mz]
  obtain ⟨_,lk,same⟩ := ov.read (ViewPlacement.internal live.view.graph live.view.placed
    (.inr (List.mem_flatMap.mpr ⟨_,m,mi⟩)) rd)
  exact ⟨_,mask.read lk,fun n h => (compress_other (by omega)).trans (same n h)⟩

theorem plain (a : Supplied J G name root x h) (m : z ∈ spine x) :
    z ∈ x.archive z.polarity ∧ z.owner = none := by
  obtain ⟨_,_,_,_,ov⟩ := a.graph
  have mem : z ∈ History.plain x z.polarity := by rw [←ov.streams]; simp [m]
  obtain ⟨arc,no⟩ := List.mem_filter.mp mem
  exact ⟨Data.mem_serial.mp arc,Option.isNone_iff_eq_none.mp no⟩

theorem endRows (a : Supplied J G name root x h) (mask : Compressed x h g)
    (mz : z ∈ spine x) (me : e ∈ [z.lo,z.hi]) :
    EndRows x z.polarity g e := by
  obtain ⟨m,no⟩ := a.plain mz
  have ref := a.ordinary _ _ m no
  obtain ⟨base,outer,tab,live,ov⟩ := a.graph
  obtain ⟨i,hi,r⟩ := List.mem_iff_getElem.mp m
  have st := (live.graph.resident _).rows _ hi
  simp only [r] at st
  simp only [List.mem_cons,List.not_mem_nil,or_false] at me
  have saved : e.stored x base := me.elim (fun eq => eq.symm ▸ st.2.1) (fun eq => eq.symm ▸ st.2.2.1)
  refine ⟨me.elim (fun eq => eq.symm ▸ ref.lo) (fun eq => eq.symm ▸ ref.hi),
    read live ov mask m ?_ saved.2.1,?_⟩
  · rcases me with rfl|rfl <;> simp [SiteData.ids]
  intro l ml
  apply read live ov mask m _ (saved.2.2 l ml).2.2.1
  change e.line = some l at ml
  rcases me with rfl|rfl <;> simp [SiteData.ids,ml]

end Supplied

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
