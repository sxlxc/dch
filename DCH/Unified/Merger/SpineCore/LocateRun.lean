module
public import DCH.Unified.Merger.SpineCore.GuardSearch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

open ArchivePath (State)
open Extract Init
open DisjointCoreFront (Anchors)
open Init.Cross (Model Stu)
open Overlay Historical
variable {τ : Params} {I J A : Inputs} {x : Data} {b flip : Bool}
  {D : DCH.JoinDelete.Physical.Directory} {s t : State} {base g h f : Heap} {root k : ℕ}
  {tab : IncidentTable} {c : Columns} {u : Name} {K G : Finset Point} {p : Point}
  {xs : List Point} {a : Anchors} {lo hi : Loc} {view : SpliceView}
  {pre post : List SiteData} {rows : List (Bool × SiteData)}

def locateAndExtractSlabRoutine : Routine 124 10 :=
  .seq 19 readAnchorsRoutine (.seq 19 Seek.search extractSlabRoutine)

def C_locate := 128 + 1 + (Seek.price + 1 + 4096)

namespace Seek

theorem execute {S V T : Finset Point} {own : view.AnchorOwners}
    (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (hdr : h.lookup root = some (headerRow x)) (geo : Geometry τ A x h c)
    (m : Model τ A I x c) (ok : Compare.Uniform x τ)
    (one : S = Stu A (!b)) (two : V = Stu A b)
    (near : DisjointCoreFront.Neighbors x b a lo hi)
    (plain : Decoded h lo a.pivot hi)
    (pivot : a.pivot.eval τ = view.old)
    (visible : view.old ∈ upperVertices (S ∪ V : Finset Point))
    {w : History.Guarded τ S V T (x.family τ b) (x.family τ (!b))
      (History.plain x (!b)) (History.plain x b) view (lo.eval τ) (hi.eval τ) own}
    (sharp : Sharp w) (slab : Slab x b c w rows)
    (cut : spine x = pre ++ (rows.map Prod.snd ++ post))
    (sp : Split s.heap h f) (ptr : s.reg 2 = .ptr a.pivot.addr) (top : s.reg 31 = .ptr root) :
    ∃ t k, locateAndExtractSlabRoutine.Runs s t C_locate s.size ∧ Split t.heap k f ∧
      Unlinked x root h k (pre.map SiteData.addr) (ids rows) (post.map SiteData.addr) ∧
      Saved t h root (pre.map SiteData.addr) (ids rows) (post.map SiteData.addr) := by
  subst S V
  obtain ⟨l,r,lane⟩ := near.span
  have mv : a.pivot ∈ x.lane b := by simp [lane]
  obtain ⟨y,ev,heap,reg,pkt⟩ := readAnchorsView_exec live ov geo near plain sp ptr
  have read := (Step.sound _ 0 ev).1
  rw [show readAnchors.allocs = 0 by decide,Nat.add_zero] at read
  have first : readAnchorsRoutine.Runs s y 128 s.size := read.mono (by decide) le_rfl
  obtain ⟨pos,zone⟩ := exposed w visible
  rw [←pivot] at pos zone
  obtain ⟨z,mz,center,path⟩ := anchor m live.graph geo w.pair mv pos zone pkt.mid
  rw [pivot] at center
  obtain ⟨lhs,rhs⟩ := both_traces m rfl rfl sharp slab cut mz center
  have world : World x τ A h := ⟨⟨_,_,_,_,_,_,live,ov,m⟩,ok⟩
  obtain ⟨j,go,hp,keep,low,high⟩ := search_runs world (heap.symm ▸ sp : Split y.heap h f)
    (by simp [lane]) mv (by simp [lane]) pkt path lhs rhs
  have eq : addresses x = pre.map SiteData.addr ++ (ids rows ++ post.map SiteData.addr) := by
    simp only [addresses,cut,List.map_append,ids]
  have start : j.reg 5 = front (ids rows ++ post.map SiteData.addr) := by
    simpa only [head,List.map_append,ids] using low
  obtain ⟨t,k,last,part,log,sv⟩ := extractSlab_runs (Extract.viewPrepare live ov geo.order hdr) eq
    (by simpa [ids] using slab.size.1) (by simpa [ids] using slab.size.2)
    ((hp.trans heap).symm ▸ sp : Split j.heap h f) (keep.trans (reg.trans top)) start high
  exact ⟨t,k,chain first (chain go last),part,log,sv⟩

end Seek

end DCH.Unified.Merger.SpineCore
