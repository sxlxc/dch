module
public import DCH.Unified.Merger.SpineCore.LocateLevel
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
open DisjointCoreFront (Anchors packet PerturbedEdit)
open Init.Cross (Model Stu)
open Overlay Historical
variable {τ : Params} {I J A : Inputs} {x : Data} {b flip : Bool}
  {D : DCH.JoinDelete.Physical.Directory} {s t : State} {base g h f : Heap} {root k : ℕ}
  {tab : IncidentTable} {c : Columns} {u : Name} {K G : Finset Point} {p : Point}
  {xs : List Point} {a : Anchors} {lo hi : Loc} {view : SpliceView}
  {pre post : List SiteData} {rows : List (Bool × SiteData)}

/-- The two input ports name the edited locator and the root. The run, detached
heap, saved splice positions and physical rows are independent of the choice
of sufficiently small perturbation. -/
theorem locateAndExtractSlab_runs
    (rep : SpineCoreRep D root I K u k h)
    (edit : PerturbedEdit I K b p xs J G flip)
    (sp : Split s.heap h f) (ptr : s.reg 2 = .ptr (u p)) (top : s.reg 31 = .ptr root) :
    ∃ t out x g a lo hi rows l r,
      locateAndExtractSlabRoutine.Runs s t C_locate s.size ∧ Split t.heap out f ∧
      SpineOverlay x g h ∧ Logical x I K u ∧ DisjointCoreFront.Neighbors x b a lo hi ∧
      a.pivot.addr = u p ∧ addresses x = l ++ (ids rows ++ r) ∧
      Unlinked x root h out l (ids rows) r ∧ Saved t h root l (ids rows) r ∧
      NoStale x (ids rows) a.pivot ∧ 1 ≤ rows.length ∧ rows.length ≤ 24 ∧
      ∀ᶠ τ in levels, ∃ view : SpliceView, view.old = TieBookWrapper.winner τ I K p ∧
        view.fresh = (packet flip b xs).map (TaggedPoint.eval τ) ∧
        ∃ (w : History.GuardAt τ I J K G b x a lo hi view) (c : Columns),
          Geometry τ (painted τ I K) x h c ∧
          Nonempty (FringeInput w.faces.part w.pair.back view (lo.eval τ) (hi.eval τ)
            ((painted τ J G).side b).toFinset) ∧ Slab x b c w rows := by
  obtain ⟨x,g,a,lo,hi,⟨base,tab,live⟩,hdr,ov,logic,near,addr,guard⟩ := slab_of_edit rep edit
  rw [←addr] at ptr
  have all : ∀ᶠ τ in levels, ∃ rows, Seek.Witness τ I J K G b flip p xs x a lo hi h rows ∧
      Seek.Located s x h f root a.pivot rows := by
    filter_upwards [guard,logic.geometry,Seek.nested logic.legal K,Compare.uniform x,
      History.from_logical logic false,History.from_logical logic true,
      CutList.edit_stationary_iff edit,edit.geometry] with τ win facts nest ok left right fixed call
    obtain ⟨pad,cert,_⟩ := facts
    obtain ⟨view,old,fresh,w,c,geo,_⟩ := win
    have m : Model τ (painted τ I K) I x c :=
      ⟨cert,pad,nest,⟨ov.nonempty,ov.streams,geo.order,geo.bounds⟩,fun d => by
        cases d;exact right;exact left⟩
    have same := (fixed (!b)).mpr rfl
    refine Seek.at_level live ov hdr near m cert ok same geo old fresh w ?_ sp ptr top
    rw [←same,old]
    cases b
    · rw [Finset.union_comm];exact mem_upperChain.mp call.1.edit.exposed
    exact mem_upperChain.mp call.1.edit.exposed
  obtain ⟨τ,rows,⟨view,_,_,w,c,geo,_,slab⟩,t,out,l,r,run,part,eq,log,save,safe⟩ := all.exists
  refine ⟨t,out,x,g,a,lo,hi,rows,l,r,run,part,ov,logic,near,addr,eq,log,save,safe,
    slab.size.1,slab.size.2,?_⟩
  filter_upwards [all] with σ cand
  obtain ⟨more,⟨other,old,fresh,win,col,geom,fr,al⟩,y,_,_,_,go,_,_,_,sv,_⟩ := cand
  obtain rfl := Seek.deterministic run go
  have nd := (Extract.prepare live ov geo.order hdr).unique
  obtain rfl := Seek.stable nd (Seek.known ov slab) (Seek.known ov al) save sv
  exact ⟨other,old,fresh,win,col,geom,fr,al⟩

end DCH.Unified.Merger.SpineCore
