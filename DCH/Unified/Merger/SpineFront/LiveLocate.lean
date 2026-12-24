module
public import DCH.Unified.Merger.SpineFront.View
public import DCH.Unified.Merger.DisjointCoreWindow.RetirePreserve
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath (State)
open Extract Overlay Historical SpineCore.Init
open SpineCore.Init.Cross (Model)
variable {D : Directory} {root k : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {h f : Heap} {b flip : Bool} {p : Point} {xs : List Point} {s : State}

/-- Keep the original placement table and the live graph together with
the actual hardware result. Determinism identifies the level-wise runs. -/
theorem liveLocate_at {x : Data} (at_ : SpineCore.AtView D root I K u k h x p)
    (edit : PerturbedEdit I K b p xs J G flip)
    (sp : Split s.heap h f) (ptr : s.reg 2 = .ptr (u p)) (top : s.reg 31 = .ptr root) :
    ∃ t out base g tab a lo hi rows l r,
      locateAndExtractSlabRoutine.Runs s t C_locate s.size ∧ Split t.heap out f ∧
      ViewGraph x root base g tab ∧ h.lookup root = some (headerRow x) ∧ SpineOverlay x g h ∧ Logical x I K u ∧
      DisjointCoreFront.Neighbors x b a lo hi ∧ a.pivot.addr = u p ∧
      addresses x = l ++ (ids rows ++ r) ∧ Unlinked x root h out l (ids rows) r ∧
      Saved t h root l (ids rows) r ∧ NoStale x (ids rows) a.pivot ∧
      1 ≤ rows.length ∧ rows.length ≤ 24 ∧ (addresses x).Nodup ∧ (ids rows).Nodup ∧ Seek.Known x b rows ∧
      (∀ z, (true,z) ∈ rows → z.inner = []) ∧
      ∀ᶠ τ in levels, Seek.Witness τ I J K G b flip p xs x a lo hi h rows := by
  obtain ⟨_,old,_,geoAt⟩ := at_.canonical
  obtain ⟨base,g,tab,live,ov⟩ := at_.physical
  have hdr := at_.header
  obtain ⟨_,a,lo,hi,_,_,_,logic,near,addr,guard⟩ := slab_of_edit_at old edit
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
    refine Seek.at_level_view live ov hdr near (at_.plain near addr) m cert ok same (geoAt _ _ _ geo) old fresh w ?_ sp ptr top
    rw [←same,old]
    cases b
    · rw [Finset.union_comm];exact mem_upperChain.mp call.1.edit.exposed
    exact mem_upperChain.mp call.1.edit.exposed
  obtain ⟨τ,rows,⟨view,_,_,w,c,geo,_,slab⟩,t,out,l,r,run,part,eq,log,save,safe⟩ := all.exists
  have nd := (Extract.viewPrepare live ov geo.order hdr).unique
  have known := Seek.known ov slab
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,run,part,live,hdr,ov,logic,near,addr,eq,log,save,safe,
    slab.size.1,slab.size.2,nd,?_,known,?_,?_⟩
  · rw [eq] at nd
    exact (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1
  · intro z mz
    obtain ⟨band,_,hit⟩ := Seek.row_of slab.aligned mz
    cases band with
    | ordinary o => cases o <;> contradiction
    | reversed e f =>
      cases e <;> cases f <;> simp only [PhysMergerStep.HistoricalRow] at hit
      exact hit.choose_spec.choose_spec.2.2.2.2.2
  filter_upwards [all] with σ cand
  obtain ⟨more,cert,y,_,_,_,other,_,_,_,sv,_⟩ := cand
  obtain rfl := Seek.deterministic run other
  obtain ⟨v,o,e,w',col,geom,fr,al⟩ := cert
  obtain rfl := Seek.stable nd known (Seek.known ov al) save sv
  exact ⟨v,o,e,w',col,geom,fr,al⟩

theorem liveLocate (rep : SpineCoreRep D root I K u k h)
    (edit : PerturbedEdit I K b p xs J G flip)
    (sp : Split s.heap h f) (ptr : s.reg 2 = .ptr (u p)) (top : s.reg 31 = .ptr root) :
    ∃ t out x base g tab a lo hi rows l r,
      locateAndExtractSlabRoutine.Runs s t C_locate s.size ∧ Split t.heap out f ∧
      ViewGraph x root base g tab ∧ h.lookup root = some (headerRow x) ∧ SpineOverlay x g h ∧ Logical x I K u ∧
      DisjointCoreFront.Neighbors x b a lo hi ∧ a.pivot.addr = u p ∧
      addresses x = l ++ (ids rows ++ r) ∧ Unlinked x root h out l (ids rows) r ∧
      Saved t h root l (ids rows) r ∧ NoStale x (ids rows) a.pivot ∧
      1 ≤ rows.length ∧ rows.length ≤ 24 ∧ (addresses x).Nodup ∧ (ids rows).Nodup ∧ Seek.Known x b rows ∧
      (∀ z, (true,z) ∈ rows → z.inner = []) ∧
      ∀ᶠ τ in levels, Seek.Witness τ I J K G b flip p xs x a lo hi h rows := by
  obtain ⟨x,at_⟩ := rep.layout
  obtain ⟨t,out,rest⟩ := liveLocate_at (s:=s)
    ((show SpineCore.AtGraph D root I K u k h x from at_).view p) edit sp ptr top
  exact ⟨t,out,x,rest⟩

end DCH.Unified.Merger.SpineFront
