module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MaskOutside
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MaskData
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexLanes
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CanonicalRows
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinBefore
public import DCH.Unified.Merger.SpineFront.KeptMarker
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
namespace Exposure
open DisjointCoreCreate.Relabel (Links loc)
open SpineFront
variable {x : Data} {i : ℕ} {d : Bool} {v : Loc} {links : Links}

open GraphRows
variable {g : Heap}

theorem back (mv : v ∈ job.data.lane d) (yes : scalarTag job.ext v.addr) :
    v ∈ job.x.all ∧ scalarTag h v.addr ∧ Sheltered (job.data.lane d) v := by
  obtain ⟨_,⟨_,lk,_,tag⟩,_⟩ := (job.post.live _ _ mv).2
  obtain ⟨_,rd,hit⟩ := yes
  cases Option.some.inj (lk.symm.trans rd)
  have mark := (tag.resolve_left (fun e => by
    rw [e] at hit
    cases hv : v.shortcut <;> simp [optPtr,hv] at hit)).2
  obtain ⟨_,_,post⟩ := job.post.slab
  exact ⟨mark.1,mark.2.2,post.sheltered job.post.model (Indexing.loc_side job mv) mark⟩

theorem shelter (lane : ∀ d, x.lane d = (job.data.lane d).map (loc links))
    (same : ∀ v, (loc links v).shortcut = v.shortcut)
    (tags : ∀ d, ∀ v ∈ job.data.lane d, scalarTag g v.addr ↔ scalarTag job.ext v.addr)
    (mv : v ∈ x.lane d) (yes : masked x g v.addr) : Sheltered (x.lane d) v := by
  rw [lane] at mv ⊢
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mv
  obtain ⟨pre,l,r,tail,eq,fl,fv,fr,sl,sr⟩ :=
    (back mw ((tags _ w mw).mp yes.2)).2.2
  refine ⟨pre.map (loc links),loc links l,loc links r,tail.map (loc links),by simp [eq],?_⟩
  simpa only [same] using And.intro fl (And.intro fv (And.intro fr (And.intro sl sr)))

theorem track (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (lane : ∀ d, x.lane d = (job.data.lane d).map (loc links))
    (same : ∀ v, (loc links v).shortcut = v.shortcut)
    (tags : ∀ d, ∀ v ∈ job.data.lane d, scalarTag g v.addr ↔ scalarTag job.ext v.addr) :
    MaskData job x (masked x g) := by
  constructor
  · rintro i ⟨m,yes⟩
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    obtain ⟨d,md⟩ := Ticket.locate mv
    rw [lane] at md
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp md
    obtain ⟨n,was,_⟩ := back mw ((tags _ w mw).mp yes)
    exact ⟨List.mem_map.mpr ⟨w,n,rfl⟩,was⟩
  · intro complete i deep
    by_cases m : i ∈ ((job.lo :: job.vs) ++ [job.hi]).map Loc.addr
    · exact .inr m
    have before_ := outside (transfer lane same deep) m
    have prev := complete i before_ (fun eq => m (by simp [eq])) (fun eq => m (by simp [eq]))
    obtain ⟨d,pre,l,v,r,tail,eq,rfl,_⟩ := before_
    have mv : v ∈ job.x.lane d := by simp [eq]
    obtain ⟨_,_,edited,_⟩ := actual
    obtain ⟨_,_,_,_,_,_,live,_,guard,_,log⟩ := edited.audit
    obtain ⟨_,_,post,change⟩ := guard.slab
    have ne : v ≠ job.a.pivot := by
      rintro rfl
      exact post.decoded _ (by simp) prev
    have after_ := job.post.model.persist mv ne
    have marked := post.old_marker change live log edit mv ne prev
    refine .inl ⟨?_,(tags _ _ after_).mpr marked⟩
    exact List.mem_map.mpr ⟨loc links v,inAll (b:=d) (by rw [lane];exact List.mem_map_of_mem after_),rfl⟩
  obtain ⟨pre,tail,_,now⟩ := job.post.model.span
  refine ⟨pre.map (loc links),((job.lo :: job.vs) ++ [job.hi]).map (loc links),
    tail.map (loc links),by simp [lane,now],?_⟩
  rw [List.map_map];rfl

end Exposure

end DCH.Unified.Merger.PhysMergerFinal.Finish
