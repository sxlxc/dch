module
public import DCH.Unified.Merger.TwoPhaseEngine.SplitSwap
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp ColumnRay
open scoped Classical

variable {bottom : Word}
variable {s t u v : State} {base g : Heap} {done : List SiteData} {y z : SiteData} {w : Word}
  {S T : Finset Point} {H : Finset Shortcut} {j : Job S T H} {js : List (Job S T H)}
  {l r : ColumnRay.Shot} {i n : ℕ} {c : PointCertificate S T H}
  {x : Data} {sd : Bool} {τ : Params}

theorem Layout.split_kept (pre : Layout base s (j::js) done bottom)
    (src : Source x sd τ s j w g n) (fork : Fork s t j w g n i l r)
    (reg : v.reg = t.reg) (land : Landed x (!sd) τ c t.heap l r v.heap)
    (west : Written v.heap l true y) (east : Written v.heap r false z)
    (go : swapTop.Runs v u 9 v.size) (head : u.reg (port 0) = .ptr r.site.addr)
    (bank : saved u = saved v) (hi : i < j.state.rows.size) :
    Layout base u (eastJob j c i hi z :: westJob j c i hi y :: js) done bottom ∧
    ∀ k ∈ (js.map Job.z).flatMap SiteData.ids, u.heap.lookup k = s.heap.lookup k := by
  obtain ⟨⟨o,part,keys⟩,nd,clean,work,_,_,feed,stack⟩ := pre
  obtain ⟨⟨_,_,_,_,a,b,hd,lo,high⟩,rest⟩ := work
  obtain ⟨_,pop,held,br,_,_,_,_,_,hdr,sp⟩ := fork
  have next : w = front ((js.map Job.z).map SiteData.addr) :=
    congrFun (Option.some.inj (hdr.symm.trans hd)) 9
  have old := Region.of_split part keys nd
  simp only [footprint,List.map_cons,List.cons_append,List.flatMap_cons,List.flatMap_append] at old
  obtain ⟨core,same⟩ := old.parent hdr sp
  obtain ⟨live,fixed⟩ := land.region (br.allocation.region core)
  have keep (k) (m : k ∈ descriptors j.z ++
      ((js.map Job.z).flatMap SiteData.ids ++ done.flatMap SiteData.ids)) :
      v.heap.lookup k = s.heap.lookup k := by
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp ((core.domain k).mpr (.inl m))
    exact (fixed _ m).trans ((br.sub _ _ lk).trans (lk.symm.trans (same _ m)))
  obtain ⟨yl,zh,perm⟩ := br.allocation.fields src.plain west east
  obtain ⟨ya,za,_,_,yh,zl⟩ := west.headers east
  rw [←List.append_assoc] at live
  have cells := live.perm (perm.append_right _)
  rw [List.append_assoc] at cells
  have link : l.work = .ptr z.addr := by
    have eq := br.link
    rw [field,br.left.site,←za] at eq
    exact eq
  have tail : r.work = front ((js.map Job.z).map SiteData.addr) := by
    have eq := br.tail
    rw [field,br.right.site,pop] at eq
    exact eq.trans ((show saved (Phase.ready s w) (arg 8) = w by
      simp (disch := apply Fusion.slots_ne; decide) [Fusion.reg_saved,Phase.ready,Store.put]).trans next)
  obtain ⟨_,_,left⟩ := west.2.1
  obtain ⟨_,_,right⟩ := east.2.1
  rw [link] at left
  rw [tail] at right
  have todo : Worklist v.heap (y::z::js.map Job.z) := by
    refine ⟨⟨_,_,_,_,a,_,left,?_,yh⟩,⟨_,_,_,_,_,b,right,zl,?_⟩,Phase.worklist_move rest ?_⟩
    · rw [yl];exact (keep _ (by simp [descriptors])).trans lo
    · rw [zh];exact (keep _ (by simp [descriptors])).trans high
    exact fun _ m _ lk => (keep _ (List.mem_append_right _ (List.mem_append_left _ m))).trans lk
  have cur : v.reg (port 0) = .ptr y.addr := by rw [reg,ya];exact br.head
  obtain ⟨after_,queue,held'⟩ := swap_worklist cells go cur todo (fun _ m => List.mem_append_left _ m)
  refine ⟨?_,fun _ m => (held' _ (List.mem_append_left _ m)).trans
    (keep _ (List.mem_append_right _ (List.mem_append_left _ m)))⟩
  have out : ∀ k ∈ done.flatMap SiteData.ids, u.heap.lookup k = s.heap.lookup k :=
    fun _ m => (held' _ (List.mem_append_right _ m)).trans
      (keep _ (List.mem_append_right _ (List.mem_append_right _ m)))
  have store : saved v = saved t := by funext j;exact congrFun reg (slot j)
  simp only [Layout,footprint,List.map_cons,List.cons_append,List.flatMap_cons,List.flatMap_append,
    westJob,eastJob]
  refine ⟨after_.split,after_.unique,fun a m => (clean a m).move (fun _ k =>
    out _ (List.mem_flatMap.mpr ⟨_,m,k⟩)),queue,by rw [head,za];rfl,?_,?_,stack.move out⟩
  · rw [bank,store,held,pop];exact Function.update_self ..
  rw [bank,store,held,pop]
  simp (disch := apply Fusion.slots_ne;decide) only [Fusion.reg_saved,Phase.ready,Store.put,Function.update_of_ne]
  exact feed

theorem Layout.split (pre : Layout base s (j::js) done bottom)
    (src : Source x sd τ s j w g n) (fork : Fork s t j w g n i l r)
    (reg : v.reg = t.reg) (land : Landed x (!sd) τ c t.heap l r v.heap)
    (west : Written v.heap l true y) (east : Written v.heap r false z)
    (go : swapTop.Runs v u 9 v.size) (head : u.reg (port 0) = .ptr r.site.addr)
    (bank : saved u = saved v) (hi : i < j.state.rows.size) :
    Layout base u (eastJob j c i hi z :: westJob j c i hi y :: js) done bottom :=
  (pre.split_kept src fork reg land west east go head bank hi).1

end DCH.Unified.Merger.TwoPhaseEngine.Refine
