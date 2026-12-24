module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanOutside
public import DCH.Unified.Merger.TwoPhaseEngine.ContactCoalesce
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {bottom : Word} {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact OracleArray
variable {a b u v out : State} {p d : ColumnRay.Shot} {sl sr : Slice (SiteInput S)}
  {other : Heap} {e f : EdgeEquality S T H} {z z' : Crossing.Contact}
  {events : List GuardWindowBridge.Schedule.Event}

theorem Deleted.worklist (cut : Deleted (stashHead (reload t b)) a b u l r p d τ sl sr)
    (fork : Fork s t j w g n i l r) (layout : Layout base s (j::js) done bottom)
    (hp : b.heap = flagged l r t.heap) (inc : Seed.Contains u.heap v.heap)
    (east : Changes (d.cells false) v.heap other) (west : Changes (p.cells true) other y.heap)
    (pl : Patched y.heap p true z τ e) (pr : Patched y.heap d false z' τ f)
    (batch : Batch x sd h τ e f a b y out events) :
    Worklist out.heap (z.finish p.site true :: z'.finish d.site false :: js.map Job.z) ∧
    ∀ k ∈ (js.map Job.z ++ done).flatMap SiteData.ids, out.heap.lookup k = s.heap.lookup k := by
  obtain ⟨sub,link,tail,yl,zh⟩ := cut.after fork layout hp inc east west
  obtain ⟨⟨o,part,keys⟩,nd,_,work,_⟩ := layout
  obtain ⟨⟨_,_,_,_,a,b,hd,lo,high⟩,rest⟩ := work
  obtain ⟨_,_,_,_,_,_,_,_,_,hdr,sp⟩ := fork
  have next : w = front ((js.map Job.z).map SiteData.addr) :=
    congrFun (Option.some.inj (hdr.symm.trans hd)) 9
  have old := Region.of_split part keys nd
  simp only [footprint,List.map_cons,List.cons_append,List.flatMap_cons] at old
  obtain ⟨core,same⟩ := old.parent hdr sp
  have keep (k) (m : k ∈ descriptors j.z ++ (js.map Job.z ++ done).flatMap SiteData.ids) :
      out.heap.lookup k = s.heap.lookup k := by
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp ((core.domain k).mpr (.inl m))
    exact (batch.frame _ _ (sub _ _ lk)).trans (lk.symm.trans (same _ m))
  have left := batch.frame _ _ pl.header
  have right := batch.frame _ _ pr.header
  unfold Shot.header at left right
  rw [link] at left
  rw [tail,next] at right
  refine ⟨⟨⟨p.p,p.q,p.l,p.r,a,.nil,left,?_,batch.frame _ _ pl.bound⟩,
    ⟨d.p,d.q,d.l,d.r,.nil,b,right,batch.frame _ _ pr.bound,?_⟩,
    Phase.worklist_move rest ?_⟩,fun _ m => keep _ (List.mem_append_right _ m)⟩
  · change out.heap.lookup p.site.lo.addr = some (boundRow p.site.lo a)
    rw [yl];exact (keep _ (by simp [descriptors])).trans lo
  · change out.heap.lookup d.site.hi.addr = some (boundRow d.site.hi b)
    rw [zh];exact (keep _ (by simp [descriptors])).trans high
  intro k m row rd
  exact (keep k (List.mem_append_right _ (by rw [List.flatMap_append];exact List.mem_append_left _ m))).trans rd

end DCH.Unified.Merger.TwoPhaseEngine.Refine
