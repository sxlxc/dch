module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanPatched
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
variable {xs : List ℕ} {k : ℕ}
open GuardWindowBridge Schedule

theorem Deleted.inherit (cut : Deleted (stashHead (reload t b)) a b u l r p d τ sl sr)
    (fork : Fork s t j w g n i l r) (flags : FlagsAt out j.z) :
    p.l = l.l ∧ p.r = r.r ∧ d.l = l.l ∧ d.r = r.r ∧
    FlagsAt out (z.finish p.site true) ∧ FlagsAt out (z'.finish d.site false) := by
  obtain ⟨_,_,_,lt,rt⟩ := cut.both
  obtain ⟨_,_,left⟩ := lt.trimmed
  obtain ⟨_,_,right⟩ := rt.trimmed
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := left.update
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := right.update
  obtain ⟨_,_,_,br,_⟩ := fork
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,first,_,rfl,rfl⟩ := br.allocation
  exact ⟨rfl,first.kept 13 (by decide) (by decide),(first.kept 12 (by decide) (by decide)).symm,
    rfl,flags,flags⟩

theorem Deleted.presentOf (cut : Deleted (stashHead (reload t b)) a b u l r p d τ sl sr)
    (fork : Fork s t j w g n i l r) (layout : Layout base s (j::js) [] bottom)
    (hp : b.heap = flagged l r t.heap) (inc : Seed.Contains u.heap v.heap)
    (east : Changes (d.cells false) v.heap other) (west : Changes (p.cells true) other y.heap)
    (pl : Patched y.heap p true z τ e) (pr : Patched y.heap d false z' τ f)
    (fixed : ∀ i, StablePort i → saved y i = saved u i)
    (batch : Batch x sd h τ e f a b y out events)
    (work : ∀ k ∈ (js.map Job.z ++ []).flatMap SiteData.ids, out.heap.lookup k = s.heap.lookup k)
    (src : Source x sd τ s j w g n) (data : Contact.Input x sd h τ S T H loc)
    (active : PresentJobs x sd τ h s (j::js)) (hi : i < j.state.rows.size)
    (lo : j.a.Ordered (.equality e)) (high : (SiteEnd.equality f).Ordered j.d)
    (width : e.point.1 < f.point.1) :
    PresentJobs x sd τ h out (cutWest j e i hi (z.finish p.site true) ::
      cutEast j f i hi (z'.finish d.site false) :: js) := by
  obtain ⟨res,cur⟩ := active _ List.mem_cons_self
  obtain ⟨ml,mr,same⟩ := cut.handles fork layout hp inc east west batch.frame
  obtain ⟨_,_,_,yl,zh⟩ := cut.after fork layout hp inc east west
  have oldL : ReadBound x sd h out.heap p.site.lo := yl.symm ▸ res.readBound same (by simp)
  have oldR : ReadBound x sd h out.heap d.site.hi := zh.symm ▸ res.readBound same (by simp)
  have stable : saved out (arg 1) = saved s (arg 1) ∧ saved out (arg 4) = saved s (arg 4) := by
    obtain ⟨_,_,_,_,push,_⟩ := batch.push
    obtain ⟨_,one,four,_⟩ := cut.registers fork
    rw [push.bank,Function.update_of_ne (by decide : arg 1 ≠ arg 3),
      Function.update_of_ne (by decide : arg 4 ≠ arg 3),fixed _ (by simp [StablePort]),
      fixed _ (by simp [StablePort])]
    exact ⟨one,four⟩
  obtain ⟨ll,lr,rl,rr,fl,fr⟩ := cut.inherit (z:=z) (z':=z') fork (out:=out)
    ⟨stable.1.trans res.flags.1,stable.2.trans res.flags.2⟩
  obtain ⟨c,mc,k,mk,ptr,ptr',le,ge⟩ := cur.fork src fork
  have lc : Straddles x sd τ out.heap (cutWest j e i hi (z.finish p.site true)) := by
    refine ⟨_,mc,_,mk,?_,?_,le,(width.trans high.1).le.trans ge⟩ <;>
      simp [cutWest,Crossing.Contact.finish,field,batch.frame _ _ pl.header,Shot.header,
        siteRow,ll,lr,ptr,ptr']
  have rc : Straddles x sd τ out.heap (cutEast j f i hi (z'.finish d.site false)) := by
    refine ⟨_,mc,_,mk,?_,?_,le.trans (lo.1.trans width).le,ge⟩ <;>
      simp [cutEast,Crossing.Contact.finish,field,batch.frame _ _ pr.header,Shot.header,
        siteRow,rl,rr,ptr,ptr']
  intro job m
  rcases List.mem_cons.mp m with rfl|m
  · obtain ⟨tree,hdr⟩ := pl.tree batch.frame ml
    exact ⟨.resident (resident_of_bounds lc lo data.other tree hdr fl oldL (pl.boundRead batch.frame)),lc⟩
  rcases List.mem_cons.mp m with rfl|m
  · obtain ⟨tree,hdr⟩ := pr.tree batch.frame mr
    exact ⟨.resident (resident_of_bounds rc high data.other tree hdr fr (pr.boundRead batch.frame) oldR),rc⟩
  obtain ⟨resident,bracket⟩ := active _ (.tail _ m)
  rw [List.append_nil] at work
  have eq (k) (mk : k ∈ job.z.ids) := work k (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem m,mk⟩)
  exact ⟨resident.move eq stable,by
    simpa only [Straddles,field,eq _ (by simp [site_parts] : job.z.addr ∈ job.z.ids)] using bracket⟩

theorem Deleted.present (cut : Deleted (stashHead (reload t b)) a b u l r p d τ sl sr)
    (fork : Fork s t j w g n i l r) (layout : Layout base s (j::js) [] bottom)
    (hp : b.heap = flagged l r t.heap) (inc : Seed.Contains u.heap v.heap)
    (east : Changes (d.cells false) v.heap other) (west : Changes (p.cells true) other y.heap)
    (pl : Patched y.heap p true z τ e) (pr : Patched y.heap d false z' τ f)
    (fixed : ∀ i, StablePort i → saved y i = saved u i)
    (batch : Batch x sd h τ e f a b y out events)
    (work : ∀ k ∈ (js.map Job.z ++ []).flatMap SiteData.ids, out.heap.lookup k = s.heap.lookup k)
    (src : Source x sd τ s j w g n) (data : ScanData x sd τ h S T H loc)
    (active : PresentJobs x sd τ h s (j::js)) (hi : i < j.state.rows.size)
    (lo : j.a.Ordered (.equality e)) (high : (SiteEnd.equality f).Ordered j.d)
    (width : e.point.1 < f.point.1) :
    PresentJobs x sd τ h out (cutWest j e i hi (z.finish p.site true) ::
      cutEast j f i hi (z'.finish d.site false) :: js) := by
  exact cut.presentOf fork layout hp inc east west pl pr fixed batch work src data.contact active hi lo high width

end DCH.Unified.Merger.TwoPhaseEngine.Refine
