module
public import DCH.Unified.Merger.TwoPhaseEngine.SweepDividers
public import DCH.Unified.Merger.TwoPhaseEngine.SweepProgram
public import DCH.Unified.Merger.TwoPhaseEngine.FrontScan
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Mixed.Sweep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands CertRefine ColumnRay PerturbCmp Overlay Fusion Refine Refine.Stationary
open TieBookWrapper (Heap Split)
open GuardWindowBridge Schedule DisjointCoreBack
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {d : Bool}
  {y z t : State} {x : Data} {h base g f o rest : Heap} {items : List (Item S T H)}
  {events : List Event} {ids : List ℕ} {ys : List SiteData}

theorem input_of_patch (sp : Split z.heap o y.heap) (part : Split y.heap g (h ∪ f))
    (keys : g.keys = ((sites items).flatMap SiteData.ids).toFinset)
    (nd : ((sites items).flatMap SiteData.ids).Nodup) (work : Worklist z.heap (sites items))
    (head : y.reg (port 1) = front ((sites items).map SiteData.addr))
    (zero : saved y (arg 9) = .nil) (blank : saved y (Emit.source 3) = .nil)
    (ready : ∀ item ∈ items, Item.ready x d τ h (enter y z) item) :
    Input x d τ h (o ∪ (h ∪ f)) (enter y z) items [] := by
  rw [part.eq] at sp
  have exchange := sp.swap part.sep
  obtain ⟨ptr,_,_,_,_,nil,log⟩ := enter_regs y z
  refine ⟨Region.of_split exchange.1 keys nd,work,ptr.trans head,nil.trans zero,?_,
    log.trans blank,?_,ready⟩
  · exact ⟨by simp,by simp,by simp,by intro pre a tail eq;simp at eq⟩
  exact fun _ _ lk => TieBookWrapper.rightRead exchange.2 (TieBookWrapper.leftRead lk)

theorem remove_patch (part : Split t.heap (Emit.eventHeap events) rest)
    (region : Region rest (o ∪ base) ids) (sep : o.Disjoint base) :
    ∃ out final, Split t.heap o out ∧ Split out (Emit.eventHeap events) final ∧
      Region final base ids := by
  obtain ⟨cells,sp,keys⟩ := region.split
  obtain ⟨r,off⟩ := sp.swap sep
  rw [r.eq] at part
  obtain ⟨q,no⟩ := part.swap r.sep
  exact ⟨_,_,q,⟨rfl,no⟩,Region.of_split ⟨rfl,off⟩ keys region.unique⟩

theorem execute (pre : Input x d τ h (o ∪ base) (enter y z) items [])
    {loc : Point → Loc} (data : ScanData x (!d) τ h S T H loc)
    (access : Contact.AccessPath x (!(!d)) h τ T H loc)
    (exactRows : PinnedLane.Explicit x h (!(!d))) (search : Bool → Update.Query)
    (W : EdgeWindows S (discretize T H))
    {v : Opening.Mem} {s : SweepState} {k q limit : ℕ} {vs : List Loc}
    (open_ : (orderedPatch d).Runs s (Mixed.state v y z) k limit)
    (pad : Padded z vs q o) (sep : o.Disjoint base)
    (cap : z.size + (items.map Item.extra).sum ≤ limit) :
    let start := widen s (fun _ => .nil) (fun _ => .nil) .nil
    ∃ t last a b w ys events tested picked i ids final,
      let out := mid v t last a b w
      let cost := k+15+i+C_col_free*(1+vs.length)
      (program d).Runs start out cost limit ∧ SweepAudit (program d) start out cost limit ∧
      t.reg (port 0) = .nil ∧ saved t (arg 9) = .nil ∧ saved t (Emit.source 3) = headE events ∧
      History h τ W (o ∪ base) (enter y z) [] items t.heap t ys events tested picked i ∧
      Ledger (sites items) ⟨[],ys,tested,picked⟩ i ∧ events.length ≤ 2*picked ∧
      Contact.Log out.heap events ∧ Split t.heap o out.heap ∧ Split out.heap (Emit.eventHeap events) final ∧
      Region final base (ids ++ ys.flatMap SiteData.ids ++ dividers events) := by
  intro start
  obtain ⟨t,a,b,w,ys,events,r,p,i,ids,rest,go,_,ptr,zero,hd,hist,pay,len,lg,part,region⟩ :=
    sweep_runs pre data access exactRows search W (fun _ => .nil) (fun _ => .nil) .nil cap
  obtain ⟨out,final,sp,split,rows⟩ := remove_patch part region sep
  obtain ⟨last,run,audit,rfl⟩ := program_runs open_ go sp pad
  exact ⟨t,last,a,b,w,ys,events,r,p,i,ids,final,run,audit,ptr,zero,hd,hist,pay,len,
    hist.released_log lg sp split rows,sp,split,rows⟩

end DCH.Unified.Merger.TwoPhaseEngine.Mixed.Sweep
