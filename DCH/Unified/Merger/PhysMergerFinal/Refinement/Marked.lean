module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Sweep
public import DCH.Unified.Merger.TwoPhaseEngine.Resume
public import DCH.Unified.Merger.TwoPhaseEngine.ReleasedPartition
import Mathlib.Tactic

/-! Dispatch the marked sweep and release the patch while retaining the decoder tape and every event divider. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

open GuardWindowBridge Schedule DisjointCoreBack
open Mixed (Ledger)
open Mixed.Sweep (Item sites mid enter resume resume_runs remove_patch)
open Refine (ScanData)
open DisjointCoreTwoPhase (arg)
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {d : Bool}
  {y z t : State} {x : Data} {h base g f o rest : Heap} {items : List (Item S T H)}
  {events : List Event} {ids : List ℕ} {ys : List SiteData}

theorem divider_rows {s : State} {prior fresh : List Event} {done : List SiteData}
    {W : EdgeWindows S (discretize T H)} {a c k : ℕ} {frame : Heap}
    (hist : Decode.History x d h τ W base s prior items frame t done fresh a c k) :
    ∀ e ∈ fresh, Refine.DividerAt h frame e := by
  induction hist with
  | stop => simp
  | step one more _ ih =>
    intro e mem
    rcases List.mem_append.mp mem with m|m
    · exact ih _ m
    obtain ⟨_,reg⟩ := more.inventory
    cases one with
    | reverse => simp at m
    | @scan _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ physical =>
      exact (physical _ m).2.2.mono reg.keep

theorem resumed (pre : Mixed.Sweep.Input x d τ h (o ∪ base) (enter y z) items [])
    {loc : Point → Loc} (data : ScanData x (!d) τ h S T H loc)
    (access : Contact.AccessPath x (!(!d)) h τ T H loc)
    (exactRows : PinnedLane.Explicit x h (!(!d))) (search : Bool → Update.Query)
    (W : EdgeWindows S (discretize T H))
    {v : Opening.Mem} {q limit : ℕ} {vs : List Loc}
    (pad : Padded z vs q o) (sep : o.Disjoint base)
    (cap : z.size + (items.map Item.extra).sum ≤ limit) :
    let start := mid v y z (fun _ => .nil) (fun _ => .nil) .nil
    ∃ t last a b w ys events tested picked i ids final,
      let out := mid v t last a b w
      let cost := 14+i+C_col_free*(1+vs.length)
      (resume (Decode.sweep d)).Runs start out cost limit ∧ SweepAudit (resume (Decode.sweep d)) start out cost limit ∧
      t.reg (port 0) = .nil ∧ saved t (arg 9) = .nil ∧ saved t (Emit.source 3) = headE events ∧
      Decode.History x d h τ W (o ∪ base) (enter y z) [] items t.heap t ys events tested picked i ∧
      Ledger (sites items) ⟨[],ys,tested,picked⟩ i ∧ events.length ≤ 2*picked ∧
      Contact.Log out.heap events ∧ Split t.heap o out.heap ∧ Split out.heap (Emit.eventHeap events) final ∧
      Region final base (ids ++ ys.flatMap SiteData.ids ++ dividers events) := by
  intro start
  obtain ⟨t,a,b,w,ys,events,r,p,i,ids,rest,go,_,ptr,zero,hd,hist,pay,len,lg,part,region⟩ :=
    Decode.sweep_runs pre data access exactRows search W (fun _ => .nil) (fun _ => .nil) .nil cap
  obtain ⟨out,final,sp,split,rows⟩ := remove_patch part region sep
  obtain ⟨last,run,audit,rfl⟩ := resume_runs go sp pad
  exact ⟨t,last,a,b,w,ys,events,r,p,i,ids,final,run,audit,ptr,zero,hd,hist,pay,len,
    Mixed.Sweep.release_log (divider_rows hist) lg sp split rows,sp,split,rows⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
