module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Depart
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Marked
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Sweep
public import DCH.Unified.Merger.TwoPhaseEngine.Resume
public import DCH.Unified.Merger.TwoPhaseEngine.ReleasedPartition
import Mathlib.Tactic

/-! Dispatch the marked sweep and release the patch while retaining the decoder tape and every event divider. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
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
open Mixed.Sweep (Item sites mid enter remove_patch)
open DisjointCoreTwoPhase (arg)
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {d : Bool}
  {y z t : State} {x : Data} {h base g f o rest : Heap} {items : List (Item S T H)}
  {events : List Event} {ids : List ℕ} {ys : List SiteData}

theorem resumed (pre : Mixed.Sweep.Input x d τ h (o ∪ base) (enter y z) items [])
    {loc : Point → Loc} (data : Ribbon.Scanner x (!d) τ h S T H loc)
    (access : Ribbon.Locator x (!(!d)) τ loc) (search : Bool → Update.Query)
    (W : EdgeWindows S (discretize T H))
    {v : Opening.Mem} {q limit : ℕ} {vs : List Loc}
    (pad : Padded z vs q o) (sep : o.Disjoint base)
    {B : ℕ} (ok : ∀ i ∈ items, Ready x d τ h z.heap B i)
    (cap : z.size + (items.map (Budget B)).sum ≤ limit) :
    let start := mid v y z (fun _ => .nil) (fun _ => .nil) .nil
    ∃ v' t last a b ys events tested picked i ids final,
      let out := mid v' t last a b .nil
      let cost := 14+(i+charge B items.length picked)+C_col_free*(1+vs.length)
      (resume d).Runs start out cost limit ∧ SweepAudit (resume d) start out cost limit ∧
      t.reg (port 0) = .nil ∧ saved t (arg 9) = .nil ∧ saved t (Emit.source 3) = headE events ∧
      History x d h τ W (o ∪ base) (enter y z) [] items t.heap t ys events tested picked i ∧
      Ledger (sites items) ⟨[],ys,tested,picked⟩ i ∧ events.length ≤ 2*picked ∧
      Contact.Log out.heap events ∧ Split t.heap o out.heap ∧ Split out.heap (Emit.eventHeap events) final ∧
      Region final base (ids ++ ys.flatMap SiteData.ids ++ dividers events) := by
  intro start
  obtain ⟨u,r,eq⟩ := gather v y z (fun _ => .nil) (fun _ => .nil) .nil
  obtain ⟨t,a,b,w,r',ys,events,r,p,i,ids,rest,go,_,ptr,zero,hd,hist,pay,len,lg,part,region⟩ :=
    sweep_runs pre data access search W (fun _ => .nil) (fun _ => .nil) u r ok cap
  obtain ⟨out,final,sp,split,rows⟩ := remove_patch part region sep
  obtain ⟨v',last,run,rfl⟩ := resume_runs eq go sp pad
  exact ⟨v',t,last,a,b,ys,events,r,p,i,ids,final,run,sweep_audit run,ptr,zero,hd,hist,pay,len,
    Mixed.Sweep.release_log (Refinement.divider_rows hist.legacy) lg sp split rows,sp,split,rows⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
