module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Mounted
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine Start.Decode
open GuardWindowBridge Schedule
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)}
  {p q : SiteEnd S T H} {s : PayloadState S} {j : Refine.Job S T H} {tab : CandidateTable S}
  {os out : List Op} {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {zs : List SiteData} {events : List Event}


open Start
open MergerCharges CertRefine
variable {x : Data} {sd : Bool} {h base : Heap} {loc : Point → Loc}
  {v t : State} {m B limit k : ℕ} {a b : Contact.Bank} {z : Forward.Aux} {r : Forward.Scratch}

theorem run (data : Ribbon.Scanner x sd τ h S T H loc)
    (access : Ribbon.Locator x (!sd) τ loc)
    (reg : Region v.heap base j.z.ids)
    (work : Worklist v.heap [j.z]) (head : v.reg (port 0) = .ptr j.z.addr)
    (zero : saved v (arg 9) = .nil) (hd : saved v (Emit.source 3) = .nil)
    (start : saved v (arg 3) = .nil)
    (room : Space m [j] [])
    (cap : peak base m + 10 * probes [j] + 10 + 2*B ≤ limit)
    (inc : Seed.Contains h base) (prep : PreparedJobs x sd τ [j])
    (live : ProbeReady x sd τ h v j) (cur : Straddles x sd τ v.heap j)
    (search : Bool → Update.Query)
    (available : Forward.Available x sd h τ v.heap j B)
    (above : Above (discretize T H) j) (frame : CandidateFrame tab j.a.point j.d.point j.state.rows)
    (a b : Contact.Bank) (z : Forward.Aux) (r : Forward.Scratch) :
    ∃ o ys n, perform.Runs (Forward.load v a b z r) o n limit ∧
      Output τ base tab j (RegisterMap.gather pins o) ys ∧ Bill τ j W B n ys ∧
        Carries x sd [j] ys := by
  have model := (prep j List.mem_cons_self).2.2
  obtain ⟨u,a',b',z',r',rows,fresh,results,entries,cost,batch,rest,phy,ops,go,_,nil,_,_,_,sites,
    _,emit,_,_,pivots,num,near,pay,sp,layout,len,extra,_,read,ptr,forest,count,park,nd,_,_,carry,_⟩ :=
    Forward.cell_of_routes (W:=W) (prior:=[]) data access (by simpa using reg)
      work head zero (by constructor <;> simp) hd room (by simpa using cap) inc prep live cur
      search available a b z r
  have empty : fresh = [] := by simpa using (held forest model above frame emit park).1
  subst fresh
  have batch_empty : batch = [] := by simpa using len
  subst batch
  obtain rfl := empty_events sp
  have same : phy = base := empty_frame (by simpa [DisjointCoreBack.dividers] using extra)
  subst phy
  rw [start] at read ptr
  obtain ⟨t,ys,flush,ok,perm⟩ := flushed forest above frame model count park
    (by simpa using layout) sites read ptr nil nd
  obtain ⟨o,both,eq⟩ := run_flush go flush
  refine ⟨o,ys,_,both,eq.symm ▸ ok,?_,fun rows z m => carry rows z (perm.subset m)⟩
  cases forest with
  | cons trace enc tail =>
    cases tail
    refine ⟨_,_,_,_,_,trace,perm.symm,?_,pay,?_,num,near,?_⟩
    · subst rows
      exact ordered enc (ordinary trace above).1
    · simpa [reportEvents] using pivots
    simp only [count,decisions,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,price]
    omega

end DCH.Unified.Merger.PhysMergerFinal.Border
