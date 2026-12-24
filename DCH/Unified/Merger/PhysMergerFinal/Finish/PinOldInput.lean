module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinCollect
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Range.Lead
import Mathlib.Tactic

/-! Obtain all early and late cache seeds from the original pivot and the physical queue. -/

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
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)

open SpineCore.Init DisjointCoreTwoPhase
open Overlay Historical PhysMergerStep
open CertRefine.Seed (Contains)
open DisjointCoreBack.Hull
open Start.Probe (TableWidth TableMem)
open TwoPhaseEngine.FrontWire (Source Load)
namespace PinUndo
variable {d : Bool} {z : SiteData} {τ : Params}

theorem old_seed
    (mz : z ∈ job.rows.map Prod.snd) (eq : z.polarity = b) :
    ∃ l ∈ z.lo.line, l.b ∈ job.data.lane (!b) ∧ job.t.heap.lookup l.addr = some (lineRow l) ∧
      ¬scalarTag job.t.heap l.b.addr := by
  obtain ⟨_,_,post⟩ := job.post.slab
  obtain ⟨t,⟨ctx,_,same,_⟩,pad⟩ :=
    (job.ordered.and (TieBookWrapper.padded post.logical.legal K)).exists
  obtain ⟨⟨flag,z⟩,mem,rfl⟩ := List.mem_map.mp mz
  rw [←same] at mem
  have side : z.polarity = if flag then b else !b :=
    (ctx.toSlab.archive (d:=flag) (z:=z)
      (List.mem_map.mpr ⟨(flag,z),List.mem_filter.mpr ⟨mem,by simp⟩,rfl⟩)).2.2
  have active : flag = true := by
    cases flag
    · cases b <;> simp_all
    rfl
  subst flag
  obtain ⟨band,_,hist⟩ := Seek.row_of ctx.aligned mem
  cases band with
  | ordinary o => cases o <;> contradiction
  | reversed i j =>
    cases i <;> cases j <;> simp only [HistoricalRow] at hist
    obtain ⟨e,_,_,_,_,lo,_⟩ := hist
    obtain ⟨_,_,l,ml,adj,hit⟩ := lo
    obtain ⟨_,mb,lk,_⟩ := ((job.post.closed _ mz).lo.2.2 _ ml)
    have mb' : l.b ∈ job.x.lane (!b) := by
      have mv : l.b.eval t ∈ upperVertices ((painted t J G).side (!b)).toFinset := adj.2.1
      rw [←mem_upperChain,←(ctx.chains (!b)).order] at mv
      obtain ⟨v,mv,s⟩ := List.mem_map.mp mv
      change v ∈ job.data.lane (!b) at mv
      rw [job.post.model.other] at mv
      exact SpineCore.Init.Compare.eval_inj (x:=job.x) ctx.cert.bare pad (inAll mv) mb s ▸ mv
    refine ⟨_,ml,by rwa [job.post.model.other],lk,?_⟩
    obtain ⟨_,_,_,live,_⟩ := post.input
    have side := ctx.cert.directions (!b)
    have order : (job.x.lane (!b)).map (Loc.eval t) = UpperChain ((painted t J G).side (!b)).toFinset := by
      rw [←job.post.model.other]
      exact (ctx.chains (!b)).order
    have safe : ¬ SpineFront.Sheltered (job.x.lane (!b)) l.b := by
      refine Reverse.Range.equality_eastern (e:=e) order
        side.owners rfl ?_ mb' adj hit
      intro ne
      obtain ⟨i,mi⟩ := Option.ne_none_iff_exists'.mp ne
      have f := live.graph.shortcut _ mb _ mi
      rw [lane_side live.graph mb'] at f
      obtain ⟨_,mk,rfl⟩ := List.mem_map.mp f
      exact ⟨_,mk,mi⟩
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mb'
    have rows := job.post.lanes (!b)
    rw [job.post.model.other] at rows
    obtain ⟨q,read,_,_,_,_,_,_,tag⟩ := (rows.cells i hi).2.2.1
    rw [eq] at read tag
    have inc : Contains job.ext job.t.heap := fun _ _ lk =>
      (swapSplit job.post.split).read (TieBookWrapper.leftRead lk)
    rintro ⟨_,rd,same⟩
    cases Option.some.inj ((inc _ _ read).symm.trans rd)
    rw [tag.resolve_right (fun m => safe m.2)] at same
    cases key : l.b.shortcut <;> simp [key,optPtr] at same

def earlyInput (i : Reg firstCount) : Source TableWidth :=
  if i = 4 then .copy (Start.editArg 0) else .clear
def lateInput (i : Reg otherCount) : Source TableWidth :=
  if i = 4 then .copy (Start.editArg 1) else
    if i = 5 then .copy (Start.editArg 126) else .clear

theorem early_of_input {m : TableMem} (job : Work root I J K G u b flip p xs h f src out)
    (sp : Split m.heap h f) (ptr : m.reg (Start.editArg 0) = .ptr (u p)) :
    ∃ initial reg, Load m earlyInput initial ∧ early.Runs ⟨initial,m.heap⟩ ⟨reg,m.heap⟩ 46003 m.size ∧
      Early job.x b job.a.pivot reg := by
  obtain ⟨_,_,post⟩ := job.post.slab
  obtain ⟨_,_,_,live,ov⟩ := post.input
  have links := (old_links live ov b).extend (g:=m.heap) (fun _ _ lk => sp.read lk)
  obtain ⟨l,r,cut,_⟩ := job.post.model.span
  let initial := fun i : Reg firstCount => if i = 4 then m.reg (Start.editArg 0) else .nil
  have plain {v : Loc} (e : v ∈ [job.lo,job.a.pivot,job.hi]) : ¬scalarTag m.heap v.addr := by
    have mem : v ∈ job.x.lane b := by rw [cut]; exact List.mem_append_right _ (List.mem_append_left r e)
    obtain ⟨_,rd,_⟩ := (Extract.viewed live ov (inAll mem)).1
    rintro ⟨row,lk,hit⟩
    cases Option.some.inj ((sp.read rd).symm.trans lk)
    exact post.decoded _ e ⟨_,rd,hit⟩
  obtain ⟨reg,go,stored⟩ := early_runs (m:=⟨initial,m.heap⟩) links (v:=job.a.pivot)
    (pre:=l++[job.lo]) (post:=job.hi::r) (by simpa using cut) (plain (by simp))
    (by intro v eq; simp at eq; subst v; exact plain (by simp)) rfl
    (by simp [initial,ptr,post.pivot])
  exact ⟨initial,reg,fun i => by simp only [initial,earlyInput];split <;> rfl,go,stored⟩

theorem late_of_input
    {m : TableMem} (same : frontSnapshot m = job.t) :
    ∃ initial reg, Load m lateInput initial ∧ late.Runs ⟨initial,m.heap⟩ ⟨reg,m.heap⟩ 22000 m.size ∧
      Captured job.data b reg (List.finRange 24) (job.rows.map Prod.snd) := by
  have inc : Contains job.ext job.t.heap := fun _ _ lk =>
    (swapSplit job.post.split).read (TieBookWrapper.leftRead lk)
  let initial := fun i : Reg otherCount => if i = 4 then m.reg (Start.editArg 1) else
    if i = 5 then m.reg (Start.editArg 126) else .nil
  have links : Links job.data (!b) job.t.heap :=
    (make_links (job.post.lanes _) job.post.pins.endpoints
      (fun v mv i mi => List.mem_map.mpr (job.post.targets _ v mv i mi))).extend inc
  have ready : Ready job.data b job.t.heap (job.rows.map Prod.snd) :=
    ⟨links,job.post.queue,fun _ mz => (job.post.closed _ mz).closed,fun _ mz => old_seed mz⟩
  have lo := job.west
  have first := job.post.head
  rw [←same] at lo first
  have left : Field job.t.heap job.lo.addr 4 (TieBookWrapper.bit b) := by
    obtain ⟨_,_,cut,new⟩ := job.post.model.span
    have mem : job.lo ∈ job.data.lane b := by simp [new]
    obtain ⟨_,rd,_,e,_⟩ := job.post.nodes _ _ mem
    exact ⟨_,inc _ _ rd,e⟩
  rw [←same] at ready left
  obtain ⟨reg,go,stored⟩ := late_runs (m:=⟨initial,m.heap⟩) ready first ⟨_,lo,left⟩ rfl
    (by simpa using job.post.small.2)
  exact ⟨initial,reg,fun i => by simp only [initial,lateInput];split_ifs <;> rfl,go,stored⟩

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
