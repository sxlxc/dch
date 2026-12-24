module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenHitRecord
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalIndex
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexProjection
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Owner
import Mathlib.Tactic

/-! A stationary target is read through a live locator or a surviving shortcut. -/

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
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}




namespace Indexing.Old
open Retiring EnclosedSpan EnclosedSpan.SweepEdges
open EnclosedSpan.SweepEdges.MachineArc
open SpineFront
variable {r₀ : Block.Frame (3+N)} (q : Block.Routed r₀ y events div initial final s a elapsed work)
  {zl x w zr z : SiteData} {tab : IncidentTable} {d : Bool} {l ln rn : Line}

theorem destination (mem : z ∈ job.data.archive b)
    (kind : (z.endAt d).kind = .established)
    (line : l ∈ (z.endAt d).line) (hit : l.hitB.isSome) :
    (∃ v ∈ job.data.lane (!b), l.hitA = some v ∧ l.route = none) ∨
    (∃ c ∈ surviving job (!b), l.route = some c.addr) := by
  have read := old_targets job ((old_index job).2 (!b))
  rw [Bool.not_not] at read
  obtain ⟨t,mt⟩ := Option.isSome_iff_exists.mp hit
  obtain ⟨src,v,mv,s,ms,h⟩ := read z mem d kind l line t mt
  obtain ⟨_,_,slab⟩ := job.post.slab
  obtain ⟨_,_,_,live,_⟩ := slab.input
  have ok := unique_names (x:=job.x) (List.nodup_cons.mp live.graph.unique).2
  cases s with
  | inl u =>
    obtain ⟨rfl,_⟩ := h
    have m : v ∈ job.x.lane (!b) := by simpa [HitBalance.slots] using ms
    refine .inl ⟨v,job.post.model.other.symm ▸ m,mv,?_⟩
    rcases src with ⟨empty_,_⟩|⟨c,mc,_,shared⟩
    · exact empty_
    have no := ok.copies (in_all m) mc
    rcases shared v mv with rfl|rfl <;> simp [Cut.ids] at no
  | inr c =>
    have m : c ∈ job.x.cuts (!b) := by simpa [HitBalance.slots] using ms
    refine .inr ⟨c,by simpa [surviving,CutList.retainedCuts] using m,?_⟩
    have addr := ok.route src mv ms h
    obtain ⟨rfl,rfl⟩ := h
    rcases src with ⟨_,on_⟩|⟨k,_,route,_⟩
    · exact (ok.copies (on_ _ mv) (Cut.both m) (by simp [Cut.ids])).elim
    rw [route] at addr
    exact route.trans (congrArg some addr)

theorem locate (job : Work root I J K G u b flip p xs h f src out) :
    ∃ tab, Located job tab := by
  have read (v) (m : v ∈ job.data.all) :
      ∃ idx, TaggedLane.ViewIndex job.ext v idx (TaggedLane.MaskedAt job.x h v) := by
    obtain ⟨d,md⟩ := Ticket.locate m
    exact (job.post.live d v md).2
  refine ⟨fun v => if hv : v ∈ job.data.all then (read v hv).choose else .blank 0,?_⟩
  intro v mv
  exact ⟨_,(read v mv).choose_spec,by simp [mv]⟩

theorem origin_live (mem : z ∈ job.data.archive b) (plain : z.owner = none)
    (d : Bool) : (z.endAt d).vertex ∈ job.data.all := by
  rw [job.post.archive] at mem
  obtain ⟨prior,keep⟩ := List.mem_filter.mp mem
  have off : z.addr ∉ (job.rows.map Prod.snd).map SiteData.addr :=
    fun n => of_decide_eq_true keep (.inr n)
  obtain ⟨west,east,_⟩ := job.post.clean _ _ prior plain ((Extract.exterior ..).mpr
    ⟨List.mem_map_of_mem prior,off⟩)
  obtain ⟨_,_,slab⟩ := job.post.slab
  obtain ⟨_,_,_,live,_⟩ := slab.input
  have old : (z.endAt d).vertex ∈ job.x.all := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp prior
    obtain ⟨_,l,r,_⟩ := (live.graph.resident b).rows i hi
    cases d
    · exact l.1
    exact r.1
  obtain ⟨side_,ms⟩ := Ticket.locate old
  exact in_all (Start.Bridge.retained job ms (by cases d;exact west;exact east))

theorem accessible (loc : Located job tab) (mem : z ∈ job.data.archive b)
    (plain : z.owner = none) (d : Bool) : Reach (fun v => (tab v).addr) q.output.heap (z.endAt d) := by
  have old := closed_at q (DisjointCoreCreate.Log.both mem)
  have read : (z.endAt d).stored job.x q.output.heap := by
    cases d
    · exact old.lo
    exact old.hi
  refine ⟨read.2.1,fun _ => ?_,?_⟩
  · obtain ⟨row,rd,ptr⟩ := ptr_of_located loc (origin_live mem plain d)
    exact ⟨row,output_ext q _ _ rd,ptr⟩
  intro est l line
  refine ⟨(read.2.2 _ line).2.2.1,?_⟩
  intro has no
  rcases destination mem est line has with ⟨v,mv,key,_⟩|⟨c,_,key⟩
  · obtain ⟨row,rd,ptr⟩ := ptr_of_located loc (in_all mv)
    exact ⟨_,key,Pull.active q mv,row,output_ext q _ _ rd,ptr⟩
  rw [no] at key
  contradiction

variable {M : ℕ} {image : SourceMap M} {r : Fin M → Word} {inv : Signals} {left right : Bool}

theorem collect (at_ : r ∘ image = inv) (nil : inv 51 = .nil)
    (west : left → held inv false x zl ln) (east : right → held inv true w zr rn)
    (sub : dropped zl x w zr left right ⊆ job.data.archive b)
    (plain : ∀ z ∈ dropped zl x w zr left right, z.owner = none) (free : LogBank) :
    ∃ t, (record image left right).Runs (Banks.store r free q.output.heap)
        (Banks.store r t q.output.heap) (logCost image left right) q.output.size ∧
      ∀ tab, Located job tab → t ∘ ledger = log (fun v => (tab v).addr) zl x w zr left right := by
  have run (tab) (loc : Located job tab) :
      ∃ t, (record image left right).Runs (Banks.store r free q.output.heap)
          (Banks.store r t q.output.heap) (logCost image left right) q.output.size ∧
        t ∘ ledger = log (fun v => (tab v).addr) zl x w zr left right := by
    have both {z} (m : z ∈ dropped zl x w zr left right) :
        Both (fun v => (tab v).addr) q.output.heap z :=
      ⟨accessible q loc (sub m) (plain _ m) false,accessible q loc (sub m) (plain _ m) true⟩
    exact record_runs at_ nil (ln:=ln) (rn:=rn)
      (fun h => ⟨west h,both (by simp [dropped,h]),both (by simp [dropped,h])⟩)
      (fun h => ⟨east h,both (by simp [dropped,h]),both (by simp [dropped,h])⟩) free
  obtain ⟨tab,loc⟩ := locate job
  obtain ⟨t,go,_⟩ := run tab loc
  refine ⟨_,go,?_⟩
  intro tab' loc'
  obtain ⟨t',go',eq⟩ := run tab' loc'
  have e := deterministic go go'
  have same : t = t' := funext fun i => (Banks.right_reg r t q.output.heap i).symm.trans
    ((congrArg (fun s => s.reg (Banks.right M logWidth i)) e).trans (Banks.right_reg ..))
  exact same.symm ▸ eq

end Indexing.Old
end DCH.Unified.Merger.PhysMergerFinal.Finish
