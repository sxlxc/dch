module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Picks
import Mathlib.Tactic

/-! Decompose the old marked points using the physical identifiers of the extracted slab. -/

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
open Start.Bridge (Taken Searches sorting)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}

open Start.Refinement (preparation prepareRate extras)
open Start.Launch (oldInner oldOuter edited)
open ColumnRay Historical MergerCharges
open Mixed.Sweep (Wide)

variable {first : First a target elapsed τ}

open DCH.Merger.Physical BridgeCode
open PhysMergerStep Fusion Overlay
open DisjointCoreWindow.History

def marks (τ : Params) (x : Data) := Second.marked τ (x.both.filter fun z => z.owner.isNone)

namespace Selection
variable {S V : Finset Point} {H L : Finset Shortcut} {view : SpliceView}
  {z : SiteData} {q : Point} {d : BoundRec} {side : Bool} {x : Data}

theorem marked_iff {zs : List SiteData} :
    q ∈ Second.marked τ zs ↔ ∃ z ∈ zs, ∃ d ∈ [z.lo,z.hi],
      d.kind = .established ∧ d.vertex.eval τ = q := by
  rw [Second.marked,List.mem_toFinset,List.mem_filterMap]
  constructor
  · rintro ⟨v,m,h⟩
    obtain ⟨z,mz,md⟩ := List.mem_flatMap.mp m
    exact ⟨z,mz,v,md,by simpa using h⟩
  rintro ⟨z,mz,v,md,k,rfl⟩
  exact ⟨v,List.mem_flatMap.mpr ⟨z,mz,md⟩,by simp [k]⟩

theorem appended (τ : Params) (zs ys : List SiteData) :
    Second.marked τ (zs ++ ys) = Second.marked τ zs ∪ Second.marked τ ys := by
  simp only [Second.marked,List.flatMap_append,List.filterMap_append,List.toFinset_append]

private theorem named {e : SiteEnd S V H} (match_ : d.matches τ side e)
    (kind : d.kind = .established) :
    ∃ c ∈ e.names, c.origin = d.vertex.eval τ := by
  cases e with
  | equality => exact Kind.noConfusion (kind.symm.trans match_.1)
  | selected c => exact ⟨c,List.mem_cons_self,match_.2.1.symm⟩

theorem from_alignment {bs : List (SiteBand S V H)} {rows : List (Bool × SiteData)}
    (aligned : bs.Forall₂ (HistoricalRow τ view L) rows) :
    Second.marked τ (rows.map Prod.snd) ⊆ siteOrigins bs := by
  intro q m
  obtain ⟨z,mz,d,md,k,rfl⟩ := marked_iff.mp m
  obtain ⟨⟨flag,z⟩,rowMem,rfl⟩ := List.mem_map.mp mz
  obtain ⟨band,mb,hist⟩ := Seek.row_of aligned rowMem
  cases band with
  | ordinary o =>
    cases o with
    | inverted => cases flag <;> contradiction
    | normal a b =>
      cases flag
      · obtain ⟨lo,hi,_⟩ := hist
        rcases List.mem_cons.mp md with rfl|tail
        · obtain ⟨c,mc,eq⟩ := named lo k
          exact mem_siteOrigins.mpr ⟨a,b,c,mb,List.mem_append_left _ mc,eq⟩
        obtain rfl := List.mem_singleton.mp tail
        obtain ⟨c,mc,eq⟩ := named hi k
        exact mem_siteOrigins.mpr ⟨a,b,c,mb,List.mem_append_right _ mc,eq⟩
      contradiction
  | reversed i j =>
    cases flag
    · cases i <;> cases j <;> contradiction
    cases i <;> cases j <;> simp only [HistoricalRow] at hist
    obtain ⟨_,_,_,_,_,lo,hi,_⟩ := hist
    rcases List.mem_cons.mp md with rfl|tail
    · exact Kind.noConfusion (k.symm.trans lo.1)
    obtain rfl := List.mem_singleton.mp tail
    exact Kind.noConfusion (k.symm.trans hi.1)

theorem slab_ids (first : First a target elapsed τ) :
    first.pass.ctx.toSlab.ids = (job.rows.map Prod.snd).map SiteData.addr := by
  obtain ⟨_,_,_,eq,_,_,_,order,_⟩ := job.ordered.exists
  rw [←first.pass.order.ids,order.ids]
  unfold TwoPhaseEngine.Slab.ids TwoPhaseEngine.Slab.sites
  rw [eq]

theorem in_spine {g h : Heap} (ov : SpineOverlay x g h)
    (m : z ∈ x.both.filter fun z => z.owner.isNone) :
    z ∈ spine x := by
  obtain ⟨mem,plain⟩ := List.mem_filter.mp m
  have inc (d) : History.plain x d ⊆ spine x := by
    rw [←ov.streams]
    exact fun _ m => (List.mem_filter.mp m).1
  rcases List.mem_append.mp mem with l|r
  · exact inc false (List.mem_filter.mpr ⟨(x.serial_perm false).mem_iff.mpr l,plain⟩)
  exact inc true (List.mem_filter.mpr ⟨(x.serial_perm true).mem_iff.mpr r,plain⟩)

theorem prior (first : First a target elapsed τ) :
    marks τ job.x ⊆ priorOrigins first ∪ marks τ job.data := by
  intro q m
  obtain ⟨z,mz,d,md,k,eq⟩ := marked_iff.mp m
  obtain ⟨mb,plain⟩ := List.mem_filter.mp mz
  by_cases hit : z.addr ∈ first.pass.ctx.toSlab.ids
  · obtain ⟨w,mw,id⟩ := List.mem_map.mp hit
    obtain ⟨_,_,_,_,live,ov,_⟩ := job.post.indices
    have all := ArchivePath.unique live.graph
    rw [ArchivePath.both_eq] at all
    have mem : w ∈ spine job.x := by
      obtain ⟨_,_,split⟩ := first.pass.ctx.contiguous
      rw [show spine job.x = _ from split]
      exact List.mem_append_right _ (List.mem_append_left _ mw)
    have same := List.inj_on_of_nodup_map all (Extract.in_archive ov mem) mb id
    subst z
    exact Finset.mem_union_left _ (from_alignment first.pass.ctx.aligned
      (marked_iff.mpr ⟨w,mw,d,md,k,eq⟩))
  rw [slab_ids first] at hit
  apply Finset.mem_union_right
  unfold marks
  rw [job.post.plain]
  exact marked_iff.mpr ⟨z,List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨mb,decide_eq_true hit⟩,plain⟩,d,md,k,eq⟩

end Selection


end DCH.Unified.Merger.PhysMergerFinal.Finish
