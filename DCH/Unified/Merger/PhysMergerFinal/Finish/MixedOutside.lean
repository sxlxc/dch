module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MixedKept
import Mathlib.Tactic

/-! A retained owner is represented outside the new divider interval and is never requeued. -/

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

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)



open DisjointCoreCreate Relabel
open ArchiveNames
namespace Assemble
variable {ctx : Context q} (c : Records q ctx) (ids : List ℕ) (g : Heap)
  (pre post : Bool → List SiteData) (rim : List Loc)
  {z : SiteData} {o : OwnerRec} {d : Bool} {k : Heap} {j : Job}


open SpineCore.Init SpineCore.Init.Cross
open Reverse (EventAt)
open Contact (firstNode lastNode)
open Ticket (Trace Stamped Mark)
open Set
variable {item : Event} {pt : Mark job τ} {ms : List (Mark job τ)}
  {east : Bool} {e : EventAt job τ}

open Overlay
open Codec.Source (Label)
variable {A B : Inputs} {u₁ v₁ a₁ : Point} {i n : ℕ}

variable {bs : List (SiteBand (Launch.oldInner job τ) (Launch.edited job τ) (Launch.family job τ))}
  {x₁ x₂ : ℝ} {m : Mark job τ} {it : Event} {ii : CrossingWire.Item}
open Launch (oldInner edited oldOuter family)

open DisjointCoreCreate.Bridge (Consecutive)
variable {cols : Columns}

theorem avoids {S : Finset Point} (ctx : Stage2Input τ (frontSource job.post))
    (e : EdgeEquality (oldOuter job τ) S ∅)
    (live : Adjacent (upperVertices (edited job τ)) e.l e.r) :
    e.point.1 ∉ Icc (job.lo.eval τ).1 (job.hi.eval τ).1 := by
  intro hit
  apply CutList.removed_absent ctx.fr.edit
  rcases le_total e.point.1 ctx.view.old.1 with l|r
  · have eq := at_column (ctx.fr.edit.old_left_link ctx.fr.left) (e:=e) ⟨hit.1,l⟩
    rw [eq.2];exact upperVertices_subset _ live.2.1
  have eq := at_column (ctx.fr.edit.old_right_link ctx.fr.right) (e:=e) ⟨r,hit.2⟩
  rw [eq.1];exact upperVertices_subset _ live.1

theorem stays_off (ctx : Stage2Input τ (frontSource job.post))
    (w : Joint (painted τ I K) d)
    (l : Adjacent (upperVertices ((painted τ J G).side d).toFinset) w.e.l w.e.r)
    (r : Adjacent (upperVertices ((painted τ J G).side (!d)).toFinset) w.i.l w.i.r) :
    w.e.point.1 ∉ Icc (job.lo.eval τ).1 (job.hi.eval τ).1 := by
  by_cases side : d = b
  · subst d;exact avoids ctx w.e l
  have eq : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  subst d
  rw [←w.same]
  cases b <;> exact avoids ctx w.i r

theorem transferred {w : Joint A d}
    (l : Adjacent (upperVertices (B.side d).toFinset) w.e.l w.e.r)
    (r : Adjacent (upperVertices (B.side (!d)).toFinset) w.i.l w.i.r) :
    Flag B w.e.l w.e.point.1 := by
  have h := Compare.on_line w.i.edge.2.2.1 w.i.along
  have m := w.i.column
  rw [w.same] at h m
  obtain ⟨i,j,eq,eq',il,ir,jl,jr⟩ := DisjointCoreCreate.Bridge.equalities l r w.e.column m
    (Compare.on_line w.e.edge.2.2.1 w.e.along) h
  have rises : Axis.Opens i j := by rw [Axis.Opens,il,ir,jl,jr];exact w.slope
  exact ⟨d,⟨i,j,eq'.trans eq.symm,rises⟩,il,congrArg Prod.fst eq⟩

theorem kept_flag (ctx : Stage2Input τ (frontSource job.post))
    (m : Model τ (painted τ I K) I job.x cols) (mo : o ∈ owners job.data) :
    ∃ x, Flag (painted τ J G) (o.leftSrc.eval τ) x ∧
      x ∉ Icc (job.lo.eval τ).1 (job.hi.eval τ).1 := by
  obtain ⟨z,mz,own⟩ := List.mem_filterMap.mp mo
  obtain ⟨d,md⟩ : ∃ d, z ∈ job.data.archive d :=
    (List.mem_append.mp mz).elim (fun l => ⟨false,l⟩) (fun l => ⟨true,l⟩)
  obtain ⟨mem,prior,safe⟩ := safe_owner md own
  obtain ⟨_,_,hit⟩ := old_support (job:=job) mem own
  have keep := Codec.preserved (A:=painted τ I K) (B:=painted τ J G)
    hit.pairs (retain_pairs prior safe hit.pairs)
    (fun d => (m.cert.directions d).source.trans (m.pad.legal.side_canonical d)) ctx.chains
  obtain ⟨w,desc⟩ := m.describe prior
  have left := keep.left _ _ desc.left.symm w.e.edge
  have right := keep.right _ _ desc.right.symm w.i.edge
  exact ⟨_,desc.left.symm ▸ transferred (w:=w) left right,stays_off ctx w left right⟩

private theorem simple_bare {I J : Inputs} {x : Data} {t : Params} (pad : TieBookWrapper.Padded I J) (c : BareCertificate t J x) :
    (x.all.map (Loc.eval t)).Nodup := by
  have nd (d : Bool) : (J.side d).Nodup := by
    rw [pad.legal.side_canonical]
    exact (upperChain_increasing _).imp (fun h e => h.ne (congrArg Prod.fst e))
  rw [Data.all,List.map_append,(c.directions false).source,(c.directions true).source]
  refine List.nodup_append.mpr ⟨nd _,nd _,?_⟩
  intro p hp q hq e
  subst q
  exact Finset.disjoint_left.mp pad.apart (List.mem_toFinset.mpr hp) (List.mem_toFinset.mpr hq)

theorem job_apart (pass : Passage first s y events div initial final work)
    (m : Model τ (painted τ I K) I job.x cols)
    (triples : NoThreeCollinear (oldOuter job τ ∪ edited job τ : Finset Point))
    (pad : TieBookWrapper.Padded J (painted τ J G))
    (mj : j ∈ c.plan.jobs) (mo : o ∈ owners job.data) :
    j.a.eval τ ≠ o.leftSrc.eval τ := by
  intro eq
  rcases trace q c pass mj with ⟨_,u,inc,old,_⟩|⟨⟨d,e⟩,n,issued⟩
  · obtain ⟨mem,safe⟩ := kept_iff.mp mo
    obtain ⟨z,mz,own⟩ := List.mem_filterMap.mp mem
    obtain ⟨y,my,own'⟩ := List.mem_filterMap.mp inc.mem
    obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
    obtain ⟨_,_,post⟩ := job.post.slab
    have a := (owner_access live.graph my own').2.2 false
    have b := (owner_access live.graph mz own).2.2 false
    rw [←old] at eq
    have same := List.inj_on_of_nodup_map (simple_bare m.pad m.cert) a b eq
    cases owner_source_unique live.graph post.logical inc.mem mem (d:=false) same
    exact safe inc.damaged
  have flag := issue_column (Reverse.history first).repaired issued (.inl n)
  rw [eq] at flag
  obtain ⟨x,prior,miss⟩ := kept_flag first.pass.ctx m mo
  rw [prior.single flag pad.apart] at miss
  exact miss (Ticket.regenerated first.pass.ctx (Reverse.history first).repaired rfl rfl triples n)

end Assemble
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
