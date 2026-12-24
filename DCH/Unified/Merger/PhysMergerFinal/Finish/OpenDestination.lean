module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenCircuit
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IncidentOrigins
import Mathlib.Tactic

/-! Route the captured bridge tickets through the table reconstructed after the enlarged sweep. -/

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

set_option maxRecDepth 16384
namespace Block
open DisjointCoreCreate Relabel
open ArchiveNames
open Assemble
variable {M γ : ℕ} {D : Directory} {k : ℕ} {r : Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work}
  {ctx : Context q} {c : Records q ctx} {x : Data} {w : SpineBack.Window}
  {ids : List ℕ} {g t : Heap} {pre post : Bool → List SiteData} {rim : List Loc}

open GraphRows
variable {a' : Body q c} {name : Name}


namespace Provisional
variable {v : OwnerPatch.Saved}
open OwnerPatch

theorem fresh_job (sn : Provisional a' D x name) (s : Booked D k q ctx)
    {d : Bool} {o : OwnerRec} (inc : Ticket.Incident job d o) :
    ∃ z ∈ owners x, o.leftSrc.addr = z.leftSrc.addr ∧ o.rightSrc.addr = z.rightSrc.addr := by
  obtain ⟨j,m,left,right⟩ := serves q c inc
  obtain ⟨p,mp,e⟩ := (Indexing.zipped a'.alloc.writes).1 _ m
  have part : p.1.owner p.2 ∈ a'.patches := List.mem_map_of_mem mp
  have mem := (a'.patches_sub s.edit s.search sn.fc _).mpr
    ⟨_,List.mem_append_right _ part,rfl⟩
  exact ⟨_,mem,show o.leftSrc.addr = p.1.a.addr from congrArg Loc.addr (e.symm ▸ left : p.1.a = o.leftSrc).symm,
    show o.rightSrc.addr = p.1.b.addr from congrArg Loc.addr (e.symm ▸ right : p.1.b = o.rightSrc).symm⟩

theorem dest (sn : Provisional a' D x name) (s : Booked D k q ctx)
    (circuit : PinCourse.Circuit x (a'.sewn D name) w) (sub : w.sites.full ⊆ x.both)
    (captured : Ticket.Captured job v) :
    ∃ dest : OwnerPatch.Map, OwnerPatch.Ready (a'.sewn D name) v dest ∧ Lands x v dest ∧
      Consistent v dest ∧ Origin job x v dest := by
  obtain ⟨live,logic⟩ := sn.live s circuit sub
  have choose_ (key : Key) (ok : enabled v key) : ∃ o, Refer job x v key o := by
    obtain ⟨old,inc,_,cap⟩ := captured.eligible ok
    obtain ⟨o,m,l,r⟩ := sn.fresh_job s inc
    exact ⟨o,m,old,inc,cap,l,r⟩
  let dst (key : Key) := if ok : enabled v key then (choose_ key ok).choose.addr else 0
  have get (key) (ok : enabled v key) : dst key = (choose_ key ok).choose.addr := by
    unfold dst;rw [dite_eq_left ok]
  have land : Lands x v dst := by
    intro key ok
    exact ⟨_,(choose_ key ok).choose_spec.1,(get _ ok).symm⟩
  have orig : Origin job x v dst := by
    constructor
    · intro key ok o m e
      have a := (choose_ key ok).choose_spec
      have eq := equal_addr sn.raw.unique_body m a.1 (e.trans (get _ ok))
      exact eq.symm ▸ a.2
    intro d old inc o m l _
    obtain ⟨j,en⟩ := captured.covers inc
    have ok : enabled v (d,j) := en
    obtain ⟨z,iz,_,lz,_⟩ := (choose_ (d,j) ok).choose_spec.2
    have same : old = z := inc.unique iz
    subst z
    have matched := left_unique live.graph logic m (choose_ (d,j) ok).choose_spec.1
      (l.symm.trans lz)
    exact ⟨(d,j),ok,(get _ ok).trans (congrArg OwnerRec.addr matched.symm)⟩
  refine ⟨dst,⟨?_,?_,?_⟩,land,consistent orig land,orig⟩
  · intro key ok
    obtain ⟨o,m,e⟩ := land _ ok
    obtain ⟨_,_,cap,l,_⟩ := orig.old key ok _ m e
    rw [←e]
    exact OwnerPatch.path (key:=key) sn.raw live m (cap.left.trans (congrArg Word.ptr l))
  · intro key ok
    obtain ⟨o,m,e⟩ := land _ ok
    rw [←e];exact held sn.raw m
  intro i j ei ej eq
  obtain ⟨o,m,e⟩ := land _ ei
  obtain ⟨z,n,g⟩ := land _ ej
  obtain ⟨_,_,cap,l,_⟩ := orig.old i ei _ m e
  exact apart sn.raw n m live.graph (l.symm.trans ((Word.ptr.inj (cap.left.symm.trans eq)).trans g.symm))

end Provisional
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
