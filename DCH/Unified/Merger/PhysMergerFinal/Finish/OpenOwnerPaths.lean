module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPathRows
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CrossResidual
import Mathlib.Tactic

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

open Border.Sequence
variable {us vs : List SiteData} {a' : Body q c} {name : Name}

open GraphRows
namespace Provisional
variable {o : OwnerRec} {z : SiteData} {d : Bool}

theorem recent (a' : Body q c) (s : Booked D k q ctx)
    (m : z ∈ a'.fresh (relabel q) d) : Indexing.Under a'.run.base z := by
  obtain ⟨lo,hi,lane,pair,w,e,wl,er,dis,win,read⟩ := c
  have l : lo = _ := a'.left
  have r : hi = _ := a'.right
  subst lo hi
  have image := s.valid.image
  have rows := ctx.batch.new_rows s.built s.edit wl er a'.alloc a'.prepared image d
  exact ((Indexing.NewRows.refresh rows (relabel q)) _ m).1.owner

def Previous (q : Routed r y events div initial final s a elapsed work) (o : OwnerRec) :=
  ∃ v ∈ DisjointCoreFront.owners job.x, v ∉ damageOwners job.x job.lo job.a.pivot job.hi ∧
    Incident.owner (relabel q) v = o

variable {leading trailing : List SiteData}

theorem owner (sn : Block.Provisional a' D x name) (s : Booked D k q ctx)
    (input : Expanded.PathInputs q ctx us vs leading trailing)
    (mo : o ∈ DisjointCoreFront.owners x) :
    (∃ d, ∃ z ∈ a'.fresh (relabel q) d, o ∈ z.owner ∧
      ∃ row, (a'.sewn D name).lookup o.addr = some row ∧ row 6 = .nil ∧ row 7 = .nil) ∨
    (Previous q o ∧ ∀ row, job.ext.lookup o.addr = some row →
      High (a'.sewn D name) o.addr row) := by
  obtain ⟨z,mz,own⟩ := List.mem_filterMap.mp mo
  have key := site_key mz (owner_in (o:=o) own)
  obtain ⟨d,m⟩ : ∃ d, z ∈ x.archive d := by
    rcases List.mem_append.mp mz with n|n
    · exact ⟨false,n⟩
    exact ⟨true,n⟩
  rw [sn.fc.archive] at m
  rcases List.mem_append.mp m with fresh|prior
  · obtain ⟨_,lk,hi⟩ := sn.high s key (recent a' s fresh o own)
    exact .inl ⟨d,_,fresh,own,_,lk,hi 6 le_rfl,hi 7 (by decide)⟩
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp prior
  obtain ⟨v,kv,rfl⟩ := Option.map_eq_some_iff.mp own
  obtain ⟨_,old,free⟩ := safe_owner ((ctx.bg.keep d).subset my) kv
  have mem := owner_in (z:=y) (o:=v) kv
  exact .inr ⟨⟨v,old,free,rfl⟩,fun _ read => sn.high s key ((sn.legacy s my mem).trans ((input.owners d y my v kv).trans read))⟩

theorem pointer (p : Option ℕ) : PinCourse.Pointer (optPtr p) := by
  cases p
  · exact .inl rfl
  exact .inr ⟨_,rfl⟩

theorem owner_ports (sn : Block.Provisional a' D x name) (s : Booked D k q ctx)
    (input : Expanded.PathInputs q ctx us vs leading trailing)
    (mo : o ∈ DisjointCoreFront.owners x)
    {row} (read : (a'.sewn D name).lookup o.addr = some row) :
    PinCourse.Pointer (row 6) ∧ PinCourse.Pointer (row 7) := by
  rcases sn.owner s input mo with ⟨_,_,_,_,_,lk,one,two⟩|⟨⟨v,old,free,rfl⟩,keep⟩
  · cases Option.some.inj (read.symm.trans lk)
    exact ⟨.inl one,.inl two⟩
  obtain ⟨t,c,_,_,outer⟩ := job.post.links.exists
  obtain ⟨z,mz,own⟩ := List.mem_filterMap.mp old
  obtain ⟨_,_,_,_,_,_,_,_,_,_,lk,one,two⟩ := outer z mz v own free
  obtain ⟨_,now,hi⟩ := keep _ lk
  cases Option.some.inj (read.symm.trans now)
  rw [hi 6 le_rfl,hi 7 (by decide),one,two]
  exact ⟨pointer _,pointer _⟩

end Provisional
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
