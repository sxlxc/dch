module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OuterActivate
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
  {c : Records q} {x : Data} {w : SpineBack.Window}
  {ids : List ℕ} {g t : Heap} {pre post : Bool → List SiteData} {rim : List Loc}

open Border.Sequence
variable {us vs : List SiteData} {a' : Body q c} {name : Name}

open SpineCore.Init SpineCore.Init.Cross OwnerPatch
open TieBookWrapper (Row)
variable {o v : OwnerRec} {base placed : Heap} {tab : IncidentTable}

theorem Snapshot.owners (sn : Snapshot a' D x name) (s : Surface D k q c)
    (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs))
    (circuit : PinCourse.Circuit x (a'.sewn D name) w)
    (sw : w.sites = slice q us vs) (ord : spine x = w.sites.full)
    (fill : Fills q x w.sites.mid) :
    OwnerPatch.Plan x a'.nextTable (a'.sewn D name) w.band.mid (notes64 q) := by
  have sub : w.sites.full ⊆ x.both := by rw [←ord];exact (spine_scan x).sub
  obtain ⟨dst,ready,land,agree,orig⟩ := sn.dest s circuit sub s.contacts
  refine ⟨s.tokens,_,ready,land,agree,?_⟩
  obtain ⟨_,_,_,prior,logic,past,stay⟩ := s.chain
  obtain ⟨live,now⟩ := sn.live s circuit sub
  obtain ⟨_,model⟩ := (SpineBack.models_before now).exists
  intro o mo high one two
  have quiet : ∀ d, ∀ z ∈ w.band.mid, Cross.target a'.nextTable d z ≠ some o.addr := by
    intro d
    rcases Bool.eq_or_eq_not d high with rfl|rfl
    · exact one
    exact two
  have seq := ord.trans (congrArg Slice.full sw)
  have nearby := quiet
  simp only [Window.band,sw] at nearby
  obtain ⟨_,_,passes⟩ := OwnerPatch.holds (tags:=relabel q) (news:=(slice q us vs).mid)
    prior logic live now mo cut seq model nearby
  constructor
  · intro key ok eq
    obtain ⟨v,inc,cap,l,r⟩ := orig.old key ok o mo eq.symm
    have same : ∀ d, (v.src d).addr = (o.src d).addr := by
      intro d
      cases d
      · exact l
      exact r
    obtain ⟨row,lk,read⟩ := passes.word prior inc.mem same (past v inc.mem)
    obtain ⟨_,rd,j,k⟩ := cap.owner
    cases Option.some.inj (lk.symm.trans rd)
    cases high
    · exact k.trans (read false)
    exact j.trans (read true)
  intro absent
  rcases sn.owner s mo with ⟨d,z,m,own,_⟩|⟨⟨v,m,off,rfl⟩,keep⟩
  · obtain ⟨p,en,eq⟩ := sn.fresh_hit s circuit ord fill orig mo d z m own quiet
    exact (absent p en eq).elim
  obtain ⟨row,rd,get⟩ := passes.word prior m (by intro d;cases d <;> rfl) (stay v m off)
  obtain ⟨_,lk,eq⟩ := keep _ rd
  exact ⟨_,lk,(eq (field high) (by cases high <;> decide)).trans (get high)⟩

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
