module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenLogical
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SiteCurrent
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationFeed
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
set_option maxHeartbeats 210000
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
open Indexing Previous
variable {i : ℕ} {ns : List ℕ} {row : TieBookWrapper.Row}
def High (h : Heap) (i : ℕ) (row : TieBookWrapper.Row) :=
  ∃ t, h.lookup i = some t ∧ ∀ j : Fin 10, 6 ≤ j → t j = row j

theorem High.patch (read : High h i row) (o : Option ℕ) (j : Fin 10)
    (small : j < 6) (w : Word) : High (updField h o j w) i row := by
  obtain ⟨r,lk,old⟩ := read
  obtain ⟨_,new,eq⟩ := SpineFront.read_update lk o j w
  exact ⟨_,new,fun k hk => (eq k).trans ((ite_eq_right (by omega)).trans (old _ hk))⟩

theorem High.splice {root : ℕ} {tab : IncidentTable} {j : Fin 10}
    {u : List Reindex.Update} {P : ℕ → Prop} {z : SiteData}
    (read : High h i row) (nd : (x.liveIds root tab).Nodup) (m : z ∈ x.both) (mi : i ∈ z.ids)
    (run : Audit (Indexing.layout x tab) P (Previous.splice root ns us) h j u) :
    High ((replaces (Previous.splice root ns us) u).result j h) i row := by
  obtain ⟨free,off,_⟩ := site_protected nd m mi
  have init : High (Reindex.apply h u) i row := by
    unfold High
    rw [(run.only.keeps _).2 i free]
    exact read
  let ends := (Previous.splice root ns us).ends
  have one := init.patch ns.head? 0 (by decide) (optPtr ends.right)
  have two := one.patch (us.map SiteData.addr).head? 0 (by decide) .nil
  have three := two.patch (us.map SiteData.addr).getLast? 1 (by decide) (optPtr ns.head?)
  obtain ⟨_,lk,keep⟩ := three
  refine ⟨_,?_,keep⟩
  exact (updField_lookup_ne (optA:=some root) _ _ (fun e => off (Option.some.inj e).symm)).trans lk

theorem high (sn : Block.Provisional a' D x name) (s : Booked D k q ctx)
    (m : i ∈ x.both.flatMap SiteData.ids) (lk : a'.run.base.lookup i = some row) :
    High (a'.sewn D name) i row := by
  have nd : (x.liveIds root (a'.newTab (relabel q))).Nodup := by
    exact Eq.mp (congrArg (fun i => (x.liveIds i (a'.newTab (relabel q))).Nodup) c.read.rootAt) sn.raw.nd
  have after := sn.replay.archive_read s.built s.edit s.search (s.old b) sn.updated sn.raw m
  obtain ⟨u,v,run,eq⟩ := sn.replay.written
  obtain ⟨z,mz,mi⟩ := List.mem_flatMap.mp m
  have original : High a'.run.stage.heap i row :=
    ⟨_,(sn.replay.steady.2 i (site_protected nd mz mi).1).trans lk,fun _ _ => rfl⟩
  unfold High
  rw [after,eq]
  exact ((original.splice nd mz mi run.west).splice nd mz mi run.east)

theorem line (sn : Block.Provisional a' D x name) (s : Booked D k q ctx)
    (start : Extract.line g ns) (sub : ns ⊆ x.both.map SiteData.addr)
    (static : ∀ i ∈ ns, ∀ row, g.lookup i = some row → High a'.run.base i row) :
    Extract.line (a'.sewn D name) ns := by
  have get {i r} (mi : i ∈ ns) (lk : g.lookup i = some r) : High (a'.sewn D name) i r := by
    obtain ⟨z,mz,e⟩ := List.mem_map.mp (sub mi)
    obtain ⟨u,rd,hi⟩ := static _ mi _ lk
    obtain ⟨t,found,eq⟩ := sn.high s (site_key mz (e ▸ List.mem_cons_self)) rd
    exact ⟨t,found,fun k m => (eq k m).trans (hi k m)⟩
  constructor
  · apply start.1.move
    intro i mi r lk
    obtain ⟨_,new,eq⟩ := get mi lk
    exact ⟨_,new,eq 8 (by decide)⟩
  apply start.2.move
  intro i mi r lk
  obtain ⟨_,new,eq⟩ := get (List.mem_reverse.mp mi) lk
  exact ⟨_,new,eq 7 (by decide)⟩

end Provisional
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
