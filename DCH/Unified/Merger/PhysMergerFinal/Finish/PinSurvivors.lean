module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinClean
import Mathlib.Tactic

/-! An exterior assignment survives erasure, and every nonempty entry has survived from a previous cache. -/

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

open Overlay Historical PhysMergerStep
open CertRefine.Seed (Contains)
open DisjointCoreBack.Hull
open Start.Probe (TableWidth TableMem)
open TwoPhaseEngine.FrontWire (Source Load)
namespace PinUndo
variable {d : Bool} {z : SiteData} {τ : Params}

open TieBookWrapper (Row)
variable {m : Reader} {vs' : View} {v : Loc} {g before : Heap}
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000


variable {i : ℕ} {row : Row} {q : Loc}

theorem Cleaned.domain (a : Cleaned job before g) : g.keys = before.keys :=
  a.keys.trans (demote_keys ..)

theorem Cleaned.was (a : Cleaned job before g)
    (lk : g.lookup i = some row) (yes : row 8 ≠ .nil) :
    before.lookup i = some row ∧ (flip = true → i ≠ job.a.pivot.cache) := by
  have m := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
  rw [a.keys,Finmap.mem_keys] at m
  obtain ⟨old,rd⟩ := Finmap.mem_iff.mp m
  obtain ⟨q,hit,same⟩ := a.keep _ _ rd
  cases Option.some.inj (lk.symm.trans hit)
  cases same.resolve_right (fun e => yes e.1)
  rw [demote] at rd
  split at rd
  · have ne : i ≠ job.a.pivot.cache := by
      intro same
      rw [←same] at rd
      cases e : before.lookup i with
      | none => simp [updField,e] at rd
      | some old =>
        rw [updField_lookup_self _ _ e] at rd
        cases Option.some.inj rd
        exact yes (Function.update_self ..)
    rw [updField_lookup_ne _ _ (by simp [Ne.symm ne])] at rd
    exact ⟨rd,fun _ => ne⟩
  exact ⟨rd,fun _ => by contradiction⟩

theorem Cleaned.other (a : Cleaned job before g)
    (mv : v ∈ job.x.all) (ne : v ≠ job.a.pivot)
    (lk : before.lookup v.cache = some row) (ptr : row 8 = .ptr z.addr)
    (mz : z ∈ spine job.x) (off : z ∉ job.rows.map Prod.snd) :
    g.lookup v.cache = some row := by
  obtain ⟨_,_,post⟩ := job.post.slab
  obtain ⟨_,_,_,live,ov⟩ := post.input
  obtain ⟨_,cols,past,_⟩ := job.post.links.exists
  have unique := (Extract.viewPrepare live ov past.order post.header).unique
  obtain ⟨l,r,cut⟩ := job.post.contiguous
  obtain ⟨_,_,span,_⟩ := job.post.model.span
  have mp : job.a.pivot ∈ job.x.all := inAll (b:=b) (by simp [span])
  have nc : v.cache ≠ job.a.pivot.cache := by
    have u := (List.nodup_cons.mp live.graph.unique).2
    simp only [List.nodup_append] at u
    exact fun e => ne (List.inj_on_of_nodup_map u.1.1.1.2.1 mv mp e)
  have rd : (demote job before).lookup v.cache = some row := by
    rw [demote];split
    · rw [updField_lookup_ne _ _ (by simp [Ne.symm nc])]; exact lk
    exact lk
  obtain ⟨q,hit,rfl|⟨_,⟨y,my,eq⟩,_⟩⟩ := a.keep _ _ rd
  · exact hit
  have mem : y ∈ spine job.x := by rw [cut];simp [my]
  cases List.inj_on_of_nodup_map unique mz mem (Word.ptr.inj (ptr.symm.trans eq))
  exact (off my).elim

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
