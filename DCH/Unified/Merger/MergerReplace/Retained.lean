module

public import DCH.Unified.Merger.MergerReplace.Dispatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical

theorem C_lower : 1024 ≤ C := Nat.le_add_left _ _

theorem retained_runs (d d' : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable)
    (phi : ℕ) (side : Bool) (p : Point) (L : List Point)
    (s : State) (owned frame : Rows 10) (lAddrs : List ℕ)
    (rep : MergerRep d dir I loc phi owned)
    (same : ∀ q ∈ I.points, d'.base q = d.base q) (legal : LegalReplace I side p L)
    (heap : s.heap = owned ∪ frame) (sep : owned.Disjoint frame)
    (dirStored : DirStored10 d' frame (I.points ∪ L.toFinset))
    (root : s.reg 9 = .ptr dir) (cur : s.reg 0 = .ptr (loc.locate p))
    (pkt : Packet10 d' frame (s.reg 1) L lAddrs) (kept : p ∈ L) :
    let J := I.replace side p L
    let report := I.report J
    ∃ t owned' outRows loc' phi' work outAddrs,
      dispatchRoutine.Runs s t work
        (C * (1 + I.left.length + I.right.length + L.length) + frame.keys.card) ∧
      t.heap = owned' ∪ outRows ∪ frame ∧
      owned'.Disjoint frame ∧ outRows.Disjoint frame ∧ owned'.Disjoint outRows ∧
      outRows.keys = outAddrs.toFinset ∧ outAddrs.Nodup ∧
      t.reg 9 = .ptr dir ∧ MergerRep d' dir J loc' phi' owned' ∧
      (∀ q ∈ I.visible, q ∈ J.visible → loc'.locate q = loc.locate q) ∧
      ReportPacket10 d' t.heap loc' (t.reg 0) report outAddrs ∧
      work + phi' ≤ phi + C * (1 + L.length + report.length) := by
  obtain ⟨t,run,ht,ptr,_,cases⟩ := dispatch_runs rep same legal heap sep dirStored root cur pkt
  obtain ⟨_,_,zero,fixed⟩ := cases.resolve_right (fun x => x.1 kept)
  have empty : I.report I = [] := by simp [Inputs.report,List.filter_eq_nil_iff]
  dsimp only
  rw [fixed,empty]
  have space := rep.live_space
  have sz : s.size ≤ C * (1 + I.left.length + I.right.length + L.length) + frame.keys.card := by
    rw [Store.size,heap,rows_union_card sep]
    exact Nat.add_le_add_right (space.trans (Nat.mul_le_mul_left C (by omega))) _
  refine ⟨t,owned,∅,loc,phi,9,[],run.mono le_rfl sz,?_,sep,fun _ m _ => Finmap.notMem_empty m,
    fun _ _ m => Finmap.notMem_empty m,by simp,by simp,ptr,rep.rep_congr_dir same,
    fun _ _ _ => rfl,zero,?_⟩
  · simpa using ht.trans heap
  have le := Nat.mul_le_mul_right (1+L.length+([] : List Point).length) C_lower
  omega

end DCH.Unified.Merger.MergerReplace
