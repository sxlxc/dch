module
public import DCH.Unified.Merger.DisjointCoreWindow.CleanTrim
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
open DCH.JoinDelete.Physical (Directory)

def scrubAndTrim : Routine R_win 10 := .seq (win 8) scrubBeforeSplice trimRoutine

structure CleanState (D : Directory) (r : ℕ) (I : Inputs) (K : Finset Point) (u : Name)
    (cost : ℕ) (b : Bool) (p : Point) (pkt : Word) (h f : Heap) (x : Data)
    (a : Anchors) (lo hi : Loc) (v s : Store R_win 10) (w saved : Heap)
    (tab : IncidentTable) : Prop where
  stage : OwnerStage D r I K u cost b p pkt h f x a lo hi v
  regs : keep (windowBank v) (windowBank s)
  nodes : (mainBank s).reg 16 = .ptr a.pivot.node ∧ (mainBank s).reg 17 = .ptr lo.node ∧
    (mainBank s).reg 18 = .ptr hi.node
  heap : Split s.heap w (saved ∪ f)
  apart : saved.Disjoint f
  history : ∃ old g base k z y, g.keys = h.keys ∧ LiveGraph x r old g base ∧
    ReleaseLog x g base ∅ k tab ((damageOwners x lo a.pivot hi).image OwnerRec.addr) ∧
    ExteriorIndices x tab v k z ∧ Detached x r z w y ∧ keep (windowBank v) (windowBank y) ∧
    ∃ params A B, TieBookWrapper.Padded A B ∧ Certificate params B x ∧
      Snapshot x params lo a.pivot hi saved ((mainBank s).reg 19)

variable {D : Directory} {r cost : ℕ} {I : Inputs} {K : Finset Point} {u : Name}
  {b : Bool} {p : Point} {h f w saved : Heap} {s v : Store R_win 10} {tab : IncidentTable}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc}

theorem scrubAndTrim_runs (stage : OwnerStage D r I K u cost b p pkt h f x a lo hi v) :
    ∃ s w saved tab, scrubAndTrim.Runs v s 56020 v.size ∧
      CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab := by
  obtain ⟨_,g,keys,_,_,_,out⟩ := stage.history
  obtain ⟨old,base,k,tab,saved,live,log,split,sep,params,A,B,pad,cert,tape⟩ := out.parts
  obtain ⟨sp,apart⟩ := split.swap sep
  have input := Scrubbing.loaded stage
  obtain ⟨y,z,one,part,keep₁,indices⟩ := scrubBeforeSplice_runs live log cert pad.legal input sp
  obtain ⟨s,w,two,frame,det,keep₂⟩ := indices.trim live log part stage.root input keep₁
  have reg (j : Fin 35) (m : 5 ≤ j.val) : (mainBank s).reg j = (mainBank v).reg j :=
    keep₂ (Fin.castAdd 89 j) m
  rw [← reg 19 (by decide)] at tape
  exact ⟨s,w,saved,tab,(Routine.seq_runs (win 8) one two).mono le_rfl (max_le le_rfl one.output_size),
    stage,keep₂,⟨(reg 16 (by decide)).trans out.nodes.1,(reg 17 (by decide)).trans out.nodes.2.1,
      (reg 18 (by decide)).trans out.nodes.2.2⟩,frame,apart,
    old,g,base,k,z,y,keys,live,log,indices,det,keep₁,params,A,B,pad,cert,tape⟩

theorem keep_selected (reg : keep (windowBank v) (windowBank s)) (i : ℕ) :
    selected s i ↔ selected v i := by
  rw [← port_selection,← port_selection,List.map_congr_left (l:=sitePorts)
    (fun j m => reg j (ports_safe j m))]

theorem CleanState.pivot (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab) :
    let record := scrubIncident v (tab a.pivot)
    PivotRows a record w ∧ (pins lo).live (stripped a record w) ∧
      (pins hi).live (stripped a record w) := by
  obtain ⟨_,_,_,k,_,_,_,live,log,idx,det,_⟩ := st.history
  obtain ⟨_,_,_,_,ready,_⟩ := st.stage.history
  obtain ⟨left,right⟩ := surviving_neighbors live log ready.near
  have keys := stripped_keys a (tab a.pivot) (det.keys.trans idx.keys)
  exact ⟨idx.pivot live log det ready.loc,Pair.move left keys,Pair.move right keys⟩

end DCH.Unified.Merger.DisjointCoreWindow
