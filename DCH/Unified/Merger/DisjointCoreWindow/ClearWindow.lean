module
public import DCH.Unified.Merger.DisjointCoreWindow.ArchiveTrim
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open ArchivePath

def trimRoutine : Routine R_win 10 := (trim.toRoutine 0).bank spare
def clearWindowRoutine : Routine R_win 10 :=
  .seq (Fin.castAdd spare (8 : Fin 124)) clearOwnersRoutine trimRoutine

structure ClearedWindow (D : Directory) (r : ℕ) (I : Inputs) (K : Finset Point)
    (u : Name) (cost : ℕ) (b : Bool) (p : Point) (pkt : Word) (h f : Heap)
    (x : Data) (a : Anchors) (lo hi : Loc) (t : Store R_win 10) : Prop where
  selection : ∀ i, selected t i ↔ relevant x lo a.pivot hi i
  reserve : archiveReserve (exterior t (x.archive false)) + archiveReserve (exterior t (x.archive true)) +
    archiveReserve ((extracted t x.both).map unowned) = x.reserve
  packet : (mainBank t).reg 30 = pkt
  nodes : (mainBank t).reg 16 = .ptr a.pivot.node ∧ (mainBank t).reg 17 = .ptr lo.node ∧
    (mainBank t).reg 18 = .ptr hi.node
  state : ∃ v old base k tab w saved,
    OwnerStage D r I K u cost b p pkt h f x a lo hi v ∧ LiveGraph x r old h base ∧
    ReleaseLog x h base ∅ k tab ((damageOwners x lo a.pivot hi).image OwnerRec.addr) ∧
    Detached x r k w t ∧ Split t.heap w (saved ∪ f) ∧ saved.Disjoint f ∧
    ∃ params A B, TieBookWrapper.Padded A B ∧ Certificate params B x ∧
      Snapshot x params lo a.pivot hi saved ((mainBank t).reg 19)

variable {D : Directory} {r cost : ℕ} {I : Inputs} {K : Finset Point} {u : Name}
  {b : Bool} {p : Point} {h f : Heap} {s : Store R_win 10} {x : Data}
  {pkt : Word} {a : Anchors} {lo hi : Loc}

theorem clearWindowRoutine_runs (rep : CoreRep D r I K u cost h)
    (ready : PreparedWindow D r I K u cost b p pkt h f x a lo hi (mainBank s))
    (direct : DirectRead x a lo hi (detailBank s)) :
    ∃ t, clearWindowRoutine.Runs s t 1793 (s.size+12) ∧
      ClearedWindow D r I K u cost b p pkt h f x a lo hi t := by
  obtain ⟨v,one,out,packet,ptr,hdr,save⟩ := clearOwnersRoutine_runs ready
  obtain ⟨old,base,k,tab,saved,live,log,split,sep,params,A,B,pad,cert,tape⟩ := out.parts
  obtain ⟨sp,apart⟩ := split.swap sep
  have stage : OwnerStage D r I K u cost b p pkt h f x a lo hi v := by
    refine ⟨⟨s,h,rfl,rep,ready,direct,out⟩,⟨x,base,old,live,rfl,rfl⟩,packet,ptr,?_,
      ⟨fun j => ⟨_,by rw [hdr];exact ready.owners.headers j⟩,_,direct,save⟩⟩
    intro i
    obtain ⟨_,res,_⟩ := direct.affected
    unfold selected relevant
    simp_rw [hdr]
    rw [ready.owners.header_iff live.graph,← res.window]
    unfold windowResults hitBank rightStore
    rw [show (detailBank v).extra (R:=35) (K:=54) = (detailBank s).extra (R:=35) (K:=54)
      by unfold Store.extra;rw [save]]
  obtain ⟨y,w,run,frame,det,keep⟩ := trim_runs (s:=v) live log sp ptr (port_input stage)
  let ext := v.extra (R:=124) (K:=spare)
  let t : Store R_win 10 := y.extend ext
  have call := (trim.toRoutine 0).bank_runs ext run
  rw [show (windowBank v).extend ext = v from Store.extend_base _] at call
  have same : ArchivePath.keep (windowBank v) (windowBank t) := by
    unfold t windowBank;rw [Store.base_extend];exact keep
  have vals : sitePorts.map (windowBank t).reg = sitePorts.map (windowBank v).reg :=
    List.map_congr_left (fun j m => same j (ports_safe _ m))
  have sel (i) : selected t i ↔ relevant x lo a.pivot hi i := by
    rw [← stage.selection,← port_selection,← port_selection,vals]
  have extEq : exteriorIds t x = exteriorIds v x := by
    funext d
    rw [exteriorIds,exteriorIds,← prune_eq,← prune_eq,vals]
  have post : Detached x r k w t := by
    obtain ⟨⟨q,tr,eq⟩,c,root,keys,unchanged⟩ := det
    rw [← extEq] at tr eq c root
    exact ⟨⟨q,tr,eq⟩,c,root,keys,unchanged⟩
  have reg (j : Fin 35) (m : 5 ≤ j.val) : (mainBank t).reg j = (mainBank v).reg j :=
    same (Fin.castAdd 89 j) m
  rw [← reg 19 (by decide)] at tape
  exact ⟨t,(Routine.seq_runs (Fin.castAdd spare (8 : Fin 124)) one call).mono le_rfl
    (max_le le_rfl one.output_size),sel,reserve_split ..,(reg 30 (by decide)).trans packet,
    ⟨(reg 16 (by decide)).trans out.nodes.1,(reg 17 (by decide)).trans out.nodes.2.1,
      (reg 18 (by decide)).trans out.nodes.2.2⟩,
    v,old,base,k,tab,w,saved,stage,live,log,post,frame,apart,params,A,B,pad,cert,tape⟩

end DCH.Unified.Merger.DisjointCoreWindow
