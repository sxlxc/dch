module
public import DCH.Unified.Merger.DisjointCoreWindow.FrontScan
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open FingerTree24Mut (Step)
open PacketSite
open Cursor (At keys)
open SplitterFast (fastSplitter K_step)
open FingerTree24SplitJoin (Rep)

open Opening SideQueue CutList RetireQueue SearchBounds DisjointCoreTwoPhase
variable {s t q v : Mem} {x data : Data} {f : Heap} {zs ys : List SiteData}
  {r m : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc} {gone : Finset ℕ}
variable (out : Scanned r I J K G b flip p xs u u' f x data a lo hi zs ys v q s t m gone)
include out

theorem Scanned.handoff :
    ∃ d : WindowData, d.lane = data.lane ∧ d.exteriorSites = data.archive ∧
      d.windowSites = side zs (!b) ∧ Spliced d J G (x.reserve - archiveReserve (side zs b)) ∧
      Waiting (phaseView t) {d with windowSites := ys} J G (d.reserve + surcharge m) ∧
      ∃ k, Split t.heap k (d.directory ∪ f) ∧ d.directory.Disjoint f ∧
        (∀ i ∈ ys.flatMap SiteData.ids, i ∈ k) ∧
        ArchivePath.Chains k (fun j => (d.exteriorSites j).map SiteData.addr) := by
  obtain ⟨g,k,dir,_,sp,sep,_,dom,_,ext,_,es,_,_,_,tape,_⟩ := out.frame.frame
  let d : WindowData := ⟨data.lane,data.archive,side zs (!b),es,dir,t.reg (Handoff.cell 33)⟩
  obtain ⟨old,lanes,_,queue,wait,_⟩ := out.edit.splice
  have chain := wait.chains
  rw [lanes] at chain
  have src := fun j => (out.paths j).1
  have eq : (phaseView t).reg (port 0) = t.reg (win 0) := by
    change (if h : 0 < R_win then t.reg ⟨0,h⟩ else .nil) = _
    exact dite_eq_left (win 0).isLt
  have size := congrArg List.length out.batch.addresses
  simp only [List.length_map] at size
  have savedEq (i : Fin 35) : saved (phaseView t) (cell i) = saved (phaseView s) (cell i) := by
    rw [read,read,out.kept.saved]
  have inside (i) (mi : i ∈ ys.flatMap SiteData.ids) := (dom i).mpr (.inr mi)
  refine ⟨d,rfl,rfl,rfl,⟨src,tape,out.edit.station.small,?_⟩,
    ⟨⟨src,tape,size.trans_le out.edit.station.small,?_⟩,?_,
      fun _ _ lk => (sp.swap sep).1.read lk,read _ _,out.frame.worklist,eq.trans out.frame.head,
      (savedEq 3).trans wait.initial,(savedEq 9).trans wait.zero,(savedEq 29).trans wait.retired_nil,
      (savedEq 25).trans wait.jobs_nil,(savedEq 31).trans wait.retained_nil,
      (savedEq 24).trans wait.forward_nil,(savedEq 2).trans wait.previous_nil,?_,
      (savedEq 13).trans wait.events_nil,?_,out.frame.unique,?_,chain⟩,g,sp,sep,inside,ext⟩
  · rw [← out.edit.station.balance,Nat.add_sub_cancel];rfl
  · change _ + archiveReserve ys = _
    rw [out.reserve,← Nat.add_assoc];rfl
  · exact ⟨fun j =>
      ⟨(ext.path j).1.move fun _ _ _ lk => ⟨_,sp.read lk,rfl⟩,
       (ext.path j).2.move fun _ _ _ lk => ⟨_,sp.read lk,rfl⟩⟩,ext.unique⟩
  · intro i lt
    rw [Emit.source,savedEq];exact wait.emit_blank i lt
  · intro z hit
    obtain ⟨z₀,mem,_,_,_,_,ch,_⟩ := out.batch.source hit
    obtain ⟨one,two⟩ := wait.flags z₀ (queue.symm ▸ mem)
    exact ⟨(savedEq 1).trans (one.trans (congrArg Prod.fst ch.flags.symm)),
      (savedEq 4).trans (two.trans (congrArg Prod.snd ch.flags.symm))⟩
  exact fun i mi => (rows_disjoint_union_right.mp sp.sep).1 _ (inside i mi)

end DCH.Unified.Merger.DisjointCoreWindow
