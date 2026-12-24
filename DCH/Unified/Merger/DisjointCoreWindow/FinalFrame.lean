module
public import DCH.Unified.Merger.DisjointCoreWindow.PreserveArchive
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

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h g k w f : Heap} {s t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {tab base : IncidentTable} {dead : Finset ℕ}

theorem LinkedRows.frame {y z : Wide}
    (linkedRows : LinkedRows D b flip xs a lo hi (tab a.pivot) w f y z)
    (live : LiveGraph x r h g base) (log : ReleaseLog x g base ∅ k tab dead)
    (det : Detached x r k w s) (n : DisjointCoreFront.Neighbors x b a lo hi) :
    ∃ core, Split z.heap core f ∧ ∀ i, ArchiveKey x r i → core.lookup i = w.lookup i := by
  obtain ⟨_,_,span⟩ := n.span
  have mp : a.pivot ∈ x.all := inAll (b:=b) (by simp [span])
  have ml : lo ∈ x.all := inAll (b:=b) (by simp [span])
  have mh : hi ∈ x.all := inAll (b:=b) (by simp [span])
  cases flip
  · have att : Attached D b xs lo hi (stripped a (tab a.pivot) w) f y z := linkedRows.result
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,part,_,ends,sp⟩ := att.layout
    refine ⟨_,sp,fun i m => ?_⟩
    have eq := detached_strip (w:=w) live log m mp
    have mem := archive_mem det live log m
    have old : i ∈ stripped a (tab a.pivot) w := by rw [Finmap.mem_iff,eq];exact Finmap.mem_iff.mp mem
    exact (attached_away ends (avoids_pins live.graph m ml) (avoids_pins live.graph m mh)
      (fun hit => part.sep _ hit (Finmap.mem_union.mpr (.inl old)))).trans eq
  obtain ⟨_,_,_,sp,_⟩ := linkedRows.result
  refine ⟨_,sp,fun i m => ?_⟩
  rw [lowerRows,Finmap.lookup_insert_of_ne _ (show i ≠ a.pivot.node from (avoids_pins live.graph m mp).2),
    Finmap.lookup_insert_of_ne _ (archive_off live.graph m
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem mp))))]

theorem SplicedWindow.finalFrame
    (out : SplicedWindow D r I K u cost b p xs J G flip pkt h f x a lo hi t) :
    ∃ core saved params A B, Split t.heap core (saved ∪ f) ∧ saved.Disjoint f ∧
      Chains core (exteriorIds t x) ∧
      core.lookup r = some (writeHeads (headerRow x) (exteriorIds t x)) ∧
      TieBookWrapper.Padded A B ∧ Certificate params B x ∧
      ∃ es, SavedTape saved ((mainBank t).reg 19) es ∧
        ∀ view : SpliceView, view.old = a.pivot.eval params →
          view.leftEnd = some (lo.eval params) → view.rightEnd = some (hi.eval params) →
          ∀ e ∈ savedEntries x lo a.pivot hi params B view, e ∈ (es.map cells).map projected := by
  obtain ⟨s,y,old,base,k,tab,w,saved,cl,live,log,det,_,apart,_,joined,params,A,B,pad,cert,tape⟩ :=
    out.state
  obtain ⟨_,_,_,_,_,_,_,own,_⟩ := cl.state
  obtain ⟨_,_,_,_,ready,_⟩ := own.history
  obtain ⟨core,frame,keep⟩ := joined.frame live log det ready.near
  have ids : exteriorIds t x = exteriorIds s x := by
    funext d
    simp only [exteriorIds,exterior,out.selection,cl.selection]
  rw [ids]
  refine ⟨core,saved,params,A,B,frame,apart,⟨fun d => ?_,det.chains.unique⟩,
    (keep _ (.inl rfl)).trans det.root,pad,cert,tape.covers live.graph pad cert ready.near⟩
  have mem (i) (m : i ∈ exteriorIds s x d) : ArchiveKey x r i := by
    obtain ⟨z,hit,rfl⟩ := List.mem_map.mp m
    exact .inr (member_iff.mpr ⟨d,List.mem_map_of_mem (List.mem_filter.mp hit).1⟩)
  exact ⟨(det.chains.path d).1.move fun i m _ lk => ⟨_,(keep i (mem i m)).trans lk,rfl⟩,
    (det.chains.path d).2.move fun i m _ lk =>
      ⟨_,(keep i (mem i (List.mem_reverse.mp m))).trans lk,rfl⟩⟩

end DCH.Unified.Merger.DisjointCoreWindow
