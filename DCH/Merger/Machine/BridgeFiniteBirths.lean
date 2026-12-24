module

public import DCH.Merger.Machine.BridgeFiniteQueue
public import DCH.Merger.Machine.CertificateFullDelta

/-! Execute the freshly emitted finite-event requests by following
the extractor's output register and linked rows. The actual sequence
of calls is indexed by exactly the new geometric tags, once each. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.FiniteQueue
open PointerMachine FingerTree.Code SourceSplice CertificateDifference CertificateEventDelta RequestHeap Overlay
open scoped Classical

def Ticket.label (q : Ticket) := (q.id,q.tagged)

private theorem ticket_of {W : World} {J : Inputs} {S : Finset Point} (pts : (W.xs false).map Cell.point=UpperChain S)
    {h : Storage} {ps : List Proposal} (source : ∀ p∈ps,Sweep.SourcePair (W.xs false) (W.xs true) p)
    (stored : ∀ p∈ps,p.Stored h) (own : ∀ p∈ps,∀ q∈upperVertices J.points,p.row≠W.loc q)
    (stream : Stream h (produced ps)) (row : Row) (m : row∈produced ps) :
    ∃ t : Ticket,t.Valid W J h ∧ t.label=(row.1,atColumn S row.2) := by
  obtain ⟨p,in_,hit⟩ := List.mem_filterMap.mp (List.mem_reverse.mp m)
  obtain ⟨id,geom⟩ := p.hit_iff.mp hit
  let q : Ticket := ⟨p,row.2⟩
  have inside : p.a.point.1<row.2 ∧ row.2<p.b.point.1 := geom.1.1
  have adj := CrossingRoute.source_adj pts (source p in_).left (inside.1.trans inside.2)
  have roof := edge_roof adj ⟨inside.1.le,inside.2.le⟩
  refine ⟨q,⟨stored p in_,geom,?_,source p in_,own p in_⟩,?_⟩
  · convert stream.column m using 1;exact Prod.ext id.symm rfl
  · exact Prod.ext id.symm (congrArg (fun y => finiteTag (row.2,y)) roof.symm)

private theorem tickets {W : World} {J : Inputs} {h : Storage} (S : Finset Point) (rows : List Row)
    (one : ∀ r∈rows,∃ q : Ticket,q.Valid W J h ∧ q.label=(r.1,atColumn S r.2)) :
    ∃ qs : List Ticket,qs.map Ticket.label=labelled S rows ∧ ∀ q∈qs,q.Valid W J h := by
  induction rows with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons r rs ih =>
    obtain ⟨q,v,label⟩ := one r List.mem_cons_self
    obtain ⟨qs,ls,ok⟩ := ih (fun r m => one r (.tail _ m))
    exact ⟨q::qs,by simp [labelled,label,ls],fun t m => (List.mem_cons.mp m).elim (fun eq => eq ▸ v) (ok t)⟩

/-- Identify the tickets in the extractor's field-four list without executing
another traversal. Each hit carries its live source cells and homogeneous column. -/
theorem tickets_from_rows {W : World} {J : Inputs} {h : Storage} {ps : List Proposal} {oldRows : List Row}
    (pts : (W.xs false).map Cell.point=UpperChain (J.side false).toFinset)
    (source : ∀ p∈ps,Sweep.SourcePair (W.xs false) (W.xs true) p)
    (rows : ∀ p∈ps,p.Stored h) (private_ : ∀ p∈ps,∀ q∈upperVertices J.points,p.row≠W.loc q)
    (stream : Stream h (produced ps)) :
    ∃qs,ids qs=addresses (changed (produced ps) oldRows) ∧
      qs.map Ticket.tagged=(labelled (J.side false).toFinset (changed (produced ps) oldRows)).map Prod.snd ∧
      ∀q∈qs,q.Valid W J h := by
  let S := (J.side false).toFinset
  let change_ := changed (produced ps) oldRows
  have sub (r : Row) (m : r∈change_) : r∈produced ps :=
    ((sublist_minus _ _).trans (unique_sublist _)).subset (List.mem_reverse.mp m)
  obtain ⟨qs,match_,valid⟩ := tickets (W:=W) (J:=J) S change_ (fun r m => ticket_of pts source rows private_ stream r (sub r m))
  have first := congrArg (List.map Prod.fst) match_
  simp only [List.map_map,labelled,Function.comp_def,Ticket.label] at first
  change ids qs=addresses change_ at first
  have last := congrArg (List.map Prod.snd) match_
  rw [List.map_map] at last
  change qs.map Ticket.tagged=(labelled S change_).map Prod.snd at last
  exact ⟨qs,first,last,valid⟩

def fromNew : Routine sizeR F := .seq 5 ((assign (.copy 20 36) : Code).code 5 |>.bank R) code

theorem from_changed_rows (W : World) (J : Inputs) (gp : NoThreeCollinear J.points) (dis : exclusive J)
    (pts : ∀ g,(W.xs g).map Cell.point=UpperChain (J.side g).toFinset) (extra : Reg→Word)
    {t : Mem} {oldRows : List Row} {ps : List Proposal} {born : Finset Tagged}
    (port : t.reg 20=nextAt (addresses (changed (produced ps) oldRows)) .nil)
    (links : Links t.heap 4 (addresses (changed (produced ps) oldRows)) .nil)
    (names : ((labelled (J.side false).toFinset (changed (produced ps) oldRows)).map Prod.snd).toFinset=born)
    (once : ((labelled (J.side false).toFinset (changed (produced ps) oldRows)).map Prod.snd).Nodup)
    (ready : W.Ready t) (source : ∀ p∈ps,Sweep.SourcePair (W.xs false) (W.xs true) p)
    (rows : ∀ p∈ps,p.Stored t.heap) (private_ : ∀ p∈ps,∀ q∈upperVertices J.points,p.row≠W.loc q)
    (stream : Stream t.heap (produced ps)) :
    ∃ (qs : List Ticket) (u : Mem) (bank : Reg→Word) (os : List (Option ExecutedSearch)),
      fromNew.Runs (t.extend extra) (u.extend bank) (2+(mark.cost+1+cost os)) t.size ∧
      (qs.map Ticket.tagged).toFinset=born ∧ (qs.map Ticket.tagged).Nodup ∧
      List.Forall₂ (Fired W J) qs os ∧ u.heap=writeAll W t.heap os ∧ W.Ready u ∧ u.reg 36=.nil := by
  obtain ⟨qs,first,last,valid⟩ := tickets_from_rows (W:=W) (J:=J) (oldRows:=oldRows) (pts false) source rows private_ stream
  let v := t.put 36 (t.reg 20)
  have cp : (assign (.copy 20 36) : Code).exec t=some v := rfl
  have init := ((assign (.copy 20 36) : Code).code 5).bank_runs extra (Script.sound _ 5 cp).1
  have frame_ (i : Reg) (hi : stableReg i) : v.reg i=t.reg i := Function.update_of_ne (fun eq => hi (by simp [eq])) ..
  have old : W.Ready v := ready.lift (t:=v) (Preserves.refl _ 5) frame_
  obtain ⟨u,bank,os,run,events,heap,after_,done_,_⟩ := drain v extra W J gp dis pts qs old valid (first ▸ links) (first ▸ port)
  exact ⟨qs,u,bank,os,(Routine.seq_runs (5 : Fin sizeR) init run).mono (by change 1+1+_≤_;omega) (by change max t.size t.size≤_;simp),
    last ▸ names,last ▸ once,events,heap,after_,done_⟩

theorem newly_issued (W : World) (J : Inputs) (gp : NoThreeCollinear J.points) (dis : exclusive J)
    (pts : ∀ g,(W.xs g).map Cell.point=UpperChain (J.side g).toFinset) (extra : Reg→Word)
    {s t : Mem} {oldRows : List Row} {ps : List Proposal} {lost born : Finset Tagged}
    (queues : Queues s t (J.side false).toFinset oldRows (produced ps) lost born)
    (ready : W.Ready t) (source : ∀ p∈ps,Sweep.SourcePair (W.xs false) (W.xs true) p)
    (rows : ∀ p∈ps,p.Stored t.heap) (private_ : ∀ p∈ps,∀ q∈upperVertices J.points,p.row≠W.loc q)
    (stream : Stream t.heap (produced ps)) :
    ∃ (qs : List Ticket) (u : Mem) (bank : Reg→Word) (os : List (Option ExecutedSearch)),
      fromNew.Runs (t.extend extra) (u.extend bank) (2+(mark.cost+1+cost os)) t.size ∧
      (qs.map Ticket.tagged).toFinset=born ∧ (qs.map Ticket.tagged).Nodup ∧
      List.Forall₂ (Fired W J) qs os ∧ u.heap=writeAll W t.heap os ∧ W.Ready u ∧ u.reg 36=.nil := by
  exact from_changed_rows W J gp dis pts extra queues.newHead queues.newLinks queues.freshLabels queues.freshOnce ready source rows private_ stream

end DCH.Merger.Physical.BridgeCode.FiniteQueue
