module

public import DCH.Merger.Machine.BridgeRequestHeap
public import DCH.Merger.Machine.BridgeGapDispatch
public import DCH.Merger.Machine.BridgeGeneralBudget

/-! Full horizontal-gap dispatch. The caller provides the source
headers and public edit guards. The machine recognizes both orders and
empty or overlapping sources, and searches exactly for a required
mixed edge in disjoint horizontal domains. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice RequestHeap
open scoped Classical

def sourceGap (xs : Bool→List Cell) (rev : Bool) :=
  ∃ a∈(xs rev).getLast?,∃ b∈(xs (!rev)).head?,a.point.1<b.point.1

theorem source_gap_of_gap {J : Inputs} (xs : Bool→List Cell) (pts : ∀ g,(xs g).map Cell.point=UpperChain (J.side g).toFinset)
    (rev : Bool) {e : Point×Point} (gap : Gap (J.side rev).toFinset (J.side (!rev)).toFinset e) : sourceGap xs rev := by
  obtain ⟨x,y,ev,max_,min_,split⟩ := gap
  obtain ⟨vx,vy⟩ := event_endpoints ev
  have non {i} {v : Point} (h : v∈upperVertices (J.side i).toFinset) : xs i≠[] := by
    have m : v∈(xs i).map Cell.point := pts i ▸ mem_upperChain.mpr h
    intro no;simp [no] at m
  have m {i} (c : Cell) (mem : c∈xs i) : c.point∈(J.side i).toFinset :=
    upperVertices_subset _ (mem_upperChain.mp (pts i ▸ List.mem_map_of_mem (f:=Cell.point) mem))
  exact ⟨_,List.getLast?_eq_some_getLast (non vx),_,List.head?_eq_some_head (non vy),
    (max_ _ (m _ (List.getLast_mem (non vx)))).trans_lt (split.trans_le (min_ _ (m _ (List.head_mem (non vy)))))⟩

theorem dispatch_gap {I : Inputs} {d p L pre post} (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    (gp : NoThreeCollinear (I.replace d p L).points) (ex : exclusive (I.replace d p L))
    (W : World) (s : Mem) (rep : W.Ready s) (points : ∀ g,(W.xs g).map Cell.point=UpperChain ((I.replace d p L).side g).toFinset)
    (lg : W.lo.map Cell.point=pre.getLast?) (rg : W.hi.map Cell.point=post.head?) :
    let J := I.replace d p L
    ∃ (t : Mem) (gap : Option ExecutedSearch),dispatchGap.Runs s t (orderSources.cost+gapProbe.cost+7+gapTime gap) s.size ∧
      t.heap=commit W.loc s.heap gap ∧
      (∀ w∈gap,Launched J W.bank w ∧ Needed I J post w.finish ∧
        (∃ rev,Gap (J.side rev).toFinset (J.side (!rev)).toFinset w.finish) ∧
        read t.heap (W.loc w.finish.2) 5=some (.ptr (W.loc w.finish.1))) ∧
      ∀ e,Needed I J post e → (∃ rev,Gap (J.side rev).toFinset (J.side (!rev)).toFinset e) → ∃ w∈gap,w.finish=e := by
  let J := I.replace d p L
  by_cases someGap : ∃ rev,sourceGap W.xs rev
  · obtain ⟨rev,a,am,b,bm,split⟩ := someGap
    obtain ⟨⟨av,last⟩,bv,first⟩ := ends_spec rev (points rev) (points (!rev)) am bm
    obtain ⟨e,⟨adj,ls,rt⟩,unique⟩ := separated_edge av bv last first split
    have edge : Adjacent (upperVertices J.points) e.1 e.2 := side_union J rev ▸ adj
    have sep : Gap (J.side rev).toFinset (J.side (!rev)).toFinset e := ⟨a.point,b.point,.gap av bv split last first,last,first,split⟩
    have only (z : Point×Point) (n : Needed I J post z) : z=e := by
      have mix := needed_mixed ex n
      have both : (z.1∈(J.side rev).toFinset ∧ z.2∈(J.side (!rev)).toFinset) ∨
          (z.2∈(J.side rev).toFinset ∧ z.1∈(J.side (!rev)).toFinset) := by
        cases rev <;> rcases mix with f|v
        · exact .inl ⟨f.1,f.2.2.1⟩
        · exact .inr ⟨v.2.2.1,v.1⟩
        · exact .inr ⟨f.2.2.1,f.1⟩
        · exact .inl ⟨v.1,v.2.2.1⟩
      exact unique z ⟨side_union J rev ▸ n.2.1,both.resolve_right (fun opp =>
        n.2.1.2.2.1.not_gt ((last _ opp.1).trans_lt (split.trans_le (first _ opp.2))))⟩
    by_cases need : Needed I J post e
    · obtain ⟨t,w,end_,_,run,heap,link,origin⟩ := dispatch_missing_origin legal gone cut gp ex need ⟨rev,sep⟩ s W.xs W.roots
        rep.threads points rep.headers W.lo W.hi lg rg rep.gl rep.gh rep.nul rep.zero rep.lv rep.hv W.bank rep.banks W.loc rep.lookup rep.alive
      exact ⟨t,some w,run,by simpa [commit,end_] using heap,fun v m => Option.some.inj m ▸
        ⟨origin,end_.symm ▸ need,⟨rev,end_.symm ▸ sep⟩,by simpa [end_] using link⟩,
        fun z n _ => ⟨w,rfl,end_.trans (only z n).symm⟩⟩
    · obtain ⟨u,order_,port⟩ := order_sources (rep.threads false) (rep.threads true) (rep.headers false) (rep.headers true) rep.nul
      rw [flip_correct W.xs points rev sep] at port
      have lf : routed rev false=rev := by cases rev <;> rfl
      have rt' : routed rev true=(!rev) := by cases rev <;> rfl
      have lh : u.reg 16=.ptr (W.roots rev) := by simpa only [lf,show header false=(16:Reg) from rfl] using (port.sources false).trans (rep.headers (routed rev false))
      have rh : u.reg 17=.ptr (W.roots (!rev)) := by simpa only [rt',show header true=(17:Reg) from rfl] using (port.sources true).trans (rep.headers (routed rev true))
      have nul := (port.publicRegs 5 (by decide)).trans rep.nul
      obtain ⟨z,t,za,zl,zr,_,_,probe,heap,flag,_,_,held⟩ := probe_separated legal gone cut rev u (port.heap ▸ rep.threads rev)
        (port.heap ▸ rep.threads (!rev)) (points rev) (points (!rev)) am bm split W.lo W.hi lg rg ((port.publicRegs 1 (by decide)).trans rep.gl)
        ((port.publicRegs 3 (by decide)).trans rep.gh) nul ((port.publicRegs 19 (by decide)).trans rep.zero) lh rh (port.heap ▸ rep.lv) (port.heap ▸ rep.hv)
      have eq := unique z ⟨side_union J rev ▸ za,zl,zr⟩
      have flag' : t.reg 18=.nil := by
        change t.reg 18=(if Needed I J post z then .ptr a.base else .nil) at flag
        simpa [eq,need] using flag
      have skip := skip_gap probe heap flag' ((held 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans nul)
      have size : u.size=s.size := congrArg (fun h => h.keys.card) port.heap
      exact ⟨t,none,(Routine.seq_runs 5 (Script.sound _ 5 order_).1 skip).mono (by simp [gapTime];omega) (by simp [size]),heap.trans port.heap,
        by simp,fun z n _ => (need (only z n ▸ n)).elim⟩
  · have overlap (rev a) (am : a∈(W.xs rev).getLast?) (b) (bm : b∈(W.xs (!rev)).head?) : b.point.1≤a.point.1 :=
      le_of_not_gt (fun split => someGap ⟨rev,a,am,b,bm,split⟩)
    obtain ⟨t,run,heap⟩ := dispatch_without_gap s W.xs W.roots rep.threads rep.headers rep.nul overlap
    exact ⟨t,none,run.mono (by simp [gapTime]) le_rfl,heap,by simp,fun _ _ ⟨rev,h⟩ => (someGap ⟨rev,source_gap_of_gap W.xs points rev h⟩).elim⟩

end DCH.Merger.Physical.BridgeCode
