module

public import DCH.Merger.Machine.BridgeGapOrientation

/-! The same gap routine works in either horizontal order, starting with
the fixed public left/right source slots. It returns after checking the
headers when the two domains overlap or one source is empty. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice Overlay BypassTable
open scoped Classical

theorem flip_correct {J : Inputs} (xs : Bool→List Cell) (pts : ∀ d, (xs d).map Cell.point=UpperChain (J.side d).toFinset)
    (rev : Bool) {e : Point×Point} (gap : Gap (J.side rev).toFinset (J.side (!rev)).toFinset e) : flipFor (xs false) (xs true)=rev := by
  obtain ⟨c,k,event,last,first,strict⟩ := gap
  obtain ⟨cv,kv⟩ := event_endpoints event
  have non (d : Bool) {p : Point} (v : p∈upperVertices (J.side d).toFinset) : xs d≠[] := by
    have mem : p∈(xs d).map Cell.point := pts d ▸ mem_upperChain.mpr v
    intro nil; simp [nil] at mem
  have left := non rev cv
  have right := non (!rev) kv
  have member {d} {p : Cell} (m : p∈xs d) : p.point∈(J.side d).toFinset :=
    upperVertices_subset _ (mem_upperChain.mp (pts d ▸ List.mem_map_of_mem (f:=Cell.point) m))
  have earlier (a) (ma : a∈xs rev) (b) (mb : b∈xs (!rev)) : a.point.1<b.point.1 :=
    (last _ (member ma)).trans_lt (strict.trans_le (first _ (member mb)))
  cases rev with
  | false =>
    simp only [Bool.not_false] at right earlier
    have cmp := earlier _ (List.getLast_mem left) _ (List.head_mem right)
    simp [flipFor,List.getLast?_eq_some_getLast left,List.head?_eq_some_head right,cmp.not_ge]
  | true =>
    simp only [Bool.not_true] at right earlier
    have cmp := earlier _ (List.head_mem left) _ (List.getLast_mem right)
    simp [flipFor,List.getLast?_eq_some_getLast right,List.head?_eq_some_head left,cmp.le]

/-- Complete execution for the missing-gap alternative of the request
scheduler. The caller supplies the two source headers in API order. The
machine chooses their order and swaps the saved bypass banks itself. -/
theorem dispatch_missing_origin {I : Inputs} {d p L pre post} (legal : LegalReplace I d p L)
    (gone : p ∉ (I.replace d p L).points) (cut : I.visible=pre++p::post)
    (gp : NoThreeCollinear (I.replace d p L).points) (ex : exclusive (I.replace d p L))
    {e : Point×Point} (need : Needed I (I.replace d p L) post e)
    (gap : ∃ rev, Gap ((I.replace d p L).side rev).toFinset ((I.replace d p L).side (!rev)).toFinset e)
    (s : Mem) (xs : Bool→List Cell) (root : Bool→ℕ) (sources : ∀ d, Thread s.heap (root d) (xs d))
    (points : ∀ rev, (xs rev).map Cell.point=UpperChain ((I.replace d p L).side rev).toFinset)
    (headers : ∀ rev,s.reg (header rev)=.ptr (root rev))
    (lo hi : Option Cell) (lg : lo.map Cell.point=pre.getLast?) (rg : hi.map Cell.point=post.head?)
    (lc : s.reg 1=word lo) (rc : s.reg 3=word hi) (null : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (lv : ∀ c∈lo, HasPayload s.heap c) (rv : ∀ c∈hi, HasPayload s.heap c)
    (records : Bool→List Saved) (saved : ∀ rev,SavedRows s rev (xs rev) (records rev))
    (loc : Point→ℕ) (lookup : ∀ rev,∀ c∈xs rev, read s.heap c.addr 2=some (.ptr (loc c.point)))
    (alive : ∀ rev,∀ c∈xs rev,loc c.point∈s.heap.keys) :
    ∃ (t : Mem) (w : ExecutedSearch), w.finish=e ∧ w.UsesTable (savedPairs (records false) ∪ savedPairs (records true)) ∧
      dispatchGap.Runs s t (orderSources.cost+gapProbe.cost+7+searchCost w.departed.length) s.size ∧
      t.heap=setField s.heap (loc e.2) 5 (.ptr (loc e.1)) ∧ read t.heap (loc e.2) 5=some (.ptr (loc e.1)) ∧ Launched (I.replace d p L) records w := by
  obtain ⟨rev,gap⟩ := gap
  obtain ⟨u,act,ports⟩ := order_sources (sources false) (sources true) (headers false) (headers true) null
  rw [flip_correct xs points rev gap] at ports
  have lf : routed rev false=rev := by cases rev <;> rfl
  have rt : routed rev true=(!rev) := by cases rev <;> rfl
  have hLeft : u.reg 16=.ptr (root rev) := by simpa only [lf,show header false=(16:Reg) from rfl] using (ports.sources false).trans (headers (routed rev false))
  have hRight : u.reg 17=.ptr (root (!rev)) := by simpa only [rt,show header true=(17:Reg) from rfl] using (ports.sources true).trans (headers (routed rev true))
  have moved (side : Bool) : SavedRows u side (xs (routed rev side)) (records (routed rev side)) :=
    let h := saved (routed rev side)
    ⟨h.fits,h.live,h.sep,fun f => ports.heap ▸ h.rows f,fun f => (ports.bypasses side f).trans (h.heads f)⟩
  obtain ⟨t,w,last,used,run,wrote,link,origin⟩ := missing_gap_install_origin legal gone cut gp ex rev need gap u
    (ports.heap ▸ sources rev) (ports.heap ▸ sources (!rev)) (points rev) (points (!rev)) lo hi lg rg
    ((ports.publicRegs 1 (by decide)).trans lc) ((ports.publicRegs 3 (by decide)).trans rc)
    ((ports.publicRegs 5 (by decide)).trans null) ((ports.publicRegs 19 (by decide)).trans zero)
    hLeft hRight
    (ports.heap ▸ lv) (ports.heap ▸ rv) (by simpa only [lf] using moved false) (by simpa only [rt] using moved true)
    loc (ports.heap ▸ lookup rev) (ports.heap ▸ lookup (!rev)) (ports.heap ▸ alive (!rev))
  have h : u.size=s.size := congrArg (fun h => h.keys.card) ports.heap
  refine ⟨t,w,last,?_,(Routine.seq_runs 5 (Script.sound _ 5 act).1 run).mono (by omega) (by simp [h]),ports.heap ▸ wrote,link,rev,origin⟩
  cases rev <;> simpa only [Bool.not_false,Bool.not_true,Finset.union_comm] using used

theorem dispatch_missing {I : Inputs} {d p L pre post} (legal : LegalReplace I d p L)
    (gone : p ∉ (I.replace d p L).points) (cut : I.visible=pre++p::post)
    (gp : NoThreeCollinear (I.replace d p L).points) (ex : exclusive (I.replace d p L))
    {e : Point×Point} (need : Needed I (I.replace d p L) post e)
    (gap : ∃ rev, Gap ((I.replace d p L).side rev).toFinset ((I.replace d p L).side (!rev)).toFinset e)
    (s : Mem) (xs : Bool→List Cell) (root : Bool→ℕ) (sources : ∀ d, Thread s.heap (root d) (xs d))
    (points : ∀ rev, (xs rev).map Cell.point=UpperChain ((I.replace d p L).side rev).toFinset)
    (headers : ∀ rev,s.reg (header rev)=.ptr (root rev))
    (lo hi : Option Cell) (lg : lo.map Cell.point=pre.getLast?) (rg : hi.map Cell.point=post.head?)
    (lc : s.reg 1=word lo) (rc : s.reg 3=word hi) (null : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (lv : ∀ c∈lo, HasPayload s.heap c) (rv : ∀ c∈hi, HasPayload s.heap c)
    (records : Bool→List Saved) (saved : ∀ rev,SavedRows s rev (xs rev) (records rev))
    (loc : Point→ℕ) (lookup : ∀ rev,∀ c∈xs rev, read s.heap c.addr 2=some (.ptr (loc c.point)))
    (alive : ∀ rev,∀ c∈xs rev,loc c.point∈s.heap.keys) :
    ∃ (t : Mem) (w : ExecutedSearch), w.finish=e ∧ w.UsesTable (savedPairs (records false) ∪ savedPairs (records true)) ∧
      dispatchGap.Runs s t (orderSources.cost+gapProbe.cost+7+searchCost w.departed.length) s.size ∧
      t.heap=setField s.heap (loc e.2) 5 (.ptr (loc e.1)) ∧ read t.heap (loc e.2) 5=some (.ptr (loc e.1)) := by
  obtain ⟨t,w,finish,table,run,heap,link,_⟩ := dispatch_missing_origin legal gone cut gp ex need gap s xs root sources points headers lo hi
    lg rg lc rc null zero lv rv records saved loc lookup alive
  exact ⟨t,w,finish,table,run,heap,link⟩

/-- On overlapping or empty domains the same machine checks both
physical orientations as necessary and does no bridge search or write. -/
theorem dispatch_without_gap (s : Mem) (xs : Bool→List Cell) (root : Bool→ℕ)
    (sources : ∀ d,Thread s.heap (root d) (xs d)) (headers : ∀ d,s.reg (header d)=.ptr (root d))
    (null : s.reg 5=.nil) (overlap : ∀ d, ∀ a∈(xs d).getLast?, ∀ b∈(xs (!d)).head?, b.point.1≤a.point.1) :
    ∃ t, dispatchGap.Runs s t (orderSources.cost+gapProbe.cost+3) s.size ∧ t.heap=s.heap := by
  obtain ⟨u,start,port⟩ := order_sources (sources false) (sources true) (headers false) (headers true) null
  let rev := flipFor (xs false) (xs true)
  have lf : routed rev false=rev := by cases rev <;> rfl
  have rt : routed rev true=(!rev) := by cases rev <;> rfl
  have lh : u.reg 16=.ptr (root rev) := by simpa only [lf,show header false=(16:Reg) from rfl] using (port.sources false).trans (headers (routed rev false))
  have rh : u.reg 17=.ptr (root (!rev)) := by simpa only [rt,show header true=(17:Reg) from rfl] using (port.sources true).trans (headers (routed rev true))
  have no := (port.publicRegs 5 (by decide)).trans null
  have empty (e : xs rev=[] ∨ xs (!rev)=[]) := probe_empty_action (port.heap ▸ sources rev) (port.heap ▸ sources (!rev)) lh rh no e
  obtain ⟨t,test,heap,flag,nil_⟩ : ∃ t, gapProbe.exec u=some t ∧ t.heap=u.heap ∧ t.reg 18=.nil ∧ t.reg 5=.nil := by
    cases a : (xs rev).getLast? with
    | none => exact empty (.inl (List.getLast?_eq_none_iff.mp a))
    | some a' =>
      cases b : (xs (!rev)).head? with
      | none => exact empty (.inr (List.head?_eq_none_iff.mp b))
      | some b' => exact probe_overlap_action (port.heap ▸ sources rev) (port.heap ▸ sources (!rev)) a b lh rh no (overlap _ _ a _ b)
  have h : u.size=s.size := congrArg (fun h => h.keys.card) port.heap
  exact ⟨t,(Routine.seq_runs 5 (Script.sound _ 5 start).1 (skip_gap test heap flag nil_)).mono (by omega) (by simp [h]),
    heap.trans port.heap⟩

end DCH.Merger.Physical.BridgeCode
