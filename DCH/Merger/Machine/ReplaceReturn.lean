module

public import DCH.Merger.Machine.ReplaceCreate
public import DCH.Merger.Machine.PublishState
public import DCH.Merger.Machine.BridgeReport
public import DCH.Merger.Machine.IndexTable

/-! Publishing the changed interval restores the indexed source representation
on the returned heap. The ghost table describes the existing cells and costs
no scan of the unchanged prefix, suffix or source chains. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation
open SharedHandle.Alignment BridgeCode TwoSource
open scoped Classical

variable {m : Memory} {I : Inputs} {dir l r : ℕ} {A B : List Cell}
  {loc : Point→ℕ} {seen : List Point}

theorem staged_source (s : Staged m I dir l r A B loc seen) {p : Point} (mem : p∈I.visible) :
    Nonempty (SourcePred m.heap I loc p) := by
  let d := chooseSide I p
  have input : p∈I.side d := by
    have h := upperVertices_subset _ (mem_upperChain.mp mem)
    by_cases left : p∈I.left
    · simp [d,chooseSide,Inputs.side,left]
    · simpa [d,chooseSide,Inputs.side,left] using List.mem_toFinset.mp ((Finset.mem_union.mp h).resolve_left (by simpa using left))
  have pts : (cells d A B).map Cell.point=I.side d := by cases d <;> first | exact s.left | exact s.right
  have root : Thread m.heap (headers l r d) (cells d A B) := by cases d <;> first | exact s.roots.leftSource | exact s.roots.rightSource
  obtain ⟨v,hv,point⟩ := List.mem_map.mp (pts ▸ input)
  obtain ⟨pre,post,cut⟩ := List.append_of_mem hv
  have pos := Position.fromThread (cut ▸ root)
  have canonical := (s.legal.side_canonical d).symm.trans pts.symm
  have order := (BaseChain.of_canonical (s.legal.side_canonical d)).increasing
  rw [←pts] at order
  have ord := (List.pairwise_map (f:=Cell.point) (R:=fun a b : Point => a.1<b.1)).mp order
  have occurrence : (occurrences A B p).atSide d=some v := by rw [occurrence_side,←point];exact partner_eq ord hv
  obtain ⟨_,valid⟩ := (s.refs p (s.mem_visible mem)).1
  have owned := valid.shell d
  rw [occurrence] at owned
  refine ⟨⟨v,pre.getLast?,input,?_,pos.before,?_,?_⟩⟩
  · change if d then _ else _
    cases D : d with
    | false => simpa [SharedHandle.side,D,ptr] using owned
    | true =>
      have empty : (occurrences A B p).atSide false=none := by
        cases h : (occurrences A B p).atSide false with
        | none => rfl
        | some c =>
          have where_ := h
          rw [occurrence_side] at where_
          have member : c∈A := List.mem_of_find?_eq_some where_
          have eq := (valid.rows false c h).1
          have left : p∈I.left := eq ▸ s.left ▸ List.mem_map_of_mem (f:=Cell.point) member
          simp [d,chooseSide,left] at D
      exact ⟨by simpa [SharedHandle.side,empty,ptr] using valid.shell false,by simpa [SharedHandle.side,D,ptr] using owned⟩
  · intro q hq
    have belongs : q∈cells d A B := cut ▸ List.mem_append_left _ (List.mem_of_mem_getLast? hq)
    have both := Retained.side_in belongs
    exact (s.stable.rows _ (List.mem_map_of_mem both)).1
  · have split : UpperChain (I.side d).toFinset=pre.map Cell.point++p::post.map Cell.point := by simp [canonical,cut,point]
    simpa only [List.getLast?_map] using Publish.previous_of_cut split

theorem after_stitch (s : Staged m I dir l r A B loc seen)
    (pre arc post : List Point) (cut : I.visible=pre++arc++post)
    (fresh : arc=I.visible.filter (fun q => decide (q∉seen)))
    (flags : ∀ q∈arc,read (applyEdits m.heap (stitch (pre.getLast?.map loc) (post.head?.map loc) (arc.map loc))) (loc q) 2=some (.ptr (loc q))) :
    let h := applyEdits m.heap (stitch (pre.getLast?.map loc) (post.head?.map loc) (arc.map loc))
    Indexed ⟨m.regs,h⟩ I dir l r A B loc := by
  let h := applyEdits m.heap (stitch (pre.getLast?.map loc) (post.head?.map loc) (arc.map loc))
  have arcVis {q : Point} (hq : q∈arc) : q∈I.visible := cut ▸ List.mem_append_left _ (List.mem_append_right _ hq)
  have outside {i : ℕ} (off : i∉I.visible.map loc) (q : Point) (mem : q∈I.visible) : loc q≠i :=
    fun e => off (e ▸ List.mem_map_of_mem mem)
  have fixed (i : ℕ) (f : Fin 9) (safe : i∉I.visible.map loc ∨ f≠1 ∧ f≠6 ∧ f≠2) :
      read h i f=read m.heap i f := by
    apply stitch_frame
    · intro eq hit
      have off := safe.resolve_right (fun hs => hs.1 eq)
      rcases List.mem_append.mp hit with body | last
      · obtain ⟨q,hq,at_⟩ := List.mem_map.mp body;exact outside off q (arcVis hq) at_
      · obtain ⟨q,hq,at_⟩ := Option.mem_map.mp (Option.mem_toList.mp last)
        exact outside off q (cut ▸ List.mem_append_right _ (List.mem_of_mem_head? hq)) at_
    · intro eq hit
      have off := safe.resolve_right (fun hs => hs.2.1 eq)
      rcases List.mem_append.mp hit with first | body
      · obtain ⟨q,hq,at_⟩ := Option.mem_map.mp (Option.mem_toList.mp first)
        exact outside off q (cut ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_getLast? hq))) at_
      · obtain ⟨q,hq,at_⟩ := List.mem_map.mp body;exact outside off q (arcVis hq) at_
    · intro eq hit
      obtain ⟨q,hq,at_⟩ := List.mem_map.mp hit
      exact outside (safe.resolve_right (fun hs => hs.2.2 eq)) q (arcVis hq) at_
  have shell {q : Cell} (mem : q∈A++B) : q.addr∉I.visible.map loc := by
    rintro hit
    obtain ⟨p,hp,id⟩ := List.mem_map.mp hit
    exact s.separate _ (s.mem_visible hp) (id ▸ List.mem_map_of_mem mem)
  have payload {q : Cell} (mem : q∈A++B) : HasPayload m.heap q := by
    rcases List.mem_append.mp mem with ha|hb
    · exact Chain.hasPayload s.roots.leftSource.cells ha
    · exact Chain.hasPayload s.roots.rightSource.cells hb
  have base {q : Cell} (mem : q∈A++B) : q.base∉I.visible.map loc := by
    rintro hit
    obtain ⟨p,hp,id⟩ := List.mem_map.mp hit
    obtain ⟨_,v⟩ := (s.refs _ (s.mem_visible hp)).1
    obtain ⟨row,lk,sx,_⟩ := (payload mem).2
    have rd := v.primary
    rw [id] at rd
    simp [FingerTree.Code.read,lk,sx] at rd
  have header (d : Bool) : headers l r d∉I.visible.map loc := by
    rintro hit
    obtain ⟨p,hp,id⟩ := List.mem_map.mp hit
    have sep := s.privateHeaders p (s.mem_visible hp)
    cases d <;> first | exact sep.1 id | exact sep.2.1 id
  have thread (d : Bool) : Thread h (headers l r d) (cells d A B) := by
    have old : Thread m.heap (headers l r d) (cells d A B) := by cases d <;> first | exact s.roots.leftSource | exact s.roots.rightSource
    have fw := old.forward.copy (k:=h) (fun i hi => by
      rcases List.mem_cons.mp hi with root | src
      · exact fixed _ _ (.inl (root ▸ header d))
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp src
        exact fixed _ _ (.inl (shell (Retained.side_in hq))))
    refine ⟨fw,old.backward.copy (fun i _ => fixed i 8 (.inr (by decide))),old.unique,build_chain _ fw.2 ?_⟩
    intro q hq
    have mem := Retained.side_in hq
    exact ⟨(fixed _ _ (.inl (shell mem))).trans (payload mem).1,base_copy (payload mem).2 (fun _ _ => fixed _ _ (.inl (base mem)))⟩
  have directory : Directory h dir (headers l r) :=
    ⟨fun d => (fixed _ _ (.inr (by cases d <;> decide))).trans (s.directory.header d),fun d => (fixed _ _ (.inl (header d))).trans (s.directory.parent d)⟩
  refine ⟨s.legal,⟨s.roots.current,directory.header false,directory.header true,thread false,thread true⟩,
    directory,s.left,s.right,s.shells,s.reserved,s.unique,s.separate,s.privateHeaders,?_⟩
  intro p hp
  obtain ⟨⟨b,v⟩,bk,parent,flag⟩ := s.refs p hp
  have belongs {d q} (oc : (occurrences A B p).atSide d=some q) : q∈A++B := by
    rw [occurrence_side] at oc;exact Retained.side_in (List.mem_of_find?_eq_some oc)
  refine ⟨⟨b,⟨⟨(fixed _ _ (.inr (by decide))).trans v.primary,fun d => (fixed _ _ (.inr (by cases d <;> decide))).trans (v.shell d)⟩,
    v.owned,hasRows_copy v.rows (fun _ _ oc => fixed _ _ (.inl (shell (belongs oc)))) (fun _ _ oc _ _ => fixed _ _ (.inl (base (belongs oc))))⟩⟩,
    fun _ _ oc => (fixed _ _ (.inl (shell (belongs oc)))).trans (bk _ _ oc),(fixed _ _ (.inr (by decide))).trans parent,?_⟩
  by_cases new_ : p∈arc
  · simpa [arcVis new_] using flags p new_
  · have skip : loc p∉arc.map loc := by
      rintro hit
      obtain ⟨q,hq,eq⟩ := List.mem_map.mp hit
      exact new_ (s.unique q (s.mem_visible (arcVis hq)) p hp eq ▸ hq)
    have same := stitch_frame m.heap (pre.getLast?.map loc) (post.head?.map loc) (arc.map loc) (loc p) 2
      (by intro e;contradiction) (by intro e;contradiction) (fun _ => skip)
    have visible : p∈seen ↔ p∈I.visible := ⟨s.survivors p hp,fun mem => by
      by_contra miss
      exact new_ (fresh ▸ List.mem_filter.mpr ⟨mem,by simp [miss]⟩)⟩
    simpa [visible] using same.trans flag

theorem indexed_image (s : Indexed m I dir l r A B loc)
    (dbl : Doubly m.heap (I.visible.map loc)) (inc : Incoming m.heap I loc) :
    EntryImage m.heap I loc (fun d => if d then B else A) := by
  obtain ⟨es,ready,agree⟩ := s.table
  have src := sources_of_ready ready
  refine ⟨⟨src.points,?_,src.adjacent⟩,dbl,inc,dir,l,r,es,m.regs,ready,agree⟩
  intro d q hq
  have both : q∈A++B := Retained.side_in (d:=d) hq
  rw [←agree _ (List.mem_map_of_mem (f:=Cell.point) both)]
  exact src.owner d q hq

theorem report_affine (n : ℕ) : reportCost n=reportCost 0+n*(emitCost+2+(rowStep.cost+2)) := by
  simp only [reportCost,publishCost,sewCost,stitchCost,Nat.zero_mul,Nat.mul_add];omega

/-- Once certificate maintenance has installed the incoming bridges, execute
the last line of Replace and return a state supporting the next locator call.
The predecessor, ownership and liveness premises of the native walk all follow
from the post-splice source representation. -/
theorem return_removed {old : Inputs} {d p L pre post}
    (legal : LegalReplace old d p L) (gone : p∉(old.replace d p L).points)
    (cut : old.visible=pre++p::post)
    (s : Mem) (m : Memory) (heap : s.heap=m.heap)
    (state : Staged m (old.replace d p L) dir l r A B loc old.visible)
    (was : Storage) (prior : Doubly was (old.visible.map loc))
    (saved : ∀ q∈pre++post,∀ f : Fin 9,f=1 ∨ f=6 → read s.heap (loc q) f=read was (loc q) f)
    (inc : Incoming s.heap (old.replace d p L) loc)
    (lr : s.reg 16=.ptr l) (rr : s.reg 17=.ptr r)
    (lo : s.reg 1=Publish.encode loc pre.getLast?) (hi : s.reg 3=Publish.encode loc post.head?)
    (zero : s.reg 19=.scalar 0) (nil_ : s.reg 5=.nil) (empty : s.reg 2=.nil) :
    let J := old.replace d p L
    let arc := old.report J
    ∃ res : CallResult (interface reportProgram).machine.State,
      (interface reportProgram).evaluates (reportProgram.state reportProgram.first s) res ∧
      res.output=arc.map loc ∧ EntryImage res.state.heap J loc (fun side => if side then B else A) ∧
      res.time≤reportCost 0+arc.length*(emitCost+2+(rowStep.cost+2)) ∧
      res.peak≤s.size+arc.length ∧ res.state.heap.keys=s.heap.keys ∧
      (∀ i,read res.state.heap i 0=read s.heap i 0) ∧
      res.state.heap=applyEdits s.heap (stitch (pre.getLast?.map loc) (post.head?.map loc) (arc.map loc)) ∧
      ∃ regs : Fin 10→Word,Indexed ⟨regs,res.state.heap⟩ J dir l r A B loc := by
  let J := old.replace d p L
  let arc := old.report J
  have partition : J.visible=pre++arc++post := JoinDelete.chain_splice gone legal.union_shrinks
    (fun a ha ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp ha)) ne) cut
  have inj : Set.InjOn loc (upperVertices J.points) := fun _ hq _ ht =>
    state.unique _ (state.mem_visible (mem_upperChain.mpr hq)) _ (state.mem_visible (mem_upperChain.mpr ht))
  have live (q) (hq : q∈J.visible) : loc q∈s.heap.keys := by
    obtain ⟨_,v⟩ := (state.refs _ (state.mem_visible hq)).1
    rw [heap];exact Retained.read_live v.primary
  obtain ⟨res,ev,out,time,peak,patch,dbl,flags⟩ := removed_report legal gone cut s loc was prior saved inj inc
    (fun _ h => heap ▸ staged_source state h) state.left state.right (heap ▸ state.roots.leftSource)
    (heap ▸ state.roots.rightSource) lr rr (fun _ h => heap ▸ (state.stable.rows _ (List.mem_map_of_mem h)).1)
    lo hi zero nil_ empty live
  have patched : res.state.heap=applyEdits m.heap (stitch (pre.getLast?.map loc) (post.head?.map loc) (arc.map loc)) := patch.trans (by rw [heap])
  have established := after_stitch state pre arc post partition rfl (fun q h => patched ▸ flags q h)
  have physical : Indexed ⟨m.regs,res.state.heap⟩ J dir l r A B loc := patched ▸ established
  have untouched (i : ℕ) (f : Fin 9) (skip : f≠1 ∧ f≠6 ∧ f≠2) : read res.state.heap i f=read s.heap i f := by
    rw [patch]
    exact stitch_frame _ _ _ _ _ _ (fun eq => (skip.1 eq).elim) (fun eq => (skip.2.1 eq).elim) (fun eq => (skip.2.2 eq).elim)
  have incoming : Incoming res.state.heap J loc := by
    intro q hq
    obtain ⟨bridge,at_,geo⟩ := inc q hq
    exact ⟨bridge,(untouched _ 5 (by decide)).trans at_,geo⟩
  refine ⟨res,ev,out,indexed_image physical dbl incoming,(report_affine _ ▸ time),peak,?_,fun i => untouched i 0 (by decide),patch,m.regs,physical⟩
  rw [patch]
  exact edits_keys ..

end DCH.Merger.Physical.PaperReplace
