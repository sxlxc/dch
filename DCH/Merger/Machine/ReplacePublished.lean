module

public import DCH.Merger.Machine.ReplaceEntry

/-! Publishing public links changes neither a source row nor the caller's
base coordinates. The same handle table remains usable by the next call. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation
open SharedHandle.Alignment BridgeCode
open scoped Classical

theorem public_frame (h : Storage) (I : Inputs) (loc : Point → ℕ) (i : ℕ) (f : Fin 9)
    (safe : i ∉ I.visible.map loc ∨ f ∉ ([1,2,5,6] : List (Fin 9))) :
    read (publicFields h I loc) i f = read h i f := by
  have outside (k) (hk : k ∈ ([1,2,5,6] : List (Fin 9))) (eq : f=k) : i∉I.visible.map loc :=
    safe.resolve_right (fun no => no (eq ▸ hk))
  apply (mark_frame _ _ _ _ _ _ _ (or_iff_not_imp_right.mpr (fun eq => outside 5 (by decide) (not_not.mp eq)))).trans
  exact stitch_frame _ _ _ _ _ _ (fun eq => by simpa using outside 1 (by decide) eq)
    (fun eq => by simpa using outside 6 (by decide) eq) (outside 2 (by decide))

theorem ready_initialized {m I dir l r A B es} (state : Ready m I dir l r A B es)
    (marked : ∀ q∈I.visible, read (publicFields m.heap I (locate es)) (locate es q) 2=some (.ptr (locate es q))) :
    Ready ⟨m.regs,publicFields m.heap I (locate es)⟩ I dir l r A B es := by
  let loc := locate es
  let h := publicFields m.heap I loc
  have owns (q) (mem : q∈I.visible) : q∈(A++B).map Cell.point := by
    have un := upperVertices_subset _ (mem_upperChain.mp mem)
    simpa [Inputs.points, ←state.left, ←state.right] using un
  have handle {i} (seen : i∈I.visible.map loc) : i∈es.map Item.addr := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp seen
    obtain ⟨e,he,_,addr⟩ := state.item (owns q hq)
    change locate es q ∈ _
    rw [←addr]; exact List.mem_map_of_mem he
  have shell {q : Cell} (mem : q∈A++B) : q.addr∉I.visible.map loc :=
    fun seen => state.separate (handle seen) (List.mem_map_of_mem mem)
  have base {q : Cell} (mem : q∈A++B) : q.base∉I.visible.map loc := by
    intro seen
    obtain ⟨e,he,id⟩ := List.mem_map.mp (handle seen)
    obtain ⟨_,val⟩ := (state.refs e he).1
    obtain ⟨row,lk,sx,_⟩ := (Retained.payload_old state mem).2
    have rd := val.primary
    rw [id] at rd
    simp [FingerTree.Code.read,lk,sx] at rd
  have header (d : Bool) : headers l r d∉I.visible.map loc := by
    intro seen
    obtain ⟨e,he,id⟩ := List.mem_map.mp (handle seen)
    have ne := state.privateHeaders e he
    cases d <;> simp_all [headers]
  have same {i f} (off : i∉I.visible.map loc) : read h i f = read m.heap i f :=
    public_frame _ _ _ _ _ (.inl off)
  have fixed (i : ℕ) (f : Fin 9) (untouched : f∉([1,2,5,6] : List (Fin 9))) : read h i f = read m.heap i f :=
    public_frame _ _ _ _ _ (.inr untouched)
  have payload {q} (mem : q∈A++B) : HasPayload h q :=
    ⟨(same (shell mem)).trans (Retained.payload_old state mem).1,
      base_copy (Retained.payload_old state mem).2 (fun _ _ => same (base mem))⟩
  have thread (d : Bool) : Thread h (headers l r d) (cells d A B) := by
    have prior : Thread m.heap (headers l r d) (cells d A B) := by cases d <;> first | exact state.roots.leftSource | exact state.roots.rightSource
    have fw := prior.forward.copy (k:=h) (fun i hi => by
      rcases List.mem_cons.mp hi with head | source
      · exact same (head ▸ header d)
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp source
        exact same (shell (Retained.side_in hq)))
    exact ⟨fw,prior.backward.copy (fun i _ => fixed i 8 (by decide)),prior.unique,
      build_chain _ fw.2 (fun q hq => payload (Retained.side_in hq))⟩
  have directory : Directory h dir (headers l r) :=
    ⟨fun d => (fixed _ _ (by cases d <;> decide)).trans (state.directory.header d),
      fun d => (same (header d)).trans (state.directory.parent d)⟩
  refine ⟨state.legal,⟨state.roots.current,directory.header false,directory.header true,thread false,thread true⟩,
    directory,state.left,state.right,state.shells,state.handles,state.points,state.side,?_,state.reserved,state.separate,state.privateHeaders⟩
  intro e he
  obtain ⟨⟨b,v⟩,bk,parent,flag⟩ := state.refs e he
  have mem {d q} (oc : e.group.owners.atSide d=some q) : q∈A++B :=
    Retained.side_in (d:=d) (show q ∈ (if d then B else A) by rw [←state.side d]; exact List.mem_filterMap.mpr ⟨e,he,oc⟩)
  have rows := hasRows_copy v.rows (fun _ _ oc => same (shell (mem oc))) (fun _ _ oc _ _ => same (base (mem oc)))
  refine ⟨⟨b,⟨⟨(fixed _ 0 (by decide)).trans v.primary,fun d => (fixed _ _ (by cases d <;> decide)).trans (v.shell d)⟩,v.owned,rows⟩⟩,
    fun d q oc => (same (shell (mem oc))).trans (bk d q oc),(fixed _ 8 (by decide)).trans parent,?_⟩
  by_cases seen : e.group.primary.point∈I.visible
  · have report := marked _ seen
    rw [locate_mem state.points he] at report
    simpa [markWord,seen,locate_mem state.points he] using report
  · have away : e.addr∉I.visible.map loc := by
      intro hit
      obtain ⟨q,hq,addr⟩ := List.mem_map.mp hit
      obtain ⟨t,ht,pt,where_⟩ := state.item (owns q hq)
      have eq := List.inj_on_of_nodup_map state.handles ht he (where_.trans addr)
      exact seen (eq ▸ pt ▸ hq)
    exact (same away).trans flag

end DCH.Merger.Physical.PaperReplace
