module

public import DCH.Merger.Machine.PaperSplicePublic

/-! The return continuation can run after bridge publication or retirement
on a different heap. The frame lists exactly the data read by the source
representation. In particular, the bridge slot of a public locator is writable. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open scoped Classical

structure SourceFrame (h k : Storage) (dir l r : ℕ) (A B : List Cell) (loc : Point→ℕ) : Prop where
  header : ∀ i∈[dir,l,r],∀ f : Fin 9,f∈[1,2,3,4,8] → ∀ w,read h i f=some w → read k i f=some w
  shell : ∀ c∈A++B,∀ f : Fin 9,f∈[0,1,2,8] → ∀ w,read h c.addr f=some w → read k c.addr f=some w
  base : ∀ c∈A++B,∀ f : Fin 9,f∈[0,1] → ∀ w,read h c.base f=some w → read k c.base f=some w
  handle : ∀ p∈(A++B).map Cell.point,∀ f : Fin 9,f∈[0,2,3,4,8] → ∀ w,read h (loc p) f=some w → read k (loc p) f=some w

theorem SourceFrame.trans {h k t dir l r A B loc} (one : SourceFrame h k dir l r A B loc) (two : SourceFrame k t dir l r A B loc) :
    SourceFrame h t dir l r A B loc := by
  exact ⟨fun i m f n w rd => two.header i m f n w (one.header i m f n w rd),
    fun i m f n w rd => two.shell i m f n w (one.shell i m f n w rd),
    fun i m f n w rd => two.base i m f n w (one.base i m f n w rd),
    fun i m f n w rd => two.handle i m f n w (one.handle i m f n w rd)⟩

theorem SourceFrame.staged {m k I dir l r A B loc seen} (s : Staged m I dir l r A B loc seen) (f : SourceFrame m.heap k dir l r A B loc) :
    Staged ⟨m.regs,k⟩ I dir l r A B loc seen := by
  have hdr (d : Bool) : headers l r d∈[dir,l,r] := by cases d <;> simp [headers]
  have copyBase {c : Cell} (mem : c∈A++B) (base : Base m.heap c) : Base k c := by
    obtain ⟨row,lk,x,y⟩ := base
    have a := f.base c mem 0 (by decide) _ (show read m.heap c.base 0=some (.scalar c.point.1) by simp [FingerTree.Code.read,lk,x])
    have b := f.base c mem 1 (by decide) _ (show read m.heap c.base 1=some (.scalar c.point.2) by simp [FingerTree.Code.read,lk,y])
    obtain ⟨r,lr,hx⟩ := fetch a;exact ⟨r,lr,hx,by simpa [FingerTree.Code.read,lr] using b⟩
  have thread (d) : Thread k (headers l r d) (cells d A B) := by
    have old : Thread m.heap (headers l r d) (cells d A B) := by cases d <;> first | exact s.roots.leftSource | exact s.roots.rightSource
    have pass {i : ℕ} (h : i∈headers l r d::(cells d A B).map Cell.addr) {field : Fin 9} (hf : field=1 ∨ field=8)
        (w) (rd : read m.heap i field=some w) : read k i field=some w := by
      rcases List.mem_cons.mp h with rfl|m
      · exact f.header _ (hdr d) _ (by rcases hf with rfl|rfl <;> decide) _ rd
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp m
      exact f.shell _ (Retained.side_in hc) _ (by rcases hf with rfl|rfl <;> decide) _ rd
    have fw := Retained.links_transfer old.forward (fun _ m => pass m (.inl rfl))
    have bw := Retained.links_transfer old.backward (fun _ m => pass (by simpa using m) (.inr rfl))
    refine ⟨fw,bw,old.unique,build_chain _ fw.2 ?_⟩
    intro c hc
    have pay := Chain.hasPayload old.cells hc
    exact ⟨f.shell _ (Retained.side_in hc) 0 (by decide) _ pay.1,copyBase (Retained.side_in hc) pay.2⟩
  have data : Directory k dir (headers l r) := ⟨fun d => f.header _ (by simp) _ (by cases d <;> decide) _ (s.directory.header d),
    fun d => f.header _ (hdr d) _ (by decide) _ (s.directory.parent d)⟩
  refine ⟨s.legal,⟨s.roots.current,data.header false,data.header true,thread false,thread true⟩,data,s.left,s.right,s.shells,
    s.reserved,s.unique,s.separate,s.privateHeaders,?_,s.survivors⟩
  intro p hp
  obtain ⟨⟨b,v⟩,back,parent,flag⟩ := s.refs p hp
  have mem {g c} (oc : (occurrences A B p).atSide g=some c) : c∈A++B := by
    rw [occurrence_side] at oc;exact Retained.side_in (List.mem_of_find?_eq_some oc)
  refine ⟨⟨b,⟨⟨f.handle _ hp _ (by decide) _ v.primary,fun d => f.handle _ hp _ (by cases d <;> decide) _ (v.shell d)⟩,
    v.owned,fun d c oc => ⟨(v.rows d c oc).1,f.shell _ (mem oc) _ (by decide) _ (v.rows d c oc).2.1,copyBase (mem oc) (v.rows d c oc).2.2⟩⟩⟩,
    fun d c oc => f.shell _ (mem oc) _ (by decide) _ (back d c oc),f.handle _ hp _ (by decide) _ parent,f.handle _ hp _ (by decide) _ flag⟩

/-- Finish a repair once its bridge writes are in place and its private
work storage has been released. The former neighbors come from the saved
entry registers; the report traversal starts at the new heap. -/
theorem SplicePost.finish {was t I d p L dir l r A B es xs slots} (post : SplicePost was t I d p L dir l r A B es xs slots)
    (legal : LegalReplace I d p L) (gone : p∉(I.replace d p L).points) (shown : Doubly was (I.visible.map post.loc)) (u : Mem)
    (frame : SourceFrame t.heap u.heap dir l r
      (Capture.patched (fun g => cells g A B) d post.guards.before xs post.guards.after_ false)
      (Capture.patched (fun g => cells g A B) d post.guards.before xs post.guards.after_ true) post.loc)
    (ports : ∀i : Reg,i∈[1,2,3,5,16,17,19] → u.reg i=t.reg i)
    (outside : ∀q∈post.guards.left++post.guards.right,∀f : Fin 9,f=1 ∨ f=6 → read u.heap (post.loc q) f=read t.heap (post.loc q) f)
    (ready : Incoming u.heap (I.replace d p L) post.loc) :
    let J := I.replace d p L
    let fresh := I.report J
    ∃ res : CallResult (interface reportProgram).machine.State,
      (interface reportProgram).evaluates (reportProgram.state reportProgram.first u) res ∧
      res.output=fresh.map post.loc ∧
      EntryImage res.state.heap J post.loc (fun g => Capture.patched (fun g => cells g A B) d post.guards.before xs post.guards.after_ g) ∧
      res.time≤reportCost 0+fresh.length*(emitCost+2+(rowStep.cost+2)) ∧ res.peak≤u.size+fresh.length ∧
      res.state.heap.keys=u.heap.keys ∧ (∀i,read res.state.heap i 0=read u.heap i 0) ∧
      res.state.heap=applyEdits u.heap (stitch (post.guards.left.getLast?.map post.loc) (post.guards.right.head?.map post.loc) (fresh.map post.loc)) ∧
      ∃ regs : Fin 10→Word, Indexed ⟨regs,res.state.heap⟩ J dir l r
        (Capture.patched (fun g => cells g A B) d post.guards.before xs post.guards.after_ false)
        (Capture.patched (fun g => cells g A B) d post.guards.before xs post.guards.after_ true) post.loc := by
  obtain ⟨m,he,st⟩ := post.staged
  obtain ⟨lo,hi,_,_,_,_,lr,rr,z,nul,emp⟩ := post.ports
  let src := Capture.patched (fun g => cells g A B) d post.guards.before xs post.guards.after_
  have src' : (fun g : Bool => if g then src true else src false)=src := by funext g;cases g <;> rfl
  change ∃ res, _ ∧ _ ∧ EntryImage _ _ _ src ∧ _
  rw [←src']
  apply return_removed legal gone post.guards.publicCut u _ rfl (SourceFrame.staged st (he ▸ frame)) was shown
    (fun q h f n => (outside q h f n).trans (post.fields q h f)) ready
    ((ports 16 (by decide)).trans lr) ((ports 17 (by decide)).trans rr) _ _ ((ports 19 (by decide)).trans z)
    ((ports 5 (by decide)).trans nul) ((ports 2 (by decide)).trans emp)
  · rw [ports 1 (by decide),List.getLast?_map] at *
    cases eq : post.guards.left.getLast? <;> simpa [eq,name,Publish.encode] using lo
  · rw [ports 3 (by decide),List.head?_map] at *
    cases eq : post.guards.right.head? <;> simpa [eq,name,Publish.encode] using hi

end DCH.Merger.Physical.PaperReplace
