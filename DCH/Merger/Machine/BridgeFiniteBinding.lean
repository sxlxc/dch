module

public import DCH.Merger.Machine.BridgePublishTag

/-! The two branches of a finite equality repair share a postcondition.
Both publish the new equality's endpoints and maintain the incoming and
outgoing bridge slots. Only an active crossing searches the source hulls. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.CrossingRoute
open PointerMachine FingerTree.Code SourceSplice Overlay CertificateDifference Capture Retarget
open scoped Classical

structure Updated (J : Inputs) (h k : Storage) (loc : Point→ℕ) (room : Point→Bool→ℕ) (i : ℕ)
    (z : Tagged) (e : Point×Point) (g : Bool) (facing other : Cell) (searched : Bool) (backward : Bool := false) (xs : Bool→List Cell := fun _ => []) : Prop where
  linked : NativePartners.Linked k loc J.left.toFinset J.right.toFinset backward i z
  slots : ∃ x y : Cell,x.point=e.1 ∧ y.point=e.2 ∧
    let out : Data := ⟨facing,other,y⟩
    let inc : Data := ⟨other,facing,x⟩
    out.Valid (J.side g).toFinset (J.side (!g)).toFinset e.1 true ∧ inc.Valid (J.side (!g)).toFinset (J.side g).toFinset e.2 false ∧
    (out.atRow (room e.1 true)).Stored k ∧ (inc.atRow (room e.2 false)).Stored k ∧
    k=labelHeap (if searched then inc.paint (out.paint (setField h (loc e.2) 5 (.ptr (loc e.1))) (room e.1 true)) (room e.2 false)
      else inc.reface (out.reface h (room e.1 true)) (room e.2 false)) i backward (.ptr (loc e.1)) (.ptr (loc e.2))

  terminals : (searched=true → ∃x∈xs g,∃y∈xs (!g),x.point=e.1 ∧ y.point=e.2 ∧
    read k (room e.1 true) 2=some (.ptr y.addr) ∧ read k (room e.2 false) 2=some (.ptr x.addr)) ∧
    (searched=false → room e.1 true≠i ∧ room e.2 false≠i)

structure Scene (J : Inputs) (s : Mem) (xs : Bool→List Cell) (root : Bool→ℕ) (bank : Bool→List Saved)
    (loc : Point→ℕ) (room : Point→Bool→ℕ) where
  sources : ∀ g,Thread s.heap (root g) (xs g)
  points : ∀ g,(xs g).map Cell.point=UpperChain (J.side g).toFinset
  headers : ∀ g,s.reg (header g)=.ptr (root g)
  saved : ∀ g,SavedRows s g (xs g) (bank g)
  back : ∀ g,∀ c∈xs g,read s.heap c.addr 2=some (.ptr (loc c.point))
  alive : ∀ g,∀ c∈xs g,loc c.point∈s.heap.keys
  slots : ∀ g,∀ c∈xs g,Room s.heap loc room c.point
  apart : ∀ g,∀ c∈xs g,∀ k∈xs (!g),room c.point true≠room k.point false

theorem Scene.copy {J s xs root bank loc room} (scene : Scene J s xs root bank loc room) {v : Mem} (h : v.heap=s.heap)
    (headers : ∀ g,v.reg (header g)=s.reg (header g)) (heads : ∀ g f,v.reg (headReg g f)=s.reg (headReg g f)) :
    Scene J v xs root bank loc room :=
  ⟨h ▸ scene.sources,scene.points,fun g => (headers g).trans (scene.headers g),fun g => let b := scene.saved g
    ⟨b.fits,b.live,b.sep,fun f => h ▸ b.rows f,fun f => (heads g f).trans (b.heads f)⟩,h ▸ scene.back,h ▸ scene.alive,h ▸ scene.slots,scene.apart⟩

def searchAndBind : Routine (R+R) F := .seq (low 5) ((prepare.code 5).bank R) (commit false)
def searchOverhead := prepare.cost+1+commitCost false

theorem search_and_bind (s : Mem) (J : Inputs) (gp : NoThreeCollinear J.points) (ex : exclusive J)
    (q : Proposal) (stored : q.Stored s.heap) (row : s.reg 36=.ptr q.row) (zero : s.reg 19=.scalar 0)
    (x : ℝ) (meet : q.edges.Meets x) (xs : Bool→List Cell) (root : Bool→ℕ) (bank : Bool→List Saved)
    (loc : Point→ℕ) (room : Point→Bool→ℕ) (scene : Scene J s xs root bank loc room)
    (source : Sweep.SourcePair (xs false) (xs true) q) (i : ℕ) (eventRow : s.reg 37=.ptr i)
    (live : i∈s.heap.keys) (private_ : ∀ u d,room u d≠i) (extra : Reg→Word) :
    ∃ (w : ExecutedSearch) (t : Wide), Assigned J (tagAt q x) w.finish ∧ Launched J bank w ∧
      searchAndBind.Runs (s.extend extra) t (searchOverhead+searchCost w.departed.length) s.size ∧
      read t.heap (loc w.finish.2) 5=some (.ptr (loc w.finish.1)) ∧
      Updated J s.heap t.heap loc room i (tagAt q x) w.finish (order q) (first q (order q)) (last q (order q)) true false xs := by
  let rev := order q
  obtain ⟨l,r,ass,ls,rt,ev⟩ := geometry J ex q x meet xs scene.points source
  obtain ⟨u,prep,ports,_,_,_,eventPort⟩ := prepare_exec_saved s q stored row zero
  have lf : routed rev false=rev := by cases rev <;> rfl
  have rf : routed rev true=(!rev) := by cases rev <;> rfl
  have lh : u.reg 16=.ptr (root rev) := by simpa only [lf,show header false=(16:Reg) from rfl] using (ports.headers false).trans (scene.headers (routed rev false))
  have rh : u.reg 17=.ptr (root (!rev)) := by simpa only [rf,show header true=(17:Reg) from rfl] using (ports.headers true).trans (scene.headers (routed rev true))
  have moved (g : Bool) : SavedRows u g (xs (routed rev g)) (bank (routed rev g)) := let h := scene.saved (routed rev g)
    ⟨h.fits,h.live,h.sep,fun f => ports.heap ▸ h.rows f,fun f => (ports.heads g f).trans (h.heads f)⟩
  have a : first q rev∈xs rev := by cases rev;exact source.left.members.1;exact source.right.members.1
  have b : last q rev∈xs (!rev) := by cases rev;exact source.right.members.2;exact source.left.members.2
  obtain ⟨beforeL,afterL,cutA⟩ := List.append_of_mem a
  obtain ⟨beforeR,afterR,cutB⟩ := List.append_of_mem b
  obtain ⟨w,t,aa,bb,fin,assigned,launched,call,mx,my,px,py,pred,linked,out,inc,va,vb,write⟩ :=
    publish_tag J bank rev (tagAt q x) false ass ev ls rt gp u loc room (cutA ▸ ports.heap ▸ scene.sources rev)
      (cutB ▸ ports.heap ▸ scene.sources (!rev)) (cutA ▸ scene.points rev) (cutB ▸ scene.points (!rev))
      (by simpa only [lf,cutA] using moved false) (by simpa only [rf,cutB] using moved true)
      ports.left ports.right lh rh (cutA ▸ ports.heap ▸ scene.back rev) (cutB ▸ ports.heap ▸ scene.back (!rev))
      (cutB ▸ ports.heap ▸ scene.alive (!rev)) (cutA ▸ ports.heap ▸ scene.slots rev) (cutB ▸ ports.heap ▸ scene.slots (!rev))
      (cutA ▸ cutB ▸ scene.apart rev) i (eventPort.trans eventRow) (ports.heap ▸ live) private_ extra
  have size : u.size=s.size := congrArg (fun h => h.keys.card) ports.heap
  have run := Routine.seq_runs (low 5) (((prepare.code 5).bank_runs extra (Script.sound _ 5 prep).1)) call
  exact ⟨w,t,assigned,launched,run.mono (by dsimp only [searchOverhead];omega) (by simp [size]),fin ▸ pred,
    fin ▸ ⟨linked,⟨aa,bb,px,py,va,vb,out,inc,ports.heap ▸ write⟩,
      ⟨fun _ => ⟨aa,cutA ▸ mx,bb,cutB ▸ my,px,py,out.target,inc.target⟩,by simp⟩⟩⟩

end DCH.Merger.Physical.BridgeCode.CrossingRoute
