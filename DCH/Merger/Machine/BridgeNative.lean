module

public import DCH.Merger.Machine.BridgeExpense

/-! FindBridge starting from the two particular source shells exposed
by a real crossing, a vertical end ray, or a separator gap. The same
physical bypass rows serve all the events in one replacement. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice BypassTable
open scoped Classical

structure SavedRows (s : Mem) (side : Bool) (xs : List Cell) (es : List Saved) : Prop where
  fits : es.length≤12
  live : ∀ e∈es,e.origin∈xs ∧ e.dest∈xs
  sep : GeometricallySeparated (savedPairs es)
  rows : ∀ f,Directory s.heap (savedArcs es f)
  heads : ∀ f,s.reg (headReg side f)=firstArc (savedArcs es f)

def savedLookups (S T : Finset Point) (a b : Point) (L R : List Saved) : Bypasses :=
  fun side => if side then lookup (restrictPairs (chainR T b) (savedPairs R))
    else lookup (restrictPairs (chainL S a) (savedPairs L))

def FromEvent (S T : Finset Point) (L R : List Saved) (e : ExecutedSearch) :=
  ∃ a b,Origin e S T a b (savedLookups S T a b L R) ∧
    BridgeEvent S T e.finish.1 e.finish.2 a b ∧ e.finish.1∈S ∧ e.finish.2∈T

def Launched (J : Inputs) (bank : Bool→List Saved) (e : ExecutedSearch) :=
  ∃ rev,FromEvent (J.side rev).toFinset (J.side (!rev)).toFinset (bank rev) (bank (!rev)) e

theorem installed_event_contacts {S T : Finset Point} {a b : Cell} {l r : Point}
    (event : BridgeEvent S T l r a.point b.point) (edge : Adjacent (upperVertices (S∪T : Finset Point)) l r)
    (ls : l∈S) (rt : r∈T) (gp : NoThreeCollinear (S∪T : Finset Point)) (s : Mem)
    {lh rh : ℕ} {beforeL afterL beforeR afterR : List Cell} (loc : Point→ℕ)
    (left : Thread s.heap lh (beforeL++a::afterL)) (right : Thread s.heap rh (beforeR++b::afterR))
    (lpoints : (beforeL++a::afterL).map Cell.point=UpperChain S) (rpoints : (beforeR++b::afterR).map Cell.point=UpperChain T)
    {L R : List Saved} (ld : SavedRows s false (beforeL++a::afterL) L) (rd : SavedRows s true (beforeR++b::afterR) R)
    (lc : s.reg 0=.ptr a.addr) (rc : s.reg 1=.ptr b.addr) (lr : s.reg 16=.ptr lh) (rr : s.reg 17=.ptr rh)
    (ol : ∀ c∈beforeL++a::afterL,read s.heap c.addr 2=some (.ptr (loc c.point)))
    (or_ : ∀ c∈beforeR++b::afterR,read s.heap c.addr 2=some (.ptr (loc c.point)))
    (live : ∀ c∈beforeR++b::afterR,loc c.point∈s.heap.keys) :
    ∃ (e : ExecutedSearch) (u : Mem),e.finish=(l,r) ∧ e.UsesTable (savedPairs L∪savedPairs R) ∧
      findAndInstall.Runs s u (searchCost e.departed.length) s.size ∧ u.heap=setField s.heap (loc r) 5 (.ptr (loc l)) ∧
      read u.heap (loc r) 5=some (.ptr (loc l)) ∧ Origin e S T a.point b.point (savedLookups S T a.point b.point L R) ∧
      ∃ x∈beforeL++a::afterL,∃ y∈beforeR++b::afterR,x.point=l ∧ y.point=r ∧ u.reg 0=.ptr x.addr ∧ u.reg 1=.ptr y.addr := by
  obtain ⟨v,vt,vr,vfull⟩ := facing_row left lpoints false
  obtain ⟨w,wt,wr,wfull⟩ := facing_row right rpoints true
  change v.xs++v.extra=beforeL++a::afterL at vfull
  change w.extra++w.xs=beforeR++b::afterR at wfull
  let A := chainL S a.point
  let B := chainR T b.point
  let j : Bypasses := fun side => if side then lookup (restrictPairs B (savedPairs R)) else lookup (restrictPairs A (savedPairs L))
  let tL := fullTables v.tape j (v.xs++v.extra) (face_contiguous v (vfull ▸ lpoints)) L ld.fits
    (vfull ▸ ld.live) ld.sep rfl
  let tR := fullTables w.tape j (w.extra++w.xs) (face_contiguous w (wfull ▸ rpoints)) R rd.fits
    (wfull ▸ rd.live) rd.sep rfl
  have ports : Ports v w s j := ⟨tL,tR,ld.rows,rd.rows,ld.heads,rd.heads,vt ▸ lc,wt ▸ rc,vr ▸ lr,wr ▸ rr⟩
  obtain ⟨av,bv,la,ab,br,_,_⟩ := event.sources edge ls rt
  have insideL (c) (hc : c∈v.xs) : c∈beforeL++a::afterL := vfull ▸ List.mem_append_left v.extra hc
  have insideR (c) (hc : c∈w.xs) : c∈beforeR++b::afterR := wfull ▸ List.mem_append_right w.extra hc
  obtain ⟨e,u,jump,match_,_,ev,update,out,Lnode,Rnode,origin,x,mx,y,my,ex,ey,px,py⟩ := event_find_contacts av bv ab edge ls rt la br gp s v w j ports loc
    (fun c hc => ol c (insideL c hc)) (fun c hc => or_ c (insideR c hc)) (fun c hc => live c (insideR c hc))
  refine ⟨e,u,match_,?_,ev,update,out,origin,x,insideL _ mx,y,insideR _ my,ex,ey,px,py⟩
  intro axis i f k hit
  rw [jump] at hit
  cases axis with
  | false =>
    simpa [ExecutedSearch.jumpPair,inputAt,Lnode,A] using Finset.mem_union_left (savedPairs R) (restrict_lookup A hit).2.2
  | true =>
    simpa [ExecutedSearch.jumpPair,inputAt,Rnode,B] using Finset.mem_union_right (savedPairs L) (restrict_lookup B hit).2.2

theorem installed_event_origin {S T : Finset Point} {a b : Cell} {l r : Point}
    (event : BridgeEvent S T l r a.point b.point) (edge : Adjacent (upperVertices (S∪T : Finset Point)) l r)
    (ls : l∈S) (rt : r∈T) (gp : NoThreeCollinear (S∪T : Finset Point)) (s : Mem)
    {lh rh : ℕ} {beforeL afterL beforeR afterR : List Cell} (loc : Point→ℕ)
    (left : Thread s.heap lh (beforeL++a::afterL)) (right : Thread s.heap rh (beforeR++b::afterR))
    (lpoints : (beforeL++a::afterL).map Cell.point=UpperChain S) (rpoints : (beforeR++b::afterR).map Cell.point=UpperChain T)
    {L R : List Saved} (ld : SavedRows s false (beforeL++a::afterL) L) (rd : SavedRows s true (beforeR++b::afterR) R)
    (lc : s.reg 0=.ptr a.addr) (rc : s.reg 1=.ptr b.addr) (lr : s.reg 16=.ptr lh) (rr : s.reg 17=.ptr rh)
    (ol : ∀ c∈beforeL++a::afterL,read s.heap c.addr 2=some (.ptr (loc c.point)))
    (or_ : ∀ c∈beforeR++b::afterR,read s.heap c.addr 2=some (.ptr (loc c.point)))
    (live : ∀ c∈beforeR++b::afterR,loc c.point∈s.heap.keys) :
    ∃ (e : ExecutedSearch) (u : Mem),e.finish=(l,r) ∧ e.UsesTable (savedPairs L∪savedPairs R) ∧
      findAndInstall.Runs s u (searchCost e.departed.length) s.size ∧ u.heap=setField s.heap (loc r) 5 (.ptr (loc l)) ∧
      read u.heap (loc r) 5=some (.ptr (loc l)) ∧ Origin e S T a.point b.point (savedLookups S T a.point b.point L R) := by
  obtain ⟨e,u,match_,uses,call,heap,link,origin,_⟩ :=
    installed_event_contacts event edge ls rt gp s loc left right lpoints rpoints ld rd lc rc lr rr ol or_ live
  exact ⟨e,u,match_,uses,call,heap,link,origin⟩

theorem installed_event {S T : Finset Point} {a b : Cell} {l r : Point}
    (event : BridgeEvent S T l r a.point b.point) (edge : Adjacent (upperVertices (S∪T : Finset Point)) l r)
    (ls : l∈S) (rt : r∈T) (gp : NoThreeCollinear (S∪T : Finset Point)) (s : Mem)
    {lh rh : ℕ} {beforeL afterL beforeR afterR : List Cell} (loc : Point→ℕ)
    (left : Thread s.heap lh (beforeL++a::afterL)) (right : Thread s.heap rh (beforeR++b::afterR))
    (lpoints : (beforeL++a::afterL).map Cell.point=UpperChain S) (rpoints : (beforeR++b::afterR).map Cell.point=UpperChain T)
    {L R : List Saved} (ld : SavedRows s false (beforeL++a::afterL) L) (rd : SavedRows s true (beforeR++b::afterR) R)
    (lc : s.reg 0=.ptr a.addr) (rc : s.reg 1=.ptr b.addr) (lr : s.reg 16=.ptr lh) (rr : s.reg 17=.ptr rh)
    (ol : ∀ c∈beforeL++a::afterL,read s.heap c.addr 2=some (.ptr (loc c.point)))
    (or_ : ∀ c∈beforeR++b::afterR,read s.heap c.addr 2=some (.ptr (loc c.point)))
    (live : ∀ c∈beforeR++b::afterR,loc c.point∈s.heap.keys) :
    ∃ (e : ExecutedSearch) (u : Mem),e.finish=(l,r) ∧ e.UsesTable (savedPairs L∪savedPairs R) ∧
      findAndInstall.Runs s u (searchCost e.departed.length) s.size ∧ u.heap=setField s.heap (loc r) 5 (.ptr (loc l)) ∧
      read u.heap (loc r) 5=some (.ptr (loc l)) := by
  obtain ⟨e,u,finish,uses,run,heap,answer,_⟩ :=
    installed_event_origin event edge ls rt gp s loc left right lpoints rpoints ld rd lc rc lr rr ol or_ live
  exact ⟨e,u,finish,uses,run,heap,answer⟩

end DCH.Merger.Physical.BridgeCode
