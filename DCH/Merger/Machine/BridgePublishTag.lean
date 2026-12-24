module

public import DCH.Merger.Machine.BridgeRetargetCall

/-! A searched bridge publishes both of its private incidences and
updates the stable equality row in the orientation of its event stream.
The native search and its departure list are returned to the replacement
accounting theorem. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.Capture
open PointerMachine FingerTree.Code SourceSplice Overlay Retarget
open scoped Classical

def pullResult : Script (R+R) F :=
  .seq (assign (.copy (high 37) (low 37))) <| .seq (assign (.copy (low 30) (low 34))) (assign (.copy (low 31) (low 35)))

def commit (rev : Bool) : Routine (R+R) F := .seq (low 5) rememberBridge <|
  .seq (low 5) (pullResult.code (low 5)) (((label rev).code 5).bank R)

def commitCost (rev : Bool) := recordCost+pullResult.cost+(label rev).cost+2

private theorem mark (s : Wide) (rev : Bool) (i : ℕ) (a b : Word)
    (loc : s.reg (high 37)=.ptr i) (live : i∈s.heap.keys) (one : s.reg (low 30)=a) (two : s.reg (low 31)=b) :
    ∃ t,(Routine.seq (low 5) (pullResult.code (low 5)) (((label rev).code 5).bank R)).Runs s t (pullResult.cost+1+(label rev).cost) s.size ∧
      t.heap=labelHeap s.heap i rev a b ∧ Incidence.Written t.heap (i,if rev then (b,a) else (a,b)) ∧
      ∀ j f,j≠i ∨ (f≠2 ∧ f≠3) → read t.heap j f=read s.heap j f := by
  let u := ((s.put (low 37) (.ptr i)).put (low 34) a).put (low 35) b
  have go : pullResult.exec s=some u := by
    simp only [pullResult,u,Script.exec,assign,Atom.exec,Assignment.eval,Option.bind_some,loc]
    congr 1
    simp only [Store.put,Function.update_of_ne (by decide : low 31≠low 34),Function.update_of_ne (by decide : low 31≠low 37),
      Function.update_of_ne (by decide : low 30≠low 37),one,two]
  obtain ⟨call,linked,frame⟩ := label_exec u.base i rev a b rfl live rfl rfl
  have run := ((label rev).code 5).bank_runs u.extra (Script.sound _ 5 call).1
  rw [Store.extend_base] at run
  exact ⟨_,(Routine.seq_runs (low 5) (Script.sound _ (low 5) go).1 run).mono le_rfl (by change max s.size s.size≤s.size;simp),rfl,linked,frame⟩

theorem publish_tag (J : Inputs) (bank : Bool→List Saved) (g : Bool) (z : Tagged) (rev : Bool)
    {l r : Point} {a b : Cell} (assigned : Assigned J z (l,r))
    (event : BridgeEvent (J.side g).toFinset (J.side (!g)).toFinset l r a.point b.point)
    (ls : l∈(J.side g).toFinset) (rt : r∈(J.side (!g)).toFinset) (gp : NoThreeCollinear J.points)
    (s : Mem) {lh rh : ℕ} {beforeL afterL beforeR afterR : List Cell}
    (loc : Point→ℕ) (room : Point→Bool→ℕ)
    (left : Thread s.heap lh (beforeL++a::afterL)) (right : Thread s.heap rh (beforeR++b::afterR))
    (lpoints : (beforeL++a::afterL).map Cell.point=UpperChain (J.side g).toFinset)
    (rpoints : (beforeR++b::afterR).map Cell.point=UpperChain (J.side (!g)).toFinset)
    (ld : SavedRows s false (beforeL++a::afterL) (bank g)) (rd : SavedRows s true (beforeR++b::afterR) (bank (!g)))
    (lc : s.reg 0=.ptr a.addr) (rc : s.reg 1=.ptr b.addr) (lr : s.reg 16=.ptr lh) (rr : s.reg 17=.ptr rh)
    (ol : ∀ c∈beforeL++a::afterL,read s.heap c.addr 2=some (.ptr (loc c.point)))
    (or_ : ∀ c∈beforeR++b::afterR,read s.heap c.addr 2=some (.ptr (loc c.point)))
    (live : ∀ c∈beforeR++b::afterR,loc c.point∈s.heap.keys)
    (slotL : ∀ c∈beforeL++a::afterL,Room s.heap loc room c.point)
    (slotR : ∀ c∈beforeR++b::afterR,Room s.heap loc room c.point)
    (apart : ∀ c∈beforeL++a::afterL,∀ k∈beforeR++b::afterR,room c.point true≠room k.point false)
    (i : ℕ) (eventRow : s.reg 37=.ptr i) (ilive : i∈s.heap.keys) (private_ : ∀ u d,room u d≠i) (extra : Reg→Word) :
    ∃ (w : ExecutedSearch) (t : Wide) (x y : Cell),
      w.finish=(l,r) ∧ Assigned J z w.finish ∧ Launched J bank w ∧
      (commit rev).Runs (s.extend extra) t (commitCost rev+searchCost w.departed.length) s.size ∧
      x∈beforeL++a::afterL ∧ y∈beforeR++b::afterR ∧ x.point=l ∧ y.point=r ∧
      read t.heap (loc r) 5=some (.ptr (loc l)) ∧ NativePartners.Linked t.heap loc J.left.toFinset J.right.toFinset rev i z ∧
      let out : Data := ⟨a,b,y⟩
      let inc : Data := ⟨b,a,x⟩
      (out.atRow (room l true)).Stored t.heap ∧ (inc.atRow (room r false)).Stored t.heap ∧
      out.Valid (J.side g).toFinset (J.side (!g)).toFinset l true ∧ inc.Valid (J.side (!g)).toFinset (J.side g).toFinset r false ∧
      t.heap=labelHeap (inc.paint (out.paint (setField s.heap (loc r) 5 (.ptr (loc l))) (room l true)) (room r false)) i rev (.ptr (loc l)) (.ptr (loc r)) := by
  obtain ⟨w,u,x,y,fin,origin,call,hx,hy,px,py,heap,link,out,inc,validA,validB,pl,pr,slot⟩ :=
    publish_call_ports event ((side_union J g).symm ▸ assigned.1) ls rt ((side_union J g).symm ▸ gp) s loc room left right
      lpoints rpoints ld rd lc rc lr rr ol or_ live slotL slotR apart extra
  have keys : u.heap.keys=s.heap.keys := by rw [heap,Data.paint_keys,Data.paint_keys,set_keys]
  obtain ⟨t,tag,after,partners,frame⟩ := mark u rev i _ _ (slot.trans eventRow) (keys ▸ ilive) pl pr
  have run := Routine.seq_runs (low 5) call tag
  exact ⟨w,t,x,y,fin,fin ▸ assigned,⟨g,a.point,b.point,origin,fin ▸ event,fin ▸ ls,fin ▸ rt⟩,
    run.mono (by dsimp only [commitCost];omega) (by have sz := congrArg Finset.card keys;change u.size=s.size at sz;simp [sz]),
    hx,hy,px,py,(frame _ 5 (.inr (by decide))).trans link,⟨l,r,assigned.1,assigned.2.2,assigned.2.1,partners⟩,
    ⟨(frame _ 0 (.inl (private_ _ _))).trans out.edit,(frame _ 1 (.inl (private_ _ _))).trans out.keep,(frame _ 2 (.inl (private_ _ _))).trans out.target⟩,
    ⟨(frame _ 0 (.inl (private_ _ _))).trans inc.edit,(frame _ 1 (.inl (private_ _ _))).trans inc.keep,(frame _ 2 (.inl (private_ _ _))).trans inc.target⟩,
    validA,validB,heap ▸ after⟩

end DCH.Merger.Physical.BridgeCode.Capture
