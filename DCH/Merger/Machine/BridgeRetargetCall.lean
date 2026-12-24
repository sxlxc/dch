module

public import DCH.Merger.Machine.BridgeRetiredLookup
public import DCH.Merger.Machine.BridgeOldContacts

/-! Rebind a newly born finite equality above a surviving public edge.
Its homogeneous column selects the two old public handles. The native
call then recovers the new facing shells from the crossing proposal,
refreshes both incidence slots, and stores the handles in the stable
new equality row. The public predecessor field is preserved. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.Retarget
open PointerMachine FingerTree.Code SourceSplice Overlay CertificateDifference Capture CrossingRoute
open scoped Classical

structure RetiredRows (I J : Inputs) (h : Storage) (loc : Point→ℕ) (fs bs : List (ℕ×Tagged)) (f : Fin 9) : Prop where
  tags : ((fs++bs).map Prod.snd).toFinset = I.eventSet \ J.eventSet
  once : ((fs++bs).map Prod.snd).Nodup
  linked : ∀ rev : Bool,∀ q∈(if rev then bs else fs),NativePartners.Linked h loc I.left.toFinset I.right.toFinset rev q.1 q.2
  forward_ : Links h f (fs.map Prod.fst) .nil
  backward_ : Links h f (bs.map Prod.fst) .nil

def readColumn : Code := .seq (load 36 0 30) (load 36 7 32)
def parkOwners : Code := .seq (assign (.copy 42 34)) (assign (.copy 43 35))
def label (rev : Bool) : Code := .seq (putField 37 2 (if rev then 35 else 34)) (putField 37 3 (if rev then 34 else 35))

def labelHeap (h : Storage) (i : ℕ) (rev : Bool) (a b : Word) :=
  setField (setField h i 2 (if rev then b else a)) i 3 (if rev then a else b)

theorem label_exec (s : Mem) (i : ℕ) (rev : Bool) (a b : Word) (row : s.reg 37=.ptr i) (live : i∈s.heap.keys)
    (l : s.reg 34=a) (r : s.reg 35=b) :
    let k := labelHeap s.heap i rev a b
    (label rev).exec s=some {s with heap:=k} ∧
      Incidence.Written k (i,if rev then (b,a) else (a,b)) ∧
      ∀ j f,j≠i ∨ (f≠2 ∧ f≠3) → read k j f=read s.heap j f := by
  let u : Mem := {s with heap:=setField s.heap i 2 (s.reg (if rev then 35 else 34))}
  have first : (putField 37 2 (if rev then 35 else 34)).exec s=some u := putField_exec row live
  have mid : i∈u.heap.keys := by simpa [u,set_keys] using live
  have second := putField_exec (s:=u) (b:=37) (f:=3) (v:=if rev then 34 else 35) row mid
  refine ⟨?_,?_,?_⟩
  · simp only [label,Script.exec,first,Option.bind_some,second]
    cases rev <;> simp [u,labelHeap,l,r]
  · cases rev <;> constructor <;> simp [labelHeap,set_read (show i∈(setField s.heap i 2 a).keys by rwa [set_keys]),
      set_read (show i∈(setField s.heap i 2 b).keys by rwa [set_keys]),set_read live]
  · intro j f safe
    have m : i∈(setField s.heap i 2 (if rev then b else a)).keys := by rwa [set_keys]
    rcases safe with ne|⟨no2,no3⟩
    · simp [labelHeap,set_read m,set_read live,ne]
    · simp [labelHeap,set_read m,set_read live,no2,no3]

def rebind (f : Fin 9) : Routine R F := .seq 5 (readColumn.code 5) <|
  .seq 5 ((oldOwners .finite f).code 5) <| .seq 5 (parkOwners.code 5) <|
  .seq 5 (prepare.code 5) <| .seq 5 (renewSlots.code 5) ((label false).code 5)

def rebindCost (f : Fin 9) := readColumn.cost+(oldOwners .finite f).cost+parkOwners.cost+
  prepare.cost+renewSlots.cost+(label false).cost+5

theorem rebind_run {I : Inputs} {d p L pre post} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points)
    (dis : exclusive I) (newDis : exclusive (I.replace d p L))
    (s : Mem) (q : Proposal) (x : ℝ) (meet : q.edges.Meets x) (col : Column s.heap (q.row,x))
    (born : tagAt q x∈(I.replace d p L).eventSet \ I.eventSet)
    (inactive : ¬activeTag pre.getLast? post.head? (tagAt q x))
    (xs : Bool→List Cell) (points : ∀ g,(xs g).map Cell.point=UpperChain ((I.replace d p L).side g).toFinset)
    (source : Sweep.SourcePair (xs false) (xs true) q) (stored : q.Stored s.heap)
    (loc : Point→ℕ) (room : Point→Bool→ℕ) (old : OldContacts I s.heap loc room p) (cell : Point→Cell)
    (public_ : ∀ u∈I.visible,(cell u).point=u ∧ (cell u).addr=loc u ∧ HasPayload s.heap (cell u))
    (fs bs : List (ℕ×Tagged)) (f : Fin 9) (rows : RetiredRows I (I.replace d p L) s.heap loc fs bs f)
    (fw : s.reg 42=nextAt (fs.map Prod.fst) .nil) (bw : s.reg 46=nextAt (bs.map Prod.fst) .nil)
    (row : s.reg 36=.ptr q.row) (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (i : ℕ) (eventRow : s.reg 37=.ptr i) (live : i∈s.heap.keys) (private_ : ∀ u g,room u g≠i) :
    let J := I.replace d p L
    let z := tagAt q x
    let e := RequestQueue.partner J z
    let g := order q
    ∃ (t : Mem) (a b : Cell),a.point=e.1 ∧ b.point=e.2 ∧
      (rebind f).Runs s t (rebindCost f) s.size ∧
      NativePartners.Linked t.heap loc J.left.toFinset J.right.toFinset false i z ∧
      let out : Data := ⟨first q g,last q g,b⟩
      let inc : Data := ⟨last q g,first q g,a⟩
      out.Valid (J.side g).toFinset (J.side (!g)).toFinset e.1 true ∧
      inc.Valid (J.side (!g)).toFinset (J.side g).toFinset e.2 false ∧
      (out.atRow (room e.1 true)).Stored t.heap ∧ (inc.atRow (room e.2 false)).Stored t.heap ∧
      t.heap=labelHeap (inc.reface (out.reface s.heap (room e.1 true)) (room e.2 false)) i false (.ptr (loc e.1)) (.ptr (loc e.2)) := by
  let J := I.replace d p L
  let z := tagAt q x
  let e := RequestQueue.partner J z
  let g := order q
  have ass := RequestQueue.partner_spec legal.result newGP newDis (Finset.mem_sdiff.mp born).1
  obtain ⟨l,r,assigned,ls,rt,ev⟩ := geometry J newDis q x meet xs points source
  have eq : (l,r)=e := event_edge_unique upperVertex_x_injective assigned.1 ass.1 z.tag assigned.2.1 ass.2.1
  obtain ⟨oldEdge,oldMixed⟩ := outside_edge legal gone cut newDis assigned inactive
  have lp : l≠p := fun h => gone ((congrArg (fun v => v∈J.points) h).mp (upperVertices_subset _ assigned.1.1))
  have rp : r≠p := fun h => gone ((congrArg (fun v => v∈J.points) h).mp (upperVertices_subset _ assigned.1.2.1))
  obtain ⟨a,b,ha,hb,sa,sb,apart,contactA,contactB⟩ := old.find l r oldEdge oldMixed lp rp
  subst l r
  have el : a.point=e.1 := congrArg Prod.fst eq
  have er : b.point=e.2 := congrArg Prod.snd eq
  obtain ⟨scale_,pos,num,den⟩ := col
  let v₀ := s.put 30 (.scalar (x*scale_))
  let v := v₀.put 32 (.scalar scale_)
  have n : (load 36 0 30 : Code).exec s=some v₀ := read_exec row num
  have den_ : (load 36 7 32 : Code).exec v₀=some v := read_exec row den
  have col_ : readColumn.exec s=some v := by simp only [readColumn,Script.exec,n,Option.bind_some,den_]
  obtain ⟨t0,run,heap,lport,rport,keep⟩ := lookup_birth ok legal gone cut oldGP newGP dis newDis born inactive v loc cell public_
    fs bs rows.tags rows.once rows.linked f rows.forward_ rows.backward_ fw bw scale_ pos rfl rfl nul
  let parked := (t0.put 34 (t0.reg 42)).put 35 (t0.reg 43)
  have cp : parkOwners.exec t0=some parked := rfl
  have port (k : Reg) (n0 : k∉[30,32,34,35,47]) (safe : selectSafe k) : parked.reg k=s.reg k := by
    simp only [List.mem_cons,not_or] at n0
    exact (Function.update_of_ne n0.2.2.2.1 ..).trans ((Function.update_of_ne n0.2.2.1 ..).trans
      ((keep k n0.2.2.2.2.1 safe).trans ((Function.update_of_ne n0.2.1 ..).trans (Function.update_of_ne n0.1 ..))))
  obtain ⟨w,prep,route,sl,sr,_,eventPort⟩ := prepare_exec_saved parked q (heap ▸ stored)
    ((port 36 (by decide) (by unfold selectSafe;decide)).trans row) ((port 19 (by decide) (by unfold selectSafe;decide)).trans zero)
  have al : parked.reg 34=.ptr (loc a.point) := (show parked.reg 34=t0.reg 42 by rfl).trans (lport.trans (congrArg (fun j => Word.ptr (loc j)) el.symm))
  have br : parked.reg 35=.ptr (loc b.point) := (show parked.reg 35=t0.reg 43 by rfl).trans (rport.trans (congrArg (fun j => Word.ptr (loc j)) er.symm))
  have h : w.heap=s.heap := route.heap.trans heap
  obtain ⟨t,renew,write,packedA,packedB,regs⟩ := renew_slots w (first q g) (last q g) a b loc room
    (sl.trans al) (sr.trans br) route.left route.right
    (h ▸ sa) (h ▸ sb) apart (h ▸ contactA) (h ▸ contactB)
  let out : Data := ⟨first q g,last q g,b⟩
  let inc : Data := ⟨last q g,first q g,a⟩
  have keys : t.heap.keys=s.heap.keys := by rw [write,Data.reface_keys,Data.reface_keys,h]
  obtain ⟨patch,endpoints,frame⟩ := label_exec t i false (.ptr (loc a.point)) (.ptr (loc b.point))
    ((regs 37 (by decide) (by decide)).trans (eventPort.trans ((port 37 (by decide) (by unfold selectSafe;decide)).trans eventRow))) (keys ▸ live)
    ((regs 34 (by decide) (by decide)).trans (sl.trans al))
    ((regs 35 (by decide) (by decide)).trans (sr.trans br))
  let k := labelHeap t.heap i false (.ptr (loc a.point)) (.ptr (loc b.point))
  change ((oldOwners .finite f).code 5).Runs v t0 (oldOwners .finite f).cost v.size at run
  have batch := Routine.seq_runs 5 (Script.sound _ 5 col_).1 (Routine.seq_runs 5 run (Routine.seq_runs 5 (Script.sound _ 5 cp).1
    (Routine.seq_runs 5 (Script.sound _ 5 prep).1 (Routine.seq_runs 5 (Script.sound _ 5 renew).1 (Script.sound _ 5 patch).1))))
  have ts : t.size=s.size := congrArg Finset.card keys
  have ws : w.size=s.size := congrArg (fun h => h.keys.card) h
  have us : t0.size=s.size := congrArg (fun h => h.keys.card) heap
  refine ⟨{t with heap:=k},a,b,el,er,batch.mono (by dsimp [rebindCost];omega) (by change max s.size (max s.size (max t0.size (max t0.size (max w.size t.size))))≤s.size; simp [ts,ws,us]),?_,?_⟩
  · exact ⟨a.point,b.point,assigned.1,assigned.2.2,assigned.2.1,endpoints⟩
  · rw [←el,←er]
    refine ⟨⟨rt,(side_union J g).symm ▸ assigned.1,ev⟩,⟨ls,(side_union J g).symm ▸ assigned.1,ev⟩,?_,?_,?_⟩
    · exact ⟨(frame _ 0 (.inl (private_ _ _))).trans packedA.edit,(frame _ 1 (.inl (private_ _ _))).trans packedA.keep,
        (frame _ 2 (.inl (private_ _ _))).trans packedA.target⟩
    · exact ⟨(frame _ 0 (.inl (private_ _ _))).trans packedB.edit,(frame _ 1 (.inl (private_ _ _))).trans packedB.keep,
        (frame _ 2 (.inl (private_ _ _))).trans packedB.target⟩
    · exact congrArg (fun j => labelHeap j i false (.ptr (loc a.point)) (.ptr (loc b.point))) (h ▸ write)

end DCH.Merger.Physical.BridgeCode.Retarget
