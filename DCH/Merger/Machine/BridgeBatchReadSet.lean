module

public import DCH.Merger.Machine.BridgePublicationFrame
public import DCH.Merger.Machine.BridgeFiniteQueue

/-! Physical rows read by the finite repair queue. A publication can be
followed by the next ticket using the original source threads, guards,
bypasses, and retired equality lists. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch
open PointerMachine FingerTree.Code SourceSplice Overlay CertificateDifference Capture Retarget CrossingRoute
open scoped Classical

structure Context extends RequestHeap.World where
  room : Point→Bool→ℕ
  oldCell : Point→Cell
  fs : List (ℕ×Tagged)
  bs : List (ℕ×Tagged)
  link : Fin 9

def Context.sourceIds (W : Context) (g : Bool) :=
  W.roots g::((W.xs g).map Cell.addr++(W.xs g).map Cell.base)

def Context.retiredIds (W : Context) := (W.fs++W.bs).map Prod.fst

def PayloadField (c : Cell) (j : ℕ) (f : Fin 9) :=
  (j=c.addr ∧ f=0) ∨ (j=c.base ∧ (f=0 ∨ f=1))

def Context.Reads (W : Context) (I : Inputs) (j : ℕ) (f : Fin 9) :=
  (∃g,j∈W.sourceIds g ∧ f∈[0,1,2,8]) ∨ (∃g v,j∈Capture.groupIds (W.bank g) v ∧ f∈[0,1,2]) ∨
  (j∈W.retiredIds ∧ (f=2 ∨ f=3 ∨ f=W.link)) ∨ (∃c∈W.lo,PayloadField c j f) ∨
  (∃c∈W.hi,PayloadField c j f) ∨ (∃q∈I.visible,PayloadField (W.oldCell q) j f)

def TicketReads (q : FiniteQueue.Ticket) (j : ℕ) (f : Fin 9) :=
  (j=q.id ∧ f∈[0,2,3,5,6,7]) ∨ ∃i,PayloadField (q.proposal.cells i) j f

structure Prepared (W : Context) (I J : Inputs) (p : Point) (s : Mem) : Prop where
  scene : Scene J s W.xs W.roots W.bank W.loc W.room
  contacts : OldContacts I s.heap W.loc W.room p
  public_ : ∀q∈I.visible,(W.oldCell q).point=q ∧ (W.oldCell q).addr=W.loc q ∧ HasPayload s.heap (W.oldCell q)
  retired : RetiredRows I J s.heap W.loc W.fs W.bs W.link
  words : s.reg 42=nextAt (W.fs.map Prod.fst) .nil ∧ s.reg 46=nextAt (W.bs.map Prod.fst) .nil ∧
    s.reg 1=word W.lo ∧ s.reg 3=word W.hi ∧ s.reg 5=.nil ∧ s.reg 19=.scalar 0
  lo : ∀c∈W.lo,HasPayload s.heap c
  hi : ∀c∈W.hi,HasPayload s.heap c

structure TicketAt (W : Context) (J : Inputs) (q : FiniteQueue.Ticket) (h : Storage) : Prop where
  stored : q.proposal.Stored h
  column : Column h (q.id,q.x)
  meet : q.proposal.edges.Meets q.x
  source : Sweep.SourcePair (W.xs false) (W.xs true) q.proposal
  owned : q.id∈h.keys
  private_ : ∀u d,W.room u d≠q.id

theorem payload_fields {h k c} (src : HasPayload h c) (get : ∀j f,PayloadField c j f → read k j f=read h j f) :
    HasPayload k c := by
  obtain ⟨b,r,lk,x,y⟩ := src
  have one : read k c.base 0=some (.scalar c.point.1) := by rw [get _ _ (.inr ⟨rfl,.inl rfl⟩)];simp [FingerTree.Code.read,lk,x]
  have two : read k c.base 1=some (.scalar c.point.2) := by rw [get _ _ (.inr ⟨rfl,.inr rfl⟩)];simp [FingerTree.Code.read,lk,y]
  obtain ⟨row,known,px⟩ := fetch one
  exact ⟨(get _ _ (.inl ⟨rfl,rfl⟩)).trans b,row,known,px,by simpa [FingerTree.Code.read,known] using two⟩

theorem TicketAt.keep {W J q h k} (v : TicketAt W J q h) (keys : k.keys=h.keys)
    (get : ∀j f,TicketReads q j f → read k j f=read h j f) : TicketAt W J q k := by
  have own (f : Fin 9) (m : f∈[0,2,3,5,6,7]) := get _ _ (.inl ⟨rfl,m⟩)
  obtain ⟨d,pos,n,m⟩ := v.column
  exact ⟨⟨(own 2 (by decide)).trans v.stored.a,(own 3 (by decide)).trans v.stored.b,(own 5 (by decide)).trans v.stored.c,
    (own 6 (by decide)).trans v.stored.d,fun i => payload_fields (v.stored.data i) (fun j f m => get j f (.inr ⟨i,m⟩))⟩,
    ⟨d,pos,(own 0 (by decide)).trans n,(own 7 (by decide)).trans m⟩,v.meet,v.source,keys ▸ v.owned,v.private_⟩

private theorem directory {h k : Storage} {as : List BridgeCode.Arc} (old : Directory h as)
    (row : ∀a∈as,∀f : Fin 9,f∈[0,1,2] → read k a.row f=read h a.row f)
    (dest : ∀a∈as,HasPayload k a.destination) : Directory k as := by
  induction old with
  | nil => exact .nil
  | cons a as x y z _ _ ih =>
    let rd := row a List.mem_cons_self
    exact .cons a as ((rd _ (by decide)).trans x) ((rd _ (by decide)).trans y) ((rd _ (by decide)).trans z) (dest a List.mem_cons_self)
      (ih (fun b m => row b (.tail _ m)) (fun b m => dest b (.tail _ m)))

theorem Context.transfer_scene (W : Context) {J : Inputs} {s t : Mem} (sc : Scene J s W.xs W.roots W.bank W.loc W.room)
    (sourceField : ∀g j,j∈W.sourceIds g → ∀f : Fin 9,f∈[0,1,2,8] → read t.heap j f=read s.heap j f)
    (bankField : ∀g v j,j∈Capture.groupIds (W.bank g) v → ∀f : Fin 9,f∈[0,1,2] → read t.heap j f=read s.heap j f)
    (headers : ∀g,t.reg (header g)=s.reg (header g)) (heads : ∀g f,t.reg (headReg g f)=s.reg (headReg g f))
    (alive : ∀g,∀c∈W.xs g,W.loc c.point∈t.heap.keys)
    (rooms : ∀g,∀c∈W.xs g,Room t.heap W.loc W.room c.point) : Scene J t W.xs W.roots W.bank W.loc W.room := by
  have source (g) {i} (m : i∈W.sourceIds g) (f : Fin 9) (ok : f∈[0,1,2,8]) := sourceField g i m f ok
  have addr (g) (c) (m : c∈W.xs g) : c.addr∈W.sourceIds g := .tail _ (List.mem_append_left _ (List.mem_map_of_mem (f:=Cell.addr) m))
  have base (g) (c) (m : c∈W.xs g) : c.base∈W.sourceIds g := .tail _ (List.mem_append_right _ (List.mem_map_of_mem (f:=Cell.base) m))
  have pay (g) (c) (m : c∈W.xs g) : HasPayload t.heap c := by
    apply payload_fields (Chain.hasPayload (sc.sources g).cells m)
    rintro j f (⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩)
    · exact source g (addr g c m) _ (by decide)
    · exact source g (base g c m) _ (by decide)
    · exact source g (base g c m) _ (by decide)
  have thread (g) : Thread t.heap (W.roots g) (W.xs g) := by
    have old := sc.sources g
    have subset {i} (m : i∈W.roots g::(W.xs g).map Cell.addr) : i∈W.sourceIds g := by
      rcases List.mem_cons.mp m with rfl|m
      · exact List.mem_cons_self
      · exact .tail _ (List.mem_append_left _ m)
    have fw := old.forward.copy fun j m => source g (subset m) 1 (by decide)
    exact ⟨fw,old.backward.copy (fun j m => source g (subset (by simpa using m)) _ (by decide)),old.unique,build_chain _ fw.2 (pay g)⟩
  have banks (g) : SavedRows t g (W.xs g) (W.bank g) := by
    let b := sc.saved g
    refine ⟨b.fits,b.live,b.sep,fun f => directory (b.rows f) ?_ ?_,fun f => (heads g f).trans (b.heads f)⟩
    · intro a m f' mf
      exact bankField g f _ (List.mem_map_of_mem (f:=Arc.row) m) _ mf
    · intro a m;obtain ⟨e,me,rfl⟩ := List.mem_map.mp m;exact pay g e.dest (b.live e (List.mem_filter.mp me).1).2
  exact
    ⟨thread,sc.points,fun g => (headers g).trans (sc.headers g),
      banks,fun g c m => (source _ (addr g c m) _ (by decide)).trans (sc.back g c m),fun g c m => alive g c m,
      fun g c m => rooms g c m,sc.apart⟩

theorem Prepared.keep {W : Context} {I J p s t} (v : Prepared W I J p s) (keys : t.heap.keys=s.heap.keys)
    (get : ∀j f,W.Reads I j f → read t.heap j f=read s.heap j f)
    (ports : ∀i,RequestHeap.stableReg i → t.reg i=s.reg i)
    (room : ∀u,read t.heap (W.loc u) 7=read s.heap (W.loc u) 7 ∧ read t.heap (W.room u true) 3=read s.heap (W.room u true) 3)
    (contacts : OldContacts I t.heap W.loc W.room p) : Prepared W I J p t := by
  have scene := W.transfer_scene v.scene (fun g j m f ok => get _ _ (.inl ⟨g,m,ok⟩))
    (fun g v j m f ok => get _ _ (.inr (.inl ⟨g,v,m,ok⟩)))
    (fun g => ports _ (by unfold RequestHeap.stableReg;cases g <;> decide))
    (fun g f => ports _ (by unfold RequestHeap.stableReg;cases g <;> cases f <;> decide))
    (fun g c m => keys ▸ v.scene.alive g c m)
    (fun g c m => let slot := v.scene.slots g c m; ⟨(room _).1.trans slot.first,(room _).2.trans slot.second,
      fun f => keys ▸ slot.resident f⟩)
  have rd {j} (m : j∈W.retiredIds) (f : Fin 9) (mf : f=2 ∨ f=3 ∨ f=W.link) := get j f (.inr (.inr (.inl ⟨m,mf⟩)))
  have old := v.retired
  have fmem {q} (mq : q∈W.fs) : q.1∈W.retiredIds := List.mem_map_of_mem (f:=Prod.fst) (List.mem_append_left _ mq)
  have bmem {q} (mq : q∈W.bs) : q.1∈W.retiredIds := List.mem_map_of_mem (f:=Prod.fst) (List.mem_append_right _ mq)
  have retired : RetiredRows I J t.heap W.loc W.fs W.bs W.link := by
    refine ⟨old.tags,old.once,?_,old.forward_.copy ?_,old.backward_.copy ?_⟩
    · intro rev q mq
      have m : q.1∈W.retiredIds := by cases rev;exact fmem mq;exact bmem mq
      obtain ⟨l,r,a,b,c,left,right⟩ := old.linked rev q mq
      exact ⟨l,r,a,b,c,(rd m 2 (.inl rfl)).trans left,(rd m 3 (.inr (.inl rfl))).trans right⟩
    · intro i mi;obtain ⟨q,m,rfl⟩ := List.mem_map.mp mi;exact rd (fmem m) _ (.inr (.inr rfl))
    · intro i mi;obtain ⟨q,m,rfl⟩ := List.mem_map.mp mi;exact rd (bmem m) _ (.inr (.inr rfl))
  obtain ⟨fw,bw,lo,hi,nil_,zero⟩ := v.words
  refine ⟨scene,contacts,fun q m => let a := v.public_ q m;⟨a.1,a.2.1,payload_fields a.2.2 (fun j f h => get j f (.inr (.inr (.inr (.inr (.inr ⟨q,m,h⟩))))))⟩,retired,
    ⟨(ports _ (by unfold RequestHeap.stableReg;decide)).trans fw,(ports _ (by unfold RequestHeap.stableReg;decide)).trans bw,(ports _ (by unfold RequestHeap.stableReg;decide)).trans lo,(ports _ (by unfold RequestHeap.stableReg;decide)).trans hi,
      (ports _ (by unfold RequestHeap.stableReg;decide)).trans nil_,(ports _ (by unfold RequestHeap.stableReg;decide)).trans zero⟩,?_,?_⟩
  · intro c m;exact payload_fields (v.lo c m) (fun j f h => get j f (.inr (.inr (.inr (.inl ⟨c,m,h⟩)))))
  · intro c m;exact payload_fields (v.hi c m) (fun j f h => get j f (.inr (.inr (.inr (.inr (.inl ⟨c,m,h⟩))))))

end DCH.Merger.Physical.BridgeCode.RepairBatch
