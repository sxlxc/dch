module

public import DCH.Merger.Machine.CertificateCrossingRow
public import DCH.Merger.Machine.CertificateEventRows

/-! Turn a thread of proposed edge pairs into the homogeneous stream
used by event difference. Failed proposals cost one test and leave no
row on the output. No column, hit flag or output length is an input. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.CertificateDifference
open PointerMachine FingerTree.Code SourceSplice SharedHandle RequestQueue
open scoped Classical

def Proposal.hit (p : Proposal) : Option Row :=
  if p.edges.accepts then some (p.row,p.edges.num/p.edges.denom) else none

theorem Proposal.hit_iff (p : Proposal) {r : Row} :
    p.hit=some r ↔ r.1=p.row ∧ p.edges.Meets r.2 := by
  constructor
  · unfold hit
    split
    next yes =>
      rintro ⟨⟩
      obtain ⟨x,m⟩ := p.edges.accepts_iff.mp yes
      obtain ⟨pos,eq⟩ := p.edges.homogeneous m
      exact ⟨rfl,by simpa [eq,pos.ne'] using m⟩
    next => simp
  · rintro ⟨addr,m⟩
    obtain ⟨pos,eq⟩ := p.edges.homogeneous m
    simp [hit,p.edges.accepts_iff.mpr ⟨_,m⟩,eq,pos.ne',←addr]

private theorem head_rows (xs : List Row) : Incidence.head xs=nextAt (addresses xs) .nil := by cases xs <;> rfl

def carry (p : Proposal) (xs : List Row) := p.hit.toList++xs

def push : Code := .seq (putField 36 1 20) (assign (.copy 36 20))
def produceStep : Code := .seq materialize (.seq (.branch (.equal 18 5) .skip push)
  (.seq (load 36 8 36) testCursor))
def produceLoop : Routine R F := .repeatWhile (.less 19 37) 5 (produceStep.code 5)
def produce : Routine R F := .seq 5 (testCursor.code 5) produceLoop

/-- Source shells and their payloads are disjoint from the writable
proposal rows. Existing certificate rows and their two partner fields
may serve as proposals while the program writes columns and next links. -/
def Apart (ps : List Proposal) := ∀ p∈ps, ∀ i, (p.cells i).addr∉ps.map Proposal.row ∧ (p.cells i).base∉ps.map Proposal.row

def Clean (s t : Mem) (as : List ℕ) := ∀ a f, a∉as ∨ (f≠0 ∧ f≠1 ∧ f≠7) → read t.heap a f=read s.heap a f

private theorem stored_after {s t : Mem} {ps : List Proposal} {as} (same : Clean s t as)
    (rows : ∀ p∈ps,p.Stored s.heap) (safe : ∀ p∈ps, ∀ i, (p.cells i).addr∉as ∧ (p.cells i).base∉as) :
    ∀ p∈ps,p.Stored t.heap := by
  intro p mem
  have r := rows p mem
  refine ⟨(same _ 2 (.inr (by decide))).trans r.a,(same _ 3 (.inr (by decide))).trans r.b,
    (same _ 5 (.inr (by decide))).trans r.c,(same _ 6 (.inr (by decide))).trans r.d,?_⟩
  intro i
  obtain ⟨sh,bs,lk,x,y⟩ := r.data i
  have a := safe p mem i
  have xv : read t.heap (p.cells i).base 0=some (.scalar (p.cells i).point.1) :=
    (same _ _ (.inl a.2)).trans (by simp [FingerTree.Code.read,lk,x])
  have yv : read t.heap (p.cells i).base 1=some (.scalar (p.cells i).point.2) :=
    (same _ _ (.inl a.2)).trans (by simp [FingerTree.Code.read,lk,y])
  obtain ⟨rec,row,c⟩ := fetch xv
  exact ⟨(same _ _ (.inl a.1)).trans sh,rec,row,c,by simpa [FingerTree.Code.read,row] using yv⟩

theorem Stream.frame {h k : Storage} {xs : List Row} (old : Stream h xs)
    (frame : ∀ a ∈ addresses xs, ∀ f,read k a f=read h a f) : Stream k xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    have here := frame x.1 List.mem_cons_self
    obtain ⟨⟨d,pos,n,den⟩,link,tail⟩ := old
    exact ⟨⟨d,pos,(here 0).trans n,(here 7).trans den⟩,(here 1).trans link,
      ih tail (fun a m => frame a (List.mem_cons_of_mem _ m))⟩

private theorem produce_one (p : Proposal) (s : Mem) (acc : List Row) (next : Word)
    (stored : p.Stored s.heap) (cursor : s.reg 36=.ptr p.row) (following : read s.heap p.row 8=some next)
    (nul : s.reg 5=.nil) (out : s.reg 20=Incidence.head acc) (old : Stream s.heap acc) (new_ : p.row∉addresses acc) :
    ∃ t,produceStep.exec s=some t ∧ t.heap.keys=s.heap.keys ∧ t.reg 36=next ∧
      t.reg 37=.scalar (if next=.nil then 0 else 1) ∧ t.reg 20=Incidence.head (carry p acc) ∧
      Stream t.heap (carry p acc) ∧ Clean s t [p.row] ∧
      ∀ k : Reg, k.val<40 → k∉[4,10,11,12,13,14,15,18,20,30,31,32,36,37] → t.reg k=s.reg k := by
  obtain ⟨u,run,keys,mark,columns,frame,keep,_⟩ := materialize_exec p s stored cursor nul
  have ptr := (keep 36 (by decide) (by decide)).trans cursor
  have nilU := (keep 5 (by decide) (by decide)).trans nul
  have oldU := (keep 20 (by decide) (by decide)).trans out
  have nextU := (frame p.row 8 (.inr (by decide))).trans following
  have live := Finmap.mem_of_lookup_eq_some (fetch nextU).choose_spec.1
  have runPush : ∃ v,(.branch (.equal 18 5) .skip push : Code).exec u=some v ∧ v.heap.keys=u.heap.keys ∧
      v.reg 20=Incidence.head (carry p acc) ∧ Stream v.heap (carry p acc) ∧
      (∀ a f,a≠p.row ∨ f≠1 → read v.heap a f=read u.heap a f) ∧
      ∀ k : Reg,k≠20 → v.reg k=u.reg k := by
    by_cases hit : ∃ x,p.edges.Meets x
    · obtain ⟨x,m⟩ := hit
      have yes : ∃ x,p.edges.Meets x := ⟨x,m⟩
      have row : p.hit=some (p.row,x) := p.hit_iff.mpr ⟨rfl,m⟩
      let w : Mem := {u with heap:=setField u.heap p.row 1 (u.reg 20)}
      let v := w.put 20 (.ptr p.row)
      have wr : (putField 36 1 20).exec u=some w := putField_exec ptr live
      have cp : (assign (.copy 36 20) : Code).exec w=some v := by simp [assign,Script.exec,Atom.exec,Assignment.eval,w,ptr,v]
      have ef (a f) (diff : a≠p.row ∨ f≠1) : read v.heap a f=read u.heap a f := read_set_other _ _ _ _ _ _ diff
      have q := columns x m
      obtain ⟨den,pos,n,d⟩ := q
      refine ⟨v,by simp [Script.exec,Comparison.target,mark,yes,nilU,push,wr,cp],set_keys ..,
        by simp [carry,row,Incidence.head,v,Store.put],?_,ef,fun k ne => Function.update_of_ne ne ..⟩
      rw [carry,row]; change Stream v.heap ((p.row,x)::acc)
      exact ⟨⟨den,pos,(ef _ _ (.inr (by decide))).trans n,(ef _ _ (.inr (by decide))).trans d⟩,
        by simp [v,w,Store.put,set_read live,oldU],old.frame (fun a m f =>
          (ef _ _ (.inl (fun eq => new_ (eq ▸ m)))).trans (frame _ _ (.inl (fun eq => new_ (eq ▸ m)))))⟩
    · have no : ¬p.edges.accepts := fun h => hit (p.edges.accepts_iff.mp h)
      have empty : carry p acc=acc := by simp [carry,Proposal.hit,no]
      rw [empty]
      exact ⟨u,by simp [Script.exec,Comparison.target,mark,hit,nilU],rfl,oldU,old.frame
        (fun a m f => frame _ _ (.inl (fun eq => new_ (eq ▸ m)))),fun _ _ _ => rfl,fun _ _ => rfl⟩
  obtain ⟨v,choose,kv,head_,stream,fr,ks⟩ := runPush
  let w := v.put 36 next
  let t := w.put 37 (.scalar (if next=.nil then 0 else 1))
  have rd : (load 36 8 36 : Code).exec v=some w := read_exec ((ks 36 (by decide)).trans ptr) ((fr _ _ (.inr (by decide))).trans nextU)
  have last : testCursor.exec w=some t := by simpa [w,t,Store.put,(ks 5 (by decide)).trans nilU] using tested w
  refine ⟨t,by rw [produceStep,Script.exec,run,Option.bind_some,Script.exec,choose,Option.bind_some,Script.exec,rd,Option.bind_some,last],kv.trans keys,rfl,rfl,head_,stream,?_,?_⟩
  · intro a f safe
    have h : a≠p.row ∨ f≠0 ∧ f≠1 ∧ f≠7 := by simpa using safe
    exact (fr _ _ (h.imp_right (fun z => z.2.1))).trans (frame _ _ (h.imp_right (fun z => ⟨z.1,z.2.2⟩)))
  · intro k low safe
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
    exact (Function.update_of_ne (by tauto : k≠37) ..).trans ((Function.update_of_ne (by tauto : k≠36) ..).trans
      ((ks k (by tauto)).trans (keep k low (by simpa only [List.mem_cons,List.not_mem_nil,or_false,not_or] using
        (show k≠4 ∧ k≠10 ∧ k≠11 ∧ k≠12 ∧ k≠13 ∧ k≠14 ∧ k≠15 ∧ k≠18 ∧ k≠30 ∧ k≠31 ∧ k≠32 from by tauto)))))

def produced (ps : List Proposal) := (ps.filterMap Proposal.hit).reverse

private theorem produced_cons (p : Proposal) (ps : List Proposal) (acc : List Row) :
    produced (p::ps)++acc = produced ps ++ carry p acc := by
  cases eq : p.hit <;> simp [eq,produced,carry]

private theorem loop_exec (ps : List Proposal) (s : Mem) (acc : List Row)
    (stored : ∀ p∈ps,p.Stored s.heap) (sep : Apart ps) (ids : (ps.map Proposal.row++addresses acc).Nodup)
    (src : Links s.heap 8 (ps.map Proposal.row) .nil) (old : Stream s.heap acc)
    (head_ : s.reg 36=nextAt (ps.map Proposal.row) .nil) (flag : s.reg 37=.scalar (if s.reg 36=.nil then 0 else 1))
    (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (out : s.reg 20=Incidence.head acc) :
    ∃ t,produceLoop.Runs s t ((produceStep.cost+2)*ps.length+1) s.size ∧ t.heap.keys=s.heap.keys ∧
      t.reg 20=Incidence.head (produced ps++acc) ∧ Stream t.heap (produced ps++acc) ∧ Clean s t (ps.map Proposal.row) ∧
      ∀ k : Reg, k.val<40 → k∉[4,10,11,12,13,14,15,18,20,30,31,32,36,37] → t.reg k=s.reg k := by
  induction ps generalizing s acc with
  | nil =>
    have done_ : (Comparison.less 19 37).target s=some false := by simp [Comparison.target,flag,head_,zero,nextAt]
    exact ⟨s,(Routine.while_done (reg:=5) (body:=produceStep.code 5) done_).mono (by simp) le_rfl,rfl,out,old,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  | cons p ps ih =>
    have ptr : s.reg 36=.ptr p.row := head_
    have more : (Comparison.less 19 37).target s=some true := by norm_num [Comparison.target,flag,ptr,zero]
    have nd : (p.row::(ps.map Proposal.row++addresses acc)).Nodup := ids
    have fresh : p.row∉addresses acc := fun m => (List.nodup_cons.mp nd).1 (List.mem_append_right _ m)
    obtain ⟨u,one,keys,cursor,flag',out',stream,frame,keep⟩ :=
      produce_one p s acc _ (stored p List.mem_cons_self) ptr src.1 nul out old fresh
    have tail : Apart ps := fun q m i => ⟨
      fun hit => (sep q (.tail p m) i).1 (.tail p.row hit),fun hit => (sep q (.tail p m) i).2 (.tail p.row hit)⟩
    have nextRows := stored_after frame (fun q (m : q∈ps) => stored q (.tail p m)) (fun q m i => by
      obtain ⟨a,b⟩ := sep q (.tail p m) i
      exact ⟨fun h => a (List.mem_cons.mpr (.inl (List.mem_singleton.mp h))),
        fun h => b (List.mem_cons.mpr (.inl (List.mem_singleton.mp h)))⟩)
    have unique : (ps.map Proposal.row++addresses (carry p acc)).Nodup := by
      cases h : p.hit with
      | none => simpa [carry,h] using (List.nodup_cons.mp nd).2
      | some r =>
        have addr := (p.hit_iff.mp h).1
        simpa [carry,h,addresses,addr] using
          (List.Perm.nodup_iff (List.perm_middle.symm : (p.row::(ps.map Proposal.row++addresses acc)).Perm
            (ps.map Proposal.row++p.row::addresses acc))).mp nd
    have links : Links u.heap 8 (ps.map Proposal.row) .nil :=
      (show Links s.heap 8 (ps.map Proposal.row) .nil from src.2).copy (fun a _ => frame a 8 (.inr (by decide)))
    obtain ⟨t,rest,keys',hd,os,fr,ks⟩ := ih u (carry p acc) nextRows tail unique links stream cursor
      (by rw [cursor];exact flag') ((keep 5 (by decide) (by decide)).trans nul)
      ((keep 19 (by decide) (by decide)).trans zero) out'
    have run := Routine.while_step more (Script.sound _ 5 one).1 rest
    have sz : u.size=s.size := congrArg Finset.card keys
    refine ⟨t,run.mono (by simp only [List.length_cons];ring_nf;omega) (by simp [sz]),keys'.trans keys,
      by rwa [produced_cons],by rwa [produced_cons],?_,fun k low safe => (ks k low safe).trans (keep k low safe)⟩
    intro a f safe
    exact (fr a f (safe.imp_left (fun no hit => no (.tail _ hit)))).trans
      (frame a f (safe.imp_left (fun no hit => no (List.mem_cons.mpr (.inl (List.mem_singleton.mp hit))))))

/-- A single pass emits a properly encoded homogeneous stream of every
transverse crossing found among its edge-pair proposals, in reverse
proposal order. The pointer code uses no allocator. -/
theorem produce_run (ps : List Proposal) (s : Mem)
    (stored : ∀ p∈ps,p.Stored s.heap) (sep : Apart ps) (ids : (ps.map Proposal.row).Nodup)
    (src : Links s.heap 8 (ps.map Proposal.row) .nil)
    (head_ : s.reg 36=nextAt (ps.map Proposal.row) .nil)
    (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (out : s.reg 20=.nil) :
    ∃ t,produce.Runs s t ((produceStep.cost+2)*ps.length+4) s.size ∧ t.heap.keys=s.heap.keys ∧
      t.reg 20=Incidence.head (produced ps) ∧ Stream t.heap (produced ps) ∧ Clean s t (ps.map Proposal.row) ∧
      ∀ k : Reg, k.val<40 → k∉[4,10,11,12,13,14,15,18,20,30,31,32,36,37] → t.reg k=s.reg k := by
  let u := s.put 37 (.scalar (if s.reg 36=.nil then 0 else 1))
  have start : testCursor.exec s=some u := by simpa only [nul] using tested s
  obtain ⟨t,rest,keys,h,os,fr,ks⟩ := loop_exec ps u [] stored sep (by simpa [addresses] using ids)
    src trivial head_ rfl nul zero out
  have run := Routine.seq_runs 5 (Script.sound _ 5 start).1 rest
  refine ⟨t,run.mono (by change 2+1+(_+1)≤_+4;omega) (by change max s.size s.size≤s.size;simp),
    keys,by simpa using h,by simpa using os,fr,?_⟩
  intro k low safe
  exact (ks _ low safe).trans (Function.update_of_ne (fun m => safe (by simp [m])) ..)

end DCH.Merger.Physical.BridgeCode.CertificateDifference
