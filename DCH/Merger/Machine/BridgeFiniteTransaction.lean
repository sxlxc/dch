module

public import DCH.Merger.Machine.BridgeBatchReadSet

/-! A field-four request stream runs every scheduled finite FindBridge
or retarget, publishes both partner fields on its physical equality
record, and restores its caller's ports between successive repairs. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch
open PointerMachine FingerTree.Code SourceSplice Overlay CertificateDifference Capture Retarget CrossingRoute
open FiniteQueue (Ticket)
open scoped Classical

/-- The three disjoint field ranges changed by a single publication,
quantified over possible public endpoints on the current hull. -/
def Outside (W : Context) (J : Inputs) (i j : ℕ) (f : Fin 9) :=
  (j≠i ∨ (f≠2 ∧ f≠3)) ∧
  (f∉[0,1,2] ∨ ∀x∈upperVertices J.points,∀g,j≠W.room x g) ∧
  (f≠5 ∨ ∀x∈upperVertices J.points,j≠W.loc x)

theorem Outside.safe {W J i j f} (v : Outside W J i j f) {z e} (edge : Assigned J z e) (search : Bool) :
    ¬Writable W.loc W.room i e search j f := by
  obtain ⟨ev,rooms,pub⟩ := v
  rintro (⟨rfl,h⟩|⟨ends,fields⟩|⟨_,rfl,rfl⟩)
  · rcases ev with no|⟨a,b⟩;exact no rfl;exact h.elim a b
  · rcases rooms with no|away
    · rcases fields with rfl|rfl|⟨_,rfl⟩ <;> exact no (by decide)
    · exact ends.elim (away _ edge.1.1 _) (away _ edge.1.2.1 _)
  · exact pub.elim (fun ne => ne rfl) (fun away => away _ edge.1.2.1 rfl)

structure Layout (W : Context) (I J : Inputs) (qs : List Ticket) : Prop where
  core : ∀q∈qs,∀j f,W.Reads I j f → Outside W J q.id j f
  later : ∀a∈qs,∀b∈qs,a.id≠b.id → ∀j f,TicketReads b j f → Outside W J a.id j f
  rooms : ∀x∈upperVertices I.points,∀y∈upperVertices J.points,∀f v,W.room x f=W.room y v → x=y ∧ f=v

theorem Layout.tail {W I J q qs} (l : Layout W I J (q::qs)) : Layout W I J qs :=
  ⟨fun a m => l.core a (.tail _ m),fun a m b n => l.later a (.tail _ m) b (.tail _ n),l.rooms⟩

def binding (f : Fin 9) : Routine (R+R) F := .seq (low 5) (((assign (.copy 36 37) : Code).code 5).bank R) (bindBirth f)
abbrev Width := (R+R)+(R+R)
def body (f : Fin 9) : Routine Width F := .seq 5 (Caller.scopedCall (binding f) (low 5)) (((FiniteQueue.next.code 5).bank R).bank (R+R))
def loop (f : Fin 9) : Routine Width F := .repeatWhile (.less 19 37) 5 (body f)
def run (f : Fin 9) : Routine Width F := .seq 5 (((FiniteQueue.mark.code 5).bank R).bank (R+R)) (loop f)

def tick (f : Fin 9) (r : Option ExecutedSearch) := Caller.allowance (R+R) F+(assign (.copy 36 37) : Code).cost+1+
  bindingTime f r+FiniteQueue.next.cost+4
def time (f : Fin 9) (os : List (Option ExecutedSearch)) := (os.map (tick f)).sum+1

inductive History (W : Context) (J : Inputs) : Storage → Storage → List Ticket → List (Option ExecutedSearch) → Prop
  | nil (h) : History W J h h [] []
  | cons {h k t q r qs os} (active : r.isSome ↔ activeTag (W.lo.map Cell.point) (W.hi.map Cell.point) q.tagged)
      (write : CrossingRoute.Updated J h k W.loc W.room q.id q.tagged (RequestQueue.partner J q.tagged) (order q.proposal)
        (first q.proposal (order q.proposal)) (last q.proposal (order q.proposal)) r.isSome false W.xs)
      (search : ∀w∈r,Assigned J q.tagged w.finish ∧ Launched J W.bank w ∧ w.finish=RequestQueue.partner J q.tagged)
      (rest : History W J k t qs os) : History W J h t (q::qs) (r::os)

theorem loop_runs {I : Inputs} {d p L pre post} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points)
    (ex : exclusive I) (ex' : exclusive (I.replace d p L)) (W : Context)
    (lg : W.lo.map Cell.point=pre.getLast?) (rg : W.hi.map Cell.point=post.head?)
    (qs : List Ticket) (layout : Layout W I (I.replace d p L) qs) (once : (FiniteQueue.ids qs).Nodup)
    (requested : ∀q∈qs,q.tagged∈requests I (I.replace d p L) p)
    (s : Mem) (inner : Reg→Word) (outer : Fin (R+R)→Word) (v : Prepared W I (I.replace d p L) p s)
    (tickets : ∀q∈qs,TicketAt W (I.replace d p L) q s.heap) (links : Links s.heap 4 (FiniteQueue.ids qs) .nil)
    (ptr : s.reg 36=nextAt (FiniteQueue.ids qs) .nil) (bit : s.reg 37=.scalar (FiniteQueue.bit qs)) :
    let J := I.replace d p L
    ∃(t : Mem) (temp : Fin (R+R)→Word) (os : List (Option ExecutedSearch)),
      (loop W.link).Runs ((s.extend inner).extend outer) ((t.extend inner).extend temp) (time W.link os) s.size ∧
      History W J s.heap t.heap qs os ∧ Prepared W I J p t ∧ t.reg 36=.nil ∧
      ∀i,RequestHeap.stableReg i → t.reg i=s.reg i := by
  let J := I.replace d p L
  induction qs generalizing s outer with
  | nil =>
    have no : (Comparison.less 19 37).target ((s.extend inner).extend outer)=some false := by
      change (Comparison.less 19 37).target s=some false;simp [Comparison.target,v.words.2.2.2.2.2,bit,FiniteQueue.bit]
    exact ⟨s,outer,[],(Routine.while_done no).mono (by simp [time]) le_rfl,.nil _,v,ptr,fun _ _ => rfl⟩
  | cons q qs ih =>
    have good := tickets q List.mem_cons_self
    have safe := requested q List.mem_cons_self
    have known := RequestQueue.partner_spec legal.result newGP ex' (requested_current safe)
    let m := s.put 37 (.ptr q.id)
    have cursor : s.reg 36=.ptr q.id := ptr
    have init : (assign (.copy 36 37) : Code).exec s=some m := by simp [m,assign,Script.exec,Atom.exec,Assignment.eval,cursor]
    have same (k : Reg) (hn : k≠37) : m.reg k=s.reg k := Function.update_of_ne hn ..
    have sc := v.scene.copy (v:=m) rfl (fun g => same _ (by cases g <;> decide)) (fun g f => same _ (by cases g <;> cases f <;> decide))
    obtain ⟨fw,bw,lo,hi,nil_,zero⟩ := v.words
    obtain ⟨u,r,call,active,writes,moves⟩ := bind_request ok legal gone cut oldGP newGP ex ex' m q.proposal q.x good.meet good.column safe
      W.xs W.roots W.bank W.loc W.room sc good.source good.stored v.contacts W.oldCell v.public_ W.fs W.bs W.link v.retired fw bw cursor nil_ zero
      W.lo W.hi lg rg lo hi v.lo v.hi q.id rfl good.owned good.private_ inner
    have start := ((assign (.copy 36 37) : Code).code 5).bank_runs inner (Script.sound _ 5 init).1
    have invoke := Routine.seq_runs (low 5) start call
    have scoped_ := Caller.scoped_run (binding W.link) (low 5) outer invoke
    let k : Mem := ⟨s.reg,u.heap⟩
    let b := k.put 36 (nextAt (FiniteQueue.ids qs) .nil)
    let n := b.put 37 (.scalar (FiniteQueue.bit qs))
    obtain ⟨keys,fr⟩ := writes.frame
    have word4 (j) : read u.heap j 4=read s.heap j 4 := fr j 4 (by simp [Writable])
    have shift : (load 36 4 36 : Code).exec k=some b := read_exec cursor ((word4 _).trans links.1)
    have mark := FiniteQueue.mark_exec b qs nil_ rfl
    have advance : FiniteQueue.next.exec k=some n := by simp only [FiniteQueue.next,Script.exec,shift,Option.bind_some];exact mark
    have nextRun := (((FiniteQueue.next.code 5).bank R).bank_runs (s.extend inner).reg ((FiniteQueue.next.code 5).bank_runs inner (Script.sound _ 5 advance).1))
    have step_ := Routine.seq_runs (5 : Fin Width) scoped_ nextRun
    have regs (i : Reg) (h : RequestHeap.stableReg i) : n.reg i=s.reg i := by
      simp only [RequestHeap.stableReg,List.mem_cons,not_or] at h;simp [n,b,k,Store.put,h]
    have room (x) : read n.heap (W.loc x) 7=read s.heap (W.loc x) 7 ∧ read n.heap (W.room x true) 3=read s.heap (W.room x true) 3 :=
      ⟨fr _ _ (by simp [Writable]),fr _ _ (by simp [Writable,good.private_])⟩
    have contacts := contacts_after legal gone cut v.contacts writes known active.mp good.private_ layout.rooms
    have prep := v.keep (t:=n) keys (fun j f h => fr _ _ ((layout.core q List.mem_cons_self j f h).safe known _)) regs room contacts
    have later (a) (m : a∈qs) : TicketAt W J a n.heap := by
      have ne : q.id≠a.id := fun eq => (List.nodup_cons.mp once).1 (eq ▸ List.mem_map_of_mem (f:=Ticket.id) m)
      exact (tickets a (.tail _ m)).keep keys (fun j f h => fr _ _ ((layout.later q List.mem_cons_self a (.tail _ m) ne j f h).safe known _))
    obtain ⟨t,tmp,os,more,history,final_,empty,keeps⟩ := ih layout.tail (List.nodup_cons.mp once).2
      (fun a m => requested a (.tail _ m)) n (s.extend inner).reg prep later (links.2.copy (fun j _ => word4 j)) rfl rfl
    have yes : (Comparison.less 19 37).target ((s.extend inner).extend outer)=some true := by
      change (Comparison.less 19 37).target s=some true;norm_num [Comparison.target,zero,bit,FiniteQueue.bit]
    have iter := Routine.while_step (body:=body W.link) (reg:=5) yes step_ more
    have size : k.size=s.size := congrArg Finset.card keys
    refine ⟨t,tmp,r::os,iter.mono ?_ ?_,.cons (lg ▸ rg ▸ active) writes (fun w m => ⟨(moves w m).1,(moves w m).2.1,(moves w m).2.2.1⟩) history,
      final_,empty,fun i h => (keeps i h).trans (regs i h)⟩
    · simp only [time,List.map_cons,List.sum_cons,tick];omega
    · change max (max s.size (max (max s.size s.size) k.size)) (max k.size k.size)≤s.size;simp [size]

theorem drain {I : Inputs} {d p L pre post} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points)
    (ex : exclusive I) (ex' : exclusive (I.replace d p L)) (W : Context)
    (lg : W.lo.map Cell.point=pre.getLast?) (rg : W.hi.map Cell.point=post.head?)
    (qs : List Ticket) (layout : Layout W I (I.replace d p L) qs) (once : (FiniteQueue.ids qs).Nodup)
    (requested : ∀q∈qs,q.tagged∈requests I (I.replace d p L) p)
    (s : Mem) (inner : Reg→Word) (outer : Fin (R+R)→Word) (v : Prepared W I (I.replace d p L) p s)
    (tickets : ∀q∈qs,TicketAt W (I.replace d p L) q s.heap) (links : Links s.heap 4 (FiniteQueue.ids qs) .nil)
    (ptr : s.reg 36=nextAt (FiniteQueue.ids qs) .nil) :
    let J := I.replace d p L
    ∃(t : Mem) (temp : Fin (R+R)→Word) (os : List (Option ExecutedSearch)),
      (run W.link).Runs ((s.extend inner).extend outer) ((t.extend inner).extend temp) (FiniteQueue.mark.cost+1+time W.link os) s.size ∧
      History W J s.heap t.heap qs os ∧ Prepared W I J p t ∧ t.reg 36=.nil ∧
      ∀i,RequestHeap.stableReg i → t.reg i=s.reg i := by
  let u := s.put 37 (.scalar (FiniteQueue.bit qs))
  have held (i : Reg) (h : RequestHeap.stableReg i) : u.reg i=s.reg i :=
    Function.update_of_ne (fun e => h (by simp [e])) ..
  have prep := v.keep (t:=u) rfl (fun _ _ _ => rfl) held (fun _ => ⟨rfl,rfl⟩) v.contacts
  have start := ((FiniteQueue.mark.code 5).bank R).bank_runs outer ((FiniteQueue.mark.code 5).bank_runs inner
    (Script.sound _ 5 (FiniteQueue.mark_exec s qs v.words.2.2.2.2.1 ptr)).1)
  obtain ⟨t,b,r,run_,history,ready,empty,regs⟩ := loop_runs ok legal gone cut oldGP newGP ex ex' W lg rg qs layout once requested u inner outer
    prep tickets links ptr rfl
  exact ⟨t,b,r,(Routine.seq_runs (5 : Fin Width) start run_).mono le_rfl (by change max s.size s.size≤s.size;simp),
    history,ready,empty,fun i h => (regs i h).trans (held i h)⟩


end DCH.Merger.Physical.BridgeCode.RepairBatch
