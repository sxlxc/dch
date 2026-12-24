module

public import DCH.Merger.Machine.BridgeGapRelease

/-! FindBridge on one replacement heap. The same native call drains all
finite tickets, checks the four directed rays, repairs a gap if present,
and frees every temporary bypass row captured from the old atlas. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch
open PointerMachine FingerTree.Code SourceSplice Overlay Capture RayScan
open FiniteQueue (Ticket)
open scoped Classical

theorem History.frame {W J h k qs jobs} (v : History W J h k qs jobs) (ok : J.Legal) (gp : GeneralPosition J.points)
    (ex : exclusive J) (present : ∀q∈qs,q.tagged∈J.eventSet) : k.keys=h.keys ∧
    ∀j f,(∀q∈qs,Outside W J q.id j f) → read k j f=read h j f := by
  induction v with
  | nil => exact ⟨rfl,fun _ _ _ => rfl⟩
  | @cons h k t q r qs os active write search rest ih =>
    have ass := RequestQueue.partner_spec ok gp ex (present q List.mem_cons_self)
    obtain ⟨base,current⟩ := write.frame
    obtain ⟨keys,next_⟩ := ih (fun a m => present a (.tail _ m))
    exact ⟨keys.trans base,fun j f h => (next_ _ _ (fun a m => h a (.tail _ m))).trans (current _ _ ((h q List.mem_cons_self).safe ass _))⟩

structure Between (W : Context) (J : Inputs) (dir : ℕ) (qs : List Ticket) (rays : Ray→Option RayRow) : Prop where
  directory : ∀q∈qs,∀f,Outside W J q.id dir f
  event : ∀q∈qs,∀i,∀e∈rays i,e.addr≠q.id

theorem History.rays {W I J p s t qs jobs dir old now} (v : History W J s.heap t.heap qs jobs)
    (ok : J.Legal) (gp : GeneralPosition J.points) (ex : exclusive J) (current : ∀q∈qs,q.tagged∈J.eventSet)
    (regs : ∀i,RequestHeap.stableReg i → t.reg i=s.reg i) (rays : PhysicalRays W dir old now s)
    (lay : RayScan.Layout W I J dir now) (cross : Between W J dir qs now)
    (data : ∀i,RequestData W I J p s.heap i old now) :
    PhysicalRays W dir old now t ∧ ∀i,RequestData W I J p t.heap i old now := by
  obtain ⟨_,frame_⟩ := v.frame ok gp ex current
  have stable (i) (e : RayRow) (m : e∈now i) {f : Fin 9} (no5 : f≠5) :
      read t.heap e.addr f=read s.heap e.addr f := by
    apply frame_ e.addr f;intro q mq
    exact ⟨.inl (cross.event q mq i e m),.inr (fun u _ b => Ne.symm (lay.private_ i e m u b)),.inl no5⟩
  have dir_ (f) := frame_ dir f (fun q m => cross.directory q m f)
  refine ⟨⟨fun i => (dir_ _).trans (rays.table i),fun i => (dir_ _).trans (rays.cache i),?_,?_,(regs _ (by unfold RequestHeap.stableReg;decide)).trans rays.port⟩,?_⟩
  · intro i e m;obtain ⟨stamp,pos,x,y,den⟩ := rays.stored i e m
    exact ⟨stamp,pos,(stable _ _ m (by decide)).trans x,(stable _ _ m (by decide)).trans y,(stable _ _ m (by decide)).trans den⟩
  · intro i
    exact (regs _ (by obtain ⟨g,b⟩ := i;unfold RequestHeap.stableReg;cases g <;> cases b <;> decide)).trans (rays.regs i)
  · intro i;let d := data i
    refine ⟨d.retained,d.fresh_,?_,d.private_⟩
    intro e m was;obtain ⟨x,y,adj,mix,span,a,b⟩ := d.linked e m was
    exact ⟨x,y,adj,mix,span,(stable i e m (by decide)).trans a,(stable i e m (by decide)).trans b⟩

def replacement (f : Fin 9) : Routine Width F := .seq 5 (run f) (.seq 5 (repairPass f allRays) (finish f))
def replacementTime (f : Fin 9) (fs rs : List (Option ExecutedSearch)) (gap : Option ExecutedSearch) :=
  FiniteQueue.mark.cost+1+time f fs+passToll f allRays+(rs.map gapTime).sum+finishToll f+gapTime gap+2

theorem replacement_run {I : Inputs} {d p L pre post} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points) (ex : exclusive I) (ex' : exclusive (I.replace d p L))
    (W : Context) (lg : W.lo.map Cell.point=pre.getLast?) (rg : W.hi.map Cell.point=post.head?)
    (qs : List Ticket) (layout : RepairBatch.Layout W I (I.replace d p L) qs) (once : (FiniteQueue.ids qs).Nodup)
    (requested : ∀q∈qs,q.tagged∈requests I (I.replace d p L) p)
    (old now : Ray→Option RayRow) (earlier : Correct I old) (current : Correct (I.replace d p L) now) (dir : ℕ)
    (rayLayout : RayScan.Layout W I (I.replace d p L) dir now) (cross : Between W (I.replace d p L) dir qs now)
    (uniq : ∀q∈I.visible,W.loc q=W.loc p → q=p)
    (s : Mem) (inner : Reg→Word) (outer : Fin (R+R)→Word) (v : Prepared W I (I.replace d p L) p s)
    (tickets : ∀q∈qs,TicketAt W (I.replace d p L) q s.heap) (links : Links s.heap 4 (FiniteQueue.ids qs) .nil)
    (ptr : s.reg 36=nextAt (FiniteQueue.ids qs) .nil) (rays : PhysicalRays W dir old now s)
    (pivot : s.reg 0=.ptr (W.loc p)) (rayReq : ∀i,RequestData W I (I.replace d p L) p s.heap i old now)
    (ids : List ℕ) (all_ : (bankIds W.bank).Perm ids) (small : ids.length≤4) (single : ids.Nodup)
    (separate : ∀g f,∀i∈groupIds (W.bank g) f,∀x∈upperVertices (I.replace d p L).points,∀a,i≠W.room x a) :
    let J := I.replace d p L
    ∃(t : Mem) (hi : Reg→Word) (tmp : Fin (R+R)→Word) (h₁ h₂ h₃ : Storage) (fs rs : List (Option ExecutedSearch)) (gap : Option ExecutedSearch),
      (replacement W.link).Runs ((s.extend inner).extend outer) ((t.extend hi).extend tmp) (replacementTime W.link fs rs gap) s.size ∧
      History W J s.heap h₁ qs fs ∧ Results W I J p now h₁ h₂ allRays rs ∧ GapResult W I J post h₂ h₃ gap ∧
      t.heap=eraseAll h₃ ids ∧ t.heap.keys=s.heap.keys \ ids.toFinset ∧ (∀g f,t.reg (headReg g f)=.nil) ∧
      ∀k : Reg,k∉[24,25,26,27,32,36,37] → t.reg k=s.reg k := by
  obtain ⟨u,b,fs,finite_,history,ready,_,regs⟩ := drain ok legal gone cut oldGP newGP ex ex' W lg rg qs layout once requested s inner outer v tickets links ptr
  have issued (q : Ticket) (m : q∈qs) : q.tagged∈(I.replace d p L).eventSet := requested_current (requested q m)
  obtain ⟨ports,req⟩ := history.rays legal.result newGP ex' issued regs rays rayLayout cross rayReq
  obtain ⟨w,c,rs,ray_,kept,keys,after,_,pack⟩ := repair_pass ok legal gone cut oldGP newGP ex ex' W lg rg old now earlier current dir rayLayout uniq
    allRays (by decide) u inner b ready ports ((regs 0 (by unfold RequestHeap.stableReg;decide)).trans pivot) (fun i _ => req i)
  obtain ⟨t,h,hi,temp,gap,last_,quotes,heap,keys',clear_,hold⟩ := finish_run ok legal gone cut oldGP newGP ex ex' W w inner c after lg rg ids all_ small single separate
  have finiteKeys := (history.frame legal.result newGP ex' issued).1
  have endKeys := keys.trans finiteKeys
  have us : u.size=s.size := congrArg Finset.card finiteKeys
  have ws : w.size=s.size := congrArg Finset.card endKeys
  have call := Routine.seq_runs (5 : Fin Width) finite_ (Routine.seq_runs (5 : Fin Width) ray_ last_)
  refine ⟨t,hi,temp,u.heap,w.heap,h,fs,rs,gap,call.mono (by unfold replacementTime;omega) (by simp [us,ws]),history,pack,quotes,heap,
    keys'.trans (congrArg (fun h : Finset ℕ => h \ ids.toFinset) endKeys),clear_,?_⟩
  intro k hk;simp only [List.mem_cons,not_or] at hk
  exact (hold k (by simp [hk])).trans ((congrFun kept k).trans (regs k (by simp [RequestHeap.stableReg,hk])))

end DCH.Merger.Physical.BridgeCode.RepairBatch
