module

public import DCH.Merger.Machine.BridgeRayTransaction
public import DCH.Merger.Machine.BridgeFiniteTransaction

/-! The complete four-way ray repair pass, with stable old endpoint fields
for every later request and a common postcondition for the gap phase. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice Overlay Capture Retarget RepairBatch
open scoped Classical

structure PhysicalRays (W : Context) (dir : ℕ) (old now : Ray→Option RayRow) (s : Mem) : Prop where
  table : Table s.heap dir now
  cache : Directory s.heap dir W.xs
  stored : Stamped s.heap now
  regs : Backup s old
  port : s.reg 38=.ptr dir

structure Layout (W : Context) (I J : Inputs) (dir : ℕ) (now : Ray→Option RayRow) : Prop where
  core : ∀i,∀e∈now i,∀j f,W.Reads I j f → Outside W J e.addr j f
  directory : ∀i,∀e∈now i,∀f,Outside W J e.addr dir f
  separated : ∀i j : Ray,i≠j → ∀e∈now i,∀c∈now j,e.addr≠c.addr
  private_ : ∀i,∀e∈now i,∀u f,W.room u f≠e.addr
  rooms : ∀x∈upperVertices I.points,∀y∈upperVertices J.points,∀f v,W.room x f=W.room y v → x=y ∧ f=v

private theorem partner_copy {h k loc S T dir i z} (old : NativePartners.Linked h loc S T dir i z)
    (f2 : read k i 2=read h i 2) (f3 : read k i 3=read h i 3) : NativePartners.Linked k loc S T dir i z := by
  obtain ⟨l,r,edge,mix,span,a,b⟩ := old
  exact ⟨l,r,edge,mix,span,f2.trans a,f3.trans b⟩

theorem Result.next {I : Inputs} {d p L pre post} (legal : LegalReplace I d p L) (gone : p∉(I.replace d p L).points)
    (cut : I.visible=pre++p::post) (gp : GeneralPosition (I.replace d p L).points) (ex : exclusive (I.replace d p L))
    {W dir old now s} (v : Prepared W I (I.replace d p L) p s) (r : PhysicalRays W dir old now s)
    (safe : Layout W I (I.replace d p L) dir now) (lg : W.lo.map Cell.point=pre.getLast?) (rg : W.hi.map Cell.point=post.head?)
    {i k job} (out : Result W I (I.replace d p L) p i now s.heap k job) :
    let t : Mem := ⟨s.reg,k⟩
    k.keys=s.heap.keys ∧ Prepared W I (I.replace d p L) p t ∧ PhysicalRays W dir old now t ∧
      ∀j : Ray,j≠i → RequestData W I (I.replace d p L) p s.heap j old now → RequestData W I (I.replace d p L) p k j old now := by
  let J := I.replace d p L
  change Result W I J p i now s.heap k job at out
  cases sel : scheduledRow I J p i now with
  | none =>
    rw [Result,sel] at out; rw [out.1];exact ⟨rfl,v,r,fun _ _ a => a⟩
  | some e =>
    rw [Result,sel] at out
    obtain ⟨a,b,tip,_,_,_,active,updated,_⟩ := out
    obtain ⟨em,request⟩ := Option.filter_eq_some_iff.mp sel
    have current := requested_current (of_decide_eq_true request)
    have ass := RequestQueue.partner_spec legal.result gp ex current
    obtain ⟨keys,fr⟩ := updated.frame
    let t : Mem := ⟨s.reg,k⟩
    have contacts := CrossingRoute.contacts_after legal gone cut v.contacts updated ass (fun m => lg ▸ rg ▸ active.mp m)
      (safe.private_ i e em) safe.rooms
    have core := v.keep (t:=t) keys (fun j f h => fr j f ((safe.core i e em _ _ h).safe ass _)) (fun _ _ => rfl)
      (fun u => ⟨fr _ _ (by simp [CrossingRoute.Writable]),fr _ _ (by simp [CrossingRoute.Writable,safe.private_ i e em])⟩) contacts
    have sameDir (f) := fr _ _ ((safe.directory i e em f).safe ass _)
    have sameStamp (j) (x : RayRow) (m : x∈now j) : x.Stored k := by
      obtain ⟨v,at_,nx,ny,den⟩ := r.stored j x m
      have priv (p d) : x.addr≠W.room p d := Ne.symm (safe.private_ j x m p d)
      exact ⟨v,at_,(fr _ 0 (by simp [CrossingRoute.Writable,priv])).trans nx,(fr _ 1 (by simp [CrossingRoute.Writable,priv])).trans ny,
        (fr _ 7 (by simp [CrossingRoute.Writable])).trans den⟩
    refine ⟨keys,core,⟨fun j => (sameDir _).trans (r.table j),fun j => (sameDir _).trans (r.cache j),sameStamp,r.regs,r.port⟩,?_⟩
    intro j ne data
    refine ⟨data.retained,data.fresh_,?_,data.private_⟩
    intro x m was
    have diff := safe.separated j i ne x m e em
    have pr (p d) : x.addr≠W.room p d := Ne.symm (safe.private_ j x m p d)
    exact partner_copy (data.linked x m was) (fr _ 2 (by simp [CrossingRoute.Writable,diff,pr])) (fr _ 3 (by simp [CrossingRoute.Writable,diff]))

def repairPass (f : Fin 9) : List Ray→Routine RepairBatch.Width F
  | [] => .skip RepairBatch.Width F
  | i::is => .seq 5 (Caller.scopedCall (service i f) (low 5)) (repairPass f is)

def passToll (f : Fin 9) : List Ray→ℕ
  | [] => 0
  | i::is => Caller.allowance (R+R) F+serviceToll i f+1+passToll f is

inductive Results (W : Context) (I J : Inputs) (p : Point) (now : Ray→Option RayRow) :
    Storage→Storage→List Ray→List (Option ExecutedSearch)→Prop
  | nil (h) : Results W I J p now h h [] []
  | cons {h k t i job is jobs} : Result W I J p i now h k job → Results W I J p now k t is jobs →
      Results W I J p now h t (i::is) (job::jobs)

theorem repair_pass {I : Inputs} {d p L pre post} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points) (ex : exclusive I) (ex' : exclusive (I.replace d p L))
    (W : Context) (lg : W.lo.map Cell.point=pre.getLast?) (rg : W.hi.map Cell.point=post.head?)
    (old now : Ray→Option RayRow) (earlier : Correct I old) (current : Correct (I.replace d p L) now) (dir : ℕ)
    (layout : Layout W I (I.replace d p L) dir now) (uniq : ∀q∈I.visible,W.loc q=W.loc p → q=p)
    (is : List Ray) (once : is.Nodup) (s : Mem) (inner : Reg→Word) (outer : Fin (R+R)→Word) (v : Prepared W I (I.replace d p L) p s)
    (r : PhysicalRays W dir old now s) (pivot : s.reg 0=.ptr (W.loc p)) (requests_ : ∀i∈is,RequestData W I (I.replace d p L) p s.heap i old now) :
    let J := I.replace d p L
    ∃(t : Mem) (tmp : Fin (R+R)→Word) (jobs : List (Option ExecutedSearch)),(repairPass W.link is).Runs ((s.extend inner).extend outer)
      ((t.extend inner).extend tmp) (passToll W.link is+(jobs.map gapTime).sum) s.size ∧
      t.reg=s.reg ∧ t.heap.keys=s.heap.keys ∧ Prepared W I J p t ∧ PhysicalRays W dir old now t ∧ Results W I J p now s.heap t.heap is jobs := by
  induction is generalizing s outer with
  | nil => exact ⟨s,outer,[],(Routine.skip_runs _).mono (by simp [passToll]) le_rfl,rfl,rfl,v,r,.nil _⟩
  | cons i is ih =>
    obtain ⟨u,job,call,out⟩ := service_ray ok legal gone cut oldGP newGP ex ex' W s inner v lg rg i old now earlier current dir r.table r.cache r.stored r.regs
      r.port pivot uniq (requests_ i List.mem_cons_self)
    let m : Mem := ⟨s.reg,u.heap⟩
    obtain ⟨keys,next_,rays,holds⟩ := out.next legal gone cut newGP ex' v r layout lg rg
    have main := Caller.scoped_run (service i W.link) (low 5) outer call
    obtain ⟨t,tmp,js,rest,regs,keys',prep,state,moves⟩ := ih (List.nodup_cons.mp once).2 m (s.extend inner).reg next_ rays pivot
      (fun j mem => holds j (fun eq => (List.nodup_cons.mp once).1 (eq ▸ mem)) (requests_ j (.tail _ mem)))
    have size : m.size=s.size := congrArg Finset.card keys
    refine ⟨t,tmp,job::js,(Routine.seq_runs (5 : Fin RepairBatch.Width) main rest).mono ?_ ?_,regs,keys'.trans keys,prep,state,.cons out moves⟩
    · simp only [passToll,List.map_cons,List.sum_cons];omega
    · simp [size]

end DCH.Merger.Physical.BridgeCode.RayScan
