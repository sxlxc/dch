module

public import DCH.Merger.Machine.BridgeRaySchedule
public import DCH.Merger.Machine.BridgeBatchReadSet

/-! An optional ray request is classified and executed by the same
program. It obtains the event ID, both supporting shells and the old
public partner directly from the two physical directories. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice Overlay Capture Retarget RepairBatch
open scoped Classical

def restoreHeads : Code := .seq (assign (.copy 42 20)) (assign (.copy 46 21))
def service (i : Ray) (f : Fin 9) : Routine (R+R) F := .seq (low 5) (((rayRequest i).code 5).bank R) <|
  .branch (.equal (low 18) (low 5)) (.skip (R+R) F) (.seq (low 5) ((restoreHeads.code 5).bank R) (bindRay i.1 i.2 f))
def serviceToll (i : Ray) (f : Fin 9) := (rayRequest i).cost+restoreHeads.cost+(probeRay i.1 i.2).cost+(rayGuards i.2).cost+
  searchOverhead i.1 i.2+loadRetired.cost+oldRayCost i.1 i.2 f+8

def scheduledRow (I J : Inputs) (p : Point) (i : Ray) (now : Ray→Option RayRow) :=
  (now i).filter (fun e => directed i.2 e∈requests I J p)

structure RequestData (W : Context) (I J : Inputs) (p : Point) (h : Storage) (i : Ray) (old now : Ray→Option RayRow) : Prop where
  retained : ∀e∈now i,∀k∈choose e.point (old (false,i.2)) (old (true,i.2)),e=k
  fresh_ : ∀e∈now i,choose e.point (old (false,i.2)) (old (true,i.2))=none → ∀g,∀k∈old (g,i.2),e.addr≠k.addr
  linked : ∀e∈now i,directed i.2 e∈I.eventSet → NativePartners.Linked h W.loc I.left.toFinset I.right.toFinset i.2 e.addr (directed i.2 e)
  private_ : ∀e∈now i,∀u d,W.room u d≠e.addr

def Result (W : Context) (I J : Inputs) (p : Point) (i : Ray) (now : Ray→Option RayRow)
    (h k : Storage) (job : Option ExecutedSearch) : Prop :=
  match scheduledRow I J p i now with
  | none => k=h ∧ job=none
  | some e =>
    let z := directed i.2 e
    let edge := RequestQueue.partner J z
    ∃a b tip,tipOf (W.xs (!i.1)) i.2=some tip ∧ found (W.xs i.1) tip=some (a,b) ∧ tagged i.2 a b tip=z ∧
      (job.isSome ↔ activeTag (W.lo.map Cell.point) (W.hi.map Cell.point) z) ∧
      CrossingRoute.Updated J h k W.loc W.room e.addr z edge (direction i.1 i.2) (first a tip i.2) (last b tip i.2) job.isSome i.2 W.xs ∧
      ∀w∈job,Assigned J z w.finish ∧ Launched J W.bank w ∧ w.finish=edge

theorem service_ray {I : Inputs} {d p L pre post} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points) (ex : exclusive I) (ex' : exclusive (I.replace d p L))
    (W : Context) (s : Mem) (extra : Reg→Word) (v : Prepared W I (I.replace d p L) p s) (lg : W.lo.map Cell.point=pre.getLast?) (rg : W.hi.map Cell.point=post.head?)
    (i : Ray) (old now : Ray→Option RayRow) (earlier : Correct I old) (current : Correct (I.replace d p L) now) (dir : ℕ)
    (tab : Table s.heap dir now) (cache : Directory s.heap dir W.xs) (stored : Stamped s.heap now) (regs : Backup s old)
    (port : s.reg 38=.ptr dir) (pivot : s.reg 0=.ptr (W.loc p)) (uniq : ∀q∈I.visible,W.loc q=W.loc p → q=p)
    (req : RequestData W I (I.replace d p L) p s.heap i old now) :
    let J := I.replace d p L
    ∃(t : Wide) (job : Option ExecutedSearch),(service i W.link).Runs (s.extend extra) t (serviceToll i W.link+gapTime job) s.size ∧
      Result W I J p i now s.heap t.heap job := by
  let J := I.replace d p L
  obtain ⟨fw,bw,lo,hi,nil_,zero⟩ := v.words
  obtain ⟨u,look,hu,eq,flag,hold⟩ := request_exec s I J p i ok oldGP ex legal.result newGP ex' dir W.loc old now earlier current tab regs
    port nil_ pivot uniq req.retained req.fresh_ req.linked
  change u.reg 18=rowWord (scheduledRow I J p i now) at flag
  have nu := (hold 5 (by decide)).trans nil_
  have size : u.size=s.size := congrArg (fun h => h.keys.card) hu
  have wide : (u.extend extra).size=s.size := size
  have first_ := ((rayRequest i).code 5).bank_runs extra (Script.sound _ 5 look).1
  cases choice : scheduledRow I J p i now with
  | none =>
    have stop : (Comparison.equal (low 18) (low 5)).target (u.extend extra)=some true := by
      change (Comparison.equal 18 5).target u=some true;simp [Comparison.target,flag,choice,rowWord,nu]
    have run := Routine.seq_runs (low 5) first_ (Routine.branch_runs (Q:=Routine.seq (low 5) ((restoreHeads.code 5).bank R) (bindRay i.1 i.2 W.link)) stop (Routine.skip_runs _))
    refine ⟨u.extend extra,none,run.mono (by simp [serviceToll,gapTime];omega) (by simp [wide]),?_⟩
    change Result W I J p i now s.heap u.heap none
    rw [Result,choice];exact ⟨hu,rfl⟩
  | some e =>
    obtain ⟨m,accept⟩ := Option.filter_eq_some_iff.mp choice
    have currentZ : issued J i.1 i.2=some (directed i.2 e) := (current i).symm.trans (by rw [m];rfl)
    have go : (Comparison.equal (low 18) (low 5)).target (u.extend extra)=some false := by
      change (Comparison.equal 18 5).target u=some false;simp [Comparison.target,flag,choice,rowWord,nu]
    let b := (u.put 20 (u.reg 42)).put 21 (u.reg 46)
    have copy : restoreHeads.exec u=some b := rfl
    have hp (k : Reg) (safe : k∉[18,20,21,30,31,37]) : b.reg k=s.reg k := by
      simp only [List.mem_cons,not_or] at safe
      exact (Function.update_of_ne (by tauto : k≠21) ..).trans ((Function.update_of_ne (by tauto : k≠20) ..).trans (hold k (by simp [safe])))
    have sc := v.scene.copy (v:=b) hu (fun g => hp _ (by cases g <;> decide)) (fun g f => hp _ (by cases g <;> cases f <;> decide))
    have live : e.addr∈s.heap.keys := by obtain ⟨_,_,rd,_⟩ := stored i e m;exact Finmap.mem_of_lookup_eq_some (fetch rd).choose_spec.1
    obtain ⟨t,r,a,b',tip,bind,st,sb,tag,active,updated,moves⟩ := from_request_directory ok legal gone cut oldGP newGP ex ex' b i.1 i.2
      W.xs W.roots W.bank W.loc W.room sc dir ((hp 38 (by decide)).trans port) (hu ▸ cache) currentZ (of_decide_eq_true accept)
      (hu ▸ v.contacts) W.oldCell (hu ▸ v.public_) W.fs W.bs W.link (hu ▸ v.retired) ((hold 42 (by decide)).trans fw)
      ((hold 46 (by decide)).trans bw) ((hp 5 (by decide)).trans nil_) ((hp 19 (by decide)).trans zero) W.lo W.hi lg rg
      ((hp 1 (by decide)).trans lo) ((hp 3 (by decide)).trans hi) (hu ▸ v.lo) (hu ▸ v.hi) e.addr (eq.trans (by rw [m];rfl)) (hu ▸ live) (req.private_ _ m) extra
    have inside := Routine.seq_runs (low 5) ((restoreHeads.code 5).bank_runs extra (Script.sound _ 5 copy).1) bind
    have run := Routine.seq_runs (low 5) first_ (Routine.branch_runs (P:=Routine.skip (R+R) F) go inside)
    have bs : b.size=s.size := size
    refine ⟨t,r,run.mono ?_ (by simp [wide,size,bs]),?_⟩
    · cases r <;> simp only [serviceToll,rayTime,gapTime,Option.map_none,Option.getD_none,Option.map_some,Option.getD_some] <;> omega
    · change Result W I J p i now s.heap t.heap r
      rw [Result,choice]
      exact ⟨a,b',tip,st,sb,tag,lg ▸ rg ▸ active,hu ▸ updated,fun w m => ⟨(moves w m).1,(moves w m).2.1,(moves w m).2.2.1⟩⟩

end DCH.Merger.Physical.BridgeCode.RayScan
