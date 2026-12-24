module

public import DCH.Merger.Machine.BridgeRequestCases
public import DCH.Merger.Machine.BridgeRayBinding

/-! A new ray record can be repaired from the persistent finger directory
alone. The cached containing edge and the source tip supply both facing
shells. Only the public guard test chooses between FindBridge and the
constant-size retired-event lookup. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice Overlay CertificateDifference Capture Retarget
open CrossingRoute (Scene)
open scoped Classical

def probeRay (g left : Bool) : Code := .seq (peek g left) (cachedProbe left)
def loadRetired : Code := .seq (assign (.copy 20 42)) (assign (.copy 21 46))
def retiredRay (g left : Bool) (f : Fin 9) : Routine R F := .seq 5 (loadRetired.code 5) (oldRay g left f)
def bindRay (g left : Bool) (f : Fin 9) : Routine (R+R) F := .seq (low 5) (((probeRay g left).code 5).bank R) <|
  .seq (low 5) (((rayGuards left).code 5).bank R) <| .branch (.equal (low 18) (low 5)) ((retiredRay g left f).bank R) (searchAndBind g left)

def rayTime (g left : Bool) (f : Fin 9) (r : Option ExecutedSearch) := (probeRay g left).cost+(rayGuards left).cost+3+
  (r.map (fun w => searchOverhead g left+searchCost w.departed.length)).getD (loadRetired.cost+1+oldRayCost g left f)

theorem from_request_directory {I : Inputs} {d p L pre post} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points)
    (dis : exclusive I) (newDis : exclusive (I.replace d p L))
    (s : Mem) (g left : Bool) (xs : Bool→List Cell) (root : Bool→ℕ) (bank : Bool→List Saved) (loc : Point→ℕ) (room : Point→Bool→ℕ)
    (scene : Scene (I.replace d p L) s xs root bank loc room) (dir : ℕ) (table : s.reg 38=.ptr dir) (cache : Directory s.heap dir xs)
    {z : Tagged} (current : issued (I.replace d p L) g left=some z) (scheduled : z∈requests I (I.replace d p L) p)
    (old : OldContacts I s.heap loc room p) (cell : Point→Cell)
    (public_ : ∀ u∈I.visible,(cell u).point=u ∧ (cell u).addr=loc u ∧ HasPayload s.heap (cell u))
    (fs bs : List (ℕ×Tagged)) (f : Fin 9) (rows : RetiredRows I (I.replace d p L) s.heap loc fs bs f)
    (fw : s.reg 20=nextAt (fs.map Prod.fst) .nil) (bw : s.reg 21=nextAt (bs.map Prod.fst) .nil)
    (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (lo hi : Option Cell) (lg : lo.map Cell.point=pre.getLast?) (rg : hi.map Cell.point=post.head?)
    (gl : s.reg 1=word lo) (gh : s.reg 3=word hi) (lv : ∀ c∈lo,HasPayload s.heap c) (rv : ∀ c∈hi,HasPayload s.heap c)
    (i : ℕ) (eventRow : s.reg 37=.ptr i) (live : i∈s.heap.keys) (private_ : ∀ u d,room u d≠i) (extra : Reg→Word) :
    let J := I.replace d p L
    let e := RequestQueue.partner J z
    ∃ (t : Wide) (r : Option ExecutedSearch) (a b tip : Cell),
      (bindRay g left f).Runs (s.extend extra) t (rayTime g left f r) s.size ∧
      tipOf (xs (!g)) left=some tip ∧ found (xs g) tip=some (a,b) ∧ tagged left a b tip=z ∧
      (r.isSome ↔ activeTag pre.getLast? post.head? z) ∧
      CrossingRoute.Updated J s.heap t.heap loc room i z e (direction g left) (first a tip left) (last b tip left) r.isSome left xs ∧
      ∀ w∈r,Assigned J z w.finish ∧ Launched J bank w ∧ w.finish=e ∧ read t.heap (loc e.2) 5=some (.ptr (loc e.1)) := by
  let J := I.replace d p L
  let e := RequestQueue.partner J z
  obtain ⟨tip,a,b,end_,hit,tag⟩ := (identifies J g left newGP newDis xs scene.points z).mp current
  obtain ⟨u,get,heap,cur,tip_,save⟩ := peek_exec g left s xs root dir scene.sources (scene.headers _) table cache nul
  have data : ∀ c∈tipOf (xs (!g)) left,HasPayload u.heap c := by
    intro c m;apply heap ▸ Chain.hasPayload (scene.sources _).cells
    cases left;exact List.mem_of_mem_getLast? m;exact List.mem_of_mem_head? m
  obtain ⟨v,test,ht,answer,keep⟩ := cached_probe_exec u left (xs g) (tipOf (xs (!g)) left) (oriented_sort (scene.points g) true)
    (fun c m => heap ▸ Chain.hasPayload (scene.sources g).cells m) data cur tip_ ((save 5 (by decide)).trans nul) ((save 19 (by decide)).trans zero)
  have stage : (probeRay g left).exec s=some v := by simp only [probeRay,Script.exec,get,Option.bind_some,test]
  have hk : v.heap=s.heap := ht.trans heap
  have ans : (tipOf (xs (!g)) left).bind (found (xs g))=some (a,b) := by rw [end_];exact hit
  obtain ⟨pa,pb⟩ := answer.2 a b ans
  have flag : v.reg 18=.ptr a.addr := by simpa [ans,word] using answer.1
  have tp : v.reg 36=.ptr tip.addr := by simpa [end_,word] using (keep 36 (by unfold probeSafe compareSafe triSafe;decide)).trans tip_
  have port (k : Reg) (good : probeSafe k) (n : k∉[22,23,36]) : v.reg k=s.reg k := (keep k good).trans (save k n)
  have nilV := (port 5 (by unfold probeSafe compareSafe triSafe;decide) (by decide)).trans nul
  obtain ⟨w,guards,hg,gate_,hold⟩ := guards_exec left v a b tip lo hi tp (ht ▸ data tip end_)
    ((port 1 (by unfold probeSafe compareSafe triSafe;decide) (by decide)).trans gl) ((port 3 (by unfold probeSafe compareSafe triSafe;decide) (by decide)).trans gh)
    nilV (hk ▸ lv) (hk ▸ rv)
  rw [tag,lg,rg,flag] at gate_
  have h : w.heap=s.heap := hg.trans hk
  have held (k : Reg) (good : probeSafe k) (n : k∉[22,23,36,18,30,31]) : w.reg k=s.reg k := by
    simp only [List.mem_cons,not_or] at n
    exact (hold k n.2.2.2.1 n.2.2.2.2.1 n.2.2.2.2.2.1).trans (port k good (by simp [n]))
  have nilW := (hold 5 (by decide) (by decide) (by decide)).trans nilV
  have pA := (hold 22 (by decide) (by decide) (by decide)).trans pa
  have pB := (hold 23 (by decide) (by decide) (by decide)).trans pb
  have pT := (hold 36 (by decide) (by decide) (by decide)).trans tp
  have pI := (held 37 (by unfold probeSafe compareSafe triSafe;decide) (by decide)).trans eventRow
  have check := ((probeRay g left).code 5).bank_runs extra (Script.sound _ 5 stage).1
  have gate := ((rayGuards left).code 5).bank_runs extra (Script.sound _ 5 guards).1
  have vsize : v.size=s.size := congrArg (fun h => h.keys.card) hk
  have wsize : w.size=s.size := congrArg (fun h => h.keys.card) h
  have wideSize : (w.extend extra).size=s.size := wsize
  by_cases active : activeTag pre.getLast? post.head? z
  · have go : (Comparison.equal (low 18) (low 5)).target (w.extend extra)=some false := by
      change (Comparison.equal 18 5).target w=some false;simp [Comparison.target,gate_,active,nilW]
    have sc := scene.copy h (fun j => held (header j) (by unfold probeSafe compareSafe triSafe;cases j <;> decide) (by cases j <;> decide))
      (fun j k => held (headReg j k) (by unfold probeSafe compareSafe triSafe;cases j <;> cases k <;> decide) (by cases j <;> cases k <;> decide))
    obtain ⟨job,t,ass,launched,call,pred,updated⟩ := search_and_bind w J newGP.triples g left xs root bank loc room sc a b tip end_ hit
      pA pB pT i pI (h ▸ live) private_ extra
    rw [tag] at ass updated
    have actual := RequestQueue.partner_spec legal.result newGP newDis (requested_current scheduled)
    have eq : job.finish=e := event_edge_unique upperVertex_x_injective ass.1 actual.1 z.tag ass.2.1 actual.2.1
    have run := Routine.seq_runs (low 5) check (Routine.seq_runs (low 5) gate
      (Routine.branch_runs (P:=(retiredRay g left f).bank R) (Q:=searchAndBind g left) go call))
    rw [eq,h] at updated
    rw [eq] at pred
    exact ⟨t,some job,a,b,tip,run.mono (by simp only [rayTime,Option.map_some,Option.getD_some];omega) (by simp [wideSize,wsize,vsize]),
      end_,hit,tag,by simp [active],updated,fun v m => Option.some.inj m ▸ ⟨ass,launched,eq,pred⟩⟩
  · have stop : (Comparison.equal (low 18) (low 5)).target (w.extend extra)=some true := by
      change (Comparison.equal 18 5).target w=some true;simp [Comparison.target,gate_,active,nilW]
    have born := inactive_request_born legal gone cut newGP newDis scheduled active
    let w' := (w.put 42 (w.reg 20)).put 46 (w.reg 21)
    have copy : loadRetired.exec w=some w' := rfl
    obtain ⟨t,call,updated⟩ := old_ray ok legal gone cut oldGP newGP dis newDis w' g left xs scene.points a b tip end_ hit (tag ▸ born)
      (tag ▸ active) pA pB pT (hg ▸ ht ▸ data tip end_) loc room (h ▸ old) cell (h ▸ public_) fs bs f (h ▸ rows)
      ((held 20 (by unfold probeSafe compareSafe triSafe;decide) (by decide)).trans fw)
      ((held 21 (by unfold probeSafe compareSafe triSafe;decide) (by decide)).trans bw) nilW i pI (h ▸ live) private_
    have bound := Routine.seq_runs 5 (Script.sound _ 5 copy).1 call
    have run := Routine.seq_runs (low 5) check (Routine.seq_runs (low 5) gate
      (Routine.branch_runs (P:=(retiredRay g left f).bank R) (Q:=searchAndBind g left) stop ((retiredRay g left f).bank_runs extra bound)))
    have sz' : w'.size=s.size := wsize
    rw [tag] at updated
    have hw' : w'.heap=s.heap := h
    rw [hw'] at updated
    exact ⟨t.extend extra,none,a,b,tip,run.mono (by simp only [rayTime,Option.map_none,Option.getD_none];omega) (by simp [wideSize,wsize,vsize,sz']),
      end_,hit,tag,by simp [active],updated,by simp⟩

theorem from_birth_directory {I : Inputs} {d p L pre post} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points)
    (dis : exclusive I) (newDis : exclusive (I.replace d p L))
    (s : Mem) (g left : Bool) (xs : Bool→List Cell) (root : Bool→ℕ) (bank : Bool→List Saved) (loc : Point→ℕ) (room : Point→Bool→ℕ)
    (scene : Scene (I.replace d p L) s xs root bank loc room) (dir : ℕ) (table : s.reg 38=.ptr dir) (cache : Directory s.heap dir xs)
    {z : Tagged} (current : issued (I.replace d p L) g left=some z) (born : z∈(I.replace d p L).eventSet \ I.eventSet)
    (old : OldContacts I s.heap loc room p) (cell : Point→Cell)
    (public_ : ∀ u∈I.visible,(cell u).point=u ∧ (cell u).addr=loc u ∧ HasPayload s.heap (cell u))
    (fs bs : List (ℕ×Tagged)) (f : Fin 9) (rows : RetiredRows I (I.replace d p L) s.heap loc fs bs f)
    (fw : s.reg 20=nextAt (fs.map Prod.fst) .nil) (bw : s.reg 21=nextAt (bs.map Prod.fst) .nil)
    (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (lo hi : Option Cell) (lg : lo.map Cell.point=pre.getLast?) (rg : hi.map Cell.point=post.head?)
    (gl : s.reg 1=word lo) (gh : s.reg 3=word hi) (lv : ∀ c∈lo,HasPayload s.heap c) (rv : ∀ c∈hi,HasPayload s.heap c)
    (i : ℕ) (eventRow : s.reg 37=.ptr i) (live : i∈s.heap.keys) (private_ : ∀ u d,room u d≠i) (extra : Reg→Word) :
    let J := I.replace d p L
    let e := RequestQueue.partner J z
    ∃ (t : Wide) (r : Option ExecutedSearch) (a b tip : Cell),
      (bindRay g left f).Runs (s.extend extra) t (rayTime g left f r) s.size ∧
      tipOf (xs (!g)) left=some tip ∧ found (xs g) tip=some (a,b) ∧ tagged left a b tip=z ∧
      (r.isSome ↔ activeTag pre.getLast? post.head? z) ∧
      CrossingRoute.Updated J s.heap t.heap loc room i z e (direction g left) (first a tip left) (last b tip left) r.isSome left xs ∧
      ∀ w∈r,Assigned J z w.finish ∧ Launched J bank w ∧ w.finish=e ∧ read t.heap (loc e.2) 5=some (.ptr (loc e.1)) := by
  exact from_request_directory ok legal gone cut oldGP newGP dis newDis s g left xs root bank loc room scene dir table cache current (Finset.mem_union_left _ born) old cell public_ fs bs f rows fw bw nul zero lo hi lg rg gl gh lv rv i eventRow live private_ extra

end DCH.Merger.Physical.BridgeCode.RayScan
