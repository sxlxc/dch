module

public import DCH.Merger.Machine.BridgeRequestCases
public import DCH.Merger.Machine.BridgeFiniteBinding

/-! Full dispatch for a new finite equality. The public splice guards
select the search branch or the retired-row lookup branch from the
actual column encoded in the proposal. The resulting partner and both
incidences are available for the next edit in either case. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.CrossingRoute
open PointerMachine FingerTree.Code SourceSplice Overlay CertificateDifference Capture Retarget
open scoped Classical

def bindBirth (f : Fin 9) : Routine (R+R) F := .seq (low 5) ((gate.code 5).bank R)
  (.branch (.equal (low 18) (low 5)) ((rebind f).bank R) searchAndBind)

def bindingTime (f : Fin 9) (r : Option ExecutedSearch) := gate.cost+2+
  (r.map (fun w => searchOverhead+searchCost w.departed.length)).getD (rebindCost f)

theorem binding_overhead (f : Fin 9) (e : Option ExecutedSearch) :
    bindingTime f e≤gate.cost+2+max searchOverhead (rebindCost f)+gapTime e := by
  cases e <;> simp [bindingTime,gapTime];omega

theorem bind_request {I : Inputs} {d p L pre post} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points)
    (dis : exclusive I) (newDis : exclusive (I.replace d p L))
    (s : Mem) (q : Proposal) (x : ℝ) (meet : q.edges.Meets x) (col : Column s.heap (q.row,x))
    (scheduled : tagAt q x∈requests I (I.replace d p L) p)
    (xs : Bool→List Cell) (root : Bool→ℕ) (bank : Bool→List Saved) (loc : Point→ℕ) (room : Point→Bool→ℕ)
    (scene : Scene (I.replace d p L) s xs root bank loc room) (source : Sweep.SourcePair (xs false) (xs true) q)
    (stored : q.Stored s.heap) (old : OldContacts I s.heap loc room p) (cell : Point→Cell)
    (public_ : ∀ u∈I.visible,(cell u).point=u ∧ (cell u).addr=loc u ∧ HasPayload s.heap (cell u))
    (fs bs : List (ℕ×Tagged)) (f : Fin 9) (rows : RetiredRows I (I.replace d p L) s.heap loc fs bs f)
    (fw : s.reg 42=nextAt (fs.map Prod.fst) .nil) (bw : s.reg 46=nextAt (bs.map Prod.fst) .nil)
    (row : s.reg 36=.ptr q.row) (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (lo hi : Option Cell) (lg : lo.map Cell.point=pre.getLast?) (rg : hi.map Cell.point=post.head?)
    (left : s.reg 1=word lo) (right : s.reg 3=word hi) (lv : ∀ c∈lo,HasPayload s.heap c) (rv : ∀ c∈hi,HasPayload s.heap c)
    (i : ℕ) (eventRow : s.reg 37=.ptr i) (live : i∈s.heap.keys) (private_ : ∀ u g,room u g≠i) (extra : Reg→Word) :
    let J := I.replace d p L
    let z := tagAt q x
    let e := RequestQueue.partner J z
    ∃ (t : Wide) (r : Option ExecutedSearch),
      (bindBirth f).Runs (s.extend extra) t (bindingTime f r) s.size ∧
      (r.isSome ↔ activeTag pre.getLast? post.head? z) ∧
      Updated J s.heap t.heap loc room i z e (order q) (first q (order q)) (last q (order q)) r.isSome false xs ∧
      ∀ w∈r,Assigned J z w.finish ∧ Launched J bank w ∧ w.finish=e ∧ read t.heap (loc e.2) 5=some (.ptr (loc e.1)) := by
  let J := I.replace d p L
  let z := tagAt q x
  let e := RequestQueue.partner J z
  obtain ⟨u,gate_,heap,flag,hold⟩ := gate_exec s q x lo hi col row left right nul lv rv
  rw [lg,rg] at flag
  have nilU := (hold 5 (by decide) (by decide) (by decide) (by decide)).trans nul
  have zeroU := (hold 19 (by decide) (by decide) (by decide) (by decide)).trans zero
  have rowU := (hold 36 (by decide) (by decide) (by decide) (by decide)).trans row
  have idU := (hold 37 (by decide) (by decide) (by decide) (by decide)).trans eventRow
  have sz : u.size=s.size := congrArg (fun h => h.keys.card) heap
  have extSize : (u.extend extra).size=s.size := sz
  have firstRun := (gate.code 5).bank_runs extra (Script.sound _ 5 gate_).1
  by_cases active : activeTag pre.getLast? post.head? z
  · have take : (Comparison.equal (low 18) (low 5)).target (u.extend extra)=some false := by
      change (Comparison.equal 18 5).target u=some false
      simp [Comparison.target,flag,active,nilU,z] at *
    have sc := scene.copy heap (fun g => hold (header g) (by cases g <;> decide) (by cases g <;> decide)
        (by cases g <;> decide) (by cases g <;> decide)) (fun g b => hold (headReg g b)
        (by cases g <;> cases b <;> decide) (by cases g <;> cases b <;> decide)
        (by cases g <;> cases b <;> decide) (by cases g <;> cases b <;> decide))
    obtain ⟨w,t,assigned,launch,call,pred,updated⟩ := search_and_bind u J newGP.triples newDis q (heap ▸ stored) rowU zeroU
      x meet xs root bank loc room sc source i idU (heap ▸ live) private_ extra
    have actual := RequestQueue.partner_spec legal.result newGP newDis (requested_current scheduled)
    have eq : w.finish=e := event_edge_unique upperVertex_x_injective assigned.1 actual.1 z.tag assigned.2.1 actual.2.1
    have run := Routine.seq_runs (low 5) firstRun (Routine.branch_runs (P:=(rebind f).bank R) (Q:=searchAndBind) take call)
    exact ⟨t,some w,run.mono (by simp only [bindingTime,Option.map_some,Option.getD_some];omega) (by simp [extSize,sz]),by simpa only [Option.isSome_some, Bool.true_eq, true_iff] using active,
      (by rw [eq,heap] at updated;exact updated),fun k h => Option.some.inj h ▸ ⟨assigned,launch,eq,(by rw [eq] at pred;exact pred)⟩⟩
  · have stop : (Comparison.equal (low 18) (low 5)).target (u.extend extra)=some true := by
      change (Comparison.equal 18 5).target u=some true
      simp [Comparison.target,flag,active,nilU,z] at *
    have born := inactive_request_born legal gone cut newGP newDis scheduled active
    obtain ⟨t,a,b,pa,pb,bind,linked,out,inc,slotsA,slotsB,write⟩ := rebind_run ok legal gone cut oldGP newGP dis newDis u q x meet
      (heap ▸ col) born active xs scene.points source (heap ▸ stored) loc room (heap ▸ old) cell (heap ▸ public_) fs bs f (heap ▸ rows)
      ((hold 42 (by decide) (by decide) (by decide) (by decide)).trans fw) ((hold 46 (by decide) (by decide) (by decide) (by decide)).trans bw)
      rowU nilU zeroU i idU (heap ▸ live) private_
    have run := Routine.seq_runs (low 5) firstRun (Routine.branch_runs (P:=(rebind f).bank R) (Q:=searchAndBind) stop ((rebind f).bank_runs extra bind))
    exact ⟨t.extend extra,none,run.mono (by simp only [bindingTime,Option.map_none,Option.getD_none];omega) (by simp [extSize,sz]),by simp [active,z] at *,
      ⟨linked,⟨a,b,pa,pb,out,inc,slotsA,slotsB,heap ▸ write⟩,by simp [private_]⟩,by simp⟩

theorem bind_birth {I : Inputs} {d p L pre post} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points)
    (dis : exclusive I) (newDis : exclusive (I.replace d p L))
    (s : Mem) (q : Proposal) (x : ℝ) (meet : q.edges.Meets x) (col : Column s.heap (q.row,x))
    (born : tagAt q x∈(I.replace d p L).eventSet \ I.eventSet)
    (xs : Bool→List Cell) (root : Bool→ℕ) (bank : Bool→List Saved) (loc : Point→ℕ) (room : Point→Bool→ℕ)
    (scene : Scene (I.replace d p L) s xs root bank loc room) (source : Sweep.SourcePair (xs false) (xs true) q)
    (stored : q.Stored s.heap) (old : OldContacts I s.heap loc room p) (cell : Point→Cell)
    (public_ : ∀ u∈I.visible,(cell u).point=u ∧ (cell u).addr=loc u ∧ HasPayload s.heap (cell u))
    (fs bs : List (ℕ×Tagged)) (f : Fin 9) (rows : RetiredRows I (I.replace d p L) s.heap loc fs bs f)
    (fw : s.reg 42=nextAt (fs.map Prod.fst) .nil) (bw : s.reg 46=nextAt (bs.map Prod.fst) .nil)
    (row : s.reg 36=.ptr q.row) (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (lo hi : Option Cell) (lg : lo.map Cell.point=pre.getLast?) (rg : hi.map Cell.point=post.head?)
    (left : s.reg 1=word lo) (right : s.reg 3=word hi) (lv : ∀ c∈lo,HasPayload s.heap c) (rv : ∀ c∈hi,HasPayload s.heap c)
    (i : ℕ) (eventRow : s.reg 37=.ptr i) (live : i∈s.heap.keys) (private_ : ∀ u g,room u g≠i) (extra : Reg→Word) :
    let J := I.replace d p L
    let z := tagAt q x
    let e := RequestQueue.partner J z
    ∃ (t : Wide) (r : Option ExecutedSearch),
      (bindBirth f).Runs (s.extend extra) t (bindingTime f r) s.size ∧
      (r.isSome ↔ activeTag pre.getLast? post.head? z) ∧
      Updated J s.heap t.heap loc room i z e (order q) (first q (order q)) (last q (order q)) r.isSome false xs ∧
      ∀ w∈r,Assigned J z w.finish ∧ Launched J bank w ∧ w.finish=e ∧ read t.heap (loc e.2) 5=some (.ptr (loc e.1)) := by
  exact bind_request ok legal gone cut oldGP newGP dis newDis s q x meet col (Finset.mem_union_left _ born) xs root bank loc room scene source stored old cell public_ fs bs f rows fw bw row nul zero lo hi lg rg left right lv rv i eventRow live private_ extra

end DCH.Merger.Physical.BridgeCode.CrossingRoute
