module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.OpeningContact
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ForwardHit
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ArchivePlan
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ReleaseTrace
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open GuardWindowBridge Schedule Dispatch PerturbCmp Fusion
open scoped Classical

variable {s : State} {d : WindowData} {J I : Inputs} {G K : Finset Point}
    {old extra : ℕ} {xs : List SiteData} {side flip b : Bool} {pivot : Point}
    {L : List Point} {z : SiteData} {c : Crossing.Contact} {v : Loc} {phy : Heap}
    {pool : Finset Point} {τ : Params} {x : Data} {csp : ℕ}

/-- The forward walk emits its event and an independent fragment while
requeueing the trimmed site at the original address. -/
theorem TwoPhaseInput.first_fragment
    (input : TwoPhaseInput s d J G old (z::xs) I K side pivot L flip extra)
    (tag : action z = .walk b)
    (contact : Crossing.OpeningContact s z b c v phy pool d.entries)
    (window : GeometricWindow τ I J K G side pivot L flip x (z::xs))
    (plan : window.model.Plan csp)
    {e : EdgeEquality ((painted τ J G).side side).toFinset
      ((painted τ J G).side (!side)).toFinset (x.family τ (!side))}
    (hit : e ∈ plan.raw.flatMap SiteBand.handles) (geom : Crossing.Geometry c b τ e) :
    ∃ t u k, ∃ y : SiteData, ∃ i j m h, Phase.forwardBody.Runs s u k (s.size+6) ∧
      Hardware.Audited Phase.forwardBody s u k (s.size+6) ∧
      Crossing.Fragment t u b c v i j m h ∧
      saved t (arg 3) = .nil ∧ saved t (arg 8) = front (xs.map SiteData.addr) ∧
      u.reg (port 0) = .ptr z.addr ∧ y.addr = z.addr ∧
      y.inner.length < z.inner.length ∧ k + siteReserve y ≤ siteReserve z + 147 ∧
      (boundary y b).matches τ b (.equality e) ∧ boundary y (!b) = boundary z (!b) ∧
      Crossing.Emitted u c b v (Crossing.extend phy c b v) pool d.entries [] ∧
      ∃ (event : Event) (base : Heap), event.query = c.query ∧
        saved u (Emit.source 3) = .ptr event.slot ∧ Split u.heap (Emit.eventHeap [event]) base ∧
        base.lookup event.query.sep = some (Crossing.divider c b v) ∧
        ∃ a ∈ plan.raw.flatMap SiteBand.handles, a.point.1 = event.query.z.evalX τ := by
  obtain ⟨p,q,l,r,w,f,n,tail,hd,tree,phi,frame⟩ := input.open_walk tag
  obtain ⟨⟨_,_,_,_,i,j,_,lo,hi⟩,_⟩ := input.rows
  have ptr : s.reg (port 0) = .ptr z.addr := input.head
  have live {u} (pop : Popped (Phase.ready s w) u z p q l r w) : Walk.target u z b ≠ .nil := by
    rw [pop.target (input.sites z List.mem_cons_self).separate,← Walk.aimed_target,contact.data.target]
    simp
  have prep := Phase.prepare_runs ptr hd
  have ready : SiteReady (Phase.ready s w) z p q l r w := by
    refine ⟨prep.2.2.2.2,hd,⟨i,lo⟩,⟨j,hi⟩,?_⟩
    intro u pop
    obtain ⟨data,key⟩ := frame u pop
    obtain ⟨cut⟩ := key.resolve_left (live pop)
    obtain ⟨rows,issue⟩ := contact.pop hd input.events_nil pop data
    rw [tag]
    exact .walk data.head data.cur cut.target_eq data.tail cut.live cut.first tree data.split phi
      cut.cut cut.length cut.rest cut.size rows issue geom
  obtain ⟨a,pop,call⟩ := Phase.dispatch_at ptr ready
  obtain ⟨data,key⟩ := frame a pop
  obtain ⟨cut⟩ := key.resolve_left (live pop)
  obtain ⟨rows,issue⟩ := contact.pop hd input.events_nil pop data
  obtain ⟨t,r,k,y,i,j,m,h,two,built,result,emitted,short,keep,pay,addr⟩ := Walk.produce_runs rows issue pop.ptr
    data.head data.cur cut.target_eq data.tail cut.live cut.first tree data.split phi
    cut.cut cut.length cut.rest cut.size
  have matches_ : (boundary y b).matches τ b (.equality e) := by
    rw [result.changed]
    exact ⟨rfl,geom.vertex,c.line,rfl,geom.edge,geom.meet⟩
  have prev : saved t (arg 2) = .nil := by
    rw [keep _ (by decide) (by decide),pop.bank,← input.previous_nil]
    simp (disch := apply slots_ne;decide) only [Phase.ready,reg_saved,Store.put,Function.update_of_ne]
  have top : saved t (arg 3) = .nil := by
    rw [keep _ (by decide) (by decide),pop.bank,← input.initial]
    simp (disch := apply slots_ne;decide) only [Phase.ready,reg_saved,Store.put,Function.update_of_ne]
  have zero := (keep (arg 9) (by decide) (by decide)).trans data.zero
  have link := (keep (arg 8) (by decide) (by decide)).trans (data.tail.trans tail)
  have head : t.reg (port 0) = .ptr z.addr := result.head.trans (congrArg Word.ptr addr)
  have more : t.reg (port 0) ≠ saved t (arg 8) := by
    rw [head,link]
    have nd := input.distinct
    rw [List.flatMap_cons,List.nodup_append] at nd
    cases xs with
    | nil => exact Word.noConfusion
    | cons q qs =>
      intro eq
      exact nd.2.2 _ (by simp [SiteData.ids] : z.addr ∈ z.ids) q.addr
        (by simp [SiteData.ids]) (Word.ptr.inj eq)
  obtain ⟨u,last,frag⟩ := built.check prev zero (fun _ => more)
  rw [tag] at call
  have sz : a.size ≤ s.size := pop.size
  have step := call Phase.forwardBranch (peak:=s.size+6) (Nat.le_add_right ..)
    (two.mono le_rfl (by omega))
  have run : Phase.forwardBody.Runs s u (k+147) (s.size+6) :=
    (Routine.seq_runs (port 27) step last).mono (by omega) (max_le le_rfl step.output_size)
  have event := frag.emitted emitted
  obtain ⟨ev,g,query,cur,part,lk,_⟩ := event.split
  exact ⟨t,u,_,y,i,j,m,h,run,Hardware.audited run,frag,top,link,frag.head.trans head,
    addr,short,by omega,matches_,result.other,event,ev,g,query,cur,part,by rwa [query],
    e,hit,by rw [query,geom.column]⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
