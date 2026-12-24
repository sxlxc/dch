module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.OpeningContact
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ArchivePlan
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open GuardWindowBridge Schedule Dispatch PerturbCmp
open scoped Classical

variable {s : State} {d : WindowData} {J I : Inputs} {G K : Finset Point}
    {old extra : ℕ} {xs : List SiteData} {side flip b : Bool} {pivot : Point}
    {L : List Point} {z : SiteData} {c : Crossing.Contact} {v : Loc} {phy : Heap}
    {pool : Finset Point} {τ : Params} {x : Data} {csp : ℕ}

/-- Run a complete head iteration, including preparation, dispatch, the
splitter walk, the in-place boundary repair and allocation of the event. -/
theorem TwoPhaseInput.first_emission
    (input : TwoPhaseInput s d J G old (z::xs) I K side pivot L flip extra)
    (tag : action z = .walk b)
    (contact : Crossing.OpeningContact s z b c v phy pool d.entries)
    (window : GeometricWindow τ I J K G side pivot L flip x (z::xs))
    (plan : window.model.Plan csp)
    {e : EdgeEquality ((painted τ J G).side side).toFinset
      ((painted τ J G).side (!side)).toFinset (x.family τ (!side))}
    (hit : e ∈ plan.raw.flatMap SiteBand.handles) (geom : Crossing.Geometry c b τ e) :
    ∃ t k y, Phase.body.Runs s t k (s.size+2) ∧ Phase.Reach s (z::xs) t ⟨y::xs,[],0,0⟩ ∧
      y.inner.length < z.inner.length ∧ k + siteReserve y ≤ siteReserve z + 88 ∧
      (boundary y b).matches τ b (.equality e) ∧
      (boundary y (!b)) = boundary z (!b) ∧
      Crossing.Emitted t c b v (Crossing.extend phy c b v) pool d.entries [] ∧
      ∃ (event : Event) (base : Heap), event.query = c.query ∧
        saved t (Emit.source 3) = .ptr event.slot ∧ Split t.heap (Emit.eventHeap [event]) base ∧
        base.lookup event.query.sep = some (Crossing.divider c b v) ∧
        ∃ a ∈ plan.raw.flatMap SiteBand.handles, a.point.1 = event.query.z.evalX τ := by
  obtain ⟨p,q,l,r,w,f,n,_,hd,tree,phi,frame⟩ := input.open_walk tag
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
  obtain ⟨u,one,save,hp,pos,tail,flag,root,code⟩ :=
    popAndClassifyRoutine_runs ready.cur ready.site lo hi
  have popped : Popped (Phase.ready s w) u z p q l r w :=
    ⟨hp,save,pos,tail,flag,root,code,one.output_size⟩
  obtain ⟨a,pop,call⟩ := route_runs branch Dispatch.tags popped (by cases b <;> simp [tag,Dispatch.tags])
  obtain ⟨data,key⟩ := frame a pop
  obtain ⟨cut⟩ := key.resolve_left (live pop)
  obtain ⟨rows,issue⟩ := contact.pop hd input.events_nil pop data
  obtain ⟨t,k,y,two,result,emitted,short,keep,pay⟩ := Walk.emit_runs rows issue pop.ptr
    data.head data.cur cut.target_eq data.tail cut.live cut.first tree data.split phi
    cut.cut cut.length cut.rest cut.size
  have matches_ : (boundary y b).matches τ b (.equality e) := by
    rw [result.changed]
    exact ⟨rfl,geom.vertex,c.line,rfl,geom.edge,geom.meet⟩
  have out : LocalOutput (Phase.ready s w) a t z l r w (action z) [y] 0 := by
    rw [tag];exact .walk result geom matches_ short keep emitted.clear
  rw [tag] at call
  have size : a.size ≤ s.size := pop.size
  have routed := call (peak:=s.size+2) (Nat.le_add_right ..) (two.mono le_rfl (by omega))
  have run : Phase.body.Runs s t (k+88) (s.size+2) := by
    have go := Routine.seq_runs (port 27) prep.1 (Routine.seq_runs (port 27) one routed)
    exact go.mono (by rw [show Dispatch.tags.length = 7 by rfl];omega)
      (by change max s.size (max s.size (s.size+2)) ≤ _;omega)
  obtain ⟨ev,g,query,top,part,lk,_⟩ := emitted.split
  refine ⟨t,_,y,run,?_,short,by omega,matches_,result.other,emitted,ev,g,query,top,part,
    by rwa [query],e,hit,by rw [query,geom.column]⟩
  have reach := Phase.Reach.step (start:=s) (xs:=z::xs) (tail:=xs) (done:=[]) (tested:=0)
    (picked:=0) .base ready pop out (k:=k+88) (by rw [tag];exact run)
  rw [tag] at reach
  simpa only [Phase.next,Phase.pending,Phase.stored,Phase.hit_pending result,
    Bool.false_eq_true,ite_false,List.cons_append,List.nil_append,Phase.selections] using reach

end DCH.Unified.Merger.DisjointCoreTwoPhase
