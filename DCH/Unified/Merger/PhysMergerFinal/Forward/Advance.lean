module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Resume
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Inventory
public import DCH.Unified.Merger.TwoPhaseEngine.ChildOrigins
import Mathlib.Tactic

/-! Track every stack link in the protected heap between loop iterations. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical
open Decode

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact (Bank)

open GuardWindowBridge Schedule
variable {bottom : Word} {W : EdgeWindows S (discretize T H)} {more : List (Job S T H)}
  {events : List Event} {extra : Contact.Bank} {out : Triple} {after_ cost k limit : ℕ}
  {q : PayloadQuery j.state j.a j.d}


variable {pending : List SiteData} {later : List Event} {input : Triple}


theorem mirror {z : Crossing.Contact} (old : BoundRec) (lives : CrossLives x sd z) :
    EndAt x sd (z.bound old) := by
  refine .inl ⟨lives.1,rfl,?_⟩
  intro l ml
  cases Option.some.inj ml
  exact ⟨lives.2.1,lives.2.2,rfl,rfl,rfl⟩

def Passes (x : Data) (sd : Bool) (js more : List (Job S T H)) (pending : List SiteData) :=
  ReadyNames x sd js → ReadyNames x sd more ∧ References x sd pending

theorem Outcome.refs (res : Outcome x sd τ base h s j js [] w g n q W loc
    events bottom extra out after_ cost more pending later)
    (canonical : j.z.keys = Candidate.keys j.z.inner) :
    Passes x sd (j::js) more pending := by
  intro seed
  have src := seed j List.mem_cons_self
  have tail : ReadyNames x sd js := fun _ m => seed _ (.tail _ m)
  cases res with
  | paused stop park =>
    refine ⟨tail,?_⟩
    intro z m
    cases List.mem_singleton.mp m
    exact park.refs src
  | selected free fit lay effect fixed named =>
    obtain ⟨_,_,_,_,fork,wl,wr,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,one,two⟩ := effect
    obtain ⟨left,right⟩ := fork.refs wl wr src named one two
    refine ⟨?_,by simp [References]⟩
    intro k m
    rcases List.mem_cons.mp m with rfl|m
    · exact right
    rcases List.mem_cons.mp m with rfl|m
    · exact left
    exact tail _ m
  | @inverted t lft rgt i l r ex u p d mid v a b y z z' aux last e f free fork hit
      hp same west east cut first second wr wl pl pr lives =>
    obtain ⟨_,_,_,br,_⟩ := fork
    obtain ⟨_,_,_,lt,rt⟩ := cut.both
    obtain ⟨_,_,left⟩ := lt.trimmed
    obtain ⟨_,_,right⟩ := rt.trimmed
    have ls := left.sublist.trans ((show l.site.inner.Sublist j.z.inner by
      rw [br.xl];apply List.take_sublist).trans src.span)
    have rs := right.sublist.trans ((show r.site.inner.Sublist j.z.inner by
      rw [br.xr];apply List.drop_sublist).trans src.span)
    have lk := left.canonical (by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := br.allocation
      change j.z.keys.take (i+1) = Candidate.keys (j.z.inner.take (i+1))
      rw [canonical,Candidate.keys,Candidate.keys,List.map_take])
    have rk := right.canonical (by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := br.allocation
      change j.z.keys.drop i = Candidate.keys (j.z.inner.drop i)
      rw [canonical,Candidate.keys,Candidate.keys,List.map_drop])
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := left.update
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := right.update
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := br.allocation
    refine ⟨?_,by simp [References]⟩
    intro k m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨src.polarity,ls,src.lo,mirror _ lives.1,
        keys_of_candidate lk⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨src.polarity,rs,mirror _ lives.2,src.hi,
        keys_of_candidate rk⟩
    exact tail _ m

structure Advance (x : Data) (sd : Bool) (τ : Params) (h base : Heap)
    (W : EdgeWindows S (discretize T H)) (jobs : List (Job S T H))
    (old : Word) (events : List Event) (out : Triple) (cost : ℕ)
    (more : List (Job S T H)) (pending : List SiteData) (later : List Event)
    (frame : Heap) (new : List Event) (batch : List ℕ) (o : Op) : Prop where
  next : ScanFrame frame out more pending later
  present : PresentJobs x sd τ h (primaryState out) more
  head : out.reg (primary (slot (Emit.source 3))) = headE later
  grows : Region frame base (new.flatMap eventRows ++ batch ++ o.spare.toList ++ pending.flatMap SiteData.ids)
  limit : (new.flatMap eventRows ++ batch ++ o.spare.toList).length ≤ 9
  length : 2*batch.length = 5*new.length
  eventsEq : later = new ++ events
  dividers : ∀ item ∈ new, DividerAt h frame item
  parked : o.parked.toList = pending
  here : o.addr ∈ batch ++ o.spare.toList ++ pending.flatMap SiteData.ids
  row : frame.lookup o.addr = some (o.row old)
  ptr : link out = .ptr o.addr
  aux : o.aux = batch
  live : Op.live x sd frame o
  names : Passes x sd jobs more pending
  trace : ∀ done, Resume τ events later W jobs more cost done (pending ++ done) o

theorem advance (res : Outcome x sd τ base h s j js [] w g n q W loc
    events bottom extra out after_ cost more pending later) (src : Source x sd τ s j w g n)
    (layout : Layout base s (j::js) [] bottom) (log : Contact.Log base events)
    (sight : j.z.inner ≠ [] → Sight j τ g h loc start)
    (present : PresentJobs x sd τ h (primaryState out) more)
    (canonical : j.z.keys = Candidate.keys j.z.inner)
    (head : out.reg (primary (slot (Emit.source 3))) = headE later) :
    ∃ frame new batch o, Advance x sd τ h base W (j::js) (saved s (arg 3)) events
      (finish out pending later events) cost more pending later frame new batch o := by
  have found := res.refs canonical
  have prev : saved s (arg 3) = bottom := layout.2.2.2.2.2.2.1.trans (stack_empty _)
  cases res with
  | @paused a z scratch extra stop park lay cert =>
    obtain ⟨⟨_,sp,keys⟩,nd,clean,work,cur,zero,top',⟨p,lk⟩,_⟩ := lay
    have live := Region.of_split sp keys nd
    simp only [footprint,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] at live
    obtain ⟨frame,left,closed⟩ := live.partition
    have retired : Clean frame z := (clean z List.mem_cons_self).move (fun i m =>
      projected left _ ((closed.domain i).mpr (.inl m)))
    have active : Region a.heap frame (footprint js []) := by simpa [footprint] using left
    simp only [finish,List.cons_ne_nil,false_and,ite_false]
    refine ⟨frame,[],[],.pause z p,
      ⟨⟨a,scratch,extra,saved a (arg 3),rfl,active.split,active.unique,by simp,work,cur,zero,
        (stack_empty _).symm,True.intro⟩,by simpa using retired,log.mono closed.keep⟩,
      present,head,by simpa [Op.spare] using closed,by simp [Op.spare],rfl,rfl,by simp,rfl,
      by simp [Op.addr,Op.spare,site_parts],?_,(link_pack a scratch extra).trans
        (top'.trans (stackHead_cons ..)),rfl,True.intro,found,fun _ => resume_pause park cert⟩
    change frame.lookup z.addr = some (siteRow z p _)
    rw [projected left _ ((closed.domain _).mpr (.inl (by simp [site_parts]))),prev]
    rwa [stack_empty] at lk
  | @selected a i c z y scratch extra free fit lay effect fixed _ hi lo drop =>
    rw [show (Banks.store a.reg scratch a.heap).extend extra = packScan a scratch extra from rfl,
      primaryState_pack] at present
    obtain ⟨grow,layout',ready⟩ := mark_frame lay present
    rw [finish,ite_eq_left (by simp),
      show (Banks.store a.reg scratch a.heap).extend extra = packScan a scratch extra from rfl,stamp_pack]
    have old : saved a (arg 3) = saved s (arg 3) :=
      (lay.2.2.2.2.2.2.1.trans (stack_empty _)).trans prev.symm
    refine ⟨markedBase base a,[],[],.select (fresh a),
      ⟨⟨marked a,scratch,extra,_,rfl,layout'⟩,by simp,log.mono grow.keep⟩,
      by rwa [primaryState_pack],?_,grow,by simp [Op.spare],rfl,rfl,by simp,rfl,
      List.mem_cons_self,?_,?_,rfl,True.intro,found,fun _ => resume_selected free fit (Sight.start_column sight src free)⟩
    · rw [packScan.get]
      change saved (marked a) (Emit.source 3) = _
      rw [marked_bank,Function.update_of_ne (by decide : Emit.source 3 ≠ arg 3)]
      exact (packScan.get a scratch extra _).symm.trans head
    · simp [Op.addr,Op.row,markedBase,old]
    rw [link_pack,marked_bank,Function.update_self]
    rfl
  | @inverted t lft rgt i l r ex u p d mid v a b y z z' aux last e f free fork hit
      hp same west east cut first second wr wl pl pr _ keep log' hd inc fixed cur batch work drop =>
    obtain ⟨frame,ids,job,len,glue,here,pos,read,aux',both,grow,live⟩ :=
      invertedRows cut fork layout src.plain hp first second wr wl pl pr keep batch
    have lg := logged_frame live ids grow first second log batch.log
    have zero : saved last (arg 9) = .nil := by
      obtain ⟨_,_,_,_,push,_⟩ := batch.push
      rw [push.bank,Function.update_of_ne (by decide : arg 9 ≠ arg 3),fixed _ (by simp [StablePort])]
      exact (cut.registers fork).1
    let left := cutWest j e i free.real.2 (z.finish p.site true)
    let right := cutEast j f i free.real.2 (z'.finish d.site false)
    have active : Region last.heap frame (footprint (left::right::js) []) := by
      rw [footprint,List.append_nil]
      exact live
    rw [finish,ite_eq_right (fun h => by have bad := congrArg List.length h.2;simp at bad;omega)]
    refine ⟨frame,[b,a],ids,.invert job,
      ⟨⟨last,lft.reg,rgt.reg,saved last (arg 3),rfl,active.split,active.unique,by simp,
        work.1,cur,zero,(stack_empty _).symm,True.intro⟩,by simp,lg⟩,
      present,head,?_,by simp [eventRows,Op.spare,len],by simp [len],rfl,?_,rfl,
      by simpa [Op.addr,Op.spare] using here,?_,(link_pack last lft.reg rgt.reg).trans pos,aux',both,
      found,fun _ => resume_inverted free hit first.column second.column (Sight.start_column sight src free) glue⟩
    · apply grow.perm
      simp only [Op.spare,Option.toList_none,List.flatMap_nil,List.flatMap_cons,List.append_nil,List.append_assoc]
      exact List.perm_append_comm
    · intro item m
      have rd := (cut.dividers fork layout hp first second wr wl item m).mono batch.frame
      apply rd.move
      apply projected live
      apply (grow.domain _).mpr
      left
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl <;> simp [eventRows]
    change frame.lookup job.addr = some (job.raw _)
    rw [projected live _ ((grow.domain _).mpr (.inl (by simp [here]))),read,
      fixed _ (by simp [StablePort]),(cut.registers fork).2.2.2]

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
