module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Refinement
public import DCH.Unified.Merger.TwoPhaseEngine.StampTransfer
public import DCH.Unified.Merger.TwoPhaseEngine.PendingSource
import Mathlib.Tactic

/-! Prepare the actual current splitter for a probe. A retained joined tree
can have nonempty outer blocks, so we use its two guard tests. They hold
automatically when both descriptors are equalities. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open CertRefine Fusion Refine
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s : State} {j : Job S T H} {x phys : Data} {g h base f : Heap} {z : SiteData}
  {js : List (Job S T H)} {done : List SiteData} {west east : Word}

structure Stamped (x : Data) (sd : Bool) (f : Heap) (s : State) (z : SiteData) : Prop where
  payload : ∃ phy l r ls rs, StampedPayload phy sd s.heap z l r ∧ Direct.Cursors f l r ls rs
  flags : FlagsAt s z
  low : ReadBound x sd f s.heap z.lo
  high : ReadBound x sd f s.heap z.hi

theorem Stamped.orient (res : Stamped x sd f s z) : DisjointCoreTwoPhase.Oriented x sd [z] := by
  intro y m d md
  obtain rfl := List.mem_singleton.mp m
  simp at md
  rcases md with rfl|rfl
  · exact res.low.orient
  exact res.high.orient

theorem Stamped.reads (res : Stamped x sd f s z) (pin : PinnedLane x f sd)
    (cache : ∀ v ∈ x.lane sd, Access.Cache f v) (inc : Seed.Contains f g)
    (keep : ∀ i ∈ descriptors z, g.lookup i = s.heap.lookup i) :
    Access.Reads g (x.lane sd) z := by
  refine ⟨fun adj => ⟨(pin.faces cache adj).1.mono inc,(pin.faces cache adj).2.mono inc⟩,?_⟩
  have read {v} (a : Access.Known f v) : SymbolicCreate.TaggedPointRow g v.cache v.point := by
    obtain ⟨_,rd,payload⟩ := a
    exact ⟨_,inc _ _ rd,payload⟩
  intro l m
  have onSide {d} (bound : ReadBound x sd f s.heap d)
      (mem : l ∈ facingLine d) (id : l ∈ d.line → l.addr ∈ descriptors z) :
      Access.Stored g l := by
    obtain ⟨left,right⟩ := bound.ends _ mem
    unfold facingLine at mem
    split at mem
    next kind =>
      obtain ⟨_,_,a,b⟩ := bound.visible kind _ mem
      exact ⟨(keep _ (id mem)).trans (bound.lines _ mem),left.mono inc,right.mono inc,
        fun _ m => read (a _ m),fun _ m => read (b _ m)⟩
    contradiction
  rcases m with m|m
  · exact onSide res.low m (fun h => by simp [descriptors,show z.lo.line = some l from h])
  exact onSide res.high m (fun h => by simp [descriptors,show z.hi.line = some l from h])

theorem Stamped.guard_equalities (res : Stamped x sd f s z)
    (low : z.lo.kind = .equality) (high : z.hi.kind = .equality)
    (closed : z.closed = true) : Stamp.Guards τ S T H z := by
  obtain ⟨_,_,_,_,_,payload,_⟩ := res.payload
  obtain ⟨c,tree⟩ := payload.closed closed
  refine fun _ => ⟨c,tree,?_⟩
  intro a d lo hi rows _
  cases a with
  | selected => exact Kind.noConfusion (low.symm.trans lo.1)
  | equality =>
    cases d with
    | selected => exact Kind.noConfusion (high.symm.trans hi.1)
    | equality => simp [Stamp.GuardTests,SiteEnd.redExit,SiteEnd.blueExit,siteRed,siteBlue]

theorem Stamped.equalities (src : StampedPayload phys sd s.heap z west east)
    {ls rs} (paths : Direct.Cursors f west east ls rs) (flags : FlagsAt s z)
    (low : z.lo.kind = .equality) (high : z.hi.kind = .equality) : Stamped x sd f s z := by
  refine ⟨⟨_,_,_,_,_,src,paths⟩,flags,⟨fun _ m => src.lines _ (.inl m),?_,?_,?_⟩,
    ⟨fun _ m => src.lines _ (.inr m),?_,?_,?_⟩⟩
  all_goals simp [Access.Supported,facingLine,low,high]

theorem Stamped.source_frame {bottom : Word} (res : Stamped x sd f s j.z)
    (p : Refine.Pending x sd τ j) (layout : Refine.Layout base s (j::js) done bottom)
    (inc : Seed.Contains f base) (lane : LaneAccess x sd f τ S)
    (guards : j.z.closed = true → Stamp.Guards τ S T H j.z) :
    Nonempty (PayloadQuery j.state j.a j.d) ∧ ∃ w g n,
      Seed.Contains f (g.erase j.z.addr) ∧ field g j.z.addr 7 = field s.heap j.z.addr 7 ∧
      Refine.Source x sd τ s j w g n := by
  obtain ⟨⟨_,part,keys⟩,nd,_,work,head,zero,_⟩ := layout
  have reg := Region.of_split part keys nd
  simp only [footprint,List.map_cons,List.cons_append,List.flatMap_cons] at reg
  obtain ⟨⟨a,b,l,r,lo,hi,hdr,low,high⟩,_⟩ := work
  let w := front ((js.map Job.z).map SiteData.addr)
  have pos : s.reg (port 0) = .ptr j.z.addr := head
  obtain ⟨_,left,right,ls,rs,pay,cur⟩ := res.payload
  obtain ⟨u,v,_,rd,tree⟩ := pay.header
  have same := Option.some.inj (rd.symm.trans hdr)
  have uv : u = a := congrFun same 0
  have vv : v = b := congrFun same 1
  have ll : left = l := congrFun same 7
  have rr : right = r := congrFun same 8
  subst u v left right
  obtain ⟨g,cut,rd,rest,keep⟩ := isolate reg pay.storage hdr
  have sub : Seed.Contains (g.erase j.z.addr) g := by
    intro i row lk
    rwa [Finmap.lookup_erase_ne (Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some lk)).1] at lk
  have outer : Seed.Contains f (g.erase j.z.addr) := fun _ _ lk => rest.keep _ _ (inc _ _ lk)
  have reads := res.reads lane.pin lane.cache outer (fun _ m => keep _ (List.mem_append_left _ m))
  obtain ⟨c,bits,oracle⟩ := lane.accurate.colors res.low.visible res.high.visible (reads.mono sub)
    p.lane.subset pay.length _ _ _ lane.chain p.low p.high p.points.symm p.rows.ordered
  have move {i row} (m : i ∈ descriptors j.z) (lk : s.heap.lookup i = some row) :
      g.lookup i = some row := sub _ _ ((keep _ (List.mem_append_left _ m)).trans lk)
  have simple := (List.nodup_append.mp reg.unique).1
  refine ⟨p.query,w,g,_,outer,detached_cursor rd hdr,pos,zero,?_,p.ordered,p.rows,p.points,p.low,p.high,simple,p.plain,?_,
    res.orient,a,b,l,r,lo,hi,x.lane sd,ls,rs,c,hdr,low,high,?_,bits,?_,oracle,
    cur.mono outer,p.neighbors,.inl rfl,rfl⟩
  · intro i eq
    apply (rest.domain i).mpr
    left
    apply List.mem_append_right
    cases js with
    | nil => contradiction
    | cons v js =>
      obtain rfl : v.z.addr = i := Word.ptr.inj eq
      simp [site_parts]
  · intro line m
    apply move _ (pay.lines _ m)
    rcases m with e|e
    · simp [descriptors,show j.z.lo.line = some line from e]
    simp [descriptors,show j.z.hi.line = some line from e]
  · intro u pop
    have prep := Phase.prepare_runs pos hdr
    have flags (i : Fin 10) (a : i ≠ 0) (b : i ≠ 8) (d : i ≠ 9) :
        saved u (arg i) = saved s (arg i) := by
      rw [pop.bank]
      have n0 : slot (arg i) ≠ slot anchor := slots_ne (fun e => a (Fin.ext e))
      have n8 : slot (arg i) ≠ slot (arg 8) := slots_ne (fun e => b (Fin.ext e))
      have n9 : slot (arg i) ≠ slot (arg 9) := slots_ne (fun e => d (Fin.ext e))
      simp only [Phase.ready,Fusion.reg_saved,Store.put,Function.update_of_ne n0,
        Function.update_of_ne n8,Function.update_of_ne n9]
    refine ⟨(congrFun pop.bank _).trans prep.2.1,
      (flags 1 (by decide) (by decide) (by decide)).trans res.flags.1,
      (flags 4 (by decide) (by decide) (by decide)).trans res.flags.2,
      (congrFun pop.bank _).trans prep.2.2.2.1,(congrFun pop.bank _).trans prep.2.2.1,
      by rw [pop.heap];exact cut,?_,rd,reads,?_⟩
    · have sep := (List.nodup_append.mp (List.nodup_append.mp
        (List.nodup_append.mp (List.nodup_append.mp simple).1).1).1).1
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at sep
      exact ⟨⟨_,_,_,_,_,rd⟩,⟨_,move (by simp [descriptors]) low⟩,
        ⟨_,move (by simp [descriptors]) high⟩,sep.1.1,sep.1.2,sep.2.1⟩
    unfold Opening.Represents at tree
    split at tree
    next e => rw [ite_eq_left e];exact pay.closed e
    next e => rwa [ite_eq_right e]
  intro yes
  rw [Opening.Represents,ite_eq_left yes] at tree
  exact (guards yes).shrinks tree p.low p.high p.points.symm bits

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
