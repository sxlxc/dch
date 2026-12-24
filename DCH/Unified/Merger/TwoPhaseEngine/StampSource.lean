module
public import DCH.Unified.Merger.TwoPhaseEngine.StampTransfer
public import DCH.Unified.Merger.TwoPhaseEngine.ChildResident
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open CertRefine ColumnRay SymbolicApply PerturbCmp Overlay Fusion
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s : State} {j : Job S T H} {x old : Data} {f g base : Heap} {l r : Word}
  {js : List (Job S T H)} {done : List SiteData} {z : SiteData}

private theorem stamped_reads (payload : StampedPayload old sd s.heap z l r)
    (lo : ReadBound x sd f s.heap z.lo) (hi : ReadBound x sd f s.heap z.hi)
    (lane : LaneAccess x sd f τ S) (inc : Seed.Contains f g)
    (keep : ∀ i ∈ descriptors z, g.lookup i = s.heap.lookup i) :
    Access.Reads g (x.lane sd) z := by
  refine ⟨fun adj => ⟨(lane.pin.faces lane.cache adj).1.mono inc,
    (lane.pin.faces lane.cache adj).2.mono inc⟩,?_⟩
  intro line m
  obtain ⟨left,right⟩ := m.elim (lo.ends _) (hi.ends _)
  have vis {b : BoundRec} (ok : ReadBound x sd f s.heap b) (a : line ∈ facingLine b) :
      line ∈ b.line ∧ (∀ v ∈ line.hitA, Access.Known f v) ∧ ∀ v ∈ line.hitB, Access.Known f v := by
    unfold facingLine at a
    split at a
    next k => exact ⟨a,(ok.visible k _ a).2.2⟩
    contradiction
  have mem : line ∈ z.lo.line ∨ line ∈ z.hi.line :=
    m.imp (fun a => (vis lo a).1) (fun a => (vis hi a).1)
  have hits := m.elim (fun a => (vis lo a).2) (fun a => (vis hi a).2)
  have addr : line.addr ∈ descriptors z := by
    rcases mem with a|a
    · simp [descriptors,show z.lo.line = some line from a]
    simp [descriptors,show z.hi.line = some line from a]
  have read {v} (a : Access.Known f v) : SymbolicCreate.TaggedPointRow g v.cache v.point := by
    obtain ⟨_,rd,fields⟩ := a
    exact ⟨_,inc _ _ rd,fields⟩
  exact ⟨(keep _ addr).trans (payload.lines _ mem),left.mono inc,right.mono inc,
    fun _ e => read (hits.1 _ e),fun _ e => read (hits.2 _ e)⟩

/-- The first query of a stamped job can use a suspended joined splitter.
The two old guard tests imply the precise shrink condition for the new
query. This produces the usual source and requires no reopening work. -/
theorem Pending.stamped_source_frame {bottom : Word} (p : Pending x sd τ j)
    (layout : Layout base s (j::js) done bottom) (inc : Seed.Contains f base)
    (payload : StampedPayload old sd s.heap j.z l r)
    (flags : FlagsAt s j.z)
    (lo : ReadBound x sd f s.heap j.z.lo) (hi : ReadBound x sd f s.heap j.z.hi)
    (lane : LaneAccess x sd f τ S) (other : LaneAccess x (!sd) f τ T)
    (span : Straddles x sd τ s.heap j)
    (guards : j.z.closed = true → Stamp.Guards τ S T H j.z) :
    Nonempty (PayloadQuery j.state j.a j.d) ∧ ∃ w g n,
      Seed.Contains f (g.erase j.z.addr) ∧ field g j.z.addr 7 = field s.heap j.z.addr 7 ∧
      Source x sd τ s j w g n := by
  obtain ⟨⟨_,part,keys⟩,nd,_,work,head,zero,_⟩ := layout
  have reg := Region.of_split part keys nd
  simp only [footprint,List.map_cons,List.cons_append,List.flatMap_cons] at reg
  obtain ⟨⟨a,b,left,right,u,v,hdr,low,high⟩,_⟩ := work
  let w := front ((js.map Job.z).map SiteData.addr)
  have pos : s.reg (port 0) = .ptr j.z.addr := head
  have tree : Opening.Represents j.z a b := by
    obtain ⟨a',b',_,rd,rep⟩ := payload.header
    have eq := Option.some.inj (hdr.symm.trans rd)
    rw [show a = a' from congrFun eq 0,show b = b' from congrFun eq 1]
    exact rep
  obtain ⟨west,mw,east,me,one,two,west_le,east_ge⟩ := span
  obtain ⟨_,_,_,_,paths⟩ := other.pin.between other.chain mw me
    (west_le.trans_lt (p.ordered.1.trans_le east_ge))
  have cursors : ∃ ls rs, Direct.Cursors f left right ls rs := by
    simp [field,hdr,siteRow] at one two
    rw [one,two]
    exact ⟨_,_,paths⟩
  obtain ⟨ls,rs,cur⟩ := cursors
  obtain ⟨g,cut,rd,rest,keep⟩ := isolate reg payload.storage hdr
  have sub : Seed.Contains (g.erase j.z.addr) g := by
    intro i row lk
    rwa [Finmap.lookup_erase_ne (Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some lk)).1] at lk
  have outer : Seed.Contains f (g.erase j.z.addr) := fun _ _ lk => rest.keep _ _ (inc _ _ lk)
  have reads := stamped_reads payload lo hi lane outer (fun _ m => keep _ (List.mem_append_left _ m))
  obtain ⟨c,bits,oracle⟩ := lane.accurate.colors lo.visible hi.visible (reads.mono sub)
    p.lane.subset payload.length _ _ _ lane.chain p.low p.high p.points.symm p.rows.ordered
  have move {i row} (m : i ∈ descriptors j.z) (lk : s.heap.lookup i = some row) :
      g.lookup i = some row := sub _ _ ((keep _ (List.mem_append_left _ m)).trans lk)
  have simple := (List.nodup_append.mp reg.unique).1
  have orient : DisjointCoreTwoPhase.Oriented x sd [j.z] := by
    intro z mz d md
    obtain rfl := List.mem_singleton.mp mz
    simp at md
    rcases md with rfl|rfl
    · exact lo.orient
    exact hi.orient
  refine ⟨p.query,w,g,_,outer,detached_cursor rd hdr,pos,zero,?_,p.ordered,p.rows,p.points,
    p.low,p.high,simple,p.plain,?_,orient,a,b,left,right,u,v,x.lane sd,ls,rs,c,hdr,low,high,
    ?_,bits,?_,oracle,cur.mono outer,p.neighbors,.inl rfl,rfl⟩
  · intro i eq
    apply (rest.domain i).mpr
    left
    apply List.mem_append_right
    cases js with
    | nil => contradiction
    | cons j' js =>
      obtain rfl : j'.z.addr = i := Word.ptr.inj eq
      simp [site_parts]
  · intro line m
    apply move _ (payload.lines _ m)
    rcases m with e|e
    · simp [descriptors,show j.z.lo.line = some line from e]
    simp [descriptors,show j.z.hi.line = some line from e]
  · intro t pop
    have prep := Phase.prepare_runs pos hdr
    have saved_arg (i : Fin 10) (a : i ≠ 0) (b : i ≠ 8) (d : i ≠ 9) :
        saved t (arg i) = saved s (arg i) := by
      rw [pop.bank]
      have n0 : slot (arg i) ≠ slot anchor := slots_ne (fun e => a (Fin.ext e))
      have n8 : slot (arg i) ≠ slot (arg 8) := slots_ne (fun e => b (Fin.ext e))
      have n9 : slot (arg i) ≠ slot (arg 9) := slots_ne (fun e => d (Fin.ext e))
      simp only [Phase.ready,Fusion.reg_saved,Store.put,Function.update_of_ne n0,
        Function.update_of_ne n8,Function.update_of_ne n9]
    refine ⟨(congrFun pop.bank _).trans prep.2.1,
      (saved_arg 1 (by decide) (by decide) (by decide)).trans flags.1,
      (saved_arg 4 (by decide) (by decide) (by decide)).trans flags.2,
      (congrFun pop.bank _).trans prep.2.2.2.1,(congrFun pop.bank _).trans prep.2.2.1,
      by rw [pop.heap];exact cut,?_,rd,reads,?_⟩
    · have sep := (List.nodup_append.mp (List.nodup_append.mp
        (List.nodup_append.mp (List.nodup_append.mp simple).1).1).1).1
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at sep
      exact ⟨⟨_,_,_,_,_,rd⟩,⟨_,move (by simp [descriptors]) low⟩,
        ⟨_,move (by simp [descriptors]) high⟩,sep.1.1,sep.1.2,sep.2.1⟩
    split
    next yes => exact payload.closed yes
    next no => rwa [Opening.Represents,ite_eq_right no] at tree
  intro yes
  rw [Opening.Represents,ite_eq_left yes] at tree
  exact (guards yes).shrinks tree p.low p.high p.points.symm bits

end DCH.Unified.Merger.TwoPhaseEngine.Refine
