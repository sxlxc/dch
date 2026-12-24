module
public import DCH.Unified.Merger.TwoPhaseEngine.PendingFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Fusion

theorem detached_cursor {z : SiteData} {a b l r : Word}
    (rd : g.lookup z.addr = some (siteRow z a b l r))
    (hdr : h.lookup z.addr = some (siteRow z a b l r w)) :
    field g z.addr 7 = field h z.addr 7 := by
  unfold field
  have eq (u : Word) : siteRow z a b l r u 7 = l := by simp [siteRow]
  simp only [rd,hdr,Option.map_some,Option.getD_some,eq]

theorem Pending.source_frame {bottom : Word} (p : Pending x sd τ j)
    (layout : Layout base s (j::js) done bottom) {f : Heap} (inc : Seed.Contains f base)
    (res : Resident x sd f s j.z)
    (chain : ChainAt (x.lane sd) τ S) (pin : PinnedLane x f sd)
    (cache : ∀ v ∈ x.lane sd, Access.Cache f v)
    (all : Access.AccurateLane f (x.lane sd) τ) :
    Nonempty (PayloadQuery j.state j.a j.d) ∧ ∃ w g n,
      Seed.Contains f (g.erase j.z.addr) ∧ field g j.z.addr 7 = field s.heap j.z.addr 7 ∧
      Source x sd τ s j w g n := by
  obtain ⟨⟨_,part,keys⟩,nd,_,work,head,zero,_⟩ := layout
  have reg := Region.of_split part keys nd
  simp only [footprint,List.map_cons,List.cons_append,List.flatMap_cons] at reg
  obtain ⟨⟨a,b,l,r,lo,hi,hdr,low,high⟩,_⟩ := work
  let w := front ((js.map Job.z).map SiteData.addr)
  have pos : s.reg (port 0) = .ptr j.z.addr := head
  obtain ⟨tree,ls,rs,cur⟩ := res.header _ _ _ _ _ hdr
  obtain ⟨g,cut,rd,rest,keep⟩ := isolate reg res.storage hdr
  have sub : Seed.Contains (g.erase j.z.addr) g := by
    intro i row lk
    rwa [Finmap.lookup_erase_ne (Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some lk)).1] at lk
  have outer : Seed.Contains f (g.erase j.z.addr) := fun _ _ lk => rest.keep _ _ (inc _ _ lk)
  have reads := res.reads pin cache outer (fun _ m => keep _ (List.mem_append_left _ m))
  obtain ⟨c,bits,oracle⟩ := all.colors res.visible.1 res.visible.2 (reads.mono sub)
    p.lane.subset (by rw [p.keys,Candidate.keys,List.length_map]) _ _ _ chain p.low p.high
    p.points.symm p.rows.ordered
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
    apply move _ (res.lines _ m)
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
    unfold TreeAt at tree
    split at tree
    next e => rw [ite_eq_left e];exact ⟨_,tree⟩
    next e => rwa [ite_eq_right e]
  intro yes
  unfold TreeAt at tree
  rw [ite_eq_left yes] at tree
  exact fresh_shrinks tree _ yes

theorem Pending.source (p : Pending x sd τ j)
    (layout : Layout base s (j::js) done) {f : Heap} (inc : Seed.Contains f base)
    (res : Resident x sd f s j.z)
    (chain : ChainAt (x.lane sd) τ S) (pin : PinnedLane x f sd)
    (cache : ∀ v ∈ x.lane sd, Access.Cache f v)
    (all : Access.AccurateLane f (x.lane sd) τ) :
    Nonempty (PayloadQuery j.state j.a j.d) ∧ ∃ w g n, Source x sd τ s j w g n := by
  obtain ⟨q,w,g,n,_,_,src⟩ := p.source_frame layout inc res chain pin cache all
  exact ⟨q,w,g,n,src⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
