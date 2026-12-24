module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanRegion
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {bottom : Word} {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact OracleArray
variable {a b u v out : State} {p d : ColumnRay.Shot} {sl sr : Slice (SiteInput S)}
  {other : Heap} {e f : EdgeEquality S T H} {z z' : Crossing.Contact}
  {events : List GuardWindowBridge.Schedule.Event}
variable {xs : List ℕ} {k : ℕ}
open GuardWindowBridge Schedule
variable {item : Event} {dir : Bool}

def eventRows (item : Event) := [item.slot,item.query.sep]

theorem Logged.region (log : Logged x sd h τ dir e a u v events item)
    (pre : Region u.heap base xs) : Region v.heap base (eventRows item ++ xs) := by
  obtain ⟨q,w,_,eq,_,issued⟩ := log
  rw [issued.exact]
  rw [←eq] at pre
  exact (pre.insert issued.fresh.1 _).insert issued.fresh.2 _

theorem batch_region (batch : Batch x sd h τ e f a b y out events)
    (pre : Region y.heap base xs) :
    ∃ ids : List ℕ, ids.length = 5 ∧ Region out.heap base (ids ++ xs) := by
  obtain ⟨q,r,job,g,push,_⟩ := batch.push
  obtain ⟨k,n,i,j,fk,fn,fi,fj,_,_,eq⟩ := push.alloc
  have before : Region g base (j::i::n::k::xs) := by
    rw [eq]
    exact (((pre.insert fk _).insert fn _).insert fi _).insert fj _
  refine ⟨[job.addr,j,i,n,k],rfl,?_⟩
  rw [push.heap]
  exact before.insert push.fresh _

theorem Deleted.perm (cut : Deleted (stashHead (reload t b)) a b u l r p d τ sl sr)
    (fork : Fork s t j w g n i l r) (plain : j.z.owner = none)
    (pl : Patched y.heap p true z τ e) (pr : Patched y.heap d false z' τ f) :
    (freshRows p d ++ descriptors j.z).Perm
      ((z.finish p.site true).ids ++ (z'.finish d.site false).ids) := by
  obtain ⟨_,_,_,lt,rt⟩ := cut.both
  obtain ⟨_,_,left⟩ := lt.trimmed
  obtain ⟨_,_,right⟩ := rt.trimmed
  have hl := pl.old
  have hr := pr.old
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := left.update
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := right.update
  obtain ⟨_,_,_,br,_⟩ := fork
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := br.allocation
  apply List.perm_iff_count.mpr
  intro k
  simp only [Crossing.Contact.finish,Crossing.Contact.bound,Crossing.Contact.line,hl,hr,
    Walk.trim,freshRows,Shot.cells,childShot,Shot.bound,DisjointCoreFront.boundary,Divide.child,Divide.pending,
    Divide.edge,takeSite,dropSite,ite_true,Bool.false_eq_true,ite_false,site_parts,descriptors,
    plain,Option.map_none,Option.map_some,Option.toList_some,Option.toList_none,List.count_append,
    List.count_cons,List.count_nil]
  omega

theorem Deleted.newRows {mid : State} {i₁ i₂ : Event}
    (cut : Deleted (stashHead (reload t b)) a b u l r p d τ sl sr)
    (fork : Fork s t j w g n i l r) (layout : Layout base s (j::js) [] bottom)
    (plain : j.z.owner = none) (hp : b.heap = flagged l r t.heap)
    (first : Logged x sd h τ false e a u mid events i₁)
    (second : Logged x sd h τ true f b mid v (i₁::events) i₂)
    (east : Changes (d.cells false) v.heap other) (west : Changes (p.cells true) other y.heap)
    (pl : Patched y.heap p true z τ e) (pr : Patched y.heap d false z' τ f)
    (keep : Seed.Contains base y.heap) (batch : Batch x sd h τ e f a b y out (i₂::i₁::events)) :
    ∃ frame ids, (ids : List ℕ).length = 5 ∧
      Region frame base (ids ++ eventRows i₂ ++ eventRows i₁) ∧
      Region out.heap frame ((z.finish p.site true :: z'.finish d.site false ::
        js.map Job.z).flatMap SiteData.ids) := by
  have old := cut.region fork layout hp
  rw [List.append_nil,←List.append_assoc] at old
  have live := second.region (first.region (old.perm ((cut.perm fork plain pl pr).append_right _)))
  have keys : y.heap.keys = v.heap.keys := by
    ext
    rw [Finmap.mem_keys,Finmap.mem_keys,west.mem,east.mem]
  have current := live.update keys (by
    intro k m
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp m
    exact (keep _ _ rd).trans (live.keep _ _ rd).symm)
  obtain ⟨ids,len,all⟩ := batch_region batch current
  rw [←List.append_assoc,←List.append_assoc,List.append_assoc _ _ ((js.map Job.z).flatMap _)] at all
  obtain ⟨frame,rest,extra⟩ := all.move.partition
  exact ⟨frame,ids,len,extra,rest⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
